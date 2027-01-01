//! Partition by the next occupied normal form in a fixed order. Only
//! complete partitions have negative force. Undo restores one pivot at a time.
use super::*;
use sudriter_cert::classes::{Basis, Classes, Slot};
pub struct Labels2A;
impl Rule for Labels2A {
    fn id(&self) -> RuleId {
        RuleId::Labels2A
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && fits(s) && s.cap <= s.tensor.dims[2] + 5)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        decide(s, &b, &[], RuleId::Labels2A)
    }
}
pub(super) fn decide(
    s: &NodeState,
    b: &Budget,
    bans: &[(u8, u32, Step)],
    rule: RuleId,
) -> RuleOutcome {
    let mut deny = [vec![], vec![]];
    for &(a, x, _) in bans {
        deny[a as usize].push(x)
    }
    match decide_in(s, b, &deny) {
        Open => Open,
        Model(w) => Model(w),
        Excluded(trace) => Excluded(match rule {
            RuleId::Q4 => Step::Four(trace),
            RuleId::RestrictedRQ => Step::Restricted(bans.to_vec(), trace),
            _ => Step::Labels(trace),
        }),
    }
}

// Keep potentially large quotient proofs borrowed while trying other axes.
// Materialize the proof tree only once a complete partition closes.
pub(super) fn decide_in(s: &NodeState, b: &Budget, deny: &[Vec<u32>; 2]) -> RuleOutcome<Vec<u8>> {
    let t = &s.tensor;
    if !fits(s) {
        return Open;
    }
    s.classes(b.optimized, deny, |c| {
        let r = if deny.iter().all(Vec::is_empty) {
            s.cap
        } else {
            s.cap.min(c.ambient())
        };
        let mut trace = vec![];
        if r < c.dim {
            trace.push(7)
        } else if r - c.dim > 5 {
            return Open;
        } else if c.joint + (1usize << (r - c.dim)) <= r {
            trace.push(6)
        } else {
            let mut search = Search {
                c,
                b,
                r,
                trace: &mut trace,
                full: 1 << (r - c.dim),
                sub: [0; 32],
                piv: c.initial,
                undo: [0; 64],
                work: 0,
            };
            let done = search.visit(1, 0);
            b.stats.visited.fetch_add(search.work as u64, Relaxed);
            if !done {
                return if search.piv.len == r {
                    model(t, &search).map_or(Open, Model)
                } else {
                    Open
                };
            }
        }
        Excluded(trace)
    })
}
struct Search<'a> {
    c: &'a Classes,
    b: &'a Budget,
    r: usize,
    trace: &'a mut Vec<u8>,
    full: usize,
    sub: [u64; 32],
    piv: Basis,
    undo: [u8; 64],
    work: usize,
}
impl Search<'_> {
    /// Adjacent chambers ruled out by mass or order form one interval.
    fn interval(&mut self, code: u8) {
        if !self.b.optimized {
            self.trace.push(code);
            return;
        }
        if let Some(x) = self.trace.last_mut()
            && *x >= 64
            && *x < 255
        {
            *x += 1
        } else {
            self.trace.push(64)
        }
    }
    fn mass(&self, old: usize, start: usize) -> bool {
        let end = self.c.heavy;
        if old == 1 || end <= start || end - start > 192 || self.piv.len + self.full - old >= self.r
        {
            return false;
        }
        let mut pairs = [(0u64, 0usize); 192];
        let mut n = 0;
        for x in &self.c.choices[start..end] {
            let k = self.sub[..old].iter().map(|h| h ^ x.key).min().unwrap();
            if k != 0 {
                pairs[n] = (k, x.len as usize - 1);
                n += 1
            }
        }
        pairs[..n].sort_unstable();
        let mut sums = [0; 192];
        let mut m = 0;
        for g in pairs[..n].chunk_by(|x, y| x.0 == y.0) {
            sums[m] = g.iter().map(|x| x.1).sum::<usize>();
            m += 1
        }
        let take = self.full / old - 1;
        if m > take {
            sums[..m].select_nth_unstable_by(take, |x, y| y.cmp(x));
        }
        self.piv.len + self.full - old + sums[..take.min(m)].iter().sum::<usize>() < self.r
    }
    fn visit(&mut self, old: usize, start: usize) -> bool {
        let current = self.piv.len;
        let mut end = start;
        let mut hits = [Slot::default(); 16];
        if old == self.full {
            if current >= self.r {
                return false;
            }
            self.trace.push(0);
            return true;
        }
        if 2 * old != self.full && self.mass(old, start) {
            self.trace.push(5);
            return true;
        }
        'outer: for i in start..self.c.choices.len() {
            if current + self.c.upper(i, self.full - old) < self.r {
                break;
            }
            end = i + 1;
            self.work += 1;
            if self.work > self.b.nodes || self.work & 255 == 0 && self.b.expired() {
                return false;
            }
            let x = self.c.choices[i];
            let outside = self.c.upper(i + 1, self.full - 2 * old);
            // The first point of the affine half is x itself.
            self.sub[old] = x.key;
            hits[0] = x;
            let mut used = 1;
            let mut upper = current + outside + x.len as usize;
            if upper + (old - 1) * (x.len as usize) < self.r {
                self.interval(33);
                continue;
            }
            for j in 1..old {
                let q = x.key ^ self.sub[j];
                self.sub[old + j] = q;
                if q == 0 {
                    self.interval(16 + j as u8);
                    continue 'outer;
                }
                if let Some(y) = self.c.lookup(q) {
                    if (y.index as usize) < i {
                        self.interval(16 + j as u8);
                        continue 'outer;
                    }
                    hits[used] = y;
                    used += 1;
                    upper += y.len as usize;
                }
                if upper + (old - 1 - j) * (x.len as usize) < self.r {
                    self.interval(33 + j as u8);
                    continue 'outer;
                }
            }
            for &hit in &hits[..used] {
                for &word in self.c.words(hit) {
                    let mut v = word;
                    while v != 0 {
                        let k = v.trailing_zeros() as usize;
                        if self.piv.rows[k] == 0 {
                            self.undo[self.piv.len] = k as u8;
                            self.piv.rows[k] = v;
                            self.piv.len += 1;
                            break;
                        }
                        v ^= self.piv.rows[k]
                    }
                }
            }
            if self.piv.len + outside < self.r {
                self.trace.push(3)
            } else {
                self.trace.push(4);
                if !self.visit(old * 2, i + 1) {
                    return false;
                }
            }
            for &k in &self.undo[current..self.piv.len] {
                self.piv.rows[k as usize] = 0
            }
            self.piv.len = current;
        }
        if current >= self.r {
            return false;
        }
        // Predict the last interval length relative to the heavy frontier.
        if self.b.optimized
            && let Some(&v) = self.trace.last()
            && v >= 64
        {
            let distance = self.c.heavy.saturating_sub(end);
            if end <= self.c.heavy && distance < 8 {
                self.trace.pop();
                self.trace.push(8 + distance as u8);
                return true;
            }
        }
        self.trace.push(0);
        true
    }
}
/// Express each slice in an independent subset of the available products.
fn model(t: &TensorF2, search: &Search<'_>) -> Option<Vec<Term>> {
    let mut piv = [(0u64, 0u64); 64];
    let mut words = vec![];
    let c = search.c;
    for &w in c.zero.iter().chain(
        search.sub[1..search.full]
            .iter()
            .filter_map(|&q| c.lookup(q))
            .flat_map(|x| c.words(x)),
    ) {
        let mut x = w;
        let mut y = 0;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if piv[i].0 == 0 {
                if words.len() >= 64 {
                    return None;
                }
                piv[i] = (x, y ^ (1 << words.len()));
                words.push(w);
                break;
            }
            x ^= piv[i].0;
            y ^= piv[i].1
        }
    }
    if words.len() > search.r {
        return None;
    }
    let [a, b, _] = t.dims;
    let mut result: Vec<_> = words
        .iter()
        .map(|&w| {
            let mut u = 0;
            let mut v = 0;
            for i in 0..a {
                let q = w >> (i * b) & ((1 << b) - 1);
                if q != 0 {
                    u |= 1 << i;
                    v = q as u32
                }
            }
            [u, v, 0]
        })
        .collect();
    for (j, word) in t.slices().into_iter().enumerate() {
        let mut x = word as u64;
        let mut y = 0;
        while x != 0 {
            let (v, m) = piv[x.trailing_zeros() as usize];
            if v == 0 {
                return None;
            }
            x ^= v;
            y ^= m
        }
        for (i, r) in result.iter_mut().enumerate() {
            if y >> i & 1 == 1 {
                r[2] |= 1 << j
            }
        }
    }
    result.retain(|t| t[2] != 0);
    t.verified(&result).then_some(result)
}
