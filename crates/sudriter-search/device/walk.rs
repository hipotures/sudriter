//! Binary flip walks. One independent walk per warp, one to four triples
//! per lane. The ATS warp layout and moves operate on raw coordinates here.
//! No device output is a proof or a trusted decomposition.
#![no_std]
#![feature(abi_ptx, asm_experimental_arch)]

use core::arch::asm;

// Every collective is reached by all 32 lanes with the same iteration count.
// The random stream used for control flow is uniform across a warp. A second
// stream per lane selects one occupied slot for the next partner probe.
#[inline(always)]
fn ballot(flag: bool) -> u32 {
    let v;
    unsafe {
        asm!("{{ .reg .pred p; setp.ne.u32 p, {}, 0; vote.sync.ballot.b32 {}, p, 0xffffffff; }}",
            in(reg32) flag as u32, out(reg32) v, options(nostack, nomem));
    }
    v
}
#[inline(always)]
fn peers(key: u32) -> u32 {
    let mask;
    unsafe {
        asm!("match.any.sync.b32 {}, {}, 0xffffffff;", out(reg32) mask, in(reg32) key, options(nostack, nomem));
    }
    mask
}
#[inline(always)]
fn shuffle(word: u32, lane: u32) -> u32 {
    let result;
    unsafe {
        asm!("shfl.sync.idx.b32 {}, {}, {}, 31, 0xffffffff;", out(reg32) result,
            in(reg32) word, in(reg32) lane, options(nostack, nomem));
    }
    result
}
// Use a butterfly on the sm_70 target. Hardware redux needs sm_80.
#[inline(always)]
fn warp_min(mut value: u32, lane: u32) -> u32 {
    for offset in [16, 8, 4, 2, 1] {
        value = value.min(shuffle(value, lane ^ offset));
    }
    value
}
#[inline(always)]
fn warp_sum(mut value: u32, lane: u32) -> u32 {
    for offset in [16, 8, 4, 2, 1] {
        value += shuffle(value, lane ^ offset);
    }
    value
}
#[inline(always)]
fn draw(state: &mut u32) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    state.wrapping_mul(0x9e3779b1)
}
#[inline(always)]
fn pick(mask: u32, random: u32) -> u32 {
    let n = ((mask.count_ones() as u64 * random as u64) >> 32) as u32 + 1;
    let lane;
    // Find the n-th set bit starting at bit zero (one-based offset).
    unsafe {
        asm!("fns.b32 {}, {}, 0, {};", out(reg32) lane, in(reg32) mask, in(reg32) n, options(nostack, nomem));
    }
    lane
}

#[derive(Clone, Copy)]
struct Term(u32, u32, u32);
const EMPTY: Term = Term(0, 0, 0);
enum Move {
    Miss,
    Flip,
    Reduction,
}
// A plus can create a directed flip against an external term. Its two
// seven-bit coordinates need not occupy different lanes.
const DIRECTED: u32 = 1 << 31;
#[inline(always)]
fn flip_key(x: u32, y: u32, d: u32, e: u32, f: u32) -> u32 {
    x.min(y) | (x.max(y) << 7) | (d << 14) | ((if x < y { e } else { f }) << 16)
}
impl Term {
    #[inline(always)]
    fn weight(self) -> u32 {
        self.0.count_ones() + self.1.count_ones() + self.2.count_ones()
    }
    #[inline(always)]
    fn matches(self, other: Self) -> u32 {
        (self.0 == other.0) as u32 + (self.1 == other.1) as u32 + (self.2 == other.2) as u32
    }
    #[inline(always)]
    fn split(mut self, mut b: Self, d: u32, e: u32, f: u32) -> (Self, Self, Self) {
        // (a,b,c) + (x,y,z) -> (a+x,b,c) + (x,b+y,c) + (x,y,z+c).
        let mut mid = self;
        mid.xor(d, self.at(d) ^ b.at(d));
        mid.xor(e, b.at(e));
        self.xor(d, b.at(d));
        b.xor(f, self.at(f));
        (self, mid, b)
    }
    #[inline(always)]
    fn at(self, d: u32) -> u32 {
        if d == 0 {
            self.0
        } else if d == 1 {
            self.1
        } else {
            self.2
        }
    }
    #[inline(always)]
    fn xor(&mut self, d: u32, v: u32) {
        if d == 0 {
            self.0 ^= v
        } else if d == 1 {
            self.1 ^= v
        } else {
            self.2 ^= v
        }
    }
    #[inline(always)]
    fn zero(self) -> bool {
        (self.0 == 0) | (self.1 == 0) | (self.2 == 0)
    }
    #[inline(always)]
    fn from_lane(self, lane: u32) -> Self {
        Self(
            shuffle(self.0, lane),
            shuffle(self.1, lane),
            shuffle(self.2, lane),
        )
    }
}

// Warp locations have five low bits for the lane, then the register slot.
struct Walk<const S: usize> {
    terms: [Term; S],
    lane: u32,
    rank: u32,
}
impl<const S: usize> Walk<S> {
    // Each lane owns its column in the [slot][mode][lane] layout.
    #[inline(always)]
    fn read(&mut self, ptr: *const u32) {
        for (i, t) in self.terms.iter_mut().enumerate() {
            unsafe {
                let p = ptr.add(i * 96);
                *t = Term(*p, *p.add(32), *p.add(64));
            }
        }
    }
    #[inline(always)]
    fn write(&self, ptr: *mut u32) {
        for (i, t) in self.terms.iter().enumerate() {
            unsafe {
                let p = ptr.add(i * 96);
                *p = t.0;
                *p.add(32) = t.1;
                *p.add(64) = t.2;
            }
        }
    }
    #[inline(always)]
    fn local(&self, slot: u32) -> Term {
        let mut r = EMPTY;
        for (j, t) in self.terms.iter().enumerate() {
            if slot == j as u32 {
                r = *t
            }
        }
        r
    }
    #[inline(always)]
    fn get(&self, id: u32) -> Term {
        self.local(id >> 5).from_lane(id & 31)
    }
    #[inline(always)]
    fn put(&mut self, id: u32, term: Term) {
        for (j, t) in self.terms.iter_mut().enumerate() {
            if id == j as u32 * 32 + self.lane {
                *t = term
            }
        }
    }
    #[inline(always)]
    fn occupied(&self) -> u32 {
        let mut live = 0;
        for (j, t) in self.terms.iter().enumerate() {
            live |= ((t.0 != 0) as u32) << j;
        }
        live
    }
    #[inline(always)]
    fn choose_slot(&self, rand: u32) -> u32 {
        if S == 1 {
            return 0;
        }
        let live = self.occupied();
        if live == 0 { 0 } else { pick(live, rand) }
    }
    // Change which pairs are visible to match.any without moving terms
    // through global memory. Permute slot s0 across lanes with a warp-uniform
    // XOR involution, then exchange s0 <-> s1 on ~half the lanes so terms
    // migrate across every slot pair while preserving the exact term multiset.
    #[inline(always)]
    fn reshuffle(&mut self, random: u32, swap: bool) {
        let partner = self.lane ^ (1 + (((random >> 16) * 31) >> 16));
        let s0 = (random as usize) & (S - 1);
        let step = 1 + ((((random >> 2) & 0x3fff) * (S as u32 - 1)) >> 14) as usize;
        let s1 = (s0 + step) & (S - 1);
        let mut a = EMPTY;
        let mut b = EMPTY;
        for (i, t) in self.terms.iter().enumerate() {
            if i == s0 {
                a = *t;
            }
            if i == s1 {
                b = *t;
            }
        }
        // Keep shfl.sync warp-uniform; the cross-slot swap is lane-local.
        a = a.from_lane(partner);
        if swap {
            let tmp = a;
            a = b;
            b = tmp;
        }
        for (i, t) in self.terms.iter_mut().enumerate() {
            if i == s0 {
                *t = a;
            } else if i == s1 {
                *t = b;
            }
        }
    }
    // Keep an equal-rank anchor only when it does not increase total
    // support. Read the resident anchor only on a plateau or return.
    #[inline(always)]
    fn drift(&self, best: *mut u32) {
        let mut current = 0;
        let mut previous = 0;
        for (i, t) in self.terms.iter().enumerate() {
            current += t.weight();
            unsafe {
                let p = best.add(i * 96);
                previous += Term(*p, *p.add(32), *p.add(64)).weight();
            }
        }
        // Even a full warp has at most 128 * 96 nonzero coefficients.
        let weights = warp_sum(current | (previous << 16), self.lane);
        if (weights & 0xffff) <= weights >> 16 {
            self.write(best);
        }
    }
    // Merge pairs sharing two factors, removing zero factors. A merge
    // touches only its destination, so the chain is bounded by the rank.
    #[inline(always)]
    fn settle(&mut self, mut id: u32) {
        loop {
            let q = self.get(id);
            if q.0 | q.1 | q.2 == 0 {
                return;
            }
            if q.zero() {
                self.put(id, EMPTY);
                self.rank -= 1;
                return;
            }
            let mut slot = u32::MAX;
            let mut merged = EMPTY;
            for (j, t) in self.terms.iter().enumerate() {
                let a = q.0 == t.0;
                let b = q.1 == t.1;
                let c = q.2 == t.2;
                let same = (a & b) | (a & c) | (b & c);
                if same && id != (j as u32 * 32 + self.lane) && !t.zero() {
                    slot = j as u32;
                    merged = *t;
                    if !a {
                        merged.0 ^= q.0;
                    } else if !b {
                        merged.1 ^= q.1;
                    } else {
                        merged.2 ^= q.2;
                    }
                }
            }
            let matched = ballot(slot != u32::MAX);
            if matched == 0 {
                return;
            }
            let dst = matched.trailing_zeros();
            self.put(id, EMPTY);
            self.rank -= 1;
            id = shuffle(slot, dst) * 32 + dst;
            self.put(id, merged);
        }
    }
    // ATS F2 subgroup reduction. All members have the same d factor.
    // The dependency xor(e_i) = 0 lets us remove one member k and xor
    // f_k into the other f_i. Each lane examines one of 32 subsets, on
    // both remaining axes. Five seven-bit slot IDs fit in one word.
    #[inline(always)]
    fn group_reduce(
        &mut self,
        slot: u32,
        members: u32,
        d: u32,
        all_slots: bool,
        warp: &mut u32,
    ) -> bool {
        let r = draw(warp);
        let e = (d + 1 + (r & 1)) % 3;
        let f = (d + 2 - (r & 1)) % 3;
        let anchor = if all_slots {
            shuffle(self.local(slot).at(d), pick(members, draw(warp)))
        } else {
            0
        };
        let mut ids = 0u64;
        let mut count = 0u32;
        let mut left = 0;
        let mut right = 0;
        for i in 0..if all_slots { S } else { 1 } {
            let s = if all_slots { i as u32 } else { slot };
            let t = self.local(s);
            let mask = if all_slots {
                ballot(t.at(d) == anchor)
            } else {
                members
            };
            let rot = (r >> 8) & 31;
            let mut candidates = mask.rotate_right(rot);
            while candidates != 0 && count < 5 {
                let lane = (candidates.trailing_zeros() + rot) & 31;
                candidates &= candidates - 1;
                let id = (shuffle(s, lane) << 5) | lane;
                ids |= (id as u64) << (7 * count);
                let x = shuffle(t.at(e), lane);
                let y = shuffle(t.at(f), lane);
                if self.lane & (1 << count) != 0 {
                    left ^= x;
                    right ^= y;
                }
                count += 1;
            }
            if count == 5 {
                break;
            }
        }
        let active = self.lane != 0 && self.lane < (1 << count);
        let lhs = ballot(active && left == 0);
        let rhs = ballot(active && right == 0);
        if lhs | rhs == 0 {
            return false;
        }
        let (mut dep, other) = if lhs != 0 {
            (lhs.trailing_zeros(), f)
        } else {
            (rhs.trailing_zeros(), e)
        };
        let id = |k: u32| ((ids >> (7 * k)) & 127) as u32;
        let remove = id(dep.trailing_zeros());
        let pivot = self.get(remove).at(other);
        self.put(remove, EMPTY);
        self.rank -= 1;
        dep &= dep - 1;
        // Update the complete relation before any pair merge changes a
        // participating term. The slots stay fixed even when terms die.
        let mut todo = dep;
        while todo != 0 {
            let dst = id(todo.trailing_zeros());
            for (j, t) in self.terms.iter_mut().enumerate() {
                if (j as u32 * 32 + self.lane) == dst {
                    t.xor(other, pivot);
                }
            }
            todo &= todo - 1;
        }
        while dep != 0 {
            self.settle(id(dep.trailing_zeros()));
            dep &= dep - 1;
        }
        true
    }

    #[inline(always)]
    fn flip(&mut self, warp: &mut u32, lane_rng: &mut u32, probes: u32, inverse: &mut u32) -> Move {
        let avoid = *inverse;
        *inverse = 0;
        if avoid & DIRECTED != 0 {
            let (x, y, d) = (avoid & 127, (avoid >> 7) & 127, (avoid >> 14) & 3);
            let (mut a, mut b) = (self.get(x), self.get(y));
            // A merge during settlement may have consumed this witness.
            if a.at(d) != 0 && a.at(d) == b.at(d) {
                let o = draw(warp) & 1;
                let (e, f) = ((d + 1 + o) % 3, (d + 2 - o) % 3);
                a.xor(e, b.at(e));
                b.xor(f, a.at(f));
                self.put(x, a);
                self.put(y, b);
                self.settle(x);
                self.settle(y);
                *inverse = flip_key(x, y, d, e, f);
                return Move::Flip;
            }
        }
        let mut d = ((draw(warp) as u64 * 3) >> 32) as u32;
        for probe in 0..probes {
            let slot = self.choose_slot(draw(lane_rng));
            let t = self.local(slot);
            let v = t.at(d);
            let same = peers(v) & !(1 << self.lane);
            let choices = ballot(v != 0 && same != 0);
            if choices != 0 {
                let ix = pick(choices, draw(warp));
                let others = shuffle(same, ix);
                if others & (others - 1) != 0
                    && self.group_reduce(slot, others | (1 << ix), d, false, warp)
                {
                    return Move::Reduction;
                }
                let iy = if others & (others - 1) == 0 {
                    others.trailing_zeros()
                } else {
                    pick(others, draw(warp))
                };
                let x = shuffle(slot, ix) * 32 + ix;
                let y = shuffle(slot, iy) * 32 + iy;
                let o = draw(warp) & 1;
                let (e, f) = ((d + 1 + o) % 3, (d + 2 - o) % 3);
                // Canonical orientation also catches the swapped inverse.
                let key = flip_key(x, y, d, e, f);
                if key == avoid && probe + 1 < probes {
                    d = (d + 1) % 3;
                    continue;
                }
                // Only two lanes change. Exchange just the required factor
                // and defer full pair settlement until a match is possible.
                let is_x = self.lane == ix;
                let dst = if is_x { e } else { f };
                let add = shuffle(t.at(if is_x { f } else { e }), if is_x { iy } else { ix });
                let changed = t.at(dst) ^ add;
                let ex = shuffle(changed, ix);
                let fy = shuffle(changed, iy);
                let mut match_possible = false;
                for (j, term) in self.terms.iter_mut().enumerate() {
                    if j as u32 == slot && (is_x || self.lane == iy) {
                        term.xor(dst, add);
                    } else {
                        match_possible |= term.at(e) == ex || term.at(f) == fy;
                    }
                }
                if ex == 0 || fy == 0 || ballot(match_possible) != 0 {
                    self.settle(x);
                    self.settle(y);
                }
                *inverse = key;
                return Move::Flip;
            }
            d = if d == 2 { 0 } else { d + 1 };
        }
        Move::Miss
    }
    #[inline(always)]
    fn plus(
        &mut self,
        warp: &mut u32,
        lane_rng: &mut u32,
        policy: u32,
        phase: u32,
        next: &mut u32,
    ) -> bool {
        let live = self.occupied();
        let occupied = ballot(live != 0);
        if occupied == 0 {
            return false;
        }
        // Keep a random cohort throughout. The overlap cohorts alternate
        // between random selection and distance minimization every 16 pluses.
        let overlap = policy != 0 && phase & 16 == 0;
        let proposals = if policy == 3 { 4 } else { 1 };
        let mut choice = 0;
        let mut best_score = 0;
        for _ in 0..proposals {
            let slot = self.choose_slot(draw(lane_rng));
            let t = self.local(slot);
            let ix = pick(occupied, draw(warp));
            let a = t.from_lane(ix);
            let mut partners = ballot(t.matches(a) == 0 && !t.zero());
            if partners == 0 {
                continue;
            }
            if overlap {
                let i = (t.0 ^ a.0).count_ones();
                let j = (t.1 ^ a.1).count_ones();
                let k = (t.2 ^ a.2).count_ones();
                let score = i + j + k + if policy == 2 { i.min(j).min(k) << 6 } else { 0 };
                let cost = if (partners >> self.lane) & 1 == 0 {
                    u32::MAX
                } else {
                    score
                };
                let lowest = warp_min(cost, self.lane);
                partners = ballot(cost == lowest);
            }
            let iy = pick(partners, draw(warp));
            let x = shuffle(slot, ix) * 32 + ix;
            let y = shuffle(slot, iy) * 32 + iy;
            let r = draw(warp);
            let d = ((r as u64 * 3) >> 32) as u32;
            let (e, f) = ((d + 1 + (r & 1)) % 3, (d + 2 - (r & 1)) % 3);
            let mut score = 1;
            if proposals > 1 {
                // ATS external-witness plus. Prefer immediate pair merges,
                // then new flip partners, then lower support growth.
                let b = t.from_lane(iy);
                let (l, m, n) = a.split(b, d, e, f);
                let mut links = 0;
                let mut touched = 0;
                // Use the register multiplexer even when LLVM elects to
                // keep this scoring loop rolled for four slots per lane.
                for j in 0..S as u32 {
                    let other = self.local(j);
                    let id = (j * 32) | self.lane;
                    if id != x && id != y && !other.zero() {
                        let u = other.matches(l);
                        let v = other.matches(m);
                        let w = other.matches(n);
                        touched |= ((u >= 2) as u32)
                            | (((v >= 2) as u32) << 1)
                            | (((w >= 2) as u32) << 2)
                            | (((u == 3) as u32) << 3)
                            | (((v == 3) as u32) << 4)
                            | (((w == 3) as u32) << 5);
                        links += ((u.max(v).max(w) >= 2) as u32) << 10;
                        links += (other.at(d) == l.at(d)) as u32
                            + (other.at(e) == m.at(e)) as u32
                            + (other.at(f) == n.at(f)) as u32;
                    }
                }
                let links = warp_sum(links, self.lane);
                let mut raw = 0;
                let mut exact = 0;
                for bit in [1, 2, 4] {
                    raw += (ballot(touched & bit != 0) != 0) as u32;
                    exact += (ballot(touched & (bit << 3) != 0) != 0) as u32;
                }
                let merges = raw.min(links >> 10);
                let gain = merges + exact.min(merges);
                let growth_score =
                    289 + a.weight() + b.weight() - l.weight() - m.weight() - n.weight();
                score = (gain << 27) + (links << 9) + growth_score;
            }
            if score > best_score {
                best_score = score;
                choice = x | (y << 7) | (d << 14) | (e << 16) | (f << 18);
            }
        }
        if best_score == 0 {
            return false;
        }
        let (x, y) = (choice & 127, (choice >> 7) & 127);
        let (d, e, f) = ((choice >> 14) & 3, (choice >> 16) & 3, choice >> 18);
        let free = !live & ((1 << S) - 1);
        let mut lanes = ballot(free != 0);
        if lanes == 0 {
            return false;
        }
        let other = lanes & !((1 << (x & 31)) | (1 << (y & 31)));
        if other != 0 {
            lanes = other;
        }
        if S > 1 {
            let load = if lanes & (1 << self.lane) != 0 {
                live.count_ones()
            } else {
                u32::MAX
            };
            let lowest = warp_min(load, self.lane);
            lanes = ballot(load == lowest);
        }
        let iz = pick(lanes, draw(warp));
        let z = shuffle(free.trailing_zeros(), iz) * 32 + iz;
        let (a, mid, b) = self.get(x).split(self.get(y), d, e, f);
        self.put(x, a);
        self.put(y, b);
        self.put(z, mid);
        self.rank += 1;
        self.settle(x);
        self.settle(y);
        self.settle(z);
        if policy == 3 {
            let mut witness = 0;
            for (j, t) in self.terms.iter().enumerate() {
                let id = (j as u32 * 32) | self.lane;
                if id != x && id != y && id != z {
                    let pair = DIRECTED | (id << 7);
                    if t.at(d) == a.at(d) {
                        witness = pair | x | (d << 14);
                    } else if t.at(e) == mid.at(e) {
                        witness = pair | z | (e << 14);
                    } else if t.at(f) == b.at(f) {
                        witness = pair | y | (f << 14);
                    }
                }
            }
            let available = ballot(witness != 0);
            *next = if available == 0 {
                0
            } else {
                shuffle(witness, pick(available, draw(warp)))
            };
        }
        true
    }
}

// Matches cuda/persistence.rs. Keep the 32 lane loads aligned to a
// 32-byte sector. The final sector holds the warp's control state.
const HISTORY_WORDS: usize = 40;
#[inline(always)]
unsafe fn walk<const S: usize>(
    current: *mut u32,
    best: *mut u32,
    state: *mut u32,
    steps: u32,
    nonce: u32,
    target: u32,
    history: *mut u32,
    accumulate: u32,
) {
    let (tid, block, width): (u32, u32, u32);
    unsafe {
        asm!("mov.u32 {}, %tid.x;",out(reg32) tid);
        asm!("mov.u32 {}, %ctaid.x;",out(reg32) block);
        asm!("mov.u32 {}, %ntid.x;",out(reg32) width);
    }
    let lane = tid & 31;
    let w = (tid + block * width) >> 5;
    let offset = w as usize * S * 96 + lane as usize;
    // Each warp owns two S * 96 term arrays, a four-word host-facing
    // record and its device-only history. Cohort replacement clears both.
    let (current, best, state, history) = unsafe {
        (
            current.add(offset),
            best.add(offset),
            state.add(w as usize * 4),
            history.add(w as usize * HISTORY_WORDS),
        )
    };
    // Only lane zero accesses the shared record. This also covers walks
    // that are already at target before the first move.
    let field = |buffer: *mut u32, i| {
        shuffle(
            if lane == 0 {
                unsafe { *buffer.add(i) }
            } else {
                0
            },
            0,
        )
    };
    let rank = field(state, 0);
    let mut low = field(state, 1);
    if steps == 0 || low <= target {
        if lane == 0 && accumulate == 0 {
            unsafe { *state.add(3) = 0 };
        }
        return;
    }
    let progress = field(state, 2);
    let mut since = progress & 0xffff;
    let mut phase = (progress >> 16) & 31;
    let mut stagnant = progress >> 21;
    let mut walk = Walk {
        terms: [EMPTY; S],
        lane,
        rank,
    };
    walk.read(current);
    // Xorshift preserves a nonzero state. A zero warp RNG therefore
    // identifies a new walk even when all stagnation counters happen
    // to return to zero at the end of a previous launch.
    let mut warp = field(history, 32);
    let mut lane_rng = unsafe { *history.add(lane as usize) };
    let mut inverse = field(history, 33);
    let window = field(history, 34);
    let mut sequence = window & 1023;
    let mut probes = (window >> 10) & 63;
    let mut misses = window >> 16;
    if warp == 0 {
        warp = (nonce ^ w.wrapping_mul(0x85ebca6b)).max(1);
        lane_rng = (warp ^ lane.wrapping_mul(0xc2b2ae35)).max(1);
        probes = 6;
        // The flip fast path checks only changed factors. Settle the
        // initial decomposition before the first move of this walk.
        for id in 0..(S as u32 * 32) {
            walk.settle(id);
        }
        if walk.rank < low {
            low = walk.rank;
            walk.write(best);
        }
    }
    let mut flips = 0;
    let plateau = 32u32 << (2 * (w & 3));
    let slack = 2 + ((w >> 2) & 3);
    let policy = (w >> 4) & 3;
    let reload_limit = 320_000u32.div_ceil(plateau).clamp(16, 1023);
    // Count completed moves across kernel boundaries. The two adaptation
    // intervals divide 1024, so only ten bits of history are required.
    let end = sequence.wrapping_add(steps);
    while sequence != end {
        if low <= target || walk.rank < 2 {
            break;
        }
        sequence = sequence.wrapping_add(1);
        if S > 1 && sequence & 127 == 64 {
            walk.reshuffle(draw(&mut warp), (draw(&mut lane_rng) >> 31) != 0);
            inverse = 0;
        }
        let before = walk.rank;
        let missed = match walk.flip(&mut warp, &mut lane_rng, probes, &mut inverse) {
            Move::Miss => {
                misses += 1;
                true
            }
            Move::Flip => {
                flips += 1;
                false
            }
            Move::Reduction => false,
        };
        if sequence & 511 == 0 {
            if misses == 0 && probes > 2 {
                probes -= 1;
            } else if misses >= 4 && probes < 32 {
                probes += 1;
            }
            misses = 0;
        }
        since = if walk.rank < before { 0 } else { since + 1 };
        if walk.rank < low {
            low = walk.rank;
            stagnant = 0;
            walk.write(best);
        } else if walk.rank == low && before > low && policy != 0 {
            walk.drift(best);
        }
        let stalled = since >= plateau;
        if stalled || (missed && draw(&mut warp) & 7 == 0) {
            inverse = 0;
            if stalled {
                since = 0;
                stagnant += 1;
            }
            let mut moved = false;
            // A group spanning several slots in the same lane is invisible
            // to a single match.any. Scan all slots before adding rank.
            if S > 1 {
                let occupied = ballot(walk.occupied() != 0);
                if occupied != 0 {
                    let slot = walk.choose_slot(draw(&mut lane_rng));
                    let axis = ((draw(&mut warp) as u64 * 3) >> 32) as u32;
                    moved = walk.group_reduce(slot, occupied, axis, true, &mut warp);
                }
            }
            let reset =
                (walk.rank > low && stagnant >= reload_limit) || stagnant >= 2 * reload_limit;
            if !moved && !reset {
                if walk.rank == low && policy != 0 {
                    walk.drift(best);
                }
                let burst = if stalled && (w & 64) != 0 && (walk.rank == low || stagnant >= 4) {
                    1 + (draw(&mut warp) & 3)
                } else {
                    1
                };
                for _ in 0..burst {
                    if walk.rank >= low + slack
                        || walk.rank >= S as u32 * 32
                        || !walk.plus(&mut warp, &mut lane_rng, policy, phase, &mut inverse)
                    {
                        break;
                    }
                    moved = true;
                    phase = (phase + 1) & 31;
                    if walk.rank < low {
                        break;
                    }
                }
            }
            if !moved && stalled {
                walk.read(best);
                walk.rank = low;
                stagnant = 0;
            } else if walk.rank < low {
                low = walk.rank;
                since = 0;
                stagnant = 0;
                walk.write(best);
            }
        }
    }
    walk.write(current);
    unsafe { *history.add(lane as usize) = lane_rng };
    if lane == 0 {
        unsafe {
            *history.add(32) = warp;
            *history.add(33) = inverse;
            *history.add(34) = (sequence & 1023) | (probes << 10) | (misses << 16);
            *state = walk.rank;
            *state.add(1) = low;
            *state.add(2) = since | (phase << 16) | (stagnant.min(2047) << 21);
            *state.add(3) = if accumulate != 0 {
                (*state.add(3)).wrapping_add(flips)
            } else {
                flips
            };
        }
    }
}

macro_rules! entry {
    ($name:ident, $slots:literal) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "ptx-kernel" fn $name(
            current: *mut u32,
            best: *mut u32,
            state: *mut u32,
            steps: u32,
            nonce: u32,
            target: u32,
            history: *mut u32,
            accumulate: u32,
        ) {
            unsafe {
                walk::<$slots>(
                    current, best, state, steps, nonce, target, history, accumulate,
                )
            }
        }
    };
}
entry!(walk32, 1);
entry!(walk64, 2);
entry!(walk128, 4);
