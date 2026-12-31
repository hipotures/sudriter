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
impl Term {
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
    #[inline(always)]
    fn flip(&mut self, warp: &mut u32, lane_rng: &mut u32) -> bool {
        let mut d = ((draw(warp) as u64 * 3) >> 32) as u32;
        for _ in 0..6 {
            let slot = self.choose_slot(draw(lane_rng));
            let t = self.local(slot);
            let v = t.at(d);
            let same = peers(v) & !(1 << self.lane);
            let choices = ballot(v != 0 && same != 0);
            if choices != 0 {
                let ix = pick(choices, draw(warp));
                let others = shuffle(same, ix);
                let iy = pick(others, draw(warp));
                let x = shuffle(slot, ix) * 32 + ix;
                let y = shuffle(slot, iy) * 32 + iy;
                let o = draw(warp) & 1;
                let (e, f) = ((d + 1 + o) % 3, (d + 2 - o) % 3);
                let mut a = t.from_lane(ix);
                let mut b = t.from_lane(iy);
                a.xor(e, b.at(e));
                b.xor(f, a.at(f));
                self.put(x, a);
                self.put(y, b);
                self.settle(x);
                self.settle(y);
                return true;
            }
            d = if d == 2 { 0 } else { d + 1 };
        }
        false
    }
    #[inline(always)]
    fn plus(&mut self, warp: &mut u32, lane_rng: &mut u32) -> bool {
        let slot = self.choose_slot(draw(lane_rng));
        let t = self.local(slot);
        let occupied = ballot(!t.zero());
        if occupied == 0 {
            return false;
        }
        let ix = pick(occupied, draw(warp));
        let mut a = t.from_lane(ix);
        let partners = ballot(t.0 != a.0 && t.1 != a.1 && t.2 != a.2 && !t.zero());
        if partners == 0 {
            return false;
        }
        let iy = pick(partners, draw(warp));
        let mut b = t.from_lane(iy);
        let x = shuffle(slot, ix) * 32 + ix;
        let y = shuffle(slot, iy) * 32 + iy;
        let free = !self.occupied() & ((1 << S) - 1);
        let empty = ballot(self.occupied() == 0);
        let lanes = if empty != 0 { empty } else { ballot(free != 0) };
        if lanes == 0 {
            return false;
        }
        let iz = pick(lanes, draw(warp));
        let z = shuffle(free.trailing_zeros(), iz) * 32 + iz;
        let r = draw(warp);
        let d = ((r as u64 * 3) >> 32) as u32;
        let (e, f) = ((d + 1 + (r & 1)) % 3, (d + 2 - (r & 1)) % 3);
        // (a,b,c) + (x,y,z) -> (a+x,b,c) + (x,b+y,c) + (x,y,z+c).
        let mut mid = a;
        mid.xor(d, a.at(d) ^ b.at(d));
        mid.xor(e, b.at(e));
        a.xor(d, b.at(d));
        b.xor(f, a.at(f));
        self.put(x, a);
        self.put(y, b);
        self.put(z, mid);
        self.rank += 1;
        self.settle(x);
        self.settle(y);
        self.settle(z);
        true
    }
}

#[inline(always)]
unsafe fn walk<const S: usize>(
    current: *mut u32,
    best: *mut u32,
    state: *mut u32,
    steps: u32,
    nonce: u32,
    target: u32,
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
    // The host allocates exactly one record and two S * 96 arrays per warp.
    let (current, best, state) = unsafe {
        (
            current.add(offset),
            best.add(offset),
            state.add(w as usize * 4),
        )
    };
    let (rank, mut low, mut since) = unsafe { (*state, *state.add(1), *state.add(2)) };
    let mut walk = Walk {
        terms: [EMPTY; S],
        lane,
        rank,
    };
    walk.read(current);
    let mut warp = (nonce ^ w.wrapping_mul(0x85ebca6b)).max(1);
    let mut lane_rng = (warp ^ lane.wrapping_mul(0xc2b2ae35)).max(1);
    let mut flips = 0;
    let plateau = 32 << (2 * (w & 3));
    let slack = 2 + ((w >> 2) & 3);
    for _ in 0..steps {
        if low <= target || walk.rank < 2 {
            break;
        }
        let before = walk.rank;
        let flipped = walk.flip(&mut warp, &mut lane_rng);
        flips += flipped as u32;
        since = if walk.rank < before { 0 } else { since + 1 };
        if walk.rank < low {
            low = walk.rank;
            walk.write(best);
        }
        if since >= plateau || (!flipped && draw(&mut warp) & 7 == 0) {
            since = 0;
            if walk.rank >= low + slack
                || walk.rank >= S as u32 * 32
                || !walk.plus(&mut warp, &mut lane_rng)
            {
                walk.read(best);
                walk.rank = low;
            } else if walk.rank < low {
                low = walk.rank;
                walk.write(best);
            }
        }
    }
    walk.write(current);
    if lane == 0 {
        unsafe {
            *state = walk.rank;
            *state.add(1) = low;
            *state.add(2) = since;
            *state.add(3) = flips;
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
        ) {
            unsafe { walk::<$slots>(current, best, state, steps, nonce, target) }
        }
    };
}
entry!(walk32, 1);
entry!(walk64, 2);
entry!(walk128, 4);
