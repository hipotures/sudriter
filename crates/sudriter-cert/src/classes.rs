//! Canonical data for checking partitions of the simple products.
//! Normal forms and ordering are part of the proof language.
use super::{TensorF2, ones};
use std::cell::RefCell;
#[derive(Clone, Copy, Debug, Default)]
pub struct Slot {
    pub key: u64,
    pub offset: u32,
    pub len: u16,
    pub index: u16,
}
pub const NONE: u16 = u16::MAX;
const TABLE_BITS: usize = 18;
#[derive(Default)]
pub struct Classes {
    slots: Vec<Slot>,
    mask: usize,
    table: Vec<u16>,
    duplicates: Vec<usize>,
    links: Vec<(u64, u16)>,
    scratch: Vec<u64>,
    pub zero: Vec<u64>,
    pool: Vec<u64>,
    pub choices: Vec<Slot>,
    pub prefix: Vec<usize>,
    pub heavy: usize,
    pub initial: Basis,
    pub joint: usize,
    pub dim: usize,
}
#[derive(Clone, Copy, Debug)]
pub struct Basis {
    pub rows: [u64; 64],
    pub len: usize,
}
impl Default for Basis {
    fn default() -> Self {
        Self {
            rows: [0; 64],
            len: 0,
        }
    }
}
impl Basis {
    #[inline]
    pub fn add(&mut self, mut x: u64) -> bool {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if self.rows[i] == 0 {
                self.rows[i] = x;
                self.len += 1;
                return true;
            }
            x ^= self.rows[i]
        }
        false
    }
    pub fn extend(&mut self, ws: &[u64]) {
        for &w in ws {
            self.add(w);
        }
    }
}
thread_local! {static STORAGE:RefCell<Classes>=RefCell::default();}
pub fn with_classes<T>(t: &TensorF2, deny: &[Vec<u32>; 2], f: impl FnOnce(&Classes) -> T) -> T {
    STORAGE.with_borrow_mut(|s| {
        s.build(t, deny);
        f(s)
    })
}
#[inline]
fn hash(key: u64) -> usize {
    (key.wrapping_mul(0x9e3779b97f4a7c15) >> (64 - TABLE_BITS)) as usize
}
impl Classes {
    fn reset(&mut self, capacity: usize) {
        assert!(capacity < NONE as usize);
        // Most labels occur once. Sparse probing avoids a second filter
        // update on every insertion. The largest table uses 512 KiB and
        // still has more than four buckets per possible label.
        let size = (16 * capacity)
            .clamp(64, 1 << TABLE_BITS)
            .next_power_of_two();
        self.mask = size - 1;
        self.table.clear();
        self.table.resize(size, 0);
        self.slots.clear();
        self.slots.reserve(capacity);
        self.pool.clear();
        self.pool.reserve(capacity);
        self.duplicates.clear();
        self.links.clear();
        self.zero.clear();
        self.choices.clear();
    }
    fn insert(&mut self, key: u64, word: u64) {
        // a+b <= 16, hence at most 255^2 simple matrices. A u16
        // can index every duplicate link, with a separate sentinel.
        let mut bucket = hash(key) & self.mask;
        loop {
            let entry = self.table[bucket];
            if entry == 0 {
                self.slots.push(Slot {
                    key,
                    offset: self.pool.len() as u32,
                    len: 1,
                    index: NONE,
                });
                self.table[bucket] = self.slots.len() as u16;
                self.pool.push(word);
                return;
            }
            let i = usize::from(entry) - 1;
            if self.slots[i].key == key {
                let slot = &mut self.slots[i];
                if slot.index == NONE {
                    self.duplicates.push(i);
                }
                let next = slot.index;
                slot.index = self.links.len() as u16;
                self.links.push((word, next));
                return;
            }
            bucket = (bucket + 1) & self.mask;
        }
    }
    #[inline]
    fn find(&self, key: u64) -> Option<usize> {
        let mut bucket = hash(key) & self.mask;
        loop {
            let entry = self.table[bucket];
            if entry == 0 {
                return None;
            }
            let i = usize::from(entry) - 1;
            if self.slots[i].key == key {
                return Some(i);
            }
            bucket = (bucket + 1) & self.mask;
        }
    }
    #[inline]
    pub fn lookup(&self, key: u64) -> Option<Slot> {
        self.find(key).map(|i| self.slots[i])
    }
    pub fn words(&self, s: Slot) -> &[u64] {
        let i = s.offset as usize;
        &self.pool[i..i + s.len as usize]
    }
    pub fn build(&mut self, t: &TensorF2, deny: &[Vec<u32>; 2]) {
        let [a, b, _] = t.dims;
        assert!(a + b <= 16 && a * b <= 64);
        let mut space = Basis::default();
        for s in t.slices() {
            space.add(s as u64);
        }
        self.dim = space.len;
        self.reset(((1 << a) - 1) * ((1 << b) - 1));
        let l = &space.rows;
        let mut cols = [0; 64];
        // Each pivot has only higher bits in its tail. Their normal
        // forms have already been computed in this reverse traversal.
        for i in (0..a * b).rev() {
            let mut value = 1u64 << i;
            if l[i] != 0 {
                let mut tail = l[i] ^ value;
                value = 0;
                while tail != 0 {
                    value ^= cols[tail.trailing_zeros() as usize];
                    tail &= tail - 1;
                }
            }
            cols[i] = value;
        }
        for x in 1u32..1 << a {
            if deny[0].contains(&x) {
                continue;
            }
            let step = ones(x).fold(0u64, |z, i| z | (1 << (i * b)));
            let mut labels = [0; 16];
            for (j, h) in labels[..b].iter_mut().enumerate() {
                *h = ones(x).fold(0, |z, i| z ^ cols[i * b + j]);
            }
            let (mut q, mut word) = (0, 0);
            for s in 1usize..1 << b {
                let j = s.trailing_zeros() as usize;
                q ^= labels[j];
                word ^= step << j;
                if deny[1].contains(&((s ^ (s >> 1)) as u32)) {
                    continue;
                }
                if q == 0 {
                    self.zero.push(word);
                } else {
                    self.insert(q, word);
                }
            }
        }
        self.initial = Basis::default();
        self.initial.extend(&self.zero);
        let mut differences = self.initial;
        // Keep a representative and actual simple matrices whose
        // differences from it form a basis modulo the zero class.
        for &i in &self.duplicates {
            let slot = &mut self.slots[i];
            let x = self.pool[slot.offset as usize];
            self.scratch.clear();
            while slot.index != NONE {
                let (v, next) = self.links[slot.index as usize];
                self.scratch.push(v);
                slot.index = next;
            }
            let mut basis = self.initial;
            slot.offset = self.pool.len() as u32;
            self.pool.push(x);
            for &v in self.scratch.iter().rev() {
                if basis.add(x ^ v) {
                    differences.add(x ^ v);
                    self.pool.push(v);
                    slot.len += 1;
                }
            }
            if slot.len > 1 {
                self.choices.push(*slot);
            }
        }
        self.joint = differences.len;
        self.choices
            .sort_unstable_by_key(|s| std::cmp::Reverse((s.len, s.key)));
        self.heavy = self.choices.len();
        self.choices
            .extend(self.slots.iter().copied().filter(|s| s.len == 1));
        self.prefix.clear();
        self.prefix.push(0);
        for (i, s) in self.choices.iter().enumerate() {
            self.prefix.push(self.prefix[i] + s.len as usize);
            let k = self.find(s.key).unwrap();
            self.slots[k].index = i as u16;
        }
    }
    #[inline]
    pub fn upper(&self, start: usize, take: usize) -> usize {
        self.prefix[(start + take).min(self.choices.len())] - self.prefix[start]
    }
    pub fn ambient(&self) -> usize {
        let mut b = self.initial;
        b.extend(&self.pool);
        b.len
    }
}
