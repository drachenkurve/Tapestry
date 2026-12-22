use std::hash::{BuildHasherDefault, Hasher};

use crate::model::{Model, State};

// FxHash: states come from our own model, so a fast non-keyed hash is enough.
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    fn write_i64(&mut self, value: i64) {
        self.write_u64(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub type FxBuild = BuildHasherDefault<FxHasher>;

// Distinct states, numbered in the order they are added.
// Each value takes only the bytes its declared range needs, and all states share one array.
pub struct States {
    // Lowest value and width in bytes of each place in a state.
    fields: Vec<(i64, usize)>,
    size: usize,
    count: usize,
    bytes: Vec<u8>,
    // Open addressing: a state's number plus one, or 0 for a free slot. The length is a power of two.
    table: Vec<u32>,
    packed: Vec<u8>,
}

impl States {
    pub fn new(model: &Model) -> Self {
        let stages = (0, model.stages.len() as i64);
        Self::with_ranges(std::iter::once(stages).chain(model.variables.iter().map(|v| (v.min, v.max))))
    }

    pub fn with_ranges(ranges: impl Iterator<Item = (i64, i64)>) -> Self {
        let width = |min: i64, max: i64| match max.wrapping_sub(min) as u64 {
            0..=0xFF => 1,
            0x100..=0xFFFF => 2,
            0x1_0000..=0xFFFF_FFFF => 4,
            _ => 8,
        };

        let fields: Vec<(i64, usize)> = ranges.map(|(min, max)| (min, width(min, max))).collect();
        let size = fields.iter().map(|(_, width)| width).sum();
        States { fields, size, count: 0, bytes: Vec::new(), table: vec![0; 1024], packed: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn get(&self, at: usize) -> State {
        let mut rest = self.packed_at(at);
        let read = |&(min, width): &(i64, usize)| {
            let (value, after) = rest.split_at(width);
            rest = after;
            let mut word = [0; 8];
            word[..width].copy_from_slice(value);
            min.wrapping_add(u64::from_le_bytes(word) as i64)
        };

        self.fields.iter().map(read).collect()
    }

    pub fn iter(&self) -> impl Iterator<Item = State> {
        (0..self.count).map(|at| self.get(at))
    }

    pub fn find(&mut self, state: &State) -> Option<usize> {
        self.pack(state);
        self.slot().1
    }

    // Adds a state that `find` did not find.
    pub fn push(&mut self, state: &State) -> usize {
        // At most half full, so probing stays short.
        if (self.count + 1) * 2 > self.table.len() {
            self.grow();
        }

        self.pack(state);
        let (slot, known) = self.slot();
        debug_assert!(known.is_none(), "a state is added once");
        self.bytes.extend_from_slice(&self.packed);
        self.count += 1;
        self.table[slot] = u32::try_from(self.count).expect("the state limit fits in 32 bits");
        self.count - 1
    }

    fn pack(&mut self, state: &State) {
        self.packed.clear();
        for (&value, &(min, width)) in state.iter().zip(&self.fields) {
            let word = value.wrapping_sub(min) as u64;
            if width == 1 {
                self.packed.push(word as u8);
            } else {
                self.packed.extend_from_slice(&word.to_le_bytes()[..width]);
            }
        }
    }

    fn packed_at(&self, at: usize) -> &[u8] {
        &self.bytes[at * self.size..(at + 1) * self.size]
    }

    // FxHash mixes upward, so the slot comes from the high bits.
    fn first_slot(&self, packed: &[u8]) -> usize {
        let mut hasher = FxHasher::default();
        hasher.write(packed);
        (hasher.finish() >> (64 - self.table.len().trailing_zeros())) as usize
    }

    // The slot of the packed state and its number, or the free slot where it belongs.
    fn slot(&self) -> (usize, Option<usize>) {
        let mut slot = self.first_slot(&self.packed);
        loop {
            match self.table[slot] as usize {
                0 => return (slot, None),
                number if self.packed_at(number - 1) == self.packed => return (slot, Some(number - 1)),
                _ => slot = (slot + 1) % self.table.len(),
            }
        }
    }

    fn grow(&mut self) {
        self.table = vec![0; self.table.len() * 2];
        for at in 0..self.count {
            let mut slot = self.first_slot(self.packed_at(at));
            while self.table[slot] != 0 {
                slot = (slot + 1) % self.table.len();
            }

            self.table[slot] = at as u32 + 1;
        }
    }
}
