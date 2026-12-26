use super::*;

// Rows of values, by number, each taking only the bits its values need, with no gaps between them.
pub struct Stored {
    pub(super) fields: Vec<Field>,
    // Words per row.
    pub(super) size: usize,
    pub(super) count: usize,
    // Fixed blocks instead of one growing array, which would be copied, and held twice, each time it grows.
    pub(super) blocks: Vec<Vec<u32>>,
}

pub(super) const BLOCK_STATES: usize = 1 << 14;

impl Stored {
    // For rows of values that each stay in a range.
    pub fn new(ranges: impl Iterator<Item = (i64, i64)>) -> Self {
        let mut used = 0;
        let fields: Vec<Field> = ranges
            .map(|(min, max)| {
                let bits = 64 - ((max - min) as u64).leading_zeros();
                let field = Field {
                    min,
                    word: (used / 32) as usize,
                    shift: used % 32,
                    mask: (1 << bits) - 1,
                };
                used += bits;
                field
            })
            .collect();
        Stored {
            fields,
            size: (used as usize).div_ceil(32).max(1),
            count: 0,
            blocks: Vec::new(),
        }
    }

    // Words per row.
    pub fn size(&self) -> usize {
        self.size
    }

    pub fn bytes(&self) -> usize {
        held(&self.blocks) + self.blocks.iter().map(held).sum::<usize>()
    }

    pub fn read(&self, at: usize, values: &mut Vec<i64>) {
        let packed = self.packed_at(at);
        values.clear();
        values.extend(self.fields.iter().map(|f| f.value(packed)));
    }

    // The same into the front of a row at least as long, leaving what comes after as it was.
    pub fn read_front(&self, at: usize, values: &mut [i64]) {
        let packed = self.packed_at(at);
        values
            .iter_mut()
            .zip(&self.fields)
            .for_each(|(value, field)| *value = field.value(packed));
    }

    // A row as it is stored.
    pub fn pack(&self, values: &[i64], packed: &mut Vec<u32>) {
        packed.clear();
        // Two spare words let any value be written the same way, even one of no bits after the last word.
        packed.resize(self.size + 2, 0);
        for (&value, f) in values.iter().zip(&self.fields) {
            let bits = ((value - f.min) as u64) << f.shift;
            packed[f.word] |= bits as u32;
            packed[f.word + 1] |= (bits >> 32) as u32;
        }

        packed.truncate(self.size);
    }

    pub fn packed_at(&self, at: usize) -> &[u32] {
        let place = at % BLOCK_STATES * self.size;
        &self.blocks[at / BLOCK_STATES][place..place + self.size]
    }

    // Adds packed rows one after another.
    pub fn append(&mut self, mut packed: &[u32]) {
        while !packed.is_empty() {
            let used = self.count % BLOCK_STATES;
            if used == 0 {
                self.blocks.push(Vec::new());
            }

            let states = (packed.len() / self.size).min(BLOCK_STATES - used);
            let (now, later) = packed.split_at(states * self.size);
            self.blocks
                .last_mut()
                .expect("a block was just added")
                .extend_from_slice(now);
            self.count += states;
            packed = later;
        }
    }
}
