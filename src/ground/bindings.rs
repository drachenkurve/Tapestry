use super::*;

// Parameters and local consts, shared by every part inside them.
// The innermost is the first, and each shares the ones around it, so an instance costs one entry however many there are.
#[derive(Clone, Default)]
pub(super) struct Bindings<'a>(pub(super) Option<Rc<Binding<'a>>>);

pub(super) struct Binding<'a> {
    pub(super) name: &'a str,
    pub(super) bound: Bound<'a>,
    pub(super) around: Bindings<'a>,
    // How many bindings the chain has, this one included.
    pub(super) depth: u32,
    // Whether this binding or one around it is a const written in where it is read.
    pub(super) written: bool,
    // At every `INDEXED`th binding, every name of the chain up to here and what it stands for.
    pub(super) index: Option<Rc<Trie<'a>>>,
}

// A binding is found by walking at most this many bindings, then the index of the last one.
pub(super) const INDEXED: u32 = 32;

// The levels of an index, each choosing one of 16 by four bits of the hash of a name.
pub(super) const TRIE_LEVELS: u32 = 4;

// A map from names to what they stand for, of which adding a name copies only the nodes on its path.
#[derive(Clone, Default)]
pub(super) struct Trie<'a> {
    pub(super) below: [Option<Rc<Trie<'a>>>; 16],
    // At the last level: the names whose hashes lead here.
    pub(super) names: Vec<(&'a str, Bound<'a>)>,
}

impl<'a> Trie<'a> {
    pub(super) fn hash(name: &str) -> u64 {
        use std::hash::Hasher;
        let mut hasher = crate::store::FxHasher::default();
        hasher.write(name.as_bytes());
        hasher.finish()
    }

    pub(super) fn slot(hash: u64, level: u32) -> usize {
        ((hash >> (60 - 4 * level)) & 15) as usize
    }

    // A new root with the name standing for this, over what `root` holds.
    pub(super) fn with(
        root: Option<&Rc<Trie<'a>>>,
        name: &'a str,
        bound: Bound<'a>,
    ) -> Rc<Trie<'a>> {
        let hash = Self::hash(name);
        let mut path: Vec<Trie<'a>> = Vec::with_capacity(TRIE_LEVELS as usize);
        let mut at = root.cloned();
        for level in 0..TRIE_LEVELS {
            let node = at.as_deref().cloned().unwrap_or_default();
            at = node.below[Self::slot(hash, level)].clone();
            path.push(node);
        }

        let mut last = at.as_deref().cloned().unwrap_or_default();
        match last.names.iter_mut().find(|(known, _)| *known == name) {
            Some((_, known)) => *known = bound,
            None => last.names.push((name, bound)),
        }

        let mut built = Rc::new(last);
        for level in (0..TRIE_LEVELS).rev() {
            let mut node = path.pop().unwrap_or_default();
            node.below[Self::slot(hash, level)] = Some(built);
            built = Rc::new(node);
        }

        built
    }

    pub(super) fn get(&self, name: &str) -> Option<&Bound<'a>> {
        let hash = Self::hash(name);
        let mut at = self;
        for level in 0..TRIE_LEVELS {
            at = at.below[Self::slot(hash, level)].as_deref()?;
        }

        at.names
            .iter()
            .find(|(known, _)| *known == name)
            .map(|(_, bound)| bound)
    }
}

// What a parameter or a local const stands for.
#[derive(Clone)]
pub(super) enum Bound<'a> {
    Constant(usize),
    // The value of a const in a function, with the names in scope where it is written.
    Written(usize, ValueKind, Bindings<'a>),
    // A parameter of a function, in its place among the values the function gets.
    Parameter(u32, ValueKind),
    // A place after the variables, and whether statements may change it.
    Local(usize, ValueKind, bool),
    // A value of a function in a place of the steps, and whether statements may change it.
    Kept(u32, ValueKind, bool),
}

impl<'a> Bindings<'a> {
    pub(super) fn new(
        parameters: &'a [Parameter],
        bounds: impl IntoIterator<Item = Bound<'a>>,
    ) -> Self {
        parameters
            .iter()
            .zip(bounds)
            .fold(Bindings::default(), |around, (parameter, bound)| {
                around.with(&parameter.name.text, bound)
            })
    }

    pub(super) fn constants(parameters: &'a [Parameter], constants: &[usize]) -> Self {
        Bindings::new(
            parameters,
            constants.iter().map(|&constant| Bound::Constant(constant)),
        )
    }

    pub(super) fn with(self, name: &'a str, bound: Bound<'a>) -> Self {
        let depth = self.0.as_ref().map_or(0, |binding| binding.depth) + 1;
        let written = matches!(bound, Bound::Written(..)) || self.written();
        // The index of the nearest binding below that has one, with the names since then added, this one last.
        let index = depth.is_multiple_of(INDEXED).then(|| {
            let mut since = vec![(name, bound.clone())];
            let mut root = None;
            for binding in self.iter() {
                if let Some(index) = &binding.index {
                    root = Some(index.clone());
                    break;
                }

                since.push((binding.name, binding.bound.clone()));
            }

            since
                .into_iter()
                .rev()
                .fold(root, |root, (name, bound)| {
                    Some(Trie::with(root.as_ref(), name, bound))
                })
                .unwrap_or_default()
        });
        Bindings(Some(Rc::new(Binding {
            name,
            bound,
            around: self,
            depth,
            written,
            index,
        })))
    }

    pub(super) fn written(&self) -> bool {
        self.0.as_ref().is_some_and(|binding| binding.written)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Binding<'a>> {
        std::iter::successors(self.0.as_deref(), |binding| binding.around.0.as_deref())
    }

    pub(super) fn get(&self, name: &str) -> Option<&Bound<'a>> {
        for binding in self.iter() {
            if binding.name == name {
                return Some(&binding.bound);
            }

            if let Some(index) = &binding.index {
                return index.get(name);
            }
        }

        None
    }
}

// One after another: dropping each inside the one before would overflow the stack in a deep story.
impl Drop for Bindings<'_> {
    fn drop(&mut self) {
        let (mut next, mut more) = (self.0.take(), Vec::new());
        while let Some(binding) = next.take().or_else(|| more.pop()) {
            if let Some(mut binding) = Rc::into_inner(binding) {
                next = binding.around.0.take();
                if let Bound::Written(.., inside) = &mut binding.bound {
                    more.extend(inside.0.take());
                }
            }
        }
    }
}
