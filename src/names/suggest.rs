use super::*;

// The known name that a misspelled one most likely stands for: one wrong character in three is still the same word.
// The first of the nearest ones is taken; each one after is only worked out as far as it could still be nearer.
pub(super) fn closest<'a>(
    name: &str,
    known: impl Iterator<Item = &'a str>,
) -> Option<(usize, &'a str)> {
    let written: Vec<char> = name.chars().collect();
    let most = (written.len() / 3)
        .max(1)
        .min(written.len().saturating_sub(1));
    let mut best: Option<(usize, &str)> = None;
    for other in known.filter(|other| *other != name) {
        let Some(bound) = best.map_or(Some(most), |(distance, _)| distance.checked_sub(1)) else {
            break;
        };

        if let Some(distance) = distance_within(&written, other, bound) {
            best = Some((distance, other));
        }
    }

    best
}

// How many characters have to be added, dropped or changed to make one name of the other, if that is at most `bound`.
// Only the band of `bound` on each side of the diagonal is worked out: farther from it the distance is past the bound anyway.
pub(super) fn distance_within(written: &[char], other: &str, bound: usize) -> Option<usize> {
    let other: Vec<char> = other.chars().collect();
    let length = other.len();
    if written.len().abs_diff(length) > bound {
        return None;
    }

    let past = bound + 1;
    let mut row: Vec<usize> = (0..=length).map(|j| j.min(past)).collect();
    for (i, a) in written.iter().enumerate().map(|(i, a)| (i + 1, a)) {
        let (low, high) = (i.saturating_sub(bound).max(1), (i + bound).min(length));
        let mut before =
            std::mem::replace(&mut row[low - 1], if low == 1 { i.min(past) } else { past });
        let mut least = row[low - 1];
        for j in low..=high {
            let changed = before + usize::from(*a != other[j - 1]);
            before = row[j];
            row[j] = changed.min(row[j - 1] + 1).min(before + 1).min(past);
            least = least.min(row[j]);
        }

        // A row never gets smaller further down, so one past the bound everywhere stays past it.
        if least > bound {
            return None;
        }
    }

    Some(row[length]).filter(|&distance| distance <= bound)
}

pub(super) fn suggestion(error: Diagnostic, other: Option<&str>) -> Diagnostic {
    match other {
        Some(other) => error.note(format!("did you mean `{other}`?")),
        None => error,
    }
}

// What a misspelled name was found nearest to among the names a module sees, by the name, the module, and the kinds asked for or None for rules.
pub(super) type Suggested = HashMap<(String, usize, Option<Vec<Space>>), Option<(usize, String)>>;

impl Names {
    // The nearest name to a misspelled one, worked out once for each name, module and kinds.
    pub(super) fn nearest(
        &self,
        name: &str,
        from: usize,
        spaces: Option<&[Space]>,
        work_out: impl FnOnce() -> Option<(usize, String)>,
    ) -> Option<(usize, String)> {
        let key = (name.to_string(), from, spaces.map(<[Space]>::to_vec));
        if let Some(found) = self
            .suggested
            .lock()
            .ok()
            .and_then(|suggested| suggested.get(&key).cloned())
        {
            return found;
        }

        let found = work_out();
        if let Ok(mut suggested) = self.suggested.lock() {
            suggested.insert(key, found.clone());
        }

        found
    }

    // Why a name means nothing here, with a hint if another module has it.
    pub fn unknown(&self, path: &Path, spaces: &[Space], what: &str) -> Diagnostic {
        self.unknown_beside(path, spaces, what, &[])
    }

    // The same where more names are in scope than the declared ones: parameters and the consts of a block.
    pub fn unknown_beside(
        &self,
        path: &Path,
        spaces: &[Space],
        what: &str,
        beside: &[&str],
    ) -> Diagnostic {
        let name = &path.name;
        let from = self.module_at(name.span.start);
        let error = Diagnostic::error(
            format!("unknown {what} `{}`", name.text),
            name.span.clone(),
            "not declared",
        );
        let elsewhere = (0..self.modules.len())
            .filter(|&module| module != from && path.around.is_empty())
            .find_map(|module| self.own(module, &name.text, spaces));
        let Some(symbol) = elsewhere else {
            // A name with a module in front is not guessed at.
            if !path.around.is_empty() {
                return error;
            }

            let declared = self.nearest(&name.text, from, Some(spaces), || {
                let declared = self
                    .visible(from)
                    .filter(|symbol| {
                        symbol
                            .kind
                            .space()
                            .is_some_and(|space| spaces.contains(&space))
                    })
                    .map(|symbol| symbol.name.as_str());
                closest(&name.text, declared).map(|(distance, other)| (distance, other.to_string()))
            });
            // Those in scope beside the declared ones come first when they are as near.
            let other = match (closest(&name.text, beside.iter().copied()), &declared) {
                (Some((near, other)), Some((far, _))) if near <= *far => Some(other),
                (Some((_, other)), None) => Some(other),
                (_, Some((_, other))) => Some(other.as_str()),
                (None, None) => None,
            };
            return suggestion(error, other);
        };

        let module = self.symbols[symbol].module;
        if self.symbols[symbol].exported {
            return error.note(format!(
                "`{}` has an exported one; write `import {};` at the top of this file",
                self.modules[module].name, self.modules[module].path
            ));
        }

        if self.modules[from]
            .uses
            .iter()
            .any(|(_, used)| *used == module)
        {
            return self.not_exported(symbol, name);
        }

        error
    }
}

#[cfg(test)]
mod tests {
    // The band gives what the whole table gives, wherever that is within the bound.
    #[test]
    fn distance_within_matches_the_whole_table() {
        let whole = |a: &[char], b: &[char]| {
            let mut row: Vec<usize> = (0..=b.len()).collect();
            for (i, x) in a.iter().enumerate() {
                let mut before = std::mem::replace(&mut row[0], i + 1);
                for (j, y) in b.iter().enumerate() {
                    let changed = before + usize::from(x != y);
                    before = row[j + 1];
                    row[j + 1] = changed.min(row[j] + 1).min(before + 1);
                }
            }

            row[b.len()]
        };
        let words = [
            "",
            "가",
            "가나",
            "나가",
            "가나다",
            "가다",
            "abc",
            "abd",
            "acb",
            "bca",
            "aaaaab",
            "aaaaac",
            "baaaaa",
            "aabbaa",
            "ab",
            "a",
        ];
        for a in words {
            for b in words {
                let written: Vec<char> = a.chars().collect();
                let other: Vec<char> = b.chars().collect();
                for bound in 0..4 {
                    let expected =
                        Some(whole(&written, &other)).filter(|&distance| distance <= bound);
                    assert_eq!(
                        super::distance_within(&written, b, bound),
                        expected,
                        "{a} {b} {bound}"
                    );
                }
            }
        }
    }
}
