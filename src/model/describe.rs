use super::*;

impl Model {
    // The lines that changes print from a state on, up to where they fail if they do.
    pub fn printed(&self, changes: &[Change], state: &State) -> Vec<String> {
        let mut lines = Vec::new();
        let mut next = state.clone();
        let _ = self.apply_into(changes, &mut next, &mut |_, parts, state| {
            let mut line = String::new();
            for part in parts {
                match part {
                    Part::Text(text) => line += text,
                    Part::Value(code, kind) => line += &self.format(*kind, code.value(state)?),
                    Part::Stage => line += &self.format(ValueKind::Stage, state[0]),
                }
            }

            lines.push(line);
            Ok(())
        });
        lines
    }

    pub fn format(&self, kind: ValueKind, value: i64) -> String {
        match kind {
            ValueKind::Bool => (value == 1).to_string(),
            ValueKind::Int => value.to_string(),
            ValueKind::Enum(enumeration) => self.enums[enumeration][value as usize].clone(),
            ValueKind::Stage => self.stages[value as usize].name.clone(),
        }
    }

    pub fn rule_label(&self, rule: usize) -> String {
        let rule = &self.rules[rule];
        format!("{}.{}", self.stages[rule.stage].name, rule.name)
    }

    pub fn describe_state(&self, state: &State) -> String {
        let mut out = format!("stage `{}`", self.stages[state[0] as usize].name);
        for (variable, value) in self.variables.iter().zip(&state[1..]) {
            if variable.hidden {
                continue;
            }

            out += &format!(
                ", {} = {}",
                variable.name,
                self.format(variable.kind, *value)
            );
        }

        out
    }

    // The stage and what differs from the start values, for a report.
    pub fn describe_changed(&self, state: &State) -> String {
        let (changed, all) = self.differing(state, &self.checkpoints[0].state, |now, _| {
            format!(" = {now}")
        });
        let rest = if all {
            ""
        } else {
            " (the rest as at the start)"
        };
        format!(
            "stage `{}`{changed}{rest}",
            self.stages[state[0] as usize].name
        )
    }

    // What a choice did to the state it was made in.
    pub fn describe_step(&self, before: &State, after: &State) -> String {
        let stages = [before, after].map(|state| &self.stages[state[0] as usize].name);
        let stage = if stages[0] == stages[1] {
            format!("stage `{}`", stages[1])
        } else {
            format!("stage `{}` -> `{}`", stages[0], stages[1])
        };
        stage
            + &self
                .differing(after, before, |now, before| format!(": {before} -> {now}"))
                .0
    }

    // The shown variables that differ, and whether all of them do.
    // Instances of one index that `text` shows alike are put together: `gone[{dogmeat, fawkes}] = true`.
    pub(super) fn differing(
        &self,
        state: &State,
        from: &State,
        text: impl Fn(&str, &str) -> String,
    ) -> (String, bool) {
        let mut groups: Vec<(&Variable, Vec<&str>, String)> = Vec::new();
        let mut all = true;
        for (i, variable) in self
            .variables
            .iter()
            .enumerate()
            .filter(|(_, variable)| !variable.hidden)
        {
            let (now, before) = (state[i + 1], from[i + 1]);
            if now == before {
                all = false;
                continue;
            }

            let shown = text(
                &self.format(variable.kind, now),
                &self.format(variable.kind, before),
            );
            let index = variable
                .name
                .split_once('[')
                .map(|(_, index)| index.trim_end_matches(']'))
                .filter(|index| !index.contains(','));
            let alike = groups
                .iter_mut()
                .rev()
                .take_while(|(first, ..)| first.declaration == variable.declaration)
                .find(|(_, _, text)| *text == shown);
            match (index, alike) {
                (Some(index), Some((_, indices, _))) => indices.push(index),
                _ => groups.push((variable, index.into_iter().collect(), shown)),
            }
        }

        let one = |(variable, indices, shown): &(&Variable, Vec<&str>, String)| match (
            indices.len(),
            variable.name.split_once('['),
        ) {
            (2.., Some((name, _))) => format!(", {name}[{{{}}}]{shown}", indices.join(", ")),
            _ => format!(", {}{shown}", variable.name),
        };
        (groups.iter().map(one).collect(), all)
    }
}
