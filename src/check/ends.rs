use super::*;

// Why an ending is never reached: a fallback that every end matches without, a part that never holds, or parts that never hold together.
pub(super) fn explain_unreachable(
    model: &Model,
    no_ends: bool,
    parts_hold: &[bool],
    ending: usize,
) -> Vec<Diagnostic> {
    let target = &model.endings[ending];
    if no_ends {
        return vec![Diagnostic::information(
            "no play from `start` ever ends",
            target.span.clone(),
            "nothing to reach",
        )];
    }

    // Where its condition holds at an end, it is reached or another ending matches too, which is reported; so it never holds there.
    if target.fallback {
        return vec![Diagnostic::information(
            "every play from `start` that ends matches another ending",
            target.span.clone(),
            "never needed",
        )];
    }

    if target.parts.is_empty() {
        return vec![Diagnostic::information(
            "its condition never holds when a play from `start` ends",
            target.span.clone(),
            "never true at an end of play",
        )];
    }

    let never: Vec<Diagnostic> = target
        .parts
        .iter()
        .zip(parts_hold)
        .filter(|(_, holds)| !**holds)
        .map(|((span, _), _)| {
            Diagnostic::information(
                "this part never holds when a play from `start` ends",
                span.clone(),
                "never true at an end of play",
            )
        })
        .collect();

    if !never.is_empty() {
        return never;
    }

    vec![Diagnostic::information(
        "every part holds at the end of some play, but never all at once",
        target.span.clone(),
        "parts never hold together",
    )]
}

// First state, in search order, from which no terminal state (ending, dead end or stuck) can be reached.
// Dead ends are reported on their own, so a state that can still fall into one is not counted here.
// Over abstract states an edge that is not sure may not exist for every real state behind it:
// a state that can stop only through such edges is undecided, and that is an error the caller resolves by masking less.
// The error holds the states such a way leaves by an edge that is not sure into a state that surely can stop, so only the counters of those edges come back.
// Every such way has one, since a terminal state surely stops; once it is sure, the next search finds the one before it.
pub(super) fn endless(
    edges: &Edges,
    terminal: &[bool],
    stop: &Stop,
) -> Result<Option<usize>, Vec<usize>> {
    let back = Back::default();
    let may = edges.can_stop(terminal, false, &back, stop);
    if edges.to.iter().any(|to| to & SURE == 0) {
        let sure = edges.can_stop(terminal, true, &back, stop);
        if may != sure {
            let into_sure = |at: usize| {
                edges
                    .of(at)
                    .iter()
                    .any(|&to| to & SURE == 0 && sure[(to & !SURE) as usize])
            };
            return Err((0..may.len())
                .filter(|&at| may[at] && !sure[at] && into_sure(at))
                .collect());
        }
    }

    Ok(may.iter().position(|&stops| !stops))
}
