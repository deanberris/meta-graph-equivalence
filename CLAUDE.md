# Working rules for this repository

- **Commit and push every iteration.** Each time a user direction has been
  acted on, commit and push it to the working branch before moving on, even
  if it is partial. The Git history is the record of the research.
- **Record the prompting direction.** Start each commit message body with a
  `Direction:` line that paraphrases the user request driving the change. Also
  append a dated entry to `docs/research-log.md` for each new direction.
- **License:** Apache-2.0 (confirmed by the repository owner). Do not change
  it.
- **Proofs:** `lake build` must pass with no `sorry`. Check new headline
  theorems with `#print axioms`, which should show only `propext`,
  `Quot.sound` and `Classical.choice`.
- **Claims in docs:** keep what is proved in Lean separate from what is cited
  from the literature and from what is conjectured.
