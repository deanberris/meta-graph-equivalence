# Working rules for this repository

- **Commit and push every iteration.** Each time a user direction has been
  acted on, commit and push it to the working branch before moving on, even
  if it is partial. The Git history is the record of the research.
- **Record the prompting direction.** Start each commit message body with a
  `Direction:` line that paraphrases the user request driving the change. Also
  append a dated entry to `docs/research-log.md` for each new direction.
- **Track future directions as GitHub issues.** Every potential direction
  (a "next step", open question or conjecture to test) gets an issue with
  the `direction` label. Docs link to the issue rather than keeping their own
  to-do lists; close the issue from the commit or PR that settles it.
- **Merge green PRs promptly.** As soon as a PR is green (its checks pass,
  or it has none, and it is mergeable), merge it with a merge commit, not a
  squash or rebase, so the full history of the research is preserved. Then
  restart the working branch from the updated default branch.
- **License:** Apache-2.0 (confirmed by the repository owner). Do not change
  it.
- **Proofs:** `lake build` must pass with no `sorry`. Check new headline
  theorems with `#print axioms`, which should show only `propext`,
  `Quot.sound` and `Classical.choice`.
- **Claims in docs:** keep what is proved in Lean separate from what is cited
  from the literature and from what is conjectured.
