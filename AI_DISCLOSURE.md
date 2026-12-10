# AI disclosure

TODO(Lucas): describe the roles of AI and of human review (in the paper and in the formalization).

## Facts about the Lean formalization

* The Lean code in `lean/` — statements, hypotheses and proofs — was written by Claude Opus 5.5
  (Anthropic) at the author's request, in agent sessions of 28–29 November 2026.
* The correspondence between the Lean statements and the paper, and the validity of every
  explicit hypothesis, was checked by four independent AI reviews (two per part; reports in
  `lean/reports/reviews/`). **No human has yet compared the Lean statements with the paper or
  audited the hypotheses.**
* Proposition 2.4 (Subsection 2.5 of the paper: local connectedness from the midsets, replacing
  the dependence on Loveland's 1977 paper), its proof, figure and example, and its Lean proof
  (`lean/SphereMidsets/Ext/LocallyConnected.lean`) were written by Claude Opus 5.5 on
  10 December 2026 at the author's request. The proof was checked by one further independent AI
  review (`paper/proposition-2-4/REVIEW.md`). The Lean module had not been compiled when it was
  added.
* The author takes full responsibility for the content of the paper.
