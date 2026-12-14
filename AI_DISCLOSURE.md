# AI disclosure

**Text:** primarily AI-generated.
**Human understanding:** the author understands some parts of the work and is working to
understand all of it.

Artificial intelligence was used extensively in this work: to discuss ideas, write proofs, edit
and proofread the text, and audit and check the results. The models used were Claude Opus 5.5
(Anthropic) and ChatGPT Astra (OpenAI). The Lean formalization was written by Claude Opus 5.5 and
audited by ChatGPT Astra and Claude Opus 5.5. The author reviewed the audits and the code. In
December 2026, independent Claude Opus 5.5 agents also audited the whole paper and the Lean code
adversarially. They found no fatal error and no serious gap, only minor gaps, which will be
corrected in the next version of the paper.

No independent human expert has yet verified the proofs. The author takes full responsibility
for the content of this work.

## What the Lean formalization checks

* **What Lean proves.** The 30 statements in `lean/Challenge.lean` and `lean/ChallengeExt.lean`
  are proved with no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). The continuous integration builds the project, audits the axioms and runs
  Comparator.
* **What is assumed.** Classical results that Mathlib lacks are explicit hypotheses of the
  theorems that use them. Lean does not check them. Four results of the paper (Theorems 7.5, 8.1,
  Proposition 9.1, Lemma 9.4) are assumed in the same way.
* **What is not formalized.** Theorem C for polyhedra, the proofs in Sections 7–9 and Corollaries
  10.2–10.4.

See [`lean/README.md`](lean/README.md) for details.
