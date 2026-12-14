# AI disclosure

*Text for the paper's disclosure section (a LaTeX version is in
`paper/ai-disclosure-section.tex`), followed by the facts about the Lean formalization.*

## Disclosure of the use of artificial intelligence

Artificial intelligence was used extensively in this work: for proofreading, writing proofs,
audits, checks, editing and discussing ideas. The models used were Claude Opus 5.5 (Anthropic)
and ChatGPT Astra (OpenAI). The Lean formalization was written by Claude Opus 5.5 and audited by
ChatGPT Astra and Claude Opus 5.5 together with the author, who checked the audits and the code.
The author takes full responsibility for the content of this work.

## Formalization in Lean 4

Part of the results of this paper have been formalized in Lean 4 with the library Mathlib; the
development is in [`lean/`](lean/) (Lean `v4.35.0-rc2`, Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`).

*What is formalized.* 30 statements, collected in `lean/Challenge.lean` and
`lean/ChallengeExt.lean`. Theorems A and B and Lemmas 4.2, 4.4, 5.1, Proposition 10.1 and
Corollary 10.5 are proved **relative to explicitly stated classical results** that Mathlib lacks
(Čech cohomology, covering dimension, the universal cover, van Kampen's theorem, `π₁(Sⁿ) = 0`,
Poincaré duality and homotopy-sphere recognition, the Poincaré conjecture, ANR and Busemann
G-space theory); these enter the Lean theorems as hypotheses, not as axioms, and Lean does not
check them. Example 2.1, Lemma 4.1, Lemma 4.5 for `n = 2`, Lemma 7.1 and Lemma 7.3 are proved
without such hypotheses, and so — once compiled — are Proposition 2.4 and Lemma 4.6 (see below).
Every compiled proof uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) and was accepted by the Lean kernel and by the independent checkers run through
Comparator.

*Not yet compiled.* The Lean proof of Proposition 2.4 (`lean/SphereMidsets/Ext/LocallyConnected.lean`,
written on 10 December 2026) and the paper-form Lemma 4.4(b,c) of this snapshot have not been
built yet; see `lean/VERIFICATION.md`, Parts 3 and 4.

*What is not formalized.* Theorem C for subcontinua of surfaces is only assembled from four
results of this paper that are not formalized (Theorems 7.5, 8.1, Proposition 9.1, Lemma 9.4);
Theorem C for polyhedra (Lemma 6.1, Corollaries 6.2, 7.6, 7.7), Lemmas 7.2, 7.4, 9.2, Corollaries
10.2–10.4, the integral-homology form of Proposition 10.1(a), the figures and the remarks are not
formalized. The correspondence between the formal statements and the paper has been checked only
by AI systems and by the author.

## Revision of 13–14 December 2026 (version 6): what was done, and by whom

*Revised by AI.* A referee audit of the paper and of the Lean code was carried out by four
Claude Opus 5.5 agents. They worked independently and did not see each other's reports:

* two adversarial proof auditors, covering Sections 1–6 and 10, and Sections 7–9;
* one exposition referee;
* one Lean and continuum-theory referee.

A fifth Claude Opus 5.5 session coordinated them and read the whole paper. It checked every finding
against the text before accepting it. Results:

* No fatal error and no serious gap was found. Every result of the paper was vouched for, some with
  minor gaps that have written fixes.
* The Lean referee found all 30 compared statements faithful to the paper, with disclosed
  divergences. It found one real tooling bug: the part-2 axiom check in CI always failed.
* The audit was static only. Nothing was compiled, because the Mathlib cache was unreachable from
  the AI's environment.

The reports, a summary and the list of corrections are in `paper/referee-audit-2026-12-13/`.

The AI then made these changes:

* §2.3 and §2.5 wording, in their LaTeX sources under `paper/proposition-2-4/`;
* the CI axiom-check line;
* `dif_pos` → `dite_eq_left` (deprecated name, identical lemma) in
  `lean/SphereMidsets/Ext/LocallyConnected.lean`;
* page count, library size and repository address in the documentation;
* a disclosure of one universe restriction in `lean/README.md`.

The compared statements (`Challenge*.lean`, `Solution*.lean`, `comparator*.json`) were not changed.

*Revised by the author.* The author has revised the audit and these changes.

*Not done in this revision:*

* The corrections to the main LaTeX source, listed in
  `paper/referee-audit-2026-12-13/CORRECTIONS.md`, have not been applied.
* The PDF has not been regenerated.
* Proposition 2.4 and the paper-form Lemma 4.4(b,c) have still not been compiled.

