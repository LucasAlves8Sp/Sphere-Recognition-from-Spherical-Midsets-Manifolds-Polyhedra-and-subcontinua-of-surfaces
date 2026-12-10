# Review and verification

The paper is `paper/sphere-recognition-spherical-midsets.pdf`. The Lean project is `lean/`; its
full verification record is [`lean/VERIFICATION.md`](lean/VERIFICATION.md), with logs in
`lean/logs/` and the statement reviews in `lean/reports/reviews/`.

## 1. Outcome

* 23 statements (11 in `lean/Challenge.lean`, 12 in `lean/ChallengeExt.lean`) are proved in
  `lean/Solution.lean` and `lean/SolutionExt.lean`, with no `sorry` outside the two challenge
  files and only Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`.
* Most are proved **from explicit hypotheses** standing for published results that Mathlib lacks;
  four are hypotheses stating **unformalized results of the paper itself**. See §2 and
  `lean/README.md`.
* Library: about 5,100 lines in `lean/SphereMidsets/`.
* **What one must trust:** the Lean kernel; Mathlib's definitions; the definitions at the top of
  the two challenge files; and the truth of every explicit hypothesis (checked so far only by AI
  reviewers).

## 2. Coverage: paper → Lean

Names in `SphereMidsets.Paper` (part 1) and `SphereMidsets.PaperExt` (part 2).

| Paper | Lean | Status |
|---|---|---|
| Example 2.1 | `Paper.example_2_1` | proved, no hypothesis |
| Lemma 4.1 | `Paper.lemma_4_1` | proved, no hypothesis (sphere form) |
| Lemma 4.2 | `Paper.lemma_4_2` | from the Čech structure |
| Lemma 4.3 / Theorem A | `Paper.theorem_A_general`, `Paper.theorem_A` | from Čech, Janos–Martin, dimension of manifolds (+ `ManifoldTop` for the general form) |
| Lemma 4.4(b,c) | `Paper.lemma_4_4_b`, `Paper.lemma_4_4_c` | from Čech; added hypothesis `dim X ≤ n` |
| Lemma 4.5 | `PaperExt.lemma_4_5`; `PaperExt.lemma_4_5_two` | from invariance of domain; **no hypothesis for n = 2** |
| Proposition 2.4 (new, Subsection 2.5) | `PaperExt.prop_2_4`, `PaperExt.prop_2_4_spherical`, `PaperExt.lovelandLocallyConnected_holds` | **proved, no hypothesis — not yet built** (see `lean/VERIFICATION.md`, Part 3) |
| Lemma 4.6 | `PaperExt.lemma_4_6`, `PaperExt.lemma_4_6_loveland`, `PaperExt.lemma_4_6_unconditional` | assuming local connectedness / Loveland / nothing (the last not yet built) |
| Lemma 5.1 | `Paper.lemma_5_1` | from universal cover, van Kampen, π₁(Sⁿ) = 0; assumes local path connectedness |
| Theorem 5.2 / Theorem B | `Paper.theorem_B_two`, `Paper.theorem_B_ge_three`, `Paper.theorem_B` | from the above, surface classification, bundled homotopy-sphere recognition, Poincaré conjecture |
| Lemma 6.1, Corollaries 6.2, 7.6, 7.7 | — | **not formalized** (Theorem C for polyhedra) |
| Lemma 7.1 | `PaperExt.lemma_7_1` | proved, no hypothesis |
| Lemmas 7.2, 7.4 | — | not formalized |
| Lemma 7.3 | `PaperExt.lemma_7_3` | proved, no hypothesis |
| Theorem 7.5, Theorem 8.1, Proposition 9.1, Lemma 9.4 | `PaperTheorem_7_5`, `PaperTheorem_8_1`, `PaperProposition_9_1`, `PaperLemma_9_4` | **assumed (unformalized results of the paper)** |
| Corollary 9.3 | `PaperExt.cor_9_3` | assembled from 8.1, 9.1 |
| Theorem 9.5 / Theorem C (surfaces) | `PaperExt.theorem_9_5`, `PaperExt.theorem_9_5_unconditional` | assembled from 7.5, 8.1, 9.1, 9.4 + Loveland (first) or Proposition 2.4 (second, not yet built) + Theorem B |
| Proposition 10.1 | `PaperExt.prop_10_1_a`, `PaperExt.prop_10_1_b` | from ANR facts and a bundled ANR recognition hypothesis |
| Corollaries 10.2–10.4 | — | not formalized (classes not definable in Mathlib) |
| Corollary 10.5 | `PaperExt.cor_10_5` | from Busemann G-space theory and Theorem B |
| Conjecture 1.1 | — | open; appears nowhere |

## 3. Reviews

Four fresh AI agents, given only a challenge file and the paper, reviewed the statements and were
told explicitly about every hypothesis and asked to check that each is valid. No blocking
finding. Should-fix findings were fixed: the added hypothesis of Lemma 4.4 is labelled; the
unformalized paper results now assume local connectedness, as the paper's proofs do. The former
caveat, that the Loveland citation (`LovelandLocallyConnected`) could not be checked against the
original paper, is resolved mathematically by Proposition 2.4 (added 2026-12-10, with one further
independent AI review of its proof: correct, minor fixes applied); its Lean proof is written but
not yet built. Details: `lean/VERIFICATION.md`.

## 4. Checks run (28–29 November 2026, unsandboxed: bubblewrap was unavailable)

Clean build; `#print axioms` for all compared and main library theorems; Comparator for both
configurations, including `--paranoid` through six kernels; negative controls (a `sorry` and a
changed definition are rejected); static source checks; `formalization.yaml` schema check. The
whole-export paranoid check ran out of memory (nanoda, con-ron). Exact results:
`lean/VERIFICATION.md`.
