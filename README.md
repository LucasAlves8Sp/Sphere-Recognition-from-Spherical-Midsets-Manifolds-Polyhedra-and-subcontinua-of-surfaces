# Sphere recognition from spherical midsets: closed manifolds, finite polyhedra, and subcontinua of surfaces

[![Lean 4](https://img.shields.io/badge/Lean_4-Theorems_A_and_B_from_explicit_hypotheses-2f6f4f.svg)](lean/)

**Lucas Alves de Almeida** (independent researcher, ORCID [0009-0009-5606-7291](https://orcid.org/0009-0009-5606-7291))

**Main results.** Let $n \ge 2$. A continuum all of whose midsets $M(a,b)=\{x : d(x,a)=d(x,b)\}$
are homeomorphic to $S^{n-1}$ has covering dimension exactly $n$ (Theorem A). A nondegenerate
closed topological manifold with such a metric is homeomorphic to $S^n$ (Theorem B). A continuum
with circle midsets is homeomorphic to $S^2$ if it is a finite polyhedron or embeds in a closed
surface (Theorem C). The general $(n-1)$-sphere midset conjecture (Conjecture 1.1) remains open
for every $n \ge 2$.

| | |
| --- | --- |
| Paper (PDF) | [`paper/sphere-recognition-spherical-midsets.pdf`](paper/sphere-recognition-spherical-midsets.pdf) (34 pages) |
| Lean formalization | [`lean/`](lean/); 30 statements compared by Comparator (`lean/Challenge.lean`, `lean/ChallengeExt.lean`), 7 of them not yet compiled |
| Review and verification | [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) |
| AI disclosure | [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) |

## Abstract

The midset of two points of a metric space is the set of points equidistant from them. Loveland
asked whether a continuum all of whose midsets are circles must be a 2-sphere; the analogous
question for $(n-1)$-sphere midsets is open in every dimension $n \ge 2$. Allowing arbitrary
compatible metrics, we prove that such a continuum has covering dimension $n$; that a closed
topological manifold with $(n-1)$-sphere midsets is homeomorphic to $S^n$; and that a continuum
with circle midsets is homeomorphic to $S^2$ whenever it is a finite polyhedron or embeds in a
closed surface. Consequences include homotopy-sphere conclusions for ANR homology manifolds. The
methods are stability of strict distance comparisons, Baire category on pairs of sites, and
cohomology classes followed as two sites exchange places.

## What was done

* **Mathematics.** The paper proves Theorem A (dimension), Theorem B (closed manifolds, every
  $n \ge 2$) and Theorem C (polyhedra and subcontinua of surfaces, $n = 2$), local connectedness
  from the midsets (Proposition 2.4, Subsection 2.5), and consequences under further hypotheses
  (Section 10: ANRs, ANR homology manifolds, Busemann G-spaces).
* **Lean formalization** ([`lean/`](lean/), 30 statements compared by Comparator):
  * proved with no external hypothesis: Example 2.1, Lemma 4.1, Lemma 4.5 for $n = 2$, Lemma 7.1,
    Lemma 7.3 (and invariance of domain in dimension one); also Proposition 2.4 and Lemma 4.6,
    **not yet compiled** (written 10 December 2026);
  * proved relative to explicitly stated classical results: Theorems A and B, Lemmas 4.2, 4.4,
    4.5 (general $n$), 5.1, Proposition 10.1 (Čech-cohomological form of (a)), Corollary 10.5;
  * assembled only: Corollary 9.3 and Theorem 9.5 (Theorem C for surface subcontinua), from four
    results of the paper that are not formalized.

## How it was done

* **Classical results as hypotheses.** Mathlib lacks Čech cohomology, covering-dimension theory,
  van Kampen's theorem, the universal cover, $\pi_1(S^n) = 0$, Poincaré duality, Hurewicz and
  Whitehead, and the Poincaré conjecture. Čech cohomology is an explicit structure recording the
  properties (C1)–(C4) of the paper; the other results are explicit hypotheses of the theorems
  that use them, each with a source. None is a Lean axiom; Lean does not check them.
* **The paper's arguments for Theorems A and B are proved**: the exchange of sites, the
  Baire-category argument of Theorem A, the carrier lemma, the fundamental-group exchange of
  Lemma 5.1; so are the shared-arc and two-point-separation lemmas and Proposition 2.4.
* **Checks**: Lean kernel and Comparator (six kernels in paranoid mode), axiom audits, negative
  controls, statement reviews by separate AI agents and an external AI audit, checked by the
  author. Details: [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md).
* **Use of AI**: see [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md).
* **Revision of 13–14 December 2026.** The paper and the Lean code were audited by AI: four
  independent Claude Opus 5.5 referees, two adversarial proof auditors, one exposition referee and
  one Lean referee. The audit was static; nothing was compiled. It found no fatal error and no
  serious gap. It found minor gaps, with written fixes, and one CI bug, which was fixed. The
  author has revised the audit and the changes. Reports, a summary and the corrections still to
  make in the LaTeX source:
  [`paper/referee-audit-2026-12-13/`](paper/referee-audit-2026-12-13/). Exactly what was done, and
  by whom: [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md).

## What is missing

**For the conjecture.** Conjecture 1.1 (a continuum all of whose midsets are $(n-1)$-spheres is
an $n$-sphere) remains open for every $n \ge 2$. For $n = 2$ the paper reduces it to continua that
are neither finite polyhedra nor embedded in closed surfaces, and shows that a counterexample is a
two-dimensional Peano continuum without cut points, separating pairs, free arcs, three-page books
or boundary charts, with $\dim_F \check H^1(X;F) \le 1$ for every field $F$; it does not show that
a counterexample is locally planar anywhere (Section 11). For $n \ge 3$ the gap between a homotopy
sphere and a sphere is the recognition problem for ANR homology manifolds.

**For the Lean formalization.**

* Compile and check the 7 statements written after the last build (Proposition 2.4, Lemma 4.6
  unconditional, Theorem 9.5 without the Loveland hypothesis, paper-form Lemma 4.4); see
  [`lean/VERIFICATION.md`](lean/VERIFICATION.md), Parts 3 and 4.
* Theorem C for polyhedra: Lemma 6.1 and Corollaries 6.2, 7.6, 7.7 (needs finite polyhedra,
  simplicial cohomology and Alexander duality on an auxiliary sphere).
* The four results that Theorem C for surfaces rests on: Theorems 7.5, 8.1, Proposition 9.1 and
  Lemma 9.4, with Lemmas 7.2, 7.4, 9.2 (needs Jordan–Schoenflies, winding numbers, descriptive set
  theory, the van Kampen obstruction, Claytor's planarity theorem).
* Corollaries 10.2–10.4, and the integral-homology form of Proposition 10.1(a).
* The classical hypotheses themselves (Čech cohomology and its properties, dimension theory,
  covering spaces and van Kampen, Poincaré duality, homotopy-sphere recognition, the Poincaré
  conjecture, ANR and G-space theory). Until they are in Mathlib the formalization is conditional
  and does not meet Palomar's rule against material hypotheses.

Suggested wording when citing the formalization: *the accompanying Lean development verifies
Theorems A and B relative to explicitly stated classical cohomological, dimensional and
recognition interfaces; several auxiliary results are proved without such interfaces; Theorem C
for surface subcontinua is checked only as an assembly from four unformalized results of the
paper; the polyhedral case is not formalized.*

## Contents

| Path | Description |
| --- | --- |
| [`paper/`](paper/) | The paper (PDF) |
| [`paper/referee-audit-2026-12-13/`](paper/referee-audit-2026-12-13/) | Referee audit (AI) of the paper and the Lean code, corrections list |
| [`lean/`](lean/) | Lean 4 / Mathlib project; see [`lean/README.md`](lean/README.md) |
| [`lean/formalization.yaml`](lean/formalization.yaml) | Metadata (formalization.yaml v0.4) |
| [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) | Coverage, reviews, checks |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | Use of AI |
| [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json) | Citation and Zenodo metadata |
| [`LICENSE.md`](LICENSE.md) | CC BY 4.0 (paper, documentation), Apache-2.0 (`lean/`) |

## Classification

MSC 2020: Primary 54E35, 57N65; Secondary 54F15, 55M10. arXiv: math.GN, math.GT.
