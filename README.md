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
| Paper (PDF) | [`paper/sphere-recognition-spherical-midsets.pdf`](paper/sphere-recognition-spherical-midsets.pdf) (32 pages) |
| Lean formalization | [`lean/`](lean/); 23 statements compared by Comparator (`lean/Challenge.lean`, `lean/ChallengeExt.lean`) |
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

## The Lean formalization in one paragraph

Mathlib lacks Čech cohomology, covering-dimension theory, van Kampen's theorem, the universal
cover, $\pi_1(S^n)=0$, Poincaré duality and the Poincaré conjecture. These published results enter
the Lean theorems as **explicit hypotheses** (never Lean axioms), so Theorems A and B, Lemmas 4.2,
4.4, 5.1 and Section 10 are proved *conditionally on them*; Lean does not check that they are
true. Proved with **no** such hypothesis: Example 2.1, Lemma 4.1, Lemma 4.5 for $n=2$, Lemma 7.1
and Lemma 7.3. Theorem C for subcontinua of surfaces is only **assembled** from four results of
the paper itself (Theorems 7.5, 8.1, Proposition 9.1, Lemma 9.4) that are not formalized; Theorem
C for polyhedra is not formalized. Every hypothesis is listed with its source in
[`lean/README.md`](lean/README.md). Because of these hypotheses the formalization does not meet
Palomar's rule against material hypotheses.

## Contents

| Path | Description |
| --- | --- |
| [`paper/`](paper/) | The paper (PDF) |
| [`lean/`](lean/) | Lean 4 / Mathlib project; see [`lean/README.md`](lean/README.md) |
| [`lean/formalization.yaml`](lean/formalization.yaml) | Metadata (formalization.yaml v0.4) |
| [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) | Coverage, reviews, checks |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | Use of AI |
| [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json) | Citation and Zenodo metadata |
| [`LICENSE.md`](LICENSE.md) | CC BY 4.0 (paper, documentation), Apache-2.0 (`lean/`) |

## Classification

MSC 2020: Primary 54E35, 57N65; Secondary 54F15, 55M10. arXiv: math.GN, math.GT.
