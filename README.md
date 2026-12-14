# Sphere recognition from spherical midsets: closed manifolds, finite polyhedra, and subcontinua of surfaces

**Lucas Alves de Almeida** (independent researcher, ORCID [0009-0009-5606-7291](https://orcid.org/0009-0009-5606-7291))

[![CI](https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces/actions/workflows/ci.yml/badge.svg)](https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25200290.svg)](https://doi.org/10.5281/zenodo.25200290)

The **paper** is [`paper/sphere-recognition-spherical-midsets.pdf`](paper/sphere-recognition-spherical-midsets.pdf)
(34 pages, preprint, not peer reviewed). The **Lean 4 formalization** is in [`lean/`](lean/).

## Identifiers

* **Zenodo** (release v1.0.0: paper, LaTeX source and Lean formalization): DOI [10.5281/zenodo.25200290](https://doi.org/10.5281/zenodo.25200290).
  All versions: DOI [10.5281/zenodo.25200289](https://doi.org/10.5281/zenodo.25200289).
* **Hexagon** (hexagonmath.org): identifier **hexagon:2612.02141**, submitted 14 December 2026. The record becomes public after compilation and moderator approval.

## The paper

The *midset* of two points $a, b$ of a metric space is $M(a,b)=\{x : d(x,a)=d(x,b)\}$. Loveland
asked whether a continuum all of whose midsets are circles must be a 2-sphere. The same question
for $(n-1)$-sphere midsets is open in every dimension $n \ge 2$. Let $n \ge 2$ and allow any
compatible metric. The paper proves:

* **Theorem A (dimension).** A continuum all of whose midsets are $(n-1)$-spheres has covering
  dimension exactly $n$.
* **Theorem B (closed manifolds).** A closed topological manifold with $(n-1)$-sphere midsets is
  homeomorphic to $S^n$.
* **Theorem C ($n = 2$).** A continuum with circle midsets is homeomorphic to $S^2$ if it is a
  finite polyhedron or embeds in a closed surface.
* **Proposition 2.4.** Such a continuum is locally connected.
* **Section 10.** Consequences for ANRs, ANR homology manifolds and Busemann G-spaces.

The general conjecture (Conjecture 1.1) remains open.

## The Lean formalization

Lean `v4.35.0-rc2` with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Thirty statements of
the paper are stated in [`lean/Challenge.lean`](lean/Challenge.lean) and
[`lean/ChallengeExt.lean`](lean/ChallengeExt.lean) and proved in `lean/Solution.lean` and
`lean/SolutionExt.lean`. The proofs have no `sorry` and use only Lean's standard axioms. The CI
builds everything, audits the axioms, and checks the
proofs against the statements with Comparator, the checker that ships with the Lean toolchain.

The formalized results fall into three groups:

* **Proved with no extra hypothesis:** Proposition 2.4, Lemma 4.6, Example 2.1, Lemma 4.1,
  Lemma 4.5 for $n = 2$, Lemma 7.1, Lemma 7.3.
* **Proved from explicitly stated classical results that Mathlib lacks:** Theorems A and B,
  Lemmas 4.2, 4.4, 4.5, 5.1, Proposition 10.1 and Corollary 10.5. The classical results include
  Čech cohomology, dimension theory, covering spaces, van Kampen's theorem and the Poincaré
  conjecture. They enter the theorems as hypotheses, not as axioms, and Lean does not check them.
* **Only assembled:** Theorem C for surfaces, from four results of the paper that are not
  formalized (Theorems 7.5, 8.1, Proposition 9.1, Lemma 9.4).

**Not formalized:** Theorem C for polyhedra, the proofs of Sections 7–9, and Corollaries
10.2–10.4.

Details, including the list of hypotheses and their sources, are in
[`lean/README.md`](lean/README.md).

To build:

```
cd lean
lake exe cache get
lake build
```

## Use of AI

The text is primarily AI-generated. The author understands some parts of the work and is working
to understand all of it. AI (Claude Opus 5.5, ChatGPT Astra) was used to write proofs and text,
to write the Lean code, and to audit and check both. The author reviewed the audits. No
independent human expert has yet verified the proofs. Details: [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md).

## Repository contents

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | The paper (PDF) and its LaTeX source ([`paper/source/`](paper/source/)) |
| [`lean/`](lean/) | Lean 4 / Mathlib project, with its own [README](lean/README.md) and [`formalization.yaml`](lean/formalization.yaml) |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | Use of AI |
| [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json) | Citation and Zenodo metadata |
| [`LICENSE.md`](LICENSE.md) | CC BY 4.0 (paper, documentation), Apache-2.0 (`lean/`) |

MSC 2020: Primary 54E35, 57N65; Secondary 54F15, 55M10.
