# Sphere recognition from spherical midsets — Lean 4 formalization

Lean 4 / Mathlib formalization of Theorems A and B, and of further results, of the paper

> Lucas Alves de Almeida, *Sphere recognition from spherical midsets: closed manifolds, finite
> polyhedra, and subcontinua of surfaces* (preprint, 34 pp.).

* **Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space all of whose midsets
  `M(a, b) = {x | d(x, a) = d(x, b)}` (for `a ≠ b`) are homeomorphic to `S^{n−1}` has covering
  dimension `n`. Also in general form: closed connected `k`-manifold midsets give dimension `k + 1`.
* **Theorem B.** Let `n ≥ 2`. A nondegenerate closed topological manifold, of unspecified
  dimension and not assumed connected, with a compatible metric whose midsets are homeomorphic to
  `S^{n−1}`, is homeomorphic to `Sⁿ`.

Also formalized: Example 2.1 (the round sphere has spherical midsets, so the hypotheses are
satisfiable), Lemmas 4.1, 4.2, 4.4(b,c), 5.1 (`Challenge.lean`, part 1), and Lemma 4.4(b,c) in paper form, Lemmas 4.5, 4.6,
7.1, 7.3, Proposition 10.1, Corollary 10.5, Corollary 9.3 and Theorem 9.5 = Theorem C for
subcontinua of surfaces (`ChallengeExt.lean`, part 2; see "Part 2" below — Theorem C is only
*assembled* there from four results of the paper that are not formalized).

The paper's Conjecture 1.1 (the `(n − 1)`-sphere midset conjecture) is **open** and appears
nowhere in this project, neither as a theorem nor as a hypothesis.

## Read this first: what "proved" means here

Every statement in `Challenge.lean` is proved in `Solution.lean` with no `sorry` and only the
axioms `propext`, `Quot.sound` and `Classical.choice`. The proofs are checked by Lean's kernel and
by Comparator.

However, **Mathlib does not contain** Čech cohomology, covering-dimension theory, universal
covers, the van Kampen theorem, `π₁(Sⁿ) = 0`, Poincaré duality, Hurewicz/Whitehead or the
Poincaré conjecture. These published results enter every theorem that uses them as **explicit
hypotheses** (arguments of the theorem). They are not Lean axioms, but Lean does not check that
they are true. The theorems are therefore of the form "if these published results hold, then the
paper's result holds". This does not meet Palomar's rule against material hypotheses.

## The hypotheses

| Hypothesis | What it says | Source | Used by |
|---|---|---|---|
| `CechCohomology X R L` (structure) | Čech cohomology of closed subsets: Mayer–Vietoris (C1), tautness (C2), dimension bounds (C3), Alexander-duality vanishing on proper subsets of spheres (C4), normalizations on spheres, `Ȟ⁰`, countability | Spanier, *Algebraic Topology*, Ch. 6; Eilenberg–Steenrod Ch. I, X; Engelking | Lemmas 4.2, 4.4, Theorems A, B |
| `JanosMartin` | totally bounded separable metric space with midsets of dim `≤ m` has dim `≤ m + 1` | Janos–Martin, Proc. AMS 70 (1978), Thm 1 | Theorems A, B |
| `DimManifold` | a closed connected `k`-manifold has covering dimension `k` | Hurewicz–Wallman Thm IV.1, III.2, V.8; Engelking | Theorems A, B |
| `CechCohomology.ManifoldTop` | `Ȟᵏ(K; F₂) ≅ F₂` for a closed `k`-manifold `K`; `0` on proper closed subsets | Hatcher Thm 3.26, Prop 3.29; Spanier 6.9 | Theorem A (general form), Theorem B (`n = 2`) |
| `CechCohomology.SurfaceRecognition` | closed surface with `Ȟ¹(·; F₂) = 0` is `S²` | classification of surfaces (Massey Ch. 1) | Theorem B (`n = 2`) |
| `UniversalCover` | simply connected covering of a path-connected, locally path-connected, semilocally simply connected space | Hatcher pp. 63–65 | Lemma 5.1, Theorem B (`n ≥ 3`) |
| `VanKampen` | Seifert–van Kampen for two open sets (generation + universal property) | Hatcher Thm 1.20 | Lemma 5.1, Theorem B (`n ≥ 3`) |
| `SphereSimplyConnected` | `S^{n−1}` simply connected for `n ≥ 3` | Hatcher Prop 1.14 | Lemma 5.1, Theorem B (`n ≥ 3`) |
| `CechCohomology.HomotopySphereRecognition` (**bundled**) | simply connected closed `n`-manifold, `n ≥ 3`, with `Ȟⁱ(X; L) = 0` for `1 ≤ i ≤ n − 2` and all `L` is homotopy equivalent to `Sⁿ` | packages UCT (Hatcher 3.2), Poincaré duality (3.30), CW type (A.12), Hurewicz (4.32), Whitehead (4.33), Čech = singular (Spanier 6.9) | Theorem B (`n ≥ 3`) |
| `TopPoincare` | compact topological `n`-manifold, `n ≥ 3`, homotopy equivalent to `Sⁿ` is homeomorphic to `Sⁿ` | Newman (n ≥ 5), Freedman (n = 4), Perelman (n = 3); Mathlib `proof_wanted` | Theorem B (`n ≥ 3`) |

Hypotheses about `H` are claimed true when `H` is the actual Čech cohomology of the space. The
precise Lean statements and citations are in the docstrings in `Challenge.lean`.

For Theorems A and B, the following arguments of the paper are proved in Lean, not assumed: the exchange-of-sites argument
(Lemmas 3.2, 4.2), the Baire argument for Theorem A, the carrier lemma, and the fundamental-group
exchange argument of Lemma 5.1 (admissible neighbourhoods via the universal cover, the free-product
retractions, local constancy, conjugate factors are trivial).

## Divergences from the paper

* Lemma 4.4(b,c) take `dim X ≤ n` as a hypothesis; Theorem A supplies it.
* Lemma 5.1 assumes local path connectedness, which the paper derives in §2.3. In Theorem B it
  follows from the charts.
* `theorem_A_general` assumes `X` connected; for spherical midsets this is Lemma 4.1.
* Theorem A, Step 3, uses Mayer–Vietoris on `K ∪ K'` and vanishing on the proper closed subset
  `K ∩ K'`, not relative cohomology and the local fundamental class.
* `theorem_B` takes the hypotheses of both cases (`n = 2` and `n ≥ 3`); the unused ones are
  true statements.

## Part 2 (`ChallengeExt.lean`): what is in it, honestly

| Paper result | Lean (`SphereMidsets.PaperExt.…`) | Status |
|---|---|---|
| Lemma 4.4(b,c), paper form | `lemma_4_4_b`, `lemma_4_4_c` | proved from the Čech structure and Theorem A's hypotheses (no added `dim X ≤ n`); **not yet built** in this snapshot (the same code was built and checked on 29 November in a version that was lost; see `VERIFICATION.md`, Part 4) |
| Invariance of domain, dim 1 | `invarianceOfDomain_one` | **proved, no hypothesis** |
| Lemma 4.5 | `lemma_4_5` | proved from `InvarianceOfDomain (n − 1)` |
| Lemma 4.5, `n = 2` | `lemma_4_5_two` | **proved, no hypothesis** |
| Lemma 4.6 | `lemma_4_6` | proved, assuming `X` locally connected |
| Lemma 4.6 | `lemma_4_6_loveland` | proved from `LovelandLocallyConnected` |
| Lemma 4.6 | `lemma_4_6_unconditional` | proved, no hypothesis beyond circle midsets (Proposition 2.4); **not yet built** (written 2026-12-10 without a Lean toolchain; see `VERIFICATION.md`, Part 3) |
| Proposition 2.4 (local connectedness from the midsets) | `prop_2_4`, `prop_2_4_spherical` | proved, **no hypothesis**; **not yet built** (written 2026-12-10 without a Lean toolchain; see `VERIFICATION.md`, Part 3) |
| (former hypothesis) | `lovelandLocallyConnected_holds` | `LovelandLocallyConnected` is a theorem; **not yet built** (written 2026-12-10 without a Lean toolchain; see `VERIFICATION.md`, Part 3) |
| Lemma 7.1 (shared arcs) | `lemma_7_1` | **proved, no hypothesis** (compactness not needed) |
| Lemma 7.3 (grid lemma) | `lemma_7_3` | **proved, no hypothesis** (closedness not needed) |
| Proposition 10.1(a) | `prop_10_1_a` | proved from `ANRLocallyNice`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`; **only the Čech-cohomological precursor of the paper's integral-homology conclusion** |
| Proposition 10.1(b) | `prop_10_1_b` | proved from the above, Theorem A's hypotheses and the **bundled** `ANRHomotopySphereRecognition` |
| Corollary 10.5 | `cor_10_5` | proved from `BusemannManifold` and Theorem B's hypotheses |
| Corollary 9.3 | `cor_9_3` | **assembled from unformalized paper results** 8.1 and 9.1 |
| Theorem 9.5 = Theorem C (surface case) | `theorem_9_5` | **assembled from unformalized paper results** 7.5, 8.1, 9.1, 9.4, plus Loveland and Theorem B (`n = 2`) |
| Theorem 9.5, without Loveland | `theorem_9_5_unconditional` | as `theorem_9_5`, with Loveland supplied by Proposition 2.4; **not yet built** (written 2026-12-10 without a Lean toolchain; see `VERIFICATION.md`, Part 3) |

### Results of the paper that are assumed, not proved

`PaperTheorem_7_5`, `CechCohomology.PaperTheorem_8_1`, `PaperProposition_9_1` and
`CechCohomology.PaperLemma_9_4` state Theorem 7.5, Theorem 8.1, Proposition 9.1 and Lemma 9.4
**of this paper**. They are not proved: their proofs need Jordan–Schoenflies, winding numbers,
Jankov–von Neumann uniformization, Kuratowski–Ulam, Yagasaki's extension theorem, the van Kampen
obstruction, Claytor's planarity theorem and the theory of planar Peano continuua (Torhorst,
Whyburn), none of which is in Mathlib. `cor_9_3` and `theorem_9_5` therefore only check that the
paper's argument assembles correctly from these four results and from what is proved; they add no
confidence in the four results themselves.

### New classical hypotheses

| Hypothesis | Statement | Source | Used by |
|---|---|---|---|
| `InvarianceOfDomain m` | continuous injective on open `U ⊆ ℝᵐ` ⇒ image open | Brouwer 1912; Hatcher 2B.3 (proved for `m = 1`) | `lemma_4_5` |
| `LovelandLocallyConnected` | spherical midsets, `n ≥ 2` ⇒ locally connected | Loveland, Houston J. Math. 3 (1977), Thms 2.2–2.3 (as used in §2.3). **Now proved** as `lovelandLocallyConnected_holds` (Proposition 2.4) | `lemma_4_6_loveland`, `theorem_9_5` (unconditional versions: `lemma_4_6_unconditional`, `theorem_9_5_unconditional`) |
| `ANRLocallyNice` | compact ANR ⇒ locally path connected, semilocally simply connected | Borsuk, *Theory of Retracts*; Hu, *Theory of Retracts* | `prop_10_1_a/b` |
| `ANRHomotopySphereRecognition` (**bundled**) | simply connected compact ANR with the Čech data of §10 ⇒ `≃ Sⁿ` | West 1977; Spanier Ch. 6 §9; Hatcher 3.2, 4.32, 4.5 | `prop_10_1_b` |
| `BusemannManifold n` | compact G-space of dim `2 ≤ n ≤ 4` is an `n`-manifold | Busemann; Krakus 1968; Thurston 1996; Halverson–Repovš | `cor_10_5` |

The hypotheses of the main project (`CechCohomology`, `JanosMartin`, `DimManifold`,
`ManifoldTop`, `SurfaceRecognition`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`,
`HomotopySphereRecognition`, `TopPoincare`) are reused where the paper uses them.

### Caveats found in review

* `LovelandLocallyConnected`: neither reviewer could obtain Loveland's 1977 paper. It no longer
  matters for correctness: the paper now proves it (Proposition 2.4, Subsection 2.5), and
  `SphereMidsets/Ext/LocallyConnected.lean` proves it in Lean with no hypothesis (the proof uses
  only boundary bumping, sequential compactness and closedness of components). That module is
  **not yet built** (written 2026-12-10 without a Lean toolchain; see `VERIFICATION.md`, Part 3).
* After review, `PaperTheorem_7_5`, `PaperTheorem_8_1`, `PaperProposition_9_1` assume `X` locally
  connected (as the paper's proofs do via §2.3), so they are no stronger than the paper; `cor_9_3`
  takes `[LocallyConnectedSpace X]`.
* Universes: coefficient rings/fields in `prop_10_1_a`, `PaperTheorem_8_1`, `cor_9_3` are in
  `Type` (the paper says "every abelian group / field"); `Hfam` has a free universe `w` (genuine
  Čech families exist for `w = u`); the surface `M` in `theorem_9_5` is in the universe of `X`; the paper-form `lemma_4_4_b`,
  `lemma_4_4_c` take the field `F : Type` and require the two cohomology structures `H`, `H₂` to
  share a universe (found in the referee audit of 2026-12-13).
* The integral singular-homology conclusion of Proposition 10.1(a) is not formalized; the
  current theorem proves the Čech-cohomological precursor (its second clause is Lemma 4.2). The
  classical homology argument is cited only in the justification of the bundled recognition
  hypothesis `ANRHomotopySphereRecognition`, whose Lean statement mentions no homology group.

## Not formalized

* **Lemma 6.1** (no three-page book), **Corollaries 6.2, 7.6, 7.7**, hence **Theorem C for
  polyhedra**: they need finite polyhedra and simplicial cohomology (links, pseudo-surfaces, Euler
  characteristic, simplicial = Čech) and Alexander duality on an auxiliary sphere, none of which
  is in Mathlib; assuming Corollary 7.6 would assume the polyhedral case of Theorem C itself.
* **Lemmas 7.2, 7.4** and the proofs of **Theorems 7.5, 8.1, Proposition 9.1, Lemmas 9.2, 9.4**
  (assumed as labelled hypotheses in part 2).
* **Corollaries 10.2–10.4**: ANR homology manifolds, Bredon cohomology manifolds and resolvability
  are not developed here (nor available in Mathlib in the required form), nor is the theory the
  corollaries need.
* Theorem D is covered only by Proposition 10.1 and Corollary 10.5.
* The external results `UniversalCover`, `VanKampen`, `SphereSimplyConnected` are assumed, not
  proved.
* Figures, remarks, Section 11. **Conjecture 1.1** is open and appears nowhere.

## Layout

* `Challenge.lean` / `Solution.lean` / `comparator.json` — part 1: 11 statements (Theorems A, B
  and their lemmas), closed by `sorry` in the challenge and proved in the solution.
* `ChallengeExt.lean` / `SolutionExt.lean` / `comparator-ext.json` — part 2: 19 statements.
* `SphereMidsets/` — the library (about 5,400 lines); `SphereMidsets/Ext/` holds part 2.
  Statement layer copied verbatim into the challenges: `Defs`, `Cohomology`, `Hypotheses`,
  `Pi1Defs`, `HypothesesPi1`, `HypothesesB`, `Ext/DefsExt`, `Ext/HypothesesExt`,
  `Ext/HypothesesSec10`.
* `scripts/` — `make_challenge.py`, `make_challenge_ext.py` (regenerate the challenge and solution
  files), `verify_all.sh` (part 1), `verify_ext.sh` (part 2), `check_sources.py`,
  `check_axioms.py`, `axioms.lean`, `axioms_ext.lean`, `check_yaml.py`.
* `reports/reviews/` — the four statement reviews (two per part, separate AI agents).
* `reports/audits/` — the external AI audit of 29 November 2026 and the response to it.
* `logs/` — the verification logs; `VERIFICATION.md` summarizes them.

## Building

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```
lake exe cache get
lake build
lake env lean scripts/axioms.lean
lake env lean scripts/axioms_ext.lean
```

## Licence

Apache-2.0 (see `LICENSE`).
