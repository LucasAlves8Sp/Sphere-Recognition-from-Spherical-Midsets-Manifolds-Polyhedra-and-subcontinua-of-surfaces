# Sphere recognition from spherical midsets — Lean 4 formalization of Theorems A and B

Lean 4 / Mathlib formalization of Theorem A and Theorem B of the paper

> Lucas Alves de Almeida, *Sphere recognition from spherical midsets: closed manifolds, finite
> polyhedra, and subcontinua of surfaces* (preprint, 32 pp.).

* **Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space all of whose midsets
  `M(a, b) = {x | d(x, a) = d(x, b)}` (for `a ≠ b`) are homeomorphic to `S^{n−1}` has covering
  dimension `n`. Also in general form: closed connected `k`-manifold midsets give dimension `k + 1`.
* **Theorem B.** Let `n ≥ 2`. A nondegenerate closed topological manifold, of unspecified
  dimension and not assumed connected, with a compatible metric whose midsets are homeomorphic to
  `S^{n−1}`, is homeomorphic to `Sⁿ`.

Also formalized: Example 2.1 (the round sphere has spherical midsets, so the hypotheses are
satisfiable), Lemma 4.1, Lemma 4.2, Lemma 4.4(b,c) and Lemma 5.1.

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
paper's result holds". This does not meet Palomar's rule against material hypotheses; it was
done deliberately, at the author's request, for publication elsewhere.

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

The paper's own arguments are proved in Lean, not assumed: the exchange-of-sites argument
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

## Not formalized

Theorem C, Theorem D and Sections 6–10 (three-page books, polyhedra, boundary charts, the exchange
graph, subcontinua of surfaces, the ANR consequences); Lemmas 4.5, 4.6 and 7.1; figures and
remarks.

## Layout

* `Challenge.lean` — statement surface: definitions copied verbatim from the library, the
  hypothesis structure and Props, and the 11 compared statements, each closed by `sorry`.
* `Solution.lean` — the same statements, proved from the library.
* `SphereMidsets/` — the library (about 3,800 lines). `Defs`, `Cohomology`, `Hypotheses`,
  `Pi1Defs`, `HypothesesPi1`, `HypothesesB` are the statement layer copied into the Challenge.
* `comparator.json` — Comparator configuration.
* `scripts/` — `make_challenge.py` (regenerates `Challenge.lean` and `Solution.lean` from the
  library), `verify_all.sh`, `check_sources.py`, `check_axioms.py`, `axioms.lean`,
  `check_yaml.py`.
* `reports/` — the two independent statement reviews.
* `VERIFICATION.md` — what was run and the results.

## Building

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```
lake exe cache get
lake build
lake env lean scripts/axioms.lean
```

## Licence

Apache-2.0 (see `LICENSE`).
