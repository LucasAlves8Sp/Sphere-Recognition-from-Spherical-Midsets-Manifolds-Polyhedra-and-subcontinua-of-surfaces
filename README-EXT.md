# Extension: Lemmas 4.5, 4.6, 7.1, 7.3, Section 10 and Theorem C (surface case)

Branch `extension`, on top of the delivered project (`master`). It adds `ChallengeExt.lean`,
`SolutionExt.lean`, `comparator-ext.json`, the library directory `SphereMidsets/Ext/` and
`scripts/make_challenge_ext.py`, `scripts/verify_ext.sh`, `scripts/axioms_ext.lean`. Nothing in
`Challenge.lean`, `Solution.lean` or `comparator.json` changed (the main Comparator run still
passes).

## What is in it, honestly

| Paper result | Lean (`SphereMidsets.PaperExt.…`) | Status |
|---|---|---|
| Invariance of domain, dim 1 | `invarianceOfDomain_one` | **proved, no hypothesis** |
| Lemma 4.5 | `lemma_4_5` | proved from `InvarianceOfDomain (n − 1)` |
| Lemma 4.5, `n = 2` | `lemma_4_5_two` | **proved, no hypothesis** |
| Lemma 4.6 | `lemma_4_6` | proved, assuming `X` locally connected |
| Lemma 4.6 | `lemma_4_6_loveland` | proved from `LovelandLocallyConnected` |
| Lemma 7.1 (shared arcs) | `lemma_7_1` | **proved, no hypothesis** (compactness not needed) |
| Lemma 7.3 (grid lemma) | `lemma_7_3` | **proved, no hypothesis** (closedness not needed) |
| Proposition 10.1(a) | `prop_10_1_a` | proved from `ANRLocallyNice`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`; cohomology part stated for Čech cohomology, not singular homology |
| Proposition 10.1(b) | `prop_10_1_b` | proved from the above, Theorem A's hypotheses and the **bundled** `ANRHomotopySphereRecognition` |
| Corollary 10.5 | `cor_10_5` | proved from `BusemannManifold` and Theorem B's hypotheses |
| Corollary 9.3 | `cor_9_3` | **assembled from unformalized paper results** 8.1 and 9.1 |
| Theorem 9.5 = Theorem C (surface case) | `theorem_9_5` | **assembled from unformalized paper results** 7.5, 8.1, 9.1, 9.4, plus Loveland and Theorem B (`n = 2`) |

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
| `LovelandLocallyConnected` | spherical midsets, `n ≥ 2` ⇒ locally connected | Loveland, Houston J. Math. 3 (1977), Thms 2.2–2.3 (as used in §2.3) | `lemma_4_6_loveland`, `theorem_9_5` |
| `ANRLocallyNice` | compact ANR ⇒ locally path connected, semilocally simply connected | Borsuk, *Theory of Retracts*; Hu, *Theory of Retracts* | `prop_10_1_a/b` |
| `ANRHomotopySphereRecognition` (**bundled**) | simply connected compact ANR with the Čech data of §10 ⇒ `≃ Sⁿ` | West 1977; Spanier Ch. 6 §9; Hatcher 3.2, 4.32, 4.5 | `prop_10_1_b` |
| `BusemannManifold n` | compact G-space of dim `2 ≤ n ≤ 4` is an `n`-manifold | Busemann; Krakus 1968; Thurston 1996; Halverson–Repovš | `cor_10_5` |

The hypotheses of the main project (`CechCohomology`, `JanosMartin`, `DimManifold`,
`ManifoldTop`, `SurfaceRecognition`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`,
`HomotopySphereRecognition`, `TopPoincare`) are reused where the paper uses them.

### Caveats found in review

* `LovelandLocallyConnected`: neither reviewer could obtain Loveland's 1977 paper; the statement is
  taken from §2.3 of the paper and the citation is **unverified**.
* After review, `PaperTheorem_7_5`, `PaperTheorem_8_1`, `PaperProposition_9_1` assume `X` locally
  connected (as the paper's proofs do via §2.3), so they are no stronger than the paper; `cor_9_3`
  takes `[LocallyConnectedSpace X]`.
* Universes: coefficient rings/fields in `prop_10_1_a`, `PaperTheorem_8_1`, `cor_9_3` are in
  `Type` (the paper says "every abelian group / field"); `Hfam` has a free universe `w` (genuine
  Čech families exist for `w = u`); the surface `M` in `theorem_9_5` is in the universe of `X`.
* The second clause of `prop_10_1_a` is Lemma 4.2; the paper's claim `Hᵢ(X; ℤ) = 0` appears only
  inside the bundled `ANRHomotopySphereRecognition`.

## Not formalized

* **Lemma 6.1** (no three-page book), **Corollaries 6.2, 7.6, 7.7**, hence **Theorem C for
  polyhedra**: these need a theory of finite polyhedra and simplicial cohomology (links,
  pseudo-surfaces, Euler characteristic, simplicial = Čech) and Alexander duality on an auxiliary
  sphere; none is in Mathlib, and assuming Corollary 7.6 would assume the polyhedral case of
  Theorem C itself.
* **Lemmas 7.2, 7.4** and the proofs of Theorems 7.5, 8.1, Proposition 9.1, Lemmas 9.2, 9.4
  (see above).
* **Corollaries 10.2–10.4**: Mathlib cannot define ANR homology manifolds, Bredon cohomology
  manifolds or resolvability; beyond that, their proofs are Proposition 10.1(b) or Theorem B plus
  a classical recognition theorem.
* **Conjecture 1.1** is open and appears nowhere.
* The proofs of van Kampen, the universal cover and `π₁(Sⁿ) = 0` (agreed earlier) were not done in
  this round; Lemma 5.1 still depends on them.
