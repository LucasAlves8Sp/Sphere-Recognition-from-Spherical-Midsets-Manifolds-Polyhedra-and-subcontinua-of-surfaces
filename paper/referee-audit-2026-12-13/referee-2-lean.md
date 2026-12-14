# Referee 2 (formalization) — Lean 4 / Mathlib review of `sphere-recognition-spherical-midsets/lean`

Snapshot reviewed: working tree of `/home/claude/v5/src/sphere-recognition-spherical-midsets` (HEAD `744514c` plus the uncommitted changes listed by `git status`), 2026-12-13.

**Method and limits.** This is a **static review**. The Mathlib cache could not be downloaded here, so nothing importing Mathlib was compiled. I worked as follows:
* read every statement-layer file, every compared statement and the paper (text and page images);
* checked each Mathlib name used by the unbuilt modules against the Mathlib source at the pinned commit `0653561`, with `grep` and a declaration index I built from it;
* resolved the identifiers of `LocallyConnected.lean` under its `open`s to check for ambiguity;
* computed the module import closure;
* ran small Mathlib-free mock files with the pinned `lean` 4.35.0-rc2 binary to test the elaboration idioms I was unsure about;
* re-ran the challenge generators in a scratch copy;
* simulated the axiom-log checker.

All scratch files are in `/home/claude/audit/lean-scratch/`. I made no changes under `/home/claude/v5`.

---

## 1. Summary and verdict

**Statement fidelity.**
* All 30 compared statements (11 in `Challenge.lean`, 19 in `ChallengeExt.lean`) say what the paper says, apart from the divergences listed in §2.
* Almost all divergences are disclosed. Only two small ones are not:
  * a universe restriction in the part-2 Lemma 4.4(b,c);
  * a wrong rationale in the docs for the local-connectedness hypothesis of `PaperTheorem_7_5`.
* I found **no WRONG statement** and no false or inconsistent hypothesis.
* Every hypothesis bundle has a genuine model: actual Čech/Alexander–Spanier cohomology, plus true classical theorems. So no compared theorem is vacuous.
* I could not derive `False` from any bundle, and I argue in §2.3 that none can be derived.
* The four "paper results" assumed in part 2 are no stronger than the paper. Where they differ, they add hypotheses, which makes the assembled theorems stronger.

**`Ext/LocallyConnected.lean` (Proposition 2.4), never compiled.**
* The mathematics is correct. It is a slightly cleaner variant of the paper's proof: it uses Mathlib's `locallyConnectedSpace_iff_connected_subsets`, which is "connected im kleinen ⇒ locally connected", instead of the paper's fact (i).
* Every Mathlib and project name exists at the pinned commit, with the argument order and implicitness the code assumes. No identifier is ambiguous under `open Set Filter Topology Metric`. Every needed module is in the import closure.
* **I predict no compile error with certainty.**
  * One certain diagnostic: a deprecation **warning** (`dif_pos` is deprecated in core Lean 4.35; mock-tested).
  * A handful of low-probability elaboration risks, each with an exact fix (§3).
* Estimated probability that it builds unchanged: **≈80%**; with the proposed file: **≈85–90%**.
* `CarrierFaithful.lean` and the new `SolutionExt` wrappers reuse an idiom that already compiled in `Section10.lean`. I expect them to build (≈95%).

**Tooling.** The scripts fail closed, and the comparator and axiom lists match the challenges exactly. But there is one real defect:
* **The CI workflow still passes `AXIOMS_FILE=…` to `check_axioms.py`, which now takes the file as an argument.** The CI audit of the part-2 log is therefore checked against the part-1 list, and the build job will **always fail**. It fails closed, not open (§5).

**Documentation.** It is honest about the conditional nature of the results and about what is not yet built. There are about ten small inaccuracies (§6).

**Overall verdict.**
* Accept, conditional on actually building the snapshot and running `verify_all.sh` and `verify_ext.sh`.
* Fix the CI invocation.
* Make the small fixes in §7.
* As things stand, 7 of the 30 statements, and the current hardened scripts, have never been run.

---

## 2. Statement fidelity

### 2.1 Definitions and hypothesis structures

| Object | Meaning in Lean | Verdict |
|---|---|---|
| `midset a b` | `{x \| dist x a = dist x b}` | Faithful (§1.1). |
| `cmp`, sides `D±`, `U±` | `dist x a − dist x b` and its sublevel and superlevel sets | Faithful (§2.1). |
| `HasSphericalMidsets X n` | `∀ a ≠ b, midset a b ≃ₜ Metric.sphere (0:ℝⁿ) 1`, subspace topology | Faithful (§1.2). |
| `IsClosedManifold K k` | Compact ∧ T2 ∧ connected ∧ `Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) K)`. At this Mathlib, charts are `OpenPartialHomeomorph`, so this is "locally Euclidean, no boundary". | Faithful to "closed connected k-manifold". |
| `CoveringDimLE`, `coveringDim` | Finite open covers have finite open refinements in which each point lies in ≤ m+1 members. This is the Engelking definition for normal spaces. `dim ∅ = 0`, as the docstring says. | Faithful. |
| `CechCohomology X R L` | (C1) closed Mayer–Vietoris, as six exactness fields; (C2) tautness in the form "zero on every closed N ⊆ D inside some open W ⊇ C"; (C3) `dim_vanish` and `dim_surj`; (C4) `sphere_proper`; normalizations `sphere_top` and `sphere_vanish`; `h0_surj`; `countable`. Properties are required only for closed sets. | **Consistent.** Model: H q C := Alexander–Spanier/Čech cohomology of `closure C` (or of C as a subspace), δ := MV connecting map for closed A, B (anything otherwise). I checked every field against Spanier Ch. 6. The (C2) form follows from tautness: some neighbourhood V of C in D kills u, and every closed N ⊆ V then kills u. (C3) follows from Ȟ^{q}(C, C')=0 for q>dim C. `countable` holds via the countable cofinal family of finite covers. A *degenerate* instance would only make the theorems *stronger*: every theorem quantifies over all H, and the H-free conclusions need only one instance to exist. The docstring's "non-degeneracy" paragraph is therefore logically confused, though harmless (§6). |
| `JanosMartin` | Separable, totally bounded, midsets of dim ≤ m ⇒ dim ≤ m+1 | **True.** Direct proof: around x, the Voronoi cell of x against a finite ε-net avoiding x lies in B(x,ε), and its boundary lies in finitely many midsets. By the sum theorem, ind ≤ m+1, and ind = dim on separable metric spaces. The cited direction is right. |
| `DimManifold` | Closed connected k-manifold ⇒ `coveringDim = k` (including k = 0) | True (Hurewicz–Wallman). |
| `ManifoldTop` (F₂) | Ȟᵏ(K;F₂) ≅ F₂; proper closed E ⊊ K ⇒ Ȟᵏ(E;F₂) = 0 | True. The second clause holds because a component of an open U ⊆ K∖{p} is noncompact (it would otherwise be clopen in K). |
| `SurfaceRecognition` | Closed surface with Ȟ¹(·;F₂)=0 ≅ S² | True. |
| `UniversalCover`, `VanKampen`, `SphereSimplyConnected` | As in Hatcher, with E and Γ in universe u | True. |
| `HomotopySphereRecognition` (bundled) | Simply connected closed n-manifold, n ≥ 3, Ȟⁱ(·;L)=0 for 1≤i≤n−2 and all `L : Type u` ⇒ ≃ₕ Sⁿ | True for real Čech (UCT, PD, Hurewicz, Whitehead; no Poincaré conjecture needed). |
| `TopPoincare n` | Compact T2 charted n-manifold ≃ₕ Sⁿ ⇒ ≅ Sⁿ, n ≥ 3 | True. |
| `IsCompactANR` | Retract of a neighbourhood in every closed embedding into a `Type u` metric space | Equivalent to ANR (Hilbert cube lifts to `Type u`). The name suggests compactness, but compactness is not part of the definition; it is always supplied by `[CompactSpace]`. |
| `IsBusemannGSpace` | Proper; Menger convex; local prolongation (`z ≠ y`); uniqueness of prolongation | Equivalent to Busemann's axioms. The uniqueness axiom is stated without the distinctness of y₁, y₂ from z, but the degenerate cases hold trivially. |
| `IsBoundaryChart`, `HasOpenArc`, `IsClosedSurface` | Open O ≅ U ∩ {y₁ ≥ 0} with an edge point in U; open O ≅ ℝ; `IsClosedManifold M 2` | Faithful to §7. "Contains a Lean boundary chart" ⇔ "contains a half-disc chart", so 7.5 and 9.4 are neither strengthened nor weakened. |
| `InvarianceOfDomain m`, `ANRLocallyNice`, `ANRHomotopySphereRecognition`, `BusemannManifold n` | As in the docstrings | All true. I checked the `ANRHomotopySphereRecognition` hypotheses suffice for H_{n−1} = 0, H_n = ℤ, H_{>n} = 0 for a finitely generated homology space: F_p kills p-torsion and ℚ kills rank. |
| `LovelandLocallyConnected` | n ≥ 2 spherical midsets ⇒ locally connected | True (now Proposition 2.4). |
| `PaperTheorem_7_5`, `PaperTheorem_8_1`, `PaperProposition_9_1`, `PaperLemma_9_4` | The paper's 7.5, 8.1 ("consequently X embeds in S²"), 9.1 and 9.4, with LC (and `Nontrivial`) **added** | No stronger than the paper. For 7.5 the added LC is unnecessary: §2.3 says Section 7 does not use LC. The README's rationale "as the paper's proofs do via §2.3" is wrong for 7.5 (doc issue only). |

### 2.2 Compared statements

Classes: F = FAITHFUL; FD = faithful with a disclosed divergence; UD = undisclosed divergence; W = wrong.

| # | Lean (`SphereMidsets.…`) | Paper | Class | Notes |
|---|---|---|---|---|
| 1 | `Paper.example_2_1` | Example 2.1 | F | For all n (n=0,1 hold trivially). |
| 2 | `Paper.lemma_4_1` | Lemma 4.1, "in particular" part | FD | Sphere form only, and adds compactness (disclosed). |
| 3 | `Paper.lemma_4_2` | Lemma 4.2, conclusion | F | States the consequence for 1≤q≤n−2. The general "ρ_t iso ⇒ 0" form is the library's `exchange_vanishing`, which is not compared. Coefficients are any R-module (more general). |
| 4 | `Paper.lemma_4_4_b` | Lemma 4.4(b) | FD | Adds `CoveringDimLE X (k+1)` (disclosed). |
| 5 | `Paper.lemma_4_4_c` | Lemma 4.4(c) | FD | Same. |
| 6 | `Paper.theorem_A_general` | Lemma 4.3, general form | F | "Continuum" = nondegenerate and connected, exactly as assumed. Listed as a divergence in the README, but it is the paper's hypothesis. |
| 7 | `Paper.theorem_A` | Theorem A / Lemma 4.3 | F | Connectedness is derived, not assumed (stronger). |
| 8 | `Paper.lemma_5_1` | Lemma 5.1 | FD | Adds `LocallyPathConnectedSpace` (disclosed). **Now removable**: Proposition 2.4 + `Peano.locallyPathConnectedSpace_of_compact_metric` give it (§7). |
| 9 | `Paper.theorem_B_two` | Theorem 5.2, n = 2 | F | A single model dimension m. This is equivalent, because the hypotheses force X to be connected (Lemma 4.1). |
| 10 | `Paper.theorem_B_ge_three` | Theorem 5.2, n ≥ 3 | FD | Bundled HSR and Poincaré (disclosed). |
| 11 | `Paper.theorem_B` | Theorem 5.2 | FD | Takes the hypotheses of both cases; the unused ones are true (disclosed). |
| 12 | `PaperExt.lemma_4_4_b` | Lemma 4.4(b) | **UD (minor)** | Paper form, with dim ≤ n from Theorem A (disclosed). Undisclosed: `F : Type` (universe 0, unlike the part-1 version's `Type v`), and H and H₂ must share the group universe `w`. Harmless (F₂ Čech is countable) but not in the README's universe caveats. |
| 13 | `PaperExt.lemma_4_4_c` | Lemma 4.4(c) | **UD (minor)** | Same as 12. |
| 14 | `PaperExt.invarianceOfDomain_one` | (classical) | F | |
| 15 | `PaperExt.lemma_4_5` | Lemma 4.5 | FD | Invariance of domain in ℝ^{n−1} as a hypothesis (disclosed). No `Nontrivial` needed. |
| 16 | `PaperExt.lemma_4_5_two` | Lemma 4.5, n = 2 | F | |
| 17 | `PaperExt.lemma_4_6` | Lemma 4.6 | FD | Assumes `LocallyConnectedSpace` (disclosed). `IsPreconnected Eᶜ` for `E.encard ≤ 2`. |
| 18 | `PaperExt.lemma_4_6_loveland` | Lemma 4.6 | FD | From the Loveland hypothesis. |
| 19 | `PaperExt.lemma_7_1` | Lemma 7.1 | F | Drops compactness (stronger). |
| 20 | `PaperExt.lemma_7_3` | Lemma 7.3 | F | Drops closedness (stronger, still true). |
| 21 | `PaperExt.prop_10_1_a` | Proposition 10.1(a) | FD | π₁ = 1 is faithful; the homology clause is only the Čech precursor (disclosed). `R, L : Type` (disclosed). |
| 22 | `PaperExt.prop_10_1_b` | Proposition 10.1(b) | FD | Bundled ANR recognition (disclosed). |
| 23 | `PaperExt.cor_10_5` | Corollary 10.5 | FD | Hypotheses of Theorem B + Busemann (disclosed). |
| 24 | `PaperExt.cor_9_3` | Corollary 9.3 | FD | Assembly from 8.1 and 9.1. **Adds `[LocallyConnectedSpace X]`**, which is disclosed and now removable via Proposition 2.4. `F : Type` (disclosed). |
| 25 | `PaperExt.theorem_9_5` | Theorem 9.5 | FD | Assembly from 7.5, 8.1, 9.1, 9.4 and Loveland. `M : Type u` (disclosed). |
| 26 | `PaperExt.prop_2_4` | Proposition 2.4 | F | Drops nonemptiness (stronger). |
| 27 | `PaperExt.prop_2_4_spherical` | Proposition 2.4, "in particular" | F | Local connectedness part only. The arc-connectedness claims are not compared. |
| 28 | `PaperExt.lovelandLocallyConnected_holds` | §2.3 | F | |
| 29 | `PaperExt.lemma_4_6_unconditional` | Lemma 4.6 | F | |
| 30 | `PaperExt.theorem_9_5_unconditional` | Theorem 9.5 | FD | Assembly only (disclosed). |

No `notation`, `macro`, `syntax`, `set_option`, local `instance` or `open scoped` occurs in either challenge file. The only non-`def`/`theorem` command is `attribute [instance] CechCohomology.addCommGroup CechCohomology.module`. The comparator therefore compares what a reader sees.

### 2.3 Attempts to trivialise the bundles

For each theorem, I checked that all of its hypotheses are satisfied at once by the intended interpretation:
* real Čech structures (for `H₂`, `Hfam`, `HQ`, `HP`) in universe `w = u`, or in any universe for countable coefficients;
* the round sphere as a non-vacuity witness for `HasSphericalMidsets` + `ChartedSpace` (Example 2.1 together with Mathlib's sphere charted space).

Hence no theorem is vacuous, and none is provable through an inconsistency:
* The structures are indexed by `Set` terms. Sets that are equal but written differently (e.g. `A ∩ A` vs `A`) cause no inconsistency, because only `res` along proofs of inclusion connects them.
* For `w < u`, an `Hfam` over all `L : Type u` might not exist. The theorems are universe-polymorphic, so they are meaningful at `w = u`. This is disclosed for `Hfam` (README).

---

## 3. `SphereMidsets/Ext/LocallyConnected.lean`: line-by-line review

### 3.1 Mathematics against the paper

The paper (Steps 1–4) uses N_ε(p), the points x_k with d < ε/2, K_k = the component in N_{ε/2}(p), and boundary bumping. The Lean proof (with r = ε/2) does the following:
1. Negates `locallyConnectedSpace_iff_connected_subsets` to get p and U such that no preconnected neighbourhood of p lies in U.
2. Picks ε ≤ ε₀ with `closedBall p ε ⊆ U` and ε ≤ d(q,p), so that `ball p r ≠ univ`. Then E(p) := component of p in `closedBall p ε` is preconnected and ⊆ U, so E(p) ∉ 𝓝 p.
3. Takes xₙ → p with d < r/2 and xₙ ∉ E(p).
4. Lets Kₙ be the component of xₙ in `closure (ball p r)` (⊆ `closedBall p r`). The project's `boundary_bumping` gives yₙ ∈ Kₙ with d(yₙ,p) ≥ r, and a subsequence gives yₙ → y₀ with d(y₀,p) ≥ r, so y₀ ≠ p.
5. For large n, cmp(p,y₀) ≤ 0 at xₙ (d(xₙ,y₀) > r/2 > d(xₙ,p)) and ≥ 0 at yₙ (d(yₙ,y₀) < r ≤ d(yₙ,p)). So mₙ ∈ Kₙ ∩ M(p,y₀), and a subsequence gives mₙ → m₀ ∈ M(p,y₀) ∩ `closedBall p r` ⊆ `ball p ε`.
6. A preconnected relative neighbourhood V of m₀ in M(p,y₀) inside `ball p ε` lies in E(m₀). For large n, mₙ ∈ V and Kₙ ∪ E(m₀) is preconnected inside `closedBall p ε`, so xₙ ∈ E(m₀).
7. E(m₀) is closed (closure argument) and contains p, so E(m₀) = E(p), a contradiction.

This is correct, and it uses exactly the hypotheses of the paper: compact, connected, locally connected midsets. Lean's use of `closure (ball p r)` instead of the closed ball is a harmless variant: boundary bumping is applied to the open ball.

`exists_preconnected_relNhds` is correct: V := `val ''` (component of m in `val⁻¹' O` in S), which is open in S since S is locally connected.

`locallyConnectedSpace_of_hasSphericalMidsets` is correct: midsets ≅ S^{n−1} are charted manifolds, hence locally path connected, hence locally connected. The idiom is identical to the compiled `Lemma51.lean:281–283`.

### 3.2 Names: all verified at Mathlib `0653561`

| Name | Location / signature used | OK |
|---|---|---|
| `locallyConnectedSpace_iff_connected_subsets` | `Topology/Connected/LocallyConnected.lean:100`, `∀ x, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U` | ✓ |
| `Metric.nhds_basis_closedBall` (+ `.mem_iff`) | `Pseudo/Defs.lean:809`. `Euclidean.nhds_basis_closedBall` exists but its namespace is not opened. | ✓ |
| `boundary_bumping` | **Project-local** (`Classical/Bump.lean:21`): `(hU : IsOpen U) (hUne : U ≠ univ) (hx : x ∈ closure U) : (connectedComponentIn (closure U) x ∩ (closure U \ U)).Nonempty`. The same call is compiled in `TheoremA.lean:174`. | ✓ |
| `connectedComponentIn_subset (F) (x)` (explicit), `mem_connectedComponentIn {x F} (hx)`, `isPreconnected_connectedComponentIn {x F}`, `IsOpen.connectedComponentIn` (protected, `[LocallyConnectedSpace]`), `IsPreconnected.subset_connectedComponentIn (hs) (hxs) (hsF)`, `connectedComponentIn_eq (h : y ∈ cc F x) : cc F x = cc F y` | `Topology/Connected/Basic.lean:519–589`, `LocallyConnected.lean:70` | ✓ |
| `IsPreconnected.union (x) {s t} (H1) (H2) (H3) (H4)` | Basic.lean:120. With dot notation the receiver goes to **H3**, so `…union (m (ψ n)) hmE hn.1 isPreconnected_connectedComponentIn` fills x, H1, H2, H4. I mock-tested this receiver placement with the pinned `lean` (`t2.lean`). | ✓ |
| `IsPreconnected.closure` (protected), `IsPreconnected.image` (protected) | Basic.lean:285, 294 | ✓ |
| `IsPreconnected.intermediate_value` | `Topology/Order/IntermediateValue.lean:125`, result `Icc (f a) (f b) ⊆ f '' s` | ✓ |
| `IsCompact.tendsto_subseq` | `Topology/Sequences.lean:298`, `∃ a ∈ s, ∃ φ, StrictMono φ ∧ Tendsto (x ∘ φ) …`; the `FirstCountableTopology` instance is available from the metric | ✓ |
| `mem_closure_iff_seq_limit` | Sequences.lean:108 (`FrechetUrysohnSpace`) | ✓ |
| `StrictMono.tendsto_atTop` | `_root_` in `Order/Filter/AtTopBot/Tendsto.lean:84` | ✓ |
| `Filter.Eventually.of_forall`, `Filter.Eventually.exists [NeBot]`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.univ_mem` | Order/Filter/Basic.lean:663, 807; Tendsto.lean:47 | ✓ |
| `IsClosed.mem_of_tendsto`, `mem_closure_of_tendsto` | `Topology/Neighborhoods.lean:356, 364` | ✓ |
| `isOpen_induced_iff` | `Topology/Order.lean:412`; the same use is compiled in `Bump.lean:51` | ✓ |
| `Metric.mem_closure_iff`, `Metric.tendsto_nhds`, `Metric.ball_mem_nhds`, `Metric.closure_ball_subset_closedBall`, `ball_subset_ball`, `closedBall_subset_closedBall`, `ball_subset_closedBall`, `mem_ball`, `mem_closedBall`, `isOpen_ball`, `isClosed_closedBall`, `dist_pos`, `half_pos`, `Set.not_subset` | All exist. The identifier resolver (`tools/resolve.py`) finds **no ambiguity** under `open Set Filter Topology Metric` plus `namespace SphereMidsets`. The only multi-hit is `cmp`, where `SphereMidsets.cmp` wins, as in all compiled files. | ✓ |
| `ChartedSpace.locallyPathConnectedSpace (H) (M)` (both explicit); the `LocallyConnectedSpace` instance from `LocallyPathConnectedSpace` (`LocallyPathConnected.lean:197`) | — | ✓ |
| Project: `cmp`, `continuous_cmp (a b)`, `mem_midset : x ∈ midset a b ↔ cmp a b x = 0`, `isClosed_midset (a b)`, `HasSphericalMidsets.connectedSpace [Nontrivial X] (hn) (hX)`, `isClosedManifold_of_homeomorph_sphere (hn) (hK) (φ)` (needs `[CompactSpace X]`, available), `LovelandLocallyConnected` | Basic.lean:25–35, Connected.lean:153, TheoremA.lean:243, HypothesesExt | ✓ |
| Import closure | Contains `Topology.Connected.LocallyConnected`, `Order.IntermediateValue`, `Sequences`, `MetricSpace.Pseudo.Lemmas`, `AtTopBot.Tendsto`, `ChartedSpace`, `Linarith`, `Ring`, `SphereMidsets.Connected/Basic` (`tools/closure.py`). | ✓ |

### 3.3 Elaboration points examined

| Line(s) | Concern | Finding |
|---|---|---|
| 72–75 | `push_neg` output form | In this Mathlib, `push_neg` is `push Not` with `not_exists` and `not_and_eq` (distrib off). `hcon : ∀ V ∈ 𝓝 p, IsPreconnected V → ¬V ⊆ U`, as the comment says. `Set.not_subset` is **not** tagged `@[push]`, so `¬V ⊆ U` is kept. ✓ |
| 78–83 | `push_neg at h` → `∀ q, q = p`; `fun z _ => ?_` against `univ ⊆ U` | ✓ (strict-implicit subset lambda mock-tested, `t3.lean`). |
| 89, 116, 174–175, 189 | `by linarith` / `by ring` inside terms | The tactic blocks are postponed until ε₁, ε₂ are unified. ✓ |
| 119–121 | `obtain ⟨y, hyK, hyB⟩` on `(A ∩ B).Nonempty`; `hyB.2 : y ∉ ball p r` | ✓ (identical to `TheoremA`). |
| 128–130 | `isClosed_le continuous_const (continuous_id.dist continuous_const)` against `{z \| r ≤ dist z p}`; `(hyr (φ n) : _)` vs `(y ∘ φ) n ∈ {…}` | Higher-order pattern unification and defeq. ✓ |
| 143–152 | `show` on `cmp` | `cmp` is a plain `def`; defeq. ✓ `linarith` has `hy₀r` and `hn` in context. ✓ |
| 153–154 | `intermediate_value … ⟨hneg, hpos⟩` where the expected type is `?y ∈ Icc _ _` with `?y` a metavariable | Works in a core mock (`t3.lean` (1)). It differs from the compiled idiom (`TheoremA:232–235`, `Connected:72–76`), which states `h0 : 0 ∈ Icc …` first. **Low risk (~5%)**; fix F2 below. |
| 156–165 | `let m … if h : … then h.choose else p`, `dif_pos h` against `m n = h.choose`, then `rw [hmn]` | Mock-tested in core Lean 4.35 (`t1.lean`): it compiles, but **emits a deprecation warning** ("`dif_pos` has been deprecated: Use `dite_eq_left`"). `filter_upwards` runs `dsimp -zeta`, so `m n` stays syntactically present for `rw`. ✓ (warning, fix F1) |
| 166–173 | `hψ.tendsto_atTop`, `hψt.eventually hm`, `.mono fun _ hn => hn.2` with comp/beta defeq | ✓ |
| 183 | `hmt (hO'.mem_nhds hm₀O') : ∀ᶠ n in atTop, m (ψ n) ∈ O'` (applying a `Tendsto` as a function) | Mathlib precedent `Topology/Algebra/InfiniteSum/Constructions.lean:203`; core mock (`t3.lean` (3)). ✓ |
| 186 | `hO'V ⟨hnO, hn.2⟩` (anonymous constructor under a strict-implicit) | ✓ |
| 192–197 | `IsPreconnected.union` receiver placement; `mem_union_left _`, `mem_union_right _` explicit set args | ✓ |
| 205–209 | Chained dot notation `isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn …` with implicit metavariables solved by the later arguments | ✓ |
| 218–225 | `have :=` instance hypotheses; `first \| infer_instance \| exact …` | ✓ (same as `Lemma51`). |
| 228–231 | `intro Y _ _ n hn hY hX` through the `def` `LovelandLocallyConnected`; `haveI := hY` | Mock-tested (`t1.lean`). ✓ |

### 3.4 Predicted compile errors and fixes

**No certain error.** Predicted diagnostics and optional hardening:

* **F1 (certain, warning only; confidence 99%).** Line 163: `dif_pos` is deprecated in core Lean 4.35.0-rc2. Fix: `have hmn : m n = h.choose := dite_eq_left h`. Same signature (`Init/Core.lean:1204`). `Lemma45.lean:96` also uses `dif_pos` (warning only).
* **F2 (possible error; probability ≈5%).** Lines 153–154: if the anonymous constructor cannot be elaborated against `?y ∈ Icc …`, replace with the compiled idiom:
  ```lean
      have hI := hK.intermediate_value hxK (hyK (φ n)) (continuous_cmp p y₀).continuousOn
      have h0 : (0 : ℝ) ∈ Icc (cmp p y₀ (x (φ n))) (cmp p y₀ (y (φ n))) := ⟨hneg, hpos⟩
      obtain ⟨z, hzK, hz⟩ := hI h0
  ```
* **F3 (cosmetic).** Line 130: `Filter.Eventually.of_forall fun n => hyr (φ n)`.
* **F4 (cosmetic).** Lines 218 and 222: `have :=` → `haveI :=`.
* If `push_neg` unexpectedly produces another form (≈3%): replace line 75 with `simp only [not_exists, not_and] at hcon`, which yields the same `∀ V, V ∈ 𝓝 p → IsPreconnected V → ¬V ⊆ U`.
* If `rw [hmn]` fails because `m` is unfolded (≈2%): use `simp only [m, dif_pos h]; exact h.choose_spec` or `show (if h' : _ then _ else _) ∈ _ ∧ _ ∈ _`.

The proposed file with F1–F4 is `/home/claude/audit/lean-scratch/LocallyConnected.proposed.lean`. The unified diff is `/home/claude/audit/lean-scratch/LocallyConnected.diff`.

---

## 4. Other modules

* **`Ext/CarrierFaithful.lean`** (unbuilt). `carrier_dim_le` uses `coveringDim_le_iff.1 (by rw [theorem_A H₂ (by omega) hX hJM hDM])`. This is the same idiom as the compiled `Section10.lean` (`prop_10_1_b`) and `TheoremB2.lean:61`; `rw` closes `↑(k+1) ≤ ↑(k+1)` by `rfl`. The argument orders match `theorem_A (H) hn hX hJM hDM` and `carrier_top_equiv (H) hk hX hdim hne` (`Carrier.lean:24–25, 157`). Universe handling is fine. Predicted to build (≈95%).
* **`SolutionExt.lean` changes** (unbuilt). These are seven wrappers whose statements are byte-identical to `ChallengeExt.lean`; the regenerated files are identical (§5). The argument orders of `carrier_top_equiv'`, `carrier_vanish_below'`, `locallyConnectedSpace_of_midsets`, `lemma_4_6'` and `theorem_9_5` match. The universe of `lovelandLocallyConnected_holds` is inferred. ✓
* **`ChallengeExt.lean` changes.** Compared with the verified commit `d5e6afe`: 7 added theorems, 3 docstring edits, no change to any previously verified statement or definition. The `HypothesesExt` change is docstring-only.
* **`Classical/PeanoLPC.lean`.** Docstring only. It now correctly names `locallyPathConnectedSpace_of_compact_metric`. It still says "in the article it is used through the Hahn–Mazurkiewicz theorem"; the paper actually cites [30, Thm 8.26].
* **Library spot check.**
  * No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `run_cmd`, `elab`, `macro`, `syntax` or `import Lean` anywhere in the project; the only notation is `local notation "𝕋"` in `CircleTop`.
  * Hypotheses are used as intended:
    * `TheoremB2` uses `DimManifold` to force m = n, `ManifoldTop` for the top class, the carrier lemma, then `SurfaceRecognition`;
    * `TheoremB` uses `lemma_5_1` with SLSC from charts, Lemma 4.2, then `HSR` and `TopPoincare`;
    * `Section9` uses 7.5, 8.1, 9.1 and 9.4 exactly where the paper does;
    * `Section10.prop_10_1_b` uses `HP 2` for Theorem A;
    * `cor_9_3` uses `sphere_vanish 3 univ 1`.
  * No proof exploits a contradictory hypothesis.
  * Since `d5e6afe`, every compiled module is unchanged byte-for-byte except docstrings, so the 23 earlier Comparator results still apply to the current statements.
  * `manifold_dim_eq` carries unused generic `{R L}` arguments (cosmetic).

---

## 5. Tooling

* **Cross-check (done here).** The `theorem` names in `Challenge.lean` (11) equal `comparator.json` and the `Paper.*` lines in `axioms.lean`, each exactly once. The same holds for `ChallengeExt.lean` (19), `comparator-ext.json` and `axioms_ext.lean`.
* **Regeneration.** `make_challenge.py` and `make_challenge_ext.py`, re-run in a scratch copy, reproduce all six generated files byte-identically.
* **`check_sources.py`** passes (0 errors, 2 size warnings).
* **CI defect (must fix).** `.github/workflows/ci.yml` runs `AXIOMS_FILE=scripts/axioms_ext.lean python3 scripts/check_axioms.py < axioms_ext.log`. The hardened `check_axioms.py` ignores `AXIOMS_FILE` and defaults to `scripts/axioms.lean`. I simulated it on a clean part-2 log: "declarations audited: 0 of 26 expected", exit 1. The build job will always fail (closed, not open). Fix: `python3 scripts/check_axioms.py scripts/axioms_ext.lean < axioms_ext.log`. This regression came from the audit fix F3; the ci.yml line was not updated.
* **`check_sources.py`** is lexical.
  * It does not handle string literals: a `"/-"` in a string can hide following code from the check.
  * It does not forbid `set_option` (e.g. `debug.skipKernelTC`), `run_cmd`, `elab`, `initialize` or `import Lean`.
  * None of these currently occurs, and Comparator's kernel replay would catch kernel-skipped declarations. Recommend adding them to the forbidden list.
* **No automatic consistency check** between the `theorem` declarations in `Challenge*.lean`, the comparator configs and the axiom files; it is guaranteed only by the generators. Recommend a ten-line check in `check_sources.py`.
* **`verify_ext.sh`**:
  * no clean build, no yaml step, no `lake check`, no Palomar-template run (only `--paranoid`);
  * its negative control 09 mutates `LovelandLocallyConnected`, which is a valid target;
  * `neg()` correctly requires a nonzero exit **and** the expected message, and it restores the file.
* **`verify_all.sh`**:
  * negative-control logic and status handling are correct;
  * if a mutation's `assert` fails, the comparator then passes, and status 1 is still flagged;
  * fine.
* **`check_axioms.py`**: the regex handles primed names and multi-line axiom lists, and it detects `error:`. Fine.
* **Never run in this snapshot**: the hardened scripts have been tested only on synthetic fixtures, and CI has never run.
* **`formalization.yaml`**: see §6.

---

## 6. Documentation accuracy

1. `lean/README.md` and `formalization.yaml` say "preprint, 32 pp."; the PDF and the repo README say 34 pages. The yaml also says "Section and statement numbers are those of this version" (the 32-page version), but Proposition 2.4 exists only in the 34-page version.
2. Library size: `lean/README` says "about 5,000 lines", REVIEW says "about 5,100". The actual figure is 5,370 lines in `SphereMidsets/**` (5,404 with the umbrella file).
3. `lean/README`, "Caveats": `PaperTheorem_7_5` assumes LC "as the paper's proofs do via §2.3". In fact §2.3 says Section 7 does **not** use LC. It is harmless (an added hypothesis), but the rationale is false.
4. The universe caveats omit `PaperExt.lemma_4_4_b/c` (`F : Type`, shared `w`).
5. The repo README, "How it was done", says "so are … Proposition 2.4 [proved]" without the "not yet compiled" caveat (it is given elsewhere).
6. `formalization.yaml`:
   * `example_2_1` and `lemma_4_1` have status "proved from explicit hypotheses" with `hypotheses: []` (they are hypothesis-free);
   * the description omits Proposition 2.4 and paper-form Lemma 4.4;
   * `main_results` and `alignment.namespace` cover only part 1;
   * "Comparator-checked … 12 of the 19" refers to builds of earlier commits. This is accurate in substance, since those statements are unchanged, but should say so.
7. `lean/VERIFICATION.md`, Part 4, and `lean/README` (Lemma 4.4 paper form): "built and checked on 29 November in a version that was lost". This is unverifiable; the logs are absent. The README should say "claimed".
8. `Cohomology.lean` docstring, "Non-degeneracy" paragraph: vacuity would come from the *non-existence* of an instance, not from degenerate ones, and `sphere_top` excludes the zero instance only when X contains a closed sphere. Reword.
9. `lean/README`, "Divergences": lists "theorem_A_general assumes X connected". The paper's general form is about a continuum, so this is not a divergence.
10. `PeanoLPC.lean`: says "used through Hahn–Mazurkiewicz" in the article; the paper cites Nadler 8.26.

Accurate claims checked:
* 11 + 19 = 30 statements, 7 unbuilt;
* the 23 statements built on 28–29 November have unchanged statements;
* every listed hypothesis is used where the tables say;
* "proved, no hypothesis" holds for Example 2.1, Lemma 4.1, `invarianceOfDomain_one`, Lemma 4.5 (n=2), Lemmas 7.1 and 7.3, Proposition 2.4 (unbuilt), `lemma_4_6_unconditional` (unbuilt);
* Mathlib at this commit indeed lacks Čech cohomology, covering dimension, van Kampen, universal covers, π₁(Sⁿ) and invariance of domain (`grep`).

---

## 7. Prioritised list of required changes

1. **Build and verify.**
   ```
   lake exe cache get && lake build
   ALLOW_NO_SANDBOX=1 SKIP_FULL_EXPORT_PARANOID=1 SCHEMA_DIR=… bash scripts/verify_all.sh
   ALLOW_NO_SANDBOX=1 bash scripts/verify_ext.sh
   ```
   Record the results. Until then, 7/30 statements and the hardened scripts are unverified.
2. **Fix CI.** Replace `AXIOMS_FILE=scripts/axioms_ext.lean python3 scripts/check_axioms.py < axioms_ext.log` with `python3 scripts/check_axioms.py scripts/axioms_ext.lean < axioms_ext.log`.
3. **`LocallyConnected.lean`.** Apply F1 (`dite_eq_left`). Apply F2 pre-emptively, or if the build complains at line 154 (see the proposed file).
4. **Docs**: §6 items 3, 4, 6 and 7 (the false rationale for 7.5's LC, the universe caveat for part-2 Lemma 4.4, yaml statuses and scope, the "lost build" wording), then items 1, 2, 5 and 8–10.
5. **Recommended: remove now-unnecessary divergences.** Using Proposition 2.4 (after it builds), add paper-form statements to part 2:
   ```lean
   theorem lemma_5_1_paper {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
       (hn : 3 ≤ n) (hX : HasSphericalMidsets X n) (hSL : SemilocallySimplyConnected X)
       (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) :
       SimplyConnectedSpace X := by
     haveI := hX.connectedSpace (by omega)
     haveI := _root_.SphereMidsets.locallyConnectedSpace_of_hasSphericalMidsets (by omega) hX
     haveI : LocallyPathConnectedSpace X :=
       _root_.SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric
     exact _root_.SphereMidsets.lemma_5_1 hX hn hSL hUC hVK hSSC
   ```
   Also add `cor_9_3` without `[LocallyConnectedSpace X]`:
   `haveI := locallyConnectedSpace_of_hasSphericalMidsets le_rfl hX; exact cor_9_3 H hX h81 h91`.
6. **Tooling hardening.**
   * Add `set_option`, `run_cmd`, `elab`, `initialize` and `import Lean` to `check_sources.py`.
   * Make it skip string literals.
   * Add a check that challenge, comparator and axiom lists agree.
   * Add a clean-build step to `verify_ext.sh`.
7. **Optional.**
   * Generalise `PaperExt.lemma_4_4_b/c` to `F : Type v`, with independent universes for H and H₂.
   * Drop the unused `{R L}` in `manifold_dim_eq`.
   * Replace `dif_pos` in `Lemma45.lean:96`.

Scratch artefacts:
* `/home/claude/audit/lean-scratch/LocallyConnected.proposed.lean`, `LocallyConnected.diff`;
* mock tests `t1.lean`–`t3.lean` (all accepted by Lean 4.35.0-rc2);
* `tools/closure.py` (import closure), `tools/decls.py` and `tools/resolve.py` (Mathlib declaration index and identifier resolution);
* `gen/` (regenerated challenge files).
