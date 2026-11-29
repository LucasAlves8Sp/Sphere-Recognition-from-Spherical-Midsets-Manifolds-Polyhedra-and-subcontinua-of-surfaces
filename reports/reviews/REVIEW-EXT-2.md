# REVIEW-EXT-2: adversarial review of the statements in `SphereMidsets.PaperExt`

Second independent reviewer. I read only `ChallengeExt.lean` and `paper.txt` (I checked the PDF
where the text extraction was unclear), and I did not read any proofs. Each claim below says
whether it comes from the paper or from my own reasoning. I could not reach Loveland's paper [20]
online; the search results only held secondary citations (the Hattori survey, arXiv
math/0204130).

## Overall verdict

**No blocking findings.** Every statement in `PaperExt` is true mathematically, as far as I can
check, and none is vacuous: the round `Sⁿ` satisfies every hypothesis, and for Cor 10.5 that is
`Sⁿ` with the angular metric, which is a G-space with great-sphere midsets.

I checked each hypothesis Prop that stands in for an unformalized result against its source:

- The five classical ones are true. Loveland's theorem carries a caveat: I could not consult the
  primary source.
- The four unformalized paper results are no stronger than the paper's statements under its
  standing assumptions (§2.1, §2.3). They have one systemic weakness (S1): they also absorb
  Loveland's theorem, so the Loveland hypothesis enters twice, once openly and once hidden.

There are two should-fix items and a few nits.

## How to read the Čech-parametrized hypotheses

`PaperTheorem_8_1`, `PaperLemma_9_4`, `ManifoldTop`, `SurfaceRecognition`,
`HomotopySphereRecognition` and `ANRHomotopySphereRecognition` are Props about a *given* structure
`H`. Every theorem that uses them has a conclusion about `X` only, not about `H`; the one exception
is `cor_9_3`, discussed below. So each theorem is meaningful as soon as one structure exists that
satisfies all of these Props. Genuine Čech cohomology is such a structure, provided it models
`CechCohomology`, which was reviewed earlier.

Universes are not a problem. One can pick `w = u` because the Čech groups of `X : Type u` live in
`Type u`, and the coefficient groups needed (`H_i(X;ℤ)`, which are countable) can be put in
`Type u`.

For `cor_9_3` the conclusion is about `H` itself (`rank H.H 1 univ ≤ 1`). It is still sound, for
this reason (my own reasoning): if the rank were at least 2, `h81` would give an embedding into S²
and `h91` would give `X ≃ₜ S²`. The structure axiom `sphere_vanish` (n = 3, q = 1, K = univ) then
forces `H.H 1 univ = 0` for **every** structure, not just the genuine one. So no exotic `H` can
break it.

## Definitions

| Definition | Verdict | Reasoning |
|---|---|---|
| `IsCompactANR` | VALID | ANR(metric) is defined by closed embeddings into metric spaces, and this matches. Restricting `Y` to `Type u` loses nothing. If X is an ANR in the standard sense (all metric Y), it is one in the Lean sense. Conversely, a Lean-ANR applied to an embedding into a copy of the Hilbert cube in `Type u` (via `ULift`, transporting the metric) gives a neighbourhood retract of Q, and Borsuk's theorem then makes X an ANR. Any embedding of a compact space into a Hausdorff space is closed, so `IsClosedEmbedding` costs nothing. The empty space counts as an ANR, which is the usual convention. |
| `IsBusemannGSpace` | VALID | It matches Busemann's axioms (*Geometry of Geodesics* §8): finitely compact = `ProperSpace`; Menger convexity with strict betweenness (`x ≠ y ≠ z`); local prolongability with a radius `ρ_p` per point, quantified correctly (∀ p ∃ ρ ∀ x z in `B(p, ρ)`). The prolongation condition drops `y ≠ x`, but that is automatic: `y = x` would force `2 d(x,z) = 0`. Uniqueness of prolongation is global, as in Busemann, and it drops `z ≠ yᵢ`, which is harmless: `y₁ = z` forces `d(z,y₂) = 0`. Satisfied by `Sⁿ` with the angular metric. |
| `IsBoundaryChart` | VALID | It matches §7: an open set homeomorphic to `U ∩ {y₁ ≥ 0}` where U is open in ℝ² and contains an edge point. That is exactly "a relatively open neighbourhood of a boundary point in the closed half-plane". It is not trivially excluded: by invariance of domain such an O is never an ℝ²-chart at the edge point, so the definition cannot accidentally make Theorem 7.5 a tautology or a contradiction. Here `y 1` means coordinate index `1 : Fin 2`; which coordinate is used does not matter. |
| `HasOpenArc` | VALID | An open subset homeomorphic to ℝ¹, which is the paper's "open (free) arc" (Lemma 4.5, Lemma 9.4 Step 4). |
| `IsClosedSurface` | VALID | `IsClosedManifold M 2`: compact, T2, connected, ℝ²-charted. |

## Classical hypotheses

| Hypothesis | Verdict | Reasoning |
|---|---|---|
| `InvarianceOfDomain m` | VALID | Brouwer, in the form "continuous and injective on an open U ⊆ ℝᵐ ⇒ image open". The `ContinuousOn`/`InjOn` form is fine because f is arbitrary off U. For m = 0 it is trivially true. |
| `LovelandLocallyConnected` | VALID-WITH-CAVEAT | The paper (§1.3, §2.3) cites [20, Thms 2.2–2.3] for exactly this: compact X whose midsets are nondegenerate, path-connected, locally connected continua is locally connected. The Lean form is only the special case of spherical midsets with n ≥ 2, plus `Nontrivial` and compactness, so it is weaker than the cited form. **Caveat:** I could not obtain [20] itself, so this rests on the paper's citation. I know of no counterexample; every known example is a sphere. |
| `ANRLocallyNice` | VALID | ANRs are locally contractible: each neighbourhood U of x contains a V that contracts in U. That gives path-connectedness "im kleinen" at every point, hence `LocallyPathConnectedSpace` (alternatively: open subsets of ANRs are ANRs). It also gives the custom `SemilocallySimplyConnected`, since loops in V are null in X. |
| `ANRHomotopySphereRecognition` | VALID | My own check of the argument. West's theorem gives the homotopy type of a finite CW complex, so the integral homology is finitely generated. Čech cohomology equals singular cohomology on ANRs. Taking `L = H_i(X;ℤ)` (countable, realisable in `Type u`) kills `H_i` for 1 ≤ i ≤ n−2. `H^{n−1}(X;F) = 0` for F = ℚ and every 𝔽_p kills `H_{n−1}`: ℚ kills the rank and 𝔽_p the p-torsion. `H^n(X;F) ≅ F` for ℚ and all 𝔽_p makes H_n have rank 1 with `H_n/p ≅ 𝔽_p`, hence `H_n ≅ ℤ`. Vanishing for q > n kills H_q, q > n. `SimplyConnectedSpace` supplies nonemptiness and `H_0 = ℤ`. Hurewicz and Whitehead then give `X ≃ Sⁿ`. The hypotheses are no stronger than what the paper's proof of Prop 10.1(b) uses. |
| `BusemannManifold n` | VALID | Busemann (dimension 2), Krakus (3), Thurston (4); Halverson–Repovš Thms 4.1, 4.4, 4.5. Restricting to compact Y is weaker. Covering dimension equals the dimension used there (separable metric). The conclusion `ChartedSpace (ℝⁿ)` means a manifold without boundary, which is what those theorems give (G-spaces are homogeneous). |
| (skim) `JanosMartin`, `DimManifold`, `ManifoldTop`, `SurfaceRecognition`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`, `HomotopySphereRecognition`, `TopPoincare` | VALID | No change to the earlier reviews; I saw nothing new. |

## Unformalized results of the paper (each Lean statement compared with the paper)

| Hypothesis | Verdict | Comparison with the paper |
|---|---|---|
| `PaperTheorem_7_5` | VALID-WITH-CAVEAT | Paper: "If n = 2, then X contains no boundary chart", under §2.1 (X a nondegenerate compact metric space with circle midsets). Lean: `Nontrivial`, `CompactSpace`, `HasSphericalMidsets X 2` ⇒ no boundary chart. This is the same statement. Caveat S1: the paper's proof uses local connectedness from §2.3 (Loveland), which the Lean statement does not assume, so it silently bundles Loveland. |
| `PaperTheorem_8_1` | VALID-WITH-CAVEAT | Paper: n = 2, F any field, `dim_F Ȟ¹(X;F) ≥ 2` ⇒ X embeds in S². Lean uses `2 ≤ Module.rank F (H.H 1 univ)` (a cardinal, so infinite dimension counts, as in the paper, whose proof picks a 2-dimensional subspace V). The F-module structure is the structure's own, with R = L = F. The target `Metric.sphere (0:ℝ³) 1` with `IsEmbedding` is correct. **Missing `Nontrivial X`**, but this is harmless: for a subsingleton X the structure axiom `dim_vanish` (with `CoveringDimLE univ 0`) already gives `H.H 1 univ = 0`, so the premise is false. Caveat S1 applies here too: the paper's proof uses §2.3 and Lemma 4.6 (Claytor needs a Peano continuum without cut points). |
| `PaperProposition_9_1` | VALID-WITH-CAVEAT | Paper: n = 2, X embeds in S² ⇒ X ≅ S². Lean matches and includes `Nontrivial`. Caveat S1: the proof uses Lemma 4.6, hence Loveland. |
| `PaperLemma_9_4` | VALID | Paper: Z a nondegenerate Peano continuum without cut points, embedded as a proper subset of a closed connected surface M, with `dim_{F₂} Ȟ¹(Z;F₂) < ∞` ⇒ Z contains an open arc or a boundary chart. Lean: `Nontrivial`, `ConnectedSpace`, `LocallyConnectedSpace`, compact metric (that is, a nondegenerate Peano continuum); `∀ z, IsPreconnected {z}ᶜ` (no cut points: since Z is nontrivial, `{z}ᶜ` is nonempty, so preconnected equals connected); `rank < ℵ₀`, which is finite dimension. Then for every `M : Type u` with `IsClosedSurface M` and every non-surjective embedding `e : Z → M`, the conclusion is `HasOpenArc Z ∨ ∃ O, IsBoundaryChart O`. The quantifiers are correct: M and e are universally quantified after the intrinsic hypotheses on Z, and nothing about midsets is assumed, exactly as in the paper. The statement uses no Loveland input. I stress-tested it against closed discs, a circle, a theta-curve, a surface minus open discs and Sierpiński-type sets (which have infinite H¹); none breaks it. The only restriction is `M : Type u` (nit N3). |

## The `PaperExt` theorems

| Theorem | Verdict | Notes |
|---|---|---|
| `invarianceOfDomain_one` | VALID | True. |
| `lemma_4_5` | VALID | This is Lemma 4.5 with the input "invariance of domain in ℝ^{n−1}". `hj2 : j ≤ n − 1` with `2 ≤ n` has no truncation problem. Nonemptiness of O is automatic from `O ≃ₜ ℝʲ`, j ≥ 1. Compactness is assumed, `Nontrivial` is not needed. The statement stays true for j < n−1 (where the paper uses dimension theory) whatever the proof route. |
| `lemma_4_5_two` | VALID | The case n = 2 with no hypothesis needed. |
| `lemma_4_6` | VALID | "No set of at most two points disconnects X" becomes `E.encard ≤ 2 → IsPreconnected Eᶜ`. Local connectedness is an explicit instance, which is exactly what §2.3 supplies. The cases E = ∅ and \|E\| = 1 are covered (connectedness by Lemma 4.1). |
| `lemma_4_6_loveland` | VALID | Same, with `hLov`. |
| `lemma_7_1` | VALID | Matches the paper and is correctly generalized (compactness is not needed). `C ≃ₜ [0,1]` makes C a compact arc, so C differs from every circle midset and `M(v,w) \ C` is an open arc. The circle in V forces \|V\| ≥ 2, so `V ∩ C = ∅` and `Cᶜ ⊇ V` is nonempty. I rechecked the proof idea: it needs nothing beyond the hypotheses given. |
| `lemma_7_3` | VALID | This is stronger than the paper: E and F need not be closed or contained in U and V. It is still true: `(U×V)\(E×F)` is the union of the rows `{u}×V` (u ∈ U\E) and the columns `U×{v}` (v ∈ V\F); each is connected, every row meets every column inside the set, and there is at least one of each. |
| `prop_10_1_a` | VALID-WITH-CAVEAT | Simple connectivity matches the paper; the semilocal input comes from `ANRLocallyNice`. Lemma 5.1's use of §2.3 (local path connectedness) is also covered by `ANRLocallyNice`, so Loveland is not needed. The second clause is **not** the paper's: the paper proves `H_i(X;ℤ) = 0` (singular homology). Lean proves Čech vanishing for every structure, which is Lemma 4.2 and needs no ANR. The docstring says so (nit N1). The coefficient restriction `R L : Type` is harmless. |
| `prop_10_1_b` | VALID | It matches Prop 10.1(b): `Ȟⁿ(X;ℚ) ≠ 0` and `Ȟⁿ(X;𝔽_p) ≠ 0` for every prime ⇒ `X ≃ₕ Sⁿ`. The hypotheses are exactly those the paper's argument needs (dimension from JM/DM, Lemma 4.4, recognition). |
| `cor_10_5` | VALID | 2 ≤ n ≤ 4, nondegenerate compact G-space, spherical midsets ⇒ `X ≃ₜ Sⁿ`. Hypotheses: `BusemannManifold` plus Theorem B's hypotheses. Not vacuous (angular metric on Sⁿ). |
| `cor_9_3` | VALID | See the section on Čech-parametrized hypotheses. It is the paper's proof. Inherits S1. |
| `theorem_9_5` | VALID | Matches Theorem 9.5: circle midsets and an embedding in a closed connected surface ⇒ X ≅ S². The hypotheses are exactly those the paper's proof cites: Lemma 4.6 (`hLov`), Cor 9.3 (`h81`, `h91`), Lemma 9.4, Lemma 4.5 (proved), Theorem 7.5 and Theorem 5.2 for n = 2 (`hMT`, `hSR`, `hJM`, `hDM`). Lemma 9.4 is used with the same H (F₂) as Cor 9.3, and the rank bound ≤ 1 < ℵ₀ fits. Minor: `M : Type u` (N3). |

## Findings

### Blocking
None.

### Should-fix

**S1. Loveland's theorem is hidden inside three of the paper-result hypotheses.**
`PaperTheorem_7_5`, `CechCohomology.PaperTheorem_8_1` and `PaperProposition_9_1` are stated for
every nondegenerate compact X with circle midsets. The paper proves them using §2.3 (local
connectedness via Loveland [20]): it is explicitly used "in the results of Sections 7 to 9", and
Theorem 8.1 and Proposition 9.1 also use Lemma 4.6. So each of these Props is "paper result **∧**
Loveland", even though `theorem_9_5` already takes `hLov` separately. That is not wrong, because
the paper's standing assumptions do include §2.3. But it hides a dependency on an external result
that I could not verify from its primary source, and it makes the hypotheses stronger than "the
paper's own argument".

Fix: add `LocallyConnectedSpace X →` to each of the three. For example:
```lean
def PaperTheorem_7_5 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → ∀ O : Set X, ¬ IsBoundaryChart O
```
Do the same for `PaperProposition_9_1`, and add `LocallyConnectedSpace X →` after
`HasSphericalMidsets X 2 →` in `PaperTheorem_8_1`. Then give `cor_9_3` either
`[LocallyConnectedSpace X]` or `hLov`. `theorem_9_5` already has `hLov`, so it only needs to pass
it through.

**S2. `PaperTheorem_8_1` is missing `Nontrivial X`.**
`HasSphericalMidsets X 2 → 2 ≤ Module.rank F (H.H 1 univ) → …` omits the paper's standing
nondegeneracy assumption. This is harmless (for a subsingleton X the rank premise is false for
every structure, by `dim_vanish`), but it is the one place where the Lean statement is formally
more general than the paper. Fix: add `Nontrivial X →`, or a `[Nontrivial X]` binder, for
uniformity with `PaperProposition_9_1`. The callers already have `[Nontrivial X]`. (This is close
to a nit; I list it because the author asked for an exact match with the paper's hypotheses.)

### Nits

- **N1.** `prop_10_1_a`: the paper's `H_i(X;ℤ) = 0` is not formalized. The cohomology clause is
  Lemma 4.2 and does not need `hANR`. The docstring could say so explicitly, e.g. "the integral
  singular homology statement is not formalized; the second conjunct is Lemma 4.2".
- **N2.** `lemma_7_3` is strictly more general than the paper (E and F not closed, not ⊆ U, V).
  That is fine, and the docstring already says closedness is not needed; it could also mention
  `E ⊆ U` is not needed.
- **N3.** In `theorem_9_5` and `PaperLemma_9_4`, `M : Type u` (the same universe as X) is a
  harmless restriction, since every closed surface is homeomorphic to one in any universe. Taking
  `M : Type*` in `theorem_9_5` would need a transport step to apply `h94`.
- **N4.** `LovelandLocallyConnected` docstring: it says the source theorems apply to
  "nondegenerate, path-connected, locally connected continua" midsets. Recording whether
  Loveland's Theorem 2.3 needs compactness of X, and whether it needs path-connectedness of the
  midsets or only connectedness, would make the citation checkable. I could not consult [20].
- **N5.** `ANRHomotopySphereRecognition` docstring cites "Whitehead (Hatcher, Theorem 4.5)". For
  the homology form, Corollary 4.33 (used in `HomotopySphereRecognition`) is the more direct
  reference.
