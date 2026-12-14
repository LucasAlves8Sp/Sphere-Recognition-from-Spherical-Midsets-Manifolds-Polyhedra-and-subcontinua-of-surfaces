module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Metrizable.Basic

/-!
# Sphere recognition from spherical midsets — statement surface

Statements of the results of the paper *Sphere recognition from spherical midsets: closed
manifolds, finite polyhedra, and subcontinua of surfaces* (Lucas Alves de Almeida) that this
project formalizes: Theorem A (both forms), Theorem B for every `n ≥ 2`, and the lemmas they rest
on (Example 2.1, Lemma 4.1 in its sphere form, Lemmas 4.2, 4.4(b,c) — with the added hypothesis
`dim X ≤ n` — and Lemma 5.1 — with the added hypothesis of local path connectedness, which the
paper derives in §2.3). Every theorem below is closed by `sorry` **in
this file only**; it is proved, under the same name and with the same statement, in
`Solution.lean` from the library `SphereMidsets`. The definitions are copied verbatim from the
library (see the section headers).

**External theorems are explicit hypotheses, never axioms.** Mathlib lacks Čech cohomology,
covering-dimension theory, the universal cover, van Kampen, `π₁(Sⁿ) = 0` and the Poincaré
conjecture. They enter as:

* the structure `CechCohomology X R L` (properties (C1)–(C4) of the paper and normalizations);
* `Prop`s about all spaces: `JanosMartin`, `DimManifold`, `UniversalCover`, `VanKampen`,
  `SphereSimplyConnected`, `TopPoincare`;
* `Prop`s about a given Čech structure: `CechCohomology.ManifoldTop`,
  `CechCohomology.SurfaceRecognition`, and the **bundled** `CechCohomology.HomotopySphereRecognition`
  (universal coefficients, Poincaré duality, CW type, Hurewicz, Whitehead).

Each is a published theorem (true for actual Čech cohomology when it is about `H`); the docstrings
give sources. Lean does not check these facts.

`LoopsTrivial` is copied with its file but used in no statement. Not formalized **in this file
(part 1)**: Theorem C, Theorem D, Sections 6–10, Lemmas 4.5, 4.6, 7.1. Part of that material is
in `ChallengeExt.lean` (part 2); see `README.md` for what remains unformalized.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

/-! ### Copied verbatim from `SphereMidsets/Defs.lean` -/

section Defs

open Set

section Metric

variable {X : Type*} [MetricSpace X]

/-- The **midset** `M(a, b) = {x | d(x, a) = d(x, b)}` of two points (paper, §1.1). -/
def midset (a b : X) : Set X := {x | dist x a = dist x b}

/-- The **comparison function** `f_{(a,b)}(x) = d(x, a) − d(x, b)` (paper, §2.1). -/
def cmp (a b : X) (x : X) : ℝ := dist x a - dist x b

/-- The closed side `D⁻_{(a,b)} = {x | f_{(a,b)}(x) ≤ 0}`, which contains the site `a`. -/
def closedSideNeg (a b : X) : Set X := {x | cmp a b x ≤ 0}

/-- The closed side `D⁺_{(a,b)} = {x | f_{(a,b)}(x) ≥ 0}`, which contains the site `b`. -/
def closedSidePos (a b : X) : Set X := {x | 0 ≤ cmp a b x}

/-- The open side `U⁻_{(a,b)} = {x | f_{(a,b)}(x) < 0}`. -/
def openSideNeg (a b : X) : Set X := {x | cmp a b x < 0}

/-- The open side `U⁺_{(a,b)} = {x | f_{(a,b)}(x) > 0}`. -/
def openSidePos (a b : X) : Set X := {x | 0 < cmp a b x}

end Metric

/-- `(X, d)` has **spherical midsets of dimension `n − 1`**: the midset of any two distinct points,
with the subspace topology, is homeomorphic to the unit sphere `S^{n−1}` of `ℝⁿ`
(paper, §1.2). For `n = 2` these are *circle midsets*. -/
def HasSphericalMidsets (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ a b : X, a ≠ b →
    Nonempty (midset a b ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `K` is a **closed connected topological `k`-manifold**: a compact, connected (in particular
nonempty) Hausdorff space that is locally homeomorphic to `ℝᵏ`, i.e. it admits an atlas of charts
to `EuclideanSpace ℝ (Fin k)`. Manifolds are without boundary; compact Hausdorff locally Euclidean
spaces are second countable and metrizable. -/
def IsClosedManifold (K : Type*) [TopologicalSpace K] (k : ℕ) : Prop :=
  CompactSpace K ∧ T2Space K ∧ ConnectedSpace K ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) K)

/-- **Lebesgue covering dimension at most `m`**: every finite open cover of `X` has a finite open
refinement of order at most `m + 1`, i.e. each point lies in at most `m + 1` of its members
(Engelking, *Dimension Theory*, 1.6.7 and 3.1.1; Hurewicz–Wallman, Ch. V). This is the standard
Lebesgue covering dimension for normal spaces, in particular for the compact metric spaces used
here; the empty space gets dimension `0` rather than `−1`. -/
def CoveringDimLE (X : Type*) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ (N : ℕ) (U : Fin N → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ (M : ℕ) (V : Fin M → Set X), (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ ∀ x, {j | x ∈ V j}.ncard ≤ m + 1

/-- The **Lebesgue covering dimension** of `X`, in `ℕ∞` (`⊤` if there is no finite bound). -/
noncomputable def coveringDim (X : Type*) [TopologicalSpace X] : ℕ∞ :=
  ⨅ (m : ℕ) (_ : CoveringDimLE X m), (m : ℕ∞)

end Defs

/-! ### Copied verbatim from `SphereMidsets/Cohomology.lean` -/

section Cohomology

open Set

universe u v w w'

/-- **Čech cohomology data and properties** for closed subsets of a compact metrizable space `X`,
with coefficients in an `R`-module `L` (paper, §2.2, properties (C1)–(C4)). -/
structure CechCohomology (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (R : Type v) [CommRing R]
    (L : Type w) [AddCommGroup L] [Module R L] where
  /-- `H q C` is the Čech cohomology group `Ȟ^q(C; L)` of a closed subset `C ⊆ X`. On non-closed
  sets only `res`, `res_refl`, `res_trans` and `δ` mention `H`; no property is required there, so
  any value (e.g. the Čech cohomology of `closure C`) satisfies the structure. -/
  H : ℕ → Set X → Type w'
  /-- The group structure on `Ȟ^q(C; L)`. -/
  [addCommGroup : ∀ q C, AddCommGroup (H q C)]
  /-- The `R`-module structure on `Ȟ^q(C; L)`. -/
  [module : ∀ q C, Module R (H q C)]
  /-- Restriction `Ȟ^q(D) → Ȟ^q(C)` along an inclusion `C ⊆ D`. -/
  res : ∀ (q : ℕ) {C D : Set X}, C ⊆ D → H q D →ₗ[R] H q C
  /-- Restriction along the identity is the identity. -/
  res_refl : ∀ (q : ℕ) (C : Set X) (u : H q C), res q (subset_refl C) u = u
  /-- Restrictions compose. -/
  res_trans : ∀ (q : ℕ) {C D E : Set X} (h₁ : C ⊆ D) (h₂ : D ⊆ E) (u : H q E),
    res q h₁ (res q h₂ u) = res q (h₁.trans h₂) u
  /-- The Mayer–Vietoris connecting map `δ : Ȟ^q(A ∩ B) → Ȟ^{q+1}(A ∪ B)`. -/
  δ : ∀ (q : ℕ) (A B : Set X), H q (A ∩ B) →ₗ[R] H (q + 1) (A ∪ B)
  /-- (C1) closed Mayer–Vietoris: `δ` followed by restriction to `A` is zero
  (exactness of the Mayer–Vietoris sequence of two closed subsets of a compact space for
  Čech = Alexander–Spanier cohomology: Spanier, *Algebraic Topology*, Chapter 6, §§6.1 and 6.6;
  Eilenberg–Steenrod, *Foundations*, Chapters I §15 and X; citation at section level). -/
  mv_res_δ_left : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    res (q + 1) subset_union_left (δ q A B w) = 0
  /-- (C1) `δ` followed by restriction to `B` is zero. -/
  mv_res_δ_right : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    res (q + 1) subset_union_right (δ q A B w) = 0
  /-- (C1) exactness at `Ȟ^{q+1}(A ∪ B)`: a class restricting to zero on `A` and on `B` is in the
  image of `δ`. -/
  mv_exact_union : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ u : H (q + 1) (A ∪ B),
    res (q + 1) subset_union_left u = 0 → res (q + 1) subset_union_right u = 0 →
      ∃ w : H q (A ∩ B), δ q A B w = u
  /-- (C1) exactness at `Ȟ⁰(A ∪ B)`: a degree-0 class restricting to zero on `A` and `B` is zero. -/
  mv_exact_union_zero : ∀ (A B : Set X), IsClosed A → IsClosed B → ∀ u : H 0 (A ∪ B),
    res 0 subset_union_left u = 0 → res 0 subset_union_right u = 0 → u = 0
  /-- (C1) exactness at `Ȟ^q(A) ⊕ Ȟ^q(B)`: classes agreeing on `A ∩ B` come from `A ∪ B`. -/
  mv_exact_mid : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ (a : H q A) (b : H q B),
    res q inter_subset_left a = res q inter_subset_right b →
      ∃ u : H q (A ∪ B), res q subset_union_left u = a ∧ res q subset_union_right u = b
  /-- (C1) exactness at `Ȟ^q(A ∩ B)`: the kernel of `δ` consists of the differences of
  restrictions. -/
  mv_exact_inter : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    δ q A B w = 0 → ∃ (a : H q A) (b : H q B), w = res q inter_subset_left a - res q inter_subset_right b
  /-- (C1) `δ` vanishes on differences of restrictions. -/
  mv_δ_diff : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ (a : H q A) (b : H q B),
    δ q A B (res q inter_subset_left a - res q inter_subset_right b) = 0
  /-- (C2) **Tautness** of closed subsets (Spanier 6.6.2–6.6.3): if a class on a closed set `D`
  restricts to zero on a closed `C ⊆ D`, it restricts to zero on every closed subset of `D` inside
  some open neighbourhood `W` of `C`. -/
  taut : ∀ (q : ℕ) {C D : Set X} (hCD : C ⊆ D), IsClosed C → IsClosed D → ∀ u : H q D,
    res q hCD u = 0 → ∃ W : Set X, IsOpen W ∧ C ⊆ W ∧
      ∀ (N : Set X) (hN : N ⊆ D), IsClosed N → N ⊆ W → res q hN u = 0
  /-- (C3) **Vanishing above the covering dimension** (Hurewicz–Wallman, Ch. VIII): if `C` has
  covering dimension `≤ m`, then `Ȟ^q(C) = 0` for `q > m`. -/
  dim_vanish : ∀ (C : Set X) (m : ℕ), IsClosed C → CoveringDimLE C m → ∀ q : ℕ, m < q →
    ∀ u : H q C, u = 0
  /-- (C3) if `C` has covering dimension `≤ m`, restriction `Ȟ^m(C) → Ȟ^m(C')` is onto for closed
  `C' ⊆ C` (from `Ȟ^{m+1}(C, C') = 0` and the exact sequence of the pair). -/
  dim_surj : ∀ (C C' : Set X) (m : ℕ) (h : C' ⊆ C), IsClosed C → IsClosed C' →
    CoveringDimLE C m → Function.Surjective (res m h)
  /-- Normalization: for a closed `K ⊆ X` homeomorphic to the sphere `S^{n−1} ⊂ ℝⁿ`, `n ≥ 2`,
  `Ȟ^{n−1}(K; L) ≅ L` (Spanier 6.9 and the cohomology of spheres). -/
  sphere_top : ∀ (n : ℕ) (K : Set X), 2 ≤ n → IsClosed K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → Nonempty (H (n - 1) K ≃ₗ[R] L)
  /-- Normalization: for `K ≅ S^{n−1}`, `Ȟ^q(K; L) = 0` for `0 < q ≠ n − 1`. -/
  sphere_vanish : ∀ (n : ℕ) (K : Set X) (q : ℕ), 2 ≤ n → IsClosed K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → 0 < q → q ≠ n - 1 →
      ∀ u : H q K, u = 0
  /-- (C4) A proper closed subset `E` of a closed `K ≅ S^{n−1}`, `n ≥ 2`, has `Ȟ^{n−1}(E; L) = 0`
  (Alexander duality, Spanier 6.2; or directly: `E` misses a point, so it embeds in a cube
  `I^{n−1}` and `Ȟ^{n−1}(I^{n−1}) = 0 → Ȟ^{n−1}(E)` is onto because `dim I^{n−1} = n − 1`). -/
  sphere_proper : ∀ (n : ℕ) (K E : Set X), 2 ≤ n → IsClosed K → IsClosed E → E ⊆ K → E ≠ K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → ∀ u : H (n - 1) E, u = 0
  /-- Degree zero: for closed `C ⊆ D` with `C` connected, restriction `Ȟ⁰(D) → Ȟ⁰(C)` is onto
  (constant classes restrict to all of `Ȟ⁰(C) = L`; Spanier 6.4). -/
  h0_surj : ∀ (C D : Set X) (h : C ⊆ D), IsClosed C → IsClosed D → IsConnected C →
    Function.Surjective (res 0 h)
  /-- Countability: with countable coefficients, the Čech cohomology of the compact metrizable
  space `X` is countable (direct limit over a countable cofinal sequence of finite open covers;
  Eilenberg–Steenrod, Ch. IX). -/
  countable : Countable L → ∀ q : ℕ, Countable (H q univ)

attribute [instance] CechCohomology.addCommGroup CechCohomology.module

end Cohomology

/-! ### Copied verbatim from `SphereMidsets/Hypotheses.lean` -/

section Hypotheses

open Set

universe u

/-- **Theorem of Janos and Martin** (one direction). A separable metric space whose metric is
totally bounded and all of whose midsets have covering dimension `≤ m` has covering dimension
`≤ m + 1`.

Source: L. Janos and H. Martin, *Metric characterizations of dimension for separable metric
spaces*, Proc. Amer. Math. Soc. 70 (1978), 209–212, Theorem 1 ("a separable metrizable space has
dimension `≤ n` iff it admits a totally bounded metric all of whose midsets have dimension
`≤ n − 1`"; here `n = m + 1 ≥ 1`; for separable metric spaces covering and inductive dimension
agree, Hurewicz–Wallman, Thm V.8). -/
def JanosMartin : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y],
    TotallyBounded (univ : Set Y) → ∀ m : ℕ,
      (∀ a b : Y, a ≠ b → CoveringDimLE (midset a b) m) → CoveringDimLE Y (m + 1)

/-- **Dimension of manifolds.** A closed connected topological `k`-manifold (compact, connected,
Hausdorff, locally Euclidean of dimension `k`; such a space is metrizable and separable) has
Lebesgue covering dimension exactly `k`.

Source: W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton 1941, Theorem IV.1 (`dim ℝᵏ = k`,
`dim Iᵏ = k`), Theorem III.1 / V.8 (monotonicity and agreement of dimensions) and the sum theorem
Theorem III.2 (a separable metric space that is a countable union of closed sets of dimension
`≤ k` has dimension `≤ k`); see also R. Engelking, *Dimension Theory*, 1978, Chapters 1 and 3 (citation at chapter
level). -/
def DimManifold : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] (k : ℕ), IsClosedManifold M k → coveringDim M = k

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]

/-- **Top cohomology of closed manifolds with `F₂` coefficients.** For a closed subset `K ⊆ X`
which is a closed connected `k`-manifold, `k ≥ 1`: `Ȟᵏ(K; F₂) ≅ F₂`, and every proper closed
subset `E ⊊ K` has `Ȟᵏ(E; F₂) = 0`.

True for Čech cohomology with `F₂` coefficients: a closed connected manifold is `F₂`-orientable
with `Hᵏ(K; F₂) ≅ F₂` (Hatcher, *Algebraic Topology*, Theorem 3.26 and the universal coefficient
theorem over a field), Čech and singular cohomology agree on manifolds (Spanier, Ch. 6 §9); and
a proper closed `E` misses a point `p`, so it has a basis of open neighbourhoods `U ⊆ K ∖ {p}`;
every component of such a `U` is a noncompact connected `k`-manifold, whose top cohomology over a
field vanishes (Hatcher, Proposition 3.29), so `Ȟᵏ(E) = lim Ȟᵏ(U) = 0` by continuity (Spanier,
Ch. 6 §6). The coefficients are `F₂` because over `ℤ` the first clause fails for non-orientable
`K` (`Ȟ²(ℝP²; ℤ) = ℤ/2`). -/
def CechCohomology.ManifoldTop (H : CechCohomology X (ZMod 2) (ZMod 2)) : Prop :=
  ∀ (k : ℕ) (K : Set X), 1 ≤ k → IsClosed K → IsClosedManifold K k →
    Nonempty (H.H k K ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ E : Set X, IsClosed E → E ⊆ K → E ≠ K → ∀ u : H.H k E, u = 0

/-- **Recognition of the 2-sphere among closed surfaces by `Ȟ¹(·; F₂)`.** If `X` is a closed
connected surface and `Ȟ¹(X; F₂) = 0`, then `X` is homeomorphic to `S²`.

True for Čech cohomology with `F₂` coefficients: by the classification of closed surfaces
(e.g. W. S. Massey, *Algebraic Topology: An Introduction*, GTM 56, Chapter 1, Theorem 5.1) a
closed connected surface is `S²`, a connected sum of tori, or a connected sum of projective
planes, and the latter two have `H¹(·; F₂) ≠ 0` (Massey, Chapter 4, §5; Hatcher, Example 2.36
and the universal coefficient theorem); Čech and singular cohomology agree on manifolds
(Spanier, Ch. 6 §9). -/
def CechCohomology.SurfaceRecognition (H : CechCohomology X (ZMod 2) (ZMod 2)) : Prop :=
  IsClosedManifold X 2 → (∀ u : H.H 1 univ, u = 0) →
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

end Hypotheses

/-! ### Copied verbatim from `SphereMidsets/Pi1Defs.lean` -/

section Pi1Defs

noncomputable section

open Set

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The inclusion of a subset as a continuous map. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The image `G(A, x) ≤ π₁(X, x)` of `π₁(A, x)` under the inclusion. -/
def imgSub (A : Set X) (x : X) (hx : x ∈ A) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map (incl A) ⟨x, hx⟩).range

/-- The inclusion `A' ↪ A` of a smaller subset, as a continuous map. -/
def inclSub {A' A : Set X} (h : A' ⊆ A) : C(A', A) := ⟨inclusion h, continuous_inclusion h⟩

end

end Pi1Defs

/-! ### Copied verbatim from `SphereMidsets/HypothesesPi1.lean` -/

section HypothesesPi1

open Set Topology

universe u

/-- Every loop with image in `N` is null-homotopic in the ambient space. -/
def LoopsTrivial {X : Type*} [TopologicalSpace X] (N : Set X) : Prop :=
  ∀ (x : X) (γ : Path x x), (∀ t, γ t ∈ N) → γ.Homotopic (Path.refl x)

/-- **Semilocal simple connectivity** (Hatcher, p. 63): every point has a neighbourhood all of
whose loops at that point are null-homotopic in the whole space. -/
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)

/-- **Existence of the universal cover.** A path-connected, locally path-connected,
semilocally simply connected space has a simply connected covering space.

Source: A. Hatcher, *Algebraic Topology*, Cambridge 2002, pp. 63–65 (construction of the
universal cover `X̃` as homotopy classes of paths from a base point; `X̃` lies in the same
universe as `X`). A covering of a nonempty connected space by a nonempty space is surjective. -/
def UniversalCover : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y], PathConnectedSpace Y → LocallyPathConnectedSpace Y →
    SemilocallySimplyConnected Y →
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → Y),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Function.Surjective p

/-- **Seifert–van Kampen theorem** for an open cover `Y = A ∪ B` by path-connected sets with
path-connected intersection, base point `y ∈ A ∩ B`: (1) `π₁(Y, y)` is generated by the images
of `π₁(A, y)` and `π₁(B, y)`; (2) any two homomorphisms out of `π₁(A, y)` and `π₁(B, y)` that
agree on `π₁(A ∩ B, y)` come from a homomorphism out of `π₁(Y, y)`.

Source: A. Hatcher, *Algebraic Topology*, Theorem 1.20: the map
`π₁(A) * π₁(B) → π₁(Y)` is surjective with kernel the normal closure of the elements
`i_A(ω) i_B(ω)⁻¹`, `ω ∈ π₁(A ∩ B)`; (2) is the universal property of this quotient of the free
product. -/
def VanKampen : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (A B : Set Y), IsOpen A → IsOpen B → A ∪ B = univ →
    IsPathConnected A → IsPathConnected B → IsPathConnected (A ∩ B) →
    ∀ (y : Y) (hA : y ∈ A) (hB : y ∈ B),
      Subgroup.closure ((imgSub A y hA : Set (FundamentalGroup Y y)) ∪ imgSub B y hB) = ⊤ ∧
      ∀ (Γ : Type u) [Group Γ] (fA : FundamentalGroup A ⟨y, hA⟩ →* Γ)
        (fB : FundamentalGroup B ⟨y, hB⟩ →* Γ),
        fA.comp (FundamentalGroup.map (inclSub inter_subset_left) ⟨y, hA, hB⟩) =
          fB.comp (FundamentalGroup.map (inclSub inter_subset_right) ⟨y, hA, hB⟩) →
        ∃ F : FundamentalGroup Y y →* Γ,
          F.comp (FundamentalGroup.map (incl A) ⟨y, hA⟩) = fA ∧
          F.comp (FundamentalGroup.map (incl B) ⟨y, hB⟩) = fB

/-- **The spheres `S^{n−1}`, `n ≥ 3`, are simply connected.**

Source: A. Hatcher, *Algebraic Topology*, Proposition 1.14 (`π₁(Sⁿ) = 0` for `n ≥ 2`). -/
def SphereSimplyConnected : Prop :=
  ∀ n : ℕ, 3 ≤ n → SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

end HypothesesPi1

/-! ### Copied verbatim from `SphereMidsets/HypothesesB.lean` -/

section HypothesesB

open Set ContinuousMap

universe u w

/-- **Homotopy-sphere recognition from cohomology** (bundled hypothesis). Let `n ≥ 3` and let `X`
be a closed connected `n`-manifold which is simply connected and has `Ȟⁱ(X; L) = 0` for
`1 ≤ i ≤ n − 2` and every abelian group `L`. Then `X` is homotopy equivalent to `Sⁿ`.

True when `Hfam L` is Čech cohomology with coefficients in `L`; this is Steps 2–4 of the proof of
Theorem 5.2 in the paper: Čech and singular cohomology agree on manifolds (E. H. Spanier,
*Algebraic Topology*, Ch. 6 §9); taking `L = Hᵢ(X; ℤ)` (a countable
group, hence realised in every universe) the universal coefficient theorem (Hatcher, Theorem 3.2)
gives `Hᵢ(X; ℤ) = 0` for `1 ≤ i ≤ n − 2`; `X` is orientable (Hatcher, Proposition 3.25), so
Poincaré duality (Hatcher, Theorem 3.30, Proposition 3.29) gives `H_{n−1}(X; ℤ) = 0`,
`Hₙ(X; ℤ) ≅ ℤ`, `Hᵢ = 0` for `i > n`; a compact manifold has the homotopy type of a CW complex
(Hatcher, Corollary A.12), and the Hurewicz theorem (Hatcher, Theorem 4.32) and Whitehead's
theorem (Hatcher, Corollary 4.33) give `X ≃ Sⁿ`. -/
def CechCohomology.HomotopySphereRecognition {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L) (n : ℕ) : Prop :=
  3 ≤ n → IsClosedManifold X n → SimplyConnectedSpace X →
    (∀ (L : Type u) [AddCommGroup L] (i : ℕ), 1 ≤ i → i ≤ n - 2 → ∀ v : (Hfam L).H i univ, v = 0) →
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- **Topological Poincaré conjecture** in dimension `n ≥ 3`: a compact Hausdorff topological
`n`-manifold homotopy equivalent to `Sⁿ` is homeomorphic to `Sⁿ`.

Sources: M. H. A. Newman, *The engulfing theorem for topological manifolds*, Ann. of Math. 84
(1966), Theorem 7 (`n ≥ 5`); M. H. Freedman, *The topology of four-dimensional manifolds*,
J. Differential Geom. 17 (1982), Theorem 1.6 (`n = 4`); G. Perelman (2002–2003), see J. Morgan and
G. Tian, *Ricci flow and the Poincaré conjecture*, Corollary 0.2(a), together with E. Moise's
triangulation theorem (`n = 3`). This is Mathlib's
`proof_wanted ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere`
(`Wanted/Geometry/Manifold/PoincareConjecture.lean`), restricted to compact `M` and `n ≥ 3`. -/
def TopPoincare (n : ℕ) : Prop :=
  3 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end HypothesesB

universe u v w w'

open ContinuousMap

namespace Paper

/-- **Example 2.1** (non-vacuity). The round sphere `Sⁿ ⊆ ℝⁿ⁺¹` with the chordal metric has
spherical midsets of dimension `n − 1`: every midset is a great `(n − 1)`-sphere. -/
theorem example_2_1 (n : ℕ) :
    HasSphericalMidsets (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  sorry

/-- **Lemma 4.1** (connectedness). A nondegenerate compact metric space with spherical midsets
of dimension `n − 1 ≥ 1` is connected. -/
theorem lemma_4_1 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : ConnectedSpace X := by
  sorry

/-- **Lemma 4.2** (middle cohomology). With spherical midsets of dimension `n − 1`, `n ≥ 2`,
`Ȟ^q(X; L) = 0` for `1 ≤ q ≤ n − 2`, for every Čech cohomology structure (any coefficients). -/
theorem lemma_4_2 {X : Type u} [MetricSpace X] [CompactSpace X] {R : Type v} [CommRing R]
    {L : Type w} [AddCommGroup L] [Module R L] (H : CechCohomology.{u, v, w, w'} X R L)
    [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) {q : ℕ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ n - 2) (v : H.H q univ) : v = 0 := by
  sorry

/-- **Lemma 4.4(b)** (carrier lemma). Spherical midsets of dimension `n − 1`, `n = k + 1 ≥ 2`,
`F` a field: if `Ȟⁿ(X; F) ≠ 0` then `Ȟⁿ(X; F) ≅ F`. **Added hypothesis** `hdim : dim X ≤ n`: the
paper has none and obtains `dim X = n` from Theorem A (here: `theorem_A` with `JanosMartin`,
`DimManifold`). -/
theorem lemma_4_4_b {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) : Nonempty (H.H (k + 1) univ ≃ₗ[F] F) := by
  sorry

/-- **Lemma 4.4(c)** (carrier lemma). Under the same hypotheses, `Ȟ^{n−1}(X; F) = 0`. **Added
hypothesis** `hdim : dim X ≤ n`, as in `lemma_4_4_b`. -/
theorem lemma_4_4_c {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) (v : H.H k univ) : v = 0 := by
  sorry

/-- **Theorem A, general form (Lemma 4.3).** A nondegenerate compact metric space all of whose
midsets of distinct points are closed connected `k`-manifolds, `k ≥ 1`, has covering dimension
`k + 1`. (Connectedness of `X` is assumed here; for spherical midsets it follows from Lemma 4.1.) -/
theorem theorem_A_general {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [ConnectedSpace X] (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) {k : ℕ} (hk : 1 ≤ k)
    (hmid : ∀ a b : X, a ≠ b → IsClosedManifold (midset a b) k)
    (hMT : H.ManifoldTop) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    coveringDim X = k + 1 := by
  sorry

/-- **Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space with spherical midsets of
dimension `n − 1` has covering dimension exactly `n`. -/
theorem theorem_A {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) : coveringDim X = n := by
  sorry

/-- **Lemma 5.1.** Let `n ≥ 3`. A nondegenerate compact metric space with spherical midsets of
dimension `n − 1` which is locally path connected and semilocally simply connected is simply
connected. (The paper obtains local path connectedness from §2.3; here it is a hypothesis.) -/
theorem lemma_5_1 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [LocallyPathConnectedSpace X] {n : ℕ} (hn : 3 ≤ n) (hX : HasSphericalMidsets X n)
    (hSL : SemilocallySimplyConnected X) (hUC : UniversalCover.{u}) (hVK : VanKampen.{u})
    (hSSC : SphereSimplyConnected) : SimplyConnectedSpace X := by
  sorry

/-- **Theorem B, `n = 2`.** A nondegenerate closed topological manifold of any dimension `m`
(compact, Hausdorff, locally Euclidean; not assumed connected) with a compatible metric all of
whose midsets are circles is homeomorphic to `S²`. -/
theorem theorem_B_two {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X 2)
    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H.ManifoldTop)
    (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  sorry

/-- **Theorem B, `n ≥ 3`.** -/
theorem theorem_B_ge_three {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}
    (hn : 3 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  sorry

/-- **Theorem B (Theorem 5.2).** Let `n ≥ 2`. A nondegenerate closed topological manifold `X` of
some dimension `m` (compact, Hausdorff, locally Euclidean; not assumed connected) with a
compatible metric all of whose midsets of distinct points are homeomorphic to `S^{n−1}` is
homeomorphic to `Sⁿ`. -/
theorem theorem_B {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}
    (hn : 2 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H₂.ManifoldTop)
    (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  sorry

end Paper

end SphereMidsets
