module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Sphere recognition from spherical midsets — extension statement surface

Statements of the parts of the paper added by the extension: Proposition 2.4, Lemma 4.4(b,c)
without the added dimension hypothesis, Lemmas 4.5, 4.6, 7.1, 7.3, Proposition 10.1, Corollary 10.5, Corollary 9.3 and Theorem 9.5 (Theorem C, surface
case). Each
theorem is closed by `sorry` **in this file only** and proved, with the same name and statement,
in `SolutionExt.lean`. Definitions are copied verbatim from the library.

External theorems are explicit hypotheses, never axioms (see the docstrings). **Four results of
the paper itself — Theorem 7.5, Theorem 8.1, Proposition 9.1, Lemma 9.4 — are not formalized and
enter Corollary 9.3 and Theorem 9.5 as explicitly labelled hypotheses** (`PaperTheorem_7_5`, …);
those two theorems only check that the paper's argument assembles from them.

Not formalized at all: Lemma 6.1, Corollaries 6.2, 7.6, 7.7 and hence Theorem C for polyhedra;
Lemmas 7.2, 7.4; Corollaries 10.2–10.4 (homology manifolds, Bredon cohomology manifolds and
resolvability are not developed here, and neither is the theory those corollaries need). The
integral singular-homology conclusion of Proposition 10.1(a) is not formalized either.
Conjecture 1.1 (open) appears nowhere.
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

/-! ### Copied verbatim from `SphereMidsets/Ext/DefsExt.lean` -/

section Ext_DefsExt

open Set Topology

universe u

/-- A compact metric space `X` is an **ANR** (absolute neighbourhood retract for metric spaces)
if whenever it is embedded as a closed subset of a metric space `Y`, it is a retract of an open
neighbourhood (Borsuk, *Theory of Retracts*, 1967, Ch. IV; for a compact space it suffices to
test one embedding into the Hilbert cube, so quantifying over `Y` in the universe of `X` loses
nothing). -/
def IsCompactANR (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (i : X → Y), IsClosedEmbedding i →
    ∃ U : Set Y, IsOpen U ∧ range i ⊆ U ∧
      ∃ r : U → X, Continuous r ∧ ∀ (x : X) (hx : i x ∈ U), r ⟨i x, hx⟩ = x

/-- A **Busemann G-space** (H. Busemann, *The Geometry of Geodesics*, 1955, §8): a finitely
compact (proper) metric space that is Menger convex, in which segments can be prolonged locally,
and in which prolongations are unique. -/
def IsBusemannGSpace (X : Type u) [MetricSpace X] : Prop :=
  ProperSpace X ∧
  (∀ x z : X, x ≠ z → ∃ y : X, x ≠ y ∧ y ≠ z ∧ dist x y + dist y z = dist x z) ∧
  (∀ p : X, ∃ ρ > 0, ∀ x z : X, dist x p < ρ → dist z p < ρ → x ≠ z →
    ∃ y : X, z ≠ y ∧ dist x z + dist z y = dist x y) ∧
  (∀ x z y₁ y₂ : X, x ≠ z → dist x z + dist z y₁ = dist x y₁ → dist x z + dist z y₂ = dist x y₂ →
    dist z y₁ = dist z y₂ → y₁ = y₂)

/-- A **boundary chart** of a space `X` (paper, §7): an open subset of `X` homeomorphic to a
relatively open subset of the closed half-plane `{y | 0 ≤ y₁}` that contains a point of the edge
`{y | y₁ = 0}`. -/
def IsBoundaryChart {X : Type*} [TopologicalSpace X] (O : Set X) : Prop :=
  IsOpen O ∧ ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ (∃ y ∈ U, y 1 = 0) ∧
    Nonempty (O ≃ₜ (U ∩ {y | 0 ≤ y 1} : Set (EuclideanSpace ℝ (Fin 2))))

/-- `X` contains an **open arc** (free arc): an open subset homeomorphic to `ℝ`. -/
def HasOpenArc (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ O : Set X, IsOpen O ∧ Nonempty (O ≃ₜ EuclideanSpace ℝ (Fin 1))

/-- A **closed connected surface**: compact, Hausdorff, connected, locally homeomorphic to `ℝ²`. -/
def IsClosedSurface (M : Type*) [TopologicalSpace M] : Prop := IsClosedManifold M 2

end Ext_DefsExt

/-! ### Copied verbatim from `SphereMidsets/Ext/HypothesesExt.lean` -/

section Ext_HypothesesExt

open Set

/-- **Brouwer's invariance of domain** in `ℝᵐ`: a continuous map that is injective on an open set
`U ⊆ ℝᵐ` maps `U` onto an open set.

Source: L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebietes*, Math. Ann. 71
(1912), 305–313; A. Hatcher, *Algebraic Topology*, Theorem 2B.3. Proved here for `m = 1`
(`invarianceOfDomain_one`). -/
def InvarianceOfDomain (m : ℕ) : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
    IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)

universe u

/-- **Loveland's local connectedness theorem**, in the form used in §2.3 of the paper: a
nondegenerate compact metric space whose midsets are all homeomorphic to `S^{n−1}`, `n ≥ 2`, is
locally connected (hence a Peano continuum).

Source: L. D. Loveland, *Metric spaces with connected midsets*, Houston J. Math. 3 (1977),
495–501, Theorems 2.2–2.3, which the paper applies to midsets that are nondegenerate,
path-connected, locally connected continua. Only the case of spherical midsets is stated here.

**Now a theorem**: `SphereMidsets.lovelandLocallyConnected_holds`
(`SphereMidsets/Ext/LocallyConnected.lean`, Proposition 2.4 of the paper), so the theorems that
still take it as a hypothesis (`lemma_4_6_loveland`, `theorem_9_5`) have unconditional versions
(`lemma_4_6_unconditional`, `theorem_9_5_unconditional`). -/
def LovelandLocallyConnected : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] (n : ℕ), 2 ≤ n → Nontrivial Y →
    HasSphericalMidsets Y n → LocallyConnectedSpace Y

end Ext_HypothesesExt

/-! ### Copied verbatim from `SphereMidsets/Ext/HypothesesSec10.lean` -/

section Ext_HypothesesSec10

open Set ContinuousMap

universe u w

/-- **Compact ANRs are locally nice**: a compact ANR is locally path connected and semilocally
simply connected (it is locally contractible).

Source: K. Borsuk, *Theory of Retracts*, 1967, Ch. IV and V; S.-T. Hu, *Theory of Retracts*,
1965, Ch. III (ANRs are locally contractible); a locally contractible space is locally path
connected and semilocally simply connected. -/
def ANRLocallyNice : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y], IsCompactANR Y →
    LocallyPathConnectedSpace Y ∧ SemilocallySimplyConnected Y

/-- **Homotopy-sphere recognition for compact ANRs** (bundled hypothesis, the classical part of
the proof of Proposition 10.1(b) of the paper). Let `n ≥ 3` and let `X` be a simply connected
compact ANR with `Ȟⁱ(X; L) = 0` for `1 ≤ i ≤ n − 2` and all abelian groups `L`, and, for
`F = ℚ` and every `F = F_p`, `Ȟ^{n−1}(X; F) = 0`, `Ȟⁿ(X; F) ≅ F` and `Ȟ^q(X; F) = 0` for `q > n`.
Then `X ≃ Sⁿ`.

True when the structures are Čech cohomology: J. E. West, *Mapping Hilbert cube manifolds to
ANR's*, Ann. of Math. 106 (1977) (a compact ANR has the homotopy type of a finite CW complex, so
its integral homology is finitely generated); Čech = singular cohomology on compact ANRs
(Spanier, Ch. 6 §9); the universal coefficient theorem (Hatcher, Theorem 3.2) gives
`H_{n−1} = 0`, `Hₙ ≅ ℤ`, `H_q = 0` for `q > n` and (with the first hypothesis) `Hᵢ = 0` for
`1 ≤ i ≤ n − 2`; Hurewicz (Hatcher, Theorem 4.32) and Whitehead (Hatcher, Theorem 4.5 and Corollary 4.33). -/
def CechCohomology.ANRHomotopySphereRecognition {X : Type u} [MetricSpace X] [CompactSpace X]
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)
    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))
    (n : ℕ) : Prop :=
  3 ≤ n → IsCompactANR X → SimplyConnectedSpace X →
    (∀ (L : Type u) [AddCommGroup L] (i : ℕ), 1 ≤ i → i ≤ n - 2 → ∀ v : (Hfam L).H i univ, v = 0) →
    (∀ v : HQ.H (n - 1) univ, v = 0) → Nonempty (HQ.H n univ ≃ₗ[ℚ] ℚ) →
    (∀ q, n < q → ∀ v : HQ.H q univ, v = 0) →
    (∀ (p : ℕ) [Fact p.Prime], (∀ v : (HP p).H (n - 1) univ, v = 0) ∧
      Nonempty ((HP p).H n univ ≃ₗ[ZMod p] ZMod p) ∧ ∀ q, n < q → ∀ v : (HP p).H q univ, v = 0) →
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- **Busemann G-spaces of dimension `2 ≤ n ≤ 4` are manifolds**: a compact Busemann G-space of
covering dimension `n`, `2 ≤ n ≤ 4`, is a topological `n`-manifold without boundary.

Sources: H. Busemann, *The Geometry of Geodesics* (n ≤ 2); B. Krakus, *Any 3-dimensional G-space is
a manifold*, Bull. Acad. Polon. Sci. 16 (1968) (n = 3); P. Thurston, *4-dimensional Busemann
G-spaces are 4-manifolds*, Differential Geom. Appl. 6 (1996) (n = 4); see D. M. Halverson and
D. Repovš, *The Bing–Borsuk and the Busemann conjectures*, Math. Commun. 13 (2008), Theorems 4.1,
4.4, 4.5 (the paper's [13]). -/
def BusemannManifold (n : ℕ) : Prop :=
  2 ≤ n → n ≤ 4 → ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y], IsBusemannGSpace Y →
    coveringDim Y = n → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) Y)

/-! ## Results of the paper itself that are NOT formalized, stated as explicit hypotheses

**Read this first.** Unlike the external hypotheses elsewhere, which are published classical
theorems, the four statements below are results *of the paper being formalized* (Theorem 7.5,
Theorem 8.1, Proposition 9.1, Lemma 9.4). Their proofs need Jordan–Schoenflies, winding numbers,
descriptive set theory (Jankov–von Neumann, Kuratowski–Ulam), Yagasaki's extension theorem, the
van Kampen obstruction, Claytor's planarity theorem and the theory of planar Peano continua, none
of which is in Mathlib, and they are not proved here. A theorem that uses one of them is only a
check that the paper's argument *assembles* correctly from them; it adds no confidence in these
four results themselves.
-/


/-- **[Paper, Theorem 7.5 — not formalized]** For a (locally connected, as in §2.3 of the paper)
nondegenerate compact metric space with circle midsets, `X` contains no boundary chart. -/
def PaperTheorem_7_5 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → ∀ O : Set X, ¬ IsBoundaryChart O

/-- **[Paper, Theorem 8.1 — not formalized]**, for a given Čech structure `H` with field
coefficients: if `dim_F Ȟ¹(X; F) ≥ 2`, then `X` embeds in `S²`. -/
def CechCohomology.PaperTheorem_8_1 {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type}
    [Field F] (H : CechCohomology.{u, 0, 0, w} X F F) : Prop :=
  Nontrivial X → LocallyConnectedSpace X → HasSphericalMidsets X 2 →
    2 ≤ Module.rank F (H.H 1 univ) →
    ∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e

/-- **[Paper, Proposition 9.1 — not formalized]** For circle midsets, if `X` embeds in `S²` then
`X ≅ S²`. -/
def PaperProposition_9_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → (∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e) →
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- **[Paper, Lemma 9.4 — not formalized]**, for a given Čech structure `H` with `F₂`
coefficients on `Z`: let `Z` be a nondegenerate Peano continuum without cut points, embedded as a
proper subset of a closed connected surface `M`, with `dim Ȟ¹(Z; F₂) < ∞`. Then `Z` contains an
open arc or a boundary chart. -/
def CechCohomology.PaperLemma_9_4 {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    (H : CechCohomology.{u, 0, 0, w} Z (ZMod 2) (ZMod 2)) : Prop :=
  Nontrivial Z → ConnectedSpace Z → LocallyConnectedSpace Z →
    (∀ z : Z, IsPreconnected ({z}ᶜ : Set Z)) →
    Module.rank (ZMod 2) (H.H 1 univ) < Cardinal.aleph0 →
    ∀ (M : Type u) [TopologicalSpace M], IsClosedSurface M →
      ∀ e : Z → M, Topology.IsEmbedding e → ¬ Function.Surjective e →
        HasOpenArc Z ∨ ∃ O : Set Z, IsBoundaryChart O

end Ext_HypothesesSec10

universe u w

open ContinuousMap

namespace PaperExt

/-- **Lemma 4.4(b)**, paper-faithful (no dimension hypothesis; `dim X ≤ n` is derived from
Theorem A, whose external hypotheses and `F₂` structure `H₂` are therefore needed). -/
theorem lemma_4_4_b {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) :
    Nonempty (H.H (k + 1) univ ≃ₗ[F] F) := by
  sorry

/-- **Lemma 4.4(c)**, paper-faithful (no dimension hypothesis). -/
theorem lemma_4_4_c {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0)
    (v : H.H k univ) : v = 0 := by
  sorry

/-- Invariance of domain in dimension one (proved, no hypothesis). -/
theorem invarianceOfDomain_one : InvarianceOfDomain 1 := by
  sorry

/-- **Lemma 4.5.** Let `n ≥ 2`, spherical midsets of dimension `n − 1`. No open subset of `X` is
homeomorphic to `ℝʲ`, `1 ≤ j ≤ n − 1`. External hypothesis: invariance of domain in `ℝ^{n−1}`. -/
theorem lemma_4_5 {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) (hIoD : InvarianceOfDomain (n - 1)) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) {O : Set X} (hO : IsOpen O) (ψ : O ≃ₜ EuclideanSpace ℝ (Fin j)) : False := by
  sorry

/-- **Lemma 4.5, `n = 2`**, with no external hypothesis: circle midsets admit no free arc. -/
theorem lemma_4_5_two {X : Type u} [MetricSpace X] [CompactSpace X]
    (hX : HasSphericalMidsets X 2) {O : Set X} (hO : IsOpen O)
    (ψ : O ≃ₜ EuclideanSpace ℝ (Fin 1)) : False := by
  sorry

/-- **Lemma 4.6.** Circle midsets, `X` nondegenerate and locally connected (which the paper derives
from Loveland's theorem, §2.3): no set of at most two points disconnects `X`. -/
theorem lemma_4_6 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [LocallyConnectedSpace X] (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) :
    IsPreconnected Eᶜ := by
  sorry

/-- **Lemma 4.6**, with local connectedness from Loveland's theorem (explicit hypothesis). -/
theorem lemma_4_6_loveland {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) (hLov : LovelandLocallyConnected.{u}) {E : Set X}
    (hE : E.encard ≤ 2) : IsPreconnected Eᶜ := by
  sorry

/-- **Lemma 7.1 (shared arcs).** Circle midsets; `V` path connected containing a topological
circle; `C` a closed arc contained in `M(v, w)` for all distinct `v, w ∈ V`. Then `X ∖ C` is path
connected. (No compactness is needed.) -/
theorem lemma_7_1 {X : Type u} [MetricSpace X] (hX : HasSphericalMidsets X 2) {V : Set X}
    (hV : IsPathConnected V) (hcirc : ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ V) {C : Set X}
    (hC : Nonempty (C ≃ₜ unitInterval))
    (hCV : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → C ⊆ midset v w) : IsPathConnected Cᶜ := by
  sorry

/-- **Lemma 7.3 (grid lemma).** For connected `U`, `V` and `E`, `F` with `U ⊄ E`, `V ⊄ F`,
`(U × V) ∖ (E × F)` is connected (closedness of `E`, `F` is not needed). -/
theorem lemma_7_3 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {U : Set α} {V : Set β}
    {E : Set α} {F : Set β} (hU : IsConnected U) (hV : IsConnected V) (hE : ¬ U ⊆ E)
    (hF : ¬ V ⊆ F) : IsConnected ((U ×ˢ V) \ (E ×ˢ F)) := by
  sorry

/-- **Proposition 10.1(a).** `n ≥ 3`, `X` a nondegenerate compact ANR with spherical midsets of
dimension `n − 1`: `X` is simply connected and `Ȟⁱ(X; L) = 0`, `1 ≤ i ≤ n − 2`, for every Čech
structure. (The paper states the second part for integral singular homology.) -/
theorem prop_10_1_a {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)
    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X) (hNice : ANRLocallyNice.{u})
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) :
    SimplyConnectedSpace X ∧
      ∀ {R : Type} [CommRing R] {L : Type} [AddCommGroup L] [Module R L]
        (H : CechCohomology.{u, 0, 0, w} X R L) (i : ℕ), 1 ≤ i → i ≤ n - 2 →
          ∀ v : H.H i univ, v = 0 := by
  sorry

/-- **Proposition 10.1(b).** If moreover `Ȟⁿ(X; ℚ) ≠ 0` and `Ȟⁿ(X; F_p) ≠ 0` for all primes `p`,
then `X ≃ Sⁿ`. -/
theorem prop_10_1_b {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)
    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X)
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)
    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))
    (hQ : ∃ c : HQ.H n univ, c ≠ 0) (hP : ∀ (p : ℕ) [Fact p.Prime], ∃ c : (HP p).H n univ, c ≠ 0)
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hNice : ANRLocallyNice.{u})
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)
    (hRec : CechCohomology.ANRHomotopySphereRecognition Hfam HQ HP n) :
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  sorry

/-- **Corollary 10.5.** `2 ≤ n ≤ 4`: a nondegenerate compact Busemann G-space with spherical midsets
of dimension `n − 1` is homeomorphic to `Sⁿ`. -/
theorem cor_10_5 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : n ≤ 4) (hX : HasSphericalMidsets X n) (hG : IsBusemannGSpace X)
    (hBM : BusemannManifold.{u} n) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H₂.ManifoldTop) (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  sorry

/-- **Corollary 9.3.** Circle midsets: `dim_F Ȟ¹(X; F) ≤ 1`. Assembled from the **unformalized**
paper results Theorem 8.1 and Proposition 9.1. -/
theorem cor_9_3 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] [LocallyConnectedSpace X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) (hX : HasSphericalMidsets X 2)
    (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u}) :
    Module.rank F (H.H 1 univ) ≤ 1 := by
  sorry

/-- **Theorem 9.5 (Theorem C, surface case).** Circle midsets and an embedding in a closed connected
surface give `X ≅ S²`. Assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,
Proposition 9.1, Lemma 9.4, plus Loveland's theorem and the hypotheses of Theorem B (`n = 2`). -/
theorem theorem_9_5 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)
    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) (hLov : LovelandLocallyConnected.{u})
    (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u})
    (h94 : H.PaperLemma_9_4) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  sorry

/-- **Proposition 2.4** (local connectedness from the midsets; for connected midsets due to
Loveland). A compact connected metric space all of whose midsets of two distinct points are
locally connected is locally connected. No external hypothesis. -/
theorem prop_2_4 {X : Type u} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (hmid : ∀ a b : X, a ≠ b → LocallyConnectedSpace (midset a b)) : LocallyConnectedSpace X := by
  sorry

/-- **Proposition 2.4, spherical case.** A nondegenerate compact metric space with spherical midsets
of dimension `n − 1`, `n ≥ 2`, is locally connected (§2.3 of the paper). No external hypothesis. -/
theorem prop_2_4_spherical {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : LocallyConnectedSpace X := by
  sorry

/-- The former explicit hypothesis `LovelandLocallyConnected` holds (Proposition 2.4). -/
theorem lovelandLocallyConnected_holds : LovelandLocallyConnected.{u} := by
  sorry

/-- **Lemma 4.6** with no hypothesis beyond circle midsets: local connectedness is Proposition 2.4. -/
theorem lemma_4_6_unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) : IsPreconnected Eᶜ := by
  sorry

/-- **Theorem 9.5 (Theorem C, surface case)** without the Loveland hypothesis (now Proposition 2.4).
Still assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,
Proposition 9.1, Lemma 9.4, and the hypotheses of Theorem B (`n = 2`). -/
theorem theorem_9_5_unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)
    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1)
    (h91 : PaperProposition_9_1.{u}) (h94 : H.PaperLemma_9_4) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  sorry

end PaperExt

end SphereMidsets
