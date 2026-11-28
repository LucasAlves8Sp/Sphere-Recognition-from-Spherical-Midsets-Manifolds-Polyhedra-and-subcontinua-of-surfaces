module

public import SphereMidsets.Cohomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Bases

/-!
# External theorems, stated as explicit hypotheses

Each `Prop` below is a published theorem that is not available in Mathlib. None of them is an
axiom: every theorem that uses one takes it as an explicit argument. The docstrings give the exact
source. Two kinds occur:

* statements about all spaces (`JanosMartin`, `DimManifold`): ordinary published theorems;
* statements about a given Čech cohomology structure `H` (`CechCohomology.ManifoldTop`,
  `CechCohomology.SurfaceRecognition`): they are hypotheses on `H`, true when `H` is Čech
  cohomology with `F₂` coefficients (the intended instance), like the fields of
  `CechCohomology` itself.
-/

@[expose] public section

open Set

namespace SphereMidsets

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

end SphereMidsets
