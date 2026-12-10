module

public import SphereMidsets.Carrier
public import Mathlib.Algebra.Field.ZMod

/-!
# Theorem B for `n = 2` (paper, Theorem 5.2, the case `n = 2`)

A nondegenerate closed topological manifold (of unspecified dimension `m`) with a compatible metric
all of whose midsets are homeomorphic to `S¹` is homeomorphic to `S²`.
-/

@[expose] public section

open Set Topology Metric

namespace SphereMidsets

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- A closed manifold, viewed as the closed subset `univ` of itself. -/
theorem IsClosedManifold.univ {k : ℕ} (h : IsClosedManifold X k) :
    IsClosedManifold (univ : Set X) k := by
  obtain ⟨_, _, _, ⟨c⟩⟩ := h
  letI := c
  refine ⟨isCompact_iff_compactSpace.1 isCompact_univ, inferInstance, ?_,
    ⟨(Homeomorph.Set.univ X).symm.chartedSpace⟩⟩
  exact (Homeomorph.Set.univ X).symm.surjective.connectedSpace
    (Homeomorph.Set.univ X).symm.continuous

/-- In Theorem B the manifold dimension is forced: a nondegenerate closed manifold of dimension
`m` with spherical midsets of dimension `n − 1` has `m = n`, and it is connected. -/
theorem manifold_dim_eq {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Nontrivial X] {n m : ℕ} (hn : 2 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    (hX : HasSphericalMidsets X n) (H : CechCohomology X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    m = n ∧ IsClosedManifold X n := by
  have := hX.connectedSpace hn
  have hman : IsClosedManifold X m := ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩
  have h1 := theorem_A H hn hX hJM hDM
  have h2 := hDM X m hman
  have hmn : m = n := by rw [h1] at h2; exact_mod_cast h2.symm
  exact ⟨hmn, hmn ▸ hman⟩

/-- **Theorem B, `n = 2`.** Let `X` be a nondegenerate closed topological manifold of some
dimension `m` (compact, Hausdorff, locally Euclidean; not assumed connected), with a compatible
metric all of whose midsets of two distinct points are homeomorphic to the circle `S¹`. Then `X` is
homeomorphic to `S²`.

External hypotheses: the Čech cohomology structure `H` with `F₂` coefficients and the facts
`ManifoldTop` (mod-2 fundamental class) and `SurfaceRecognition` (classification of surfaces)
about it; the theorem of Janos and Martin; the dimension of manifolds. -/
theorem theorem_B_two [Nontrivial X] {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    (hX : HasSphericalMidsets X 2) (H : CechCohomology X (ZMod 2) (ZMod 2))
    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition)
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, hman⟩ := manifold_dim_eq (R := ZMod 2) (L := ZMod 2) (m := m) le_rfl hX H hJM hDM
  have hdim : CoveringDimLE X 2 := coveringDim_le_iff.1 (by rw [theorem_A H le_rfl hX hJM hDM])
  obtain ⟨e⟩ := (hMT 2 univ (by norm_num) isClosed_univ hman.univ).1
  have hne : ∃ c : H.H (1 + 1) univ, c ≠ 0 :=
    ⟨e.symm 1, fun h => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg e h)⟩
  exact hSR hman fun v => carrier_vanish_below (F := ZMod 2) H (k := 1) le_rfl hX hdim hne v

end SphereMidsets
