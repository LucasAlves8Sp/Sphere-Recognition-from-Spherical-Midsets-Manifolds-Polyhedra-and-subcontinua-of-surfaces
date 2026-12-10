module

public import SphereMidsets.TheoremB2
public import SphereMidsets.Lemma51
public import SphereMidsets.HypothesesB
public import Mathlib.Analysis.Convex.Contractible

/-!
# Theorem B (paper, Theorem 5.2)

Let `n ≥ 2`. A nondegenerate closed topological manifold (of unspecified dimension, not assumed
connected) with a compatible metric all of whose midsets are homeomorphic to `S^{n−1}` is
homeomorphic to `Sⁿ`.
-/

@[expose] public section

open Set Topology Metric ContinuousMap

namespace SphereMidsets

universe u w

/-- A topological manifold is semilocally simply connected (charts give convex, hence
contractible, neighbourhoods). -/
theorem semilocallySimplyConnected_of_chartedSpace {X : Type*} [TopologicalSpace X] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] : SemilocallySimplyConnected X := by
  intro x
  set e := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  set B := ball (e x) r
  refine ⟨e.source ∩ e ⁻¹' B, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hx, mem_ball_self hr⟩, fun γ hγ => ?_⟩
  have : ContractibleSpace B := (convex_ball (e x) r).contractibleSpace (nonempty_ball.2 hr)
  let γB : Path (⟨e x, mem_ball_self hr⟩ : B) ⟨e x, mem_ball_self hr⟩ :=
    { toFun := fun t => ⟨e (γ t), (hγ t).2⟩
      continuous_toFun := (e.continuousOn.comp_continuous γ.continuous
        fun t => (hγ t).1).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let ψ : C(B, X) := ⟨fun z => e.symm z,
    e.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hrt z.2⟩
  have hδ := (SimplyConnectedSpace.paths_homotopic γB (Path.refl _)).map ψ
  exact homotopic_refl_of_eq (e.left_inv hx) γ (γB.map ψ.continuous)
    (fun t => (e.left_inv (hγ t).1).symm) hδ

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- **Theorem B, `n ≥ 3`.**

External hypotheses: a Čech cohomology structure `H₂` with `F₂` coefficients (for Theorem A),
the theorem of Janos and Martin and the dimension of manifolds (Theorem A), a family `Hfam` of
Čech cohomology structures with integer coefficients and coefficients in every abelian group, the
bundled `HomotopySphereRecognition` about it, the universal cover, van Kampen, simple
connectivity of spheres, and the topological Poincaré conjecture. -/
theorem theorem_B_ge_three [Nontrivial X] {m n : ℕ} (hn : 3 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n)
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)
    (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨hmn, hman⟩ := manifold_dim_eq (R := ZMod 2) (L := ZMod 2) (m := m) (by omega) hX H₂
    hJM hDM
  subst hmn
  have := hX.connectedSpace (by omega)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) X
  have hSC := lemma_5_1 hX hn (semilocallySimplyConnected_of_chartedSpace (m := m)) hUC hVK hSSC
  have hvan : ∀ (L : Type u) [AddCommGroup L] (i : ℕ), 1 ≤ i → i ≤ m - 2 →
      ∀ v : (Hfam L).H i univ, v = 0 := fun L _ i h1 h2 v =>
    cohomology_vanishing_middle (Hfam L) (by omega) hX h1 h2 v
  obtain ⟨he⟩ := hHSR hn hman hSC hvan
  exact hTP hn X he

/-- **Theorem B.** Let `n ≥ 2`. A nondegenerate closed topological manifold `X` of some dimension
`m` (compact, Hausdorff, locally Euclidean; not assumed connected) with a compatible metric all of
whose midsets of two distinct points are homeomorphic to `S^{n−1}` is homeomorphic to `Sⁿ`.

External hypotheses: those of `theorem_B_two` (used when `n = 2`) and of `theorem_B_ge_three`
(used when `n ≥ 3`). -/
theorem theorem_B [Nontrivial X] {m n : ℕ} (hn : 2 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology X (ZMod 2) (ZMod 2)) (hMT : H₂.ManifoldTop)
    (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n)
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)
    (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact theorem_B_two (m := m) hX H₂ hMT hSR hJM hDM
  · exact theorem_B_ge_three (m := m) hn3 hX H₂ hJM hDM Hfam hHSR hUC hVK hSSC hTP

end SphereMidsets
