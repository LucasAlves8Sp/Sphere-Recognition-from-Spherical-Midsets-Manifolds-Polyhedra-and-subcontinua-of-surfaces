module

public import SphereMidsets.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The round sphere (paper, Example 2.1)

For distinct unit vectors `a, b ∈ Sⁿ ⊂ ℝⁿ⁺¹` and the chordal metric `d(x, y) = |x − y|`, the midset
`M(a, b)` is the great sphere `Sⁿ ∩ (a − b)^⊥ ≅ Sⁿ⁻¹`. Hence the round sphere has spherical midsets
of dimension `n − 1`; this shows that the hypotheses of Theorems A and B are satisfiable.
-/

@[expose] public section

open Set Metric InnerProductSpace RealInnerProductSpace

namespace SphereMidsets

/-- On the unit sphere of a real inner product space, `x` is equidistant from `a` and `b` iff
`⟪x, a − b⟫ = 0`. -/
theorem dist_eq_dist_iff_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x a b : E} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dist x a = dist x b ↔ ⟪a - b, x⟫ = 0 := by
  rw [dist_eq_norm, dist_eq_norm]
  have ka : ‖x - a‖ ^ 2 = 2 - 2 * ⟪x, a⟫ := by
    rw [@norm_sub_sq_real, hx, ha]; ring
  have kb : ‖x - b‖ ^ 2 = 2 - 2 * ⟪x, b⟫ := by
    rw [@norm_sub_sq_real, hx, hb]; ring
  rw [inner_sub_left, real_inner_comm x a, real_inner_comm x b] at *
  constructor
  · intro h
    have : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by rw [h]
    linarith
  · intro h
    have h2 : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Example 2.1 (the round sphere).** The unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` with the chordal (Euclidean)
metric has spherical midsets of dimension `n − 1`: the midset of two distinct points is the great
sphere orthogonal to their difference, homeomorphic to `Sⁿ⁻¹`. -/
theorem roundSphere_hasSphericalMidsets (n : ℕ) :
    HasSphericalMidsets (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  intro a b hab
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ)⟩
  set v : EuclideanSpace ℝ (Fin (n + 1)) := (a : EuclideanSpace ℝ (Fin (n + 1))) - b
  have hv : v ≠ 0 := sub_ne_zero.2 fun h => hab (Subtype.ext h)
  let ψ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv).repr
  have ha : ‖(a : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using a.2
  have hb : ‖(b : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using b.2
  -- membership in the midset
  have hmem : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      x ∈ midset a b ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ (ℝ ∙ v)ᗮ := by
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using x.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, midset, Set.mem_setOf_eq,
      Subtype.dist_eq, Subtype.dist_eq]
    exact dist_eq_dist_iff_inner hx ha hb
  refine ⟨{
    toFun := fun x => ⟨ψ ⟨(x.1 : EuclideanSpace ℝ (Fin (n + 1))), (hmem x.1).1 x.2⟩, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      simpa using x.1.2⟩
    invFun := fun y => ⟨⟨((ψ.symm y : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))), by
      rw [mem_sphere_zero_iff_norm]
      have : ‖(ψ.symm y : (ℝ ∙ v)ᗮ)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]; simpa using y.2
      exact this⟩, (hmem _).2 (ψ.symm y).2⟩
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

end SphereMidsets
