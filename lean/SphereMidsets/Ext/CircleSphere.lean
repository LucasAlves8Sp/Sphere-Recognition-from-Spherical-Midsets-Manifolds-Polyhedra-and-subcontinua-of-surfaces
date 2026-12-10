module

public import SphereMidsets.Ext.CircleTop
public import SphereMidsets.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The unit circle of `ℝ²` as `AddCircle (2π)`
-/

@[expose] public section

noncomputable section

open Set Topology Real

namespace SphereMidsets

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The model circle. -/
abbrev Circ : Type := AddCircle (2 * π)

theorem circleVec_two_surjective (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ z : Circle, circleVec 2 z = v := by
  have hv : (v : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h := v.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_two] at h
    simpa [sq_abs] using h
  refine ⟨⟨⟨(v : EuclideanSpace ℝ (Fin 2)) 0, (v : EuclideanSpace ℝ (Fin 2)) 1⟩, ?_⟩, ?_⟩
  · show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith [hv]
  · ext i
    fin_cases i <;> simp [circleVec]

/-- The unit sphere of `ℝ²` is homeomorphic to the model circle. -/
def sphereTwoHomeomorph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circ := by
  let e : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => ⟨circleVec (0 + 2) z, by simp [norm_circleVec]⟩
  have hc : Continuous e := (continuous_circleVec _).subtype_mk _
  have hb : Function.Bijective e := ⟨fun z w h => circleVec_injective 0 (congrArg Subtype.val h),
    fun v => by obtain ⟨z, hz⟩ := circleVec_two_surjective v; exact ⟨z, Subtype.ext hz⟩⟩
  exact (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb)).symm.trans
    AddCircle.homeomorphCircle'.symm

end SphereMidsets
