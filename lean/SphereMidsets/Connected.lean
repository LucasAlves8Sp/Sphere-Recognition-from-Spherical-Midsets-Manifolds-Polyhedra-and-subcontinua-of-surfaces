module

public import SphereMidsets.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Path

/-!
# Connectedness and exchange paths (paper, Lemmas 3.2 and 4.1)

* There is no continuous injection of a circle into `ℝ`.
* **Lemma 4.1**: a metric space with at least two points whose midsets are connected and contain
  a circle is connected; in particular a nondegenerate metric space with spherical midsets of
  dimension `n − 1`, `n ≥ 2`, is connected.
* **Lemma 3.2**: with spherical midsets of dimension `n − 1 ≥ 1` there is a path of pairs of
  distinct sites from `(c, d)` to `(d, c)`.
* The four-point example: connectedness cannot be dropped for `n = 1`.
-/

@[expose] public section

open Set Topology Metric Real

namespace SphereMidsets

/-- Antipodal points of the circle are distinct. -/
theorem circle_exp_add_pi_ne (t : ℝ) : Circle.exp (t + π) ≠ Circle.exp t := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (1 : ℝ) = 2 * m := by nlinarith [Real.pi_pos]
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

/-- **There is no continuous injection of a circle into `ℝ`.** -/
theorem not_injective_circle_real {f : Circle → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  let g : ℝ → ℝ := fun t => f (Circle.exp (t + π)) - f (Circle.exp t)
  have hg : Continuous g :=
    (hf.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const))).sub
      (hf.comp Circle.exp.continuous)
  have hgπ : g π = -g 0 := by
    simp only [g, zero_add]
    rw [show π + π = 2 * π by ring, Circle.exp_two_pi, ← Circle.exp_zero]; ring
  have : ∃ c ∈ Icc 0 π, g c = 0 := by
    rcases le_total (g 0) 0 with h | h
    · exact intermediate_value_Icc Real.pi_pos.le hg.continuousOn ⟨h, by rw [hgπ]; linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hg.continuousOn ⟨by rw [hgπ]; linarith, h⟩
  obtain ⟨c, -, hc⟩ := this
  exact circle_exp_add_pi_ne c (hinj (sub_eq_zero.1 hc))

variable {X : Type*} [MetricSpace X]

/-- **Lemma 4.1 (connectedness).** A metric space with at least two points in which every midset
of two distinct points is connected and contains a topological circle is connected. -/
theorem connectedSpace_of_midsets [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → IsConnected (midset a b) ∧
      ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ midset a b) :
    ConnectedSpace X := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne X
  obtain ⟨hM, e₀, he₀, he₀M⟩ := h a₀ b₀ hab₀
  set m₀ := e₀ 1
  set C := connectedComponent m₀
  have hMC : midset a₀ b₀ ⊆ C :=
    hM.isPreconnected.subset_connectedComponent (he₀M (mem_range_self 1))
  -- midsets of two points of `C` lie in `C`
  have hsub : ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' → midset a a' ⊆ C := by
    intro a ha a' ha' hne
    obtain ⟨z, hzC, hz⟩ : ∃ z ∈ C, cmp a a' z = 0 := by
      have hI := isPreconnected_connectedComponent.intermediate_value ha ha'
        (continuous_cmp a a').continuousOn
      have h0 : (0 : ℝ) ∈ Icc (cmp a a' a) (cmp a a' a') := by
        rw [cmp_left, cmp_right]; constructor <;> linarith [dist_nonneg (x := a) (y := a')]
      obtain ⟨z, hzC, hz⟩ := hI h0
      exact ⟨z, hzC, hz⟩
    have hz' : z ∈ midset a a' := mem_midset.2 hz
    have := (h a a' hne).1.isPreconnected.subset_connectedComponent hz'
    rwa [← connectedComponent_eq hzC] at this
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨m₀, eq_univ_of_forall fun x => ?_⟩
  by_contra hxC
  have hrange : range e₀ ⊆ C := he₀M.trans hMC
  refine not_injective_circle_real (f := fun z => dist x (e₀ z))
    (continuous_const.dist he₀.continuous) fun z z' hzz => ?_
  by_contra hne
  have hne' : e₀ z ≠ e₀ z' := fun h => hne (he₀.injective h)
  exact hxC (hsub _ (hrange (mem_range_self z)) _ (hrange (mem_range_self z')) hne'
    (show dist x (e₀ z) = dist x (e₀ z') from hzz))

/-- The standard circle in the first two coordinates of `ℝⁿ`. -/
noncomputable def circleVec (n : ℕ) (z : Circle) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if (i : ℕ) = 0 then (z : ℂ).re else if (i : ℕ) = 1 then (z : ℂ).im else 0

theorem continuous_circleVec (n : ℕ) : Continuous (circleVec n) := by
  unfold circleVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact continuous_const

theorem norm_circleVec (m : ℕ) (z : Circle) : ‖circleVec (m + 2) z‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h1; nlinarith
  simp [circleVec, Fin.val_succ, sq_abs, hz]

theorem circleVec_injective (m : ℕ) : Function.Injective (circleVec (m + 2)) := by
  intro z w h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) => v 1) h
  simp only [circleVec] at h0 h1
  simp at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- For `n ≥ 2`, the unit sphere of `ℝⁿ` contains a topological circle. -/
theorem exists_circle_in_sphere {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsEmbedding e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let e : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    fun z => ⟨circleVec (m + 2) z, by simp [norm_circleVec]⟩
  have hc : Continuous e := (continuous_circleVec _).subtype_mk _
  have hi : Function.Injective e := fun z w h =>
    circleVec_injective m (congrArg Subtype.val h)
  exact ⟨e, (hc.isClosedEmbedding hi).isEmbedding⟩

theorem isConnected_sphere_fin {n : ℕ} (hn : 2 ≤ n) :
    IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  apply isConnected_sphere _ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hn

/-- With spherical midsets of dimension `n − 1 ≥ 1`, every midset of distinct points is connected
and contains a topological circle. -/
theorem HasSphericalMidsets.connected_and_circle {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) {a b : X} (hab : a ≠ b) :
    IsConnected (midset a b) ∧ ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ midset a b := by
  obtain ⟨φ⟩ := hX a b hab
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere_fin hn)
  have hM : ConnectedSpace (midset a b) := φ.symm.surjective.connectedSpace φ.symm.continuous
  refine ⟨isConnected_iff_connectedSpace.2 hM, ?_⟩
  obtain ⟨e, he⟩ := exists_circle_in_sphere hn
  refine ⟨fun z => (φ.symm (e z) : X), ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.comp (φ.symm.isEmbedding.comp he)
  · rintro _ ⟨z, rfl⟩; exact (φ.symm (e z)).2

/-- **Lemma 4.1**, second part: a nondegenerate metric space with spherical midsets of dimension
`n − 1`, `n ≥ 2`, is connected. -/
theorem HasSphericalMidsets.connectedSpace [Nontrivial X] {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) : ConnectedSpace X :=
  connectedSpace_of_midsets fun _ _ hab => hX.connected_and_circle hn hab

/-- **Lemma 3.2 (exchange paths).** With spherical midsets of dimension `n − 1 ≥ 1` and two distinct
points, there is a path `γ` of pairs of distinct points with `γ(1)` the swap of `γ(0)`. -/
theorem HasSphericalMidsets.exists_exchange_path {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) {a b : X} (hab : a ≠ b) :
    ∃ (c d : X) (γ : Path (c, d) (d, c)), ∀ s, (γ s).1 ≠ (γ s).2 := by
  obtain ⟨-, e, he, -⟩ := hX.connected_and_circle hn hab
  let f : ℝ → X × X := fun s => (e (Circle.exp (π * s)), e (Circle.exp (π * s + π)))
  have hf : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact he.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    · exact he.continuous.comp (Circle.exp.continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))
  refine ⟨e (Circle.exp 0), e (Circle.exp π),
    { toFun := fun s => f s
      continuous_toFun := hf.comp continuous_subtype_val
      source' := by simp [f]
      target' := by
        simp only [f, Set.Icc.coe_one, mul_one]
        rw [show π + π = 2 * π by ring, Circle.exp_two_pi, Circle.exp_zero] }, fun s => ?_⟩
  intro h
  exact circle_exp_add_pi_ne _ (he.injective h).symm

/-- Four points at mutual distance one. -/
def FourPoint : Type := Fin 4

instance : DecidableEq FourPoint := inferInstanceAs (DecidableEq (Fin 4))
instance : Fintype FourPoint := inferInstanceAs (Fintype (Fin 4))

noncomputable instance : MetricSpace FourPoint where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp only [eq_comm]
  dist_triangle x y z := by split_ifs <;> simp_all <;> norm_num
  eq_of_dist_eq_zero := by intro x y h; by_contra hxy; simp [hxy] at h

theorem FourPoint.dist_eq (x y : FourPoint) : dist x y = if x = y then 0 else 1 := rfl

/-- **The four-point example** (paper, §1.1): in the space of four points at mutual distance one,
the midset of any two distinct points consists of exactly two points (the double midset property,
i.e. midsets homeomorphic to `S⁰`), but the space is not connected. So connectedness cannot be
dropped from Conjecture 1.1 for `n = 1`. -/
theorem fourPoint_example :
    (∀ a b : FourPoint, a ≠ b → (midset a b).ncard = 2) ∧ ¬ ConnectedSpace FourPoint := by
  constructor
  · intro a b hab
    have : midset a b = ↑(Finset.univ.filter fun x : FourPoint => x ≠ a ∧ x ≠ b) := by
      ext x
      simp only [midset, FourPoint.dist_eq, Set.mem_setOf_eq, Finset.coe_filter,
        Finset.mem_univ, true_and]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
    rw [this, Set.ncard_coe_finset]
    have hf : (Finset.univ.filter fun x : FourPoint => x ≠ a ∧ x ≠ b) = Finset.univ \ {a, b} := by
      ext x; simp
    rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hab]
    rfl
  · intro hc
    haveI : DiscreteTopology FourPoint := DiscreteTopology.of_forall_le_dist one_pos
      fun x y hxy => by simp [FourPoint.dist_eq, hxy]
    have h01 := (isPreconnected_univ (α := FourPoint)).subsingleton
      (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (1 : Fin 4))
    exact absurd (show ((0 : Fin 4) = 1) from h01) (by decide)

end SphereMidsets
