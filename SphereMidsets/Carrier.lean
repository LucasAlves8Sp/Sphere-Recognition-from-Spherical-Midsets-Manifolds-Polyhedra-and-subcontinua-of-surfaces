module

public import SphereMidsets.TheoremA
public import Mathlib.Order.Zorn
public import Mathlib.Algebra.Field.Basic

/-!
# The carrier lemma (paper, Lemma 4.4)

Let `X` be a nondegenerate compact metric space with spherical midsets of dimension `n − 1`,
`n ≥ 2`, and `F` a field.
(a) Every class in `Ȟⁿ(X; F)` restricts to zero on every proper closed subset, and every proper
closed subset `C` has `Ȟⁿ(C; F) = 0`.
If moreover `Ȟⁿ(X; F) ≠ 0`, then (b) `Ȟⁿ(X; F) ≅ F` and (c) `Ȟ^{n−1}(X; F) = 0`.
-/

@[expose] public section

open Set Topology Metric

namespace SphereMidsets

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type*} [Field F]
  (H : CechCohomology X F F)

namespace CechCohomology

variable {H}

/-- Restriction along an equality of sets, as a linear equivalence. -/
def resEquiv (q : ℕ) {S T : Set X} (h : S = T) : H.H q T ≃ₗ[F] H.H q S where
  toLinearMap := H.res q h.subset
  invFun := H.res q h.symm.subset
  left_inv u := by
    show H.res q _ (H.res q _ u) = u
    rw [H.res_trans]; exact H.res_refl q T u
  right_inv u := by
    show H.res q _ (H.res q _ u) = u
    rw [H.res_trans]; exact H.res_refl q S u

end CechCohomology

/-- Under `dim X ≤ k + 1` (with `k + 1 ≥ 2`), the restriction of a degree-`(k+1)` class of `X`
to a proper closed subset is zero (Lemma 4.4(a), first part). -/
theorem carrier_restrict_zero [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (c : H.H (k + 1) univ) {C : Set X} (hC : IsClosed C)
    (hCne : C ≠ univ) : H.ru (k + 1) C c = 0 := by
  by_contra hcC
  -- a minimal closed support `Y ⊆ C`
  let S : Set (Set X) := {Y | IsClosed Y ∧ Y ⊆ C ∧ H.ru (k + 1) Y c ≠ 0}
  obtain ⟨Y, hYC, hYmin⟩ := zorn_superset_nonempty S (fun 𝒴 h𝒴S hch hne => by
    refine ⟨⋂₀ 𝒴, ⟨isClosed_sInter fun Y hY => (h𝒴S hY).1,
      fun x hx => (h𝒴S hne.some_mem).2.1 (hx _ hne.some_mem), fun h0 => ?_⟩,
      fun Y hY => sInter_subset_of_mem hY⟩
    obtain ⟨Y, hY, hY0⟩ := H.vanish_of_chain isClosed_univ c 𝒴 hne hch
      (fun Y hY => (h𝒴S hY).1) (fun Y _ => subset_univ Y) (subset_univ _) h0
    exact (h𝒴S hY).2.2 hY0) C ⟨hC, subset_rfl, hcC⟩
  obtain ⟨hYc, -, hY0⟩ := hYmin.prop
  -- `Y = X`
  have hYuniv : Y = univ := by
    by_contra hYne
    obtain ⟨z, hzY⟩ := (ne_univ_iff_exists_notMem Y).1 hYne
    -- the distance to `z` is not injective on `Y`
    obtain ⟨a, haY, b, hbY, hab, hzab⟩ : ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ dist z a = dist z b := by
      by_contra hinj
      push_neg at hinj
      haveI : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
      have hdim : CoveringDimLE Y 1 := coveringDimLE_one_of_injective
        (f := fun y : Y => dist z y) (continuous_const.dist continuous_subtype_val)
        (fun y y' hyy' => Subtype.ext (by
          by_contra hne; exact hinj y y.2 y' y'.2 hne hyy'))
      exact hY0 (H.dim_vanish Y 1 hYc hdim (k + 1) (by omega) _)
    -- the two pieces of `Y` cut by the midset of `a, b`
    set A := Y ∩ closedSideNeg a b
    set B := Y ∩ closedSidePos a b
    have hAc : IsClosed A := hYc.inter (isClosed_closedSideNeg a b)
    have hBc : IsClosed B := hYc.inter (isClosed_closedSidePos a b)
    have hmin : ∀ E : Set X, IsClosed E → E ⊆ Y → E ≠ Y → H.ru (k + 1) E c = 0 := by
      intro E hE hEY hne
      by_contra h
      exact hne (hYmin.eq_of_subset ⟨hE, hEY.trans hYC, h⟩ hEY)
    have hA0 : H.ru (k + 1) A c = 0 := hmin A hAc inter_subset_left fun he =>
      right_notMem_closedSideNeg hab (by rw [← he] at hbY; exact hbY.2)
    have hB0 : H.ru (k + 1) B c = 0 := hmin B hBc inter_subset_left fun he =>
      left_notMem_closedSidePos hab (by rw [← he] at haY; exact haY.2)
    have hAB : A ∪ B = Y := by
      rw [← inter_union_distrib_left, closedSideNeg_union_closedSidePos, inter_univ]
    set u' := H.ru (k + 1) (A ∪ B) c
    have hu'A : H.res (k + 1) subset_union_left u' = 0 := by
      show H.res _ _ (H.res _ _ c) = 0; rw [H.res_trans]; exact hA0
    have hu'B : H.res (k + 1) subset_union_right u' = 0 := by
      show H.res _ _ (H.res _ _ c) = 0; rw [H.res_trans]; exact hB0
    obtain ⟨w, hw⟩ := H.mv_exact_union k A B hAc hBc u' hu'A hu'B
    -- `A ∩ B` is a proper closed subset of the midset (it misses `z`)
    obtain ⟨φ⟩ := hX a b hab
    have hABK : A ∩ B ⊆ midset a b := fun x hx => by
      rw [← closedSideNeg_inter_closedSidePos]; exact ⟨hx.1.2, hx.2.2⟩
    have hzK : z ∈ midset a b := hzab
    have hABne : A ∩ B ≠ midset a b := fun he => hzY (by rw [← he] at hzK; exact hzK.1.1)
    have hw0 : w = 0 := by
      simpa using H.sphere_proper (k + 1) (midset a b) (A ∩ B) (by omega) (isClosed_midset a b)
        (hAc.inter hBc) hABK hABne ⟨φ⟩ w
    have hu'0 : u' = 0 := by rw [← hw, hw0, map_zero]
    apply hY0
    have : H.ru (k + 1) Y c = H.res (k + 1) hAB.symm.subset u' := by
      show _ = H.res _ _ (H.res _ _ c); rw [H.res_trans]; rfl
    rw [this, hu'0, map_zero]
  rw [hYuniv] at hYC
  exact hCne (eq_univ_of_univ_subset hYC)

/-- **Lemma 4.4(a), second part.** If moreover `dim X ≤ n`, every proper closed subset `C` has
`Ȟⁿ(C; F) = 0`. -/
theorem carrier_proper_vanish [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1)) {C : Set X}
    (hC : IsClosed C) (hCne : C ≠ univ) (u : H.H (k + 1) C) : u = 0 := by
  have hdimU := hdim.of_homeomorph (Homeomorph.Set.univ X).symm
  obtain ⟨c, rfl⟩ := H.dim_surj univ C (k + 1) (subset_univ C) isClosed_univ hC hdimU u
  exact carrier_restrict_zero H hk hX c hC hCne

/-- In the situation of Lemma 4.4, if `Ȟⁿ(X; F) ≠ 0` then for every pair of distinct sites the
Mayer–Vietoris connecting map `Ȟ^{n−1}(K_t) → Ȟⁿ(D⁻ ∪ D⁺)` is injective (and onto). -/
theorem carrier_delta_bijective [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) {a b : X} (hab : a ≠ b) :
    Function.Bijective (H.δ k (closedSideNeg a b) (closedSidePos a b)) := by
  set A := closedSideNeg a b
  set B := closedSidePos a b
  have hAc : IsClosed A := isClosed_closedSideNeg a b
  have hBc : IsClosed B := isClosed_closedSidePos a b
  have hAB : A ∪ B = univ := closedSideNeg_union_closedSidePos a b
  -- `δ` is onto: the restrictions of a top class to the proper closed sides vanish
  have hsurj : Function.Surjective (H.δ k A B) := fun u => H.mv_exact_union k A B hAc hBc u
    (carrier_proper_vanish H hk hX hdim hAc (closedSideNeg_ne_univ hab) _)
    (carrier_proper_vanish H hk hX hdim hBc (closedSidePos_ne_univ hab) _)
  refine ⟨?_, hsurj⟩
  -- the source is one-dimensional
  obtain ⟨φ⟩ := hX.homeomorph_inter hab
  obtain ⟨e⟩ := H.sphere_top (k + 1) (A ∩ B) (by omega) (hAc.inter hBc) ⟨φ⟩
  -- the target is nonzero
  obtain ⟨c, hc⟩ := hne
  have hc' : CechCohomology.resEquiv (H := H) (k + 1) hAB c ≠ 0 := by
    simpa using hc
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hv0
  have hev : e v ≠ 0 := by simpa using hv0
  apply hc'
  obtain ⟨x, hx⟩ := hsurj (CechCohomology.resEquiv (H := H) (k + 1) hAB c)
  have hxv : x = (e x * (e v)⁻¹) • v := by
    apply e.injective
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hev, mul_one]
  rw [← hx, hxv, map_smul, hv, smul_zero]

/-- **Lemma 4.4(b) (carrier lemma).** If `Ȟⁿ(X; F) ≠ 0`, then `Ȟⁿ(X; F) ≅ F`. -/
theorem carrier_top_equiv [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) : Nonempty (H.H (k + 1) univ ≃ₗ[F] F) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hbij := carrier_delta_bijective H hk hX hdim hne hab
  obtain ⟨φ⟩ := hX.homeomorph_inter hab
  obtain ⟨e⟩ := H.sphere_top (k + 1) (closedSideNeg a b ∩ closedSidePos a b) (by omega)
    ((isClosed_closedSideNeg a b).inter (isClosed_closedSidePos a b)) ⟨φ⟩
  exact ⟨(CechCohomology.resEquiv (H := H) (k + 1) (closedSideNeg_union_closedSidePos a b)).trans
    ((LinearEquiv.ofBijective _ hbij).symm.trans e)⟩

/-- **Lemma 4.4(c) (carrier lemma).** If `Ȟⁿ(X; F) ≠ 0`, then `Ȟ^{n−1}(X; F) = 0`. -/
theorem carrier_vanish_below [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) (v : H.H k univ) : v = 0 := by
  refine exchange_vanishing H (n := k + 1) (by omega) hX k (fun a b hab => ⟨?_, ?_⟩) v
  · intro u u' huu'
    have h1 := (Prod.ext_iff.1 huu').1
    have h2 := (Prod.ext_iff.1 huu').2
    simp only at h1 h2
    refine sub_eq_zero.1 (CechCohomology.rho_injective (H := H) (isClosed_closedSideNeg a b)
      (isClosed_closedSidePos a b) (closedSideNeg_union_closedSidePos a b) (q := k) ?_ (u - u')
      (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self]))
    intro q' hq' w
    obtain ⟨φ⟩ := hX.homeomorph_inter hab
    have hK : IsClosed (closedSideNeg a b ∩ closedSidePos a b) :=
      (isClosed_closedSideNeg a b).inter (isClosed_closedSidePos a b)
    rcases Nat.eq_zero_or_pos q' with rfl | hq'pos
    · have hconn : IsConnected (closedSideNeg a b ∩ closedSidePos a b) := by
        rw [closedSideNeg_inter_closedSidePos]
        exact (hX.connected_and_circle (by omega) hab).1
      obtain ⟨c, hc⟩ := H.h0_surj _ _ inter_subset_left hK (isClosed_closedSideNeg a b) hconn w
      have := H.mv_δ_diff 0 _ _ (isClosed_closedSideNeg a b) (isClosed_closedSidePos a b) c 0
      rwa [map_zero, sub_zero, hc] at this
    · rw [H.sphere_vanish (k + 1) _ q' (by omega) hK ⟨φ⟩ hq'pos (by omega) w, map_zero]
  · intro p
    have hinj := (carrier_delta_bijective H hk hX hdim hne hab).1
    have hagree : ∀ (c : H.H k (closedSideNeg a b)) (c' : H.H k (closedSidePos a b)),
        H.res k inter_subset_left c = H.res k inter_subset_right c' := by
      intro c c'
      have := H.mv_δ_diff k _ _ (isClosed_closedSideNeg a b) (isClosed_closedSidePos a b) c c'
      rw [← map_zero (H.δ k (closedSideNeg a b) (closedSidePos a b))] at this
      exact sub_eq_zero.1 (hinj this)
    obtain ⟨u, hu1, hu2⟩ := CechCohomology.rho_surjective (H := H) (isClosed_closedSideNeg a b)
      (isClosed_closedSidePos a b) (closedSideNeg_union_closedSidePos a b) hagree p.1 p.2
    exact ⟨u, Prod.ext hu1 hu2⟩

end SphereMidsets
