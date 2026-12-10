module

public import SphereMidsets.Ext.CircleSphere

/-!
# Lemma 7.1 (shared arcs)

For circle midsets: if a closed arc `C` lies in the midset of every pair of distinct points of a
path-connected set `V` containing a topological circle, then `X ∖ C` is path connected.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

variable {X : Type*} [MetricSpace X]

/-- A path in `V` from `v` to `w` meets the midset `M(v, w)`. -/
theorem exists_mem_midset_of_joinedIn {V : Set X} {v w : X} (h : JoinedIn V v w) :
    ∃ m ∈ V, m ∈ midset v w := by
  let γ := h.somePath
  have hg : Continuous fun t => cmp v w (γ t) := (continuous_cmp v w).comp γ.continuous
  have h0 : cmp v w (γ 0) ≤ 0 := by
    rw [γ.source, cmp_left]; linarith [dist_nonneg (x := v) (y := w)]
  have h1 : 0 ≤ cmp v w (γ 1) := by rw [γ.target, cmp_right]; exact dist_nonneg
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg ⟨h0, h1⟩
  exact ⟨γ t, h.somePath_mem t, mem_midset.2 ht⟩

/-- The unit interval is not homeomorphic to the circle. -/
theorem not_homeomorph_unitInterval_circ (h : unitInterval ≃ₜ Circ) : False := by
  set c := h ⟨1 / 2, by norm_num, by norm_num⟩
  have hne : ({c} : Set Circ) ≠ univ := by
    intro hu
    have h0 : ((0 : ℝ) : Circ) ∈ ({c} : Set Circ) := hu ▸ mem_univ _
    have hπ : ((Real.pi : ℝ) : Circ) ∈ ({c} : Set Circ) := hu ▸ mem_univ _
    have hπ' : ((Real.pi : ℝ) : Circ) ∈ ((↑) : ℝ → Circ) '' Ioo 0 (0 + 2 * Real.pi) :=
      ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩
    rw [CircleTop.image_coe_Ioo] at hπ'
    exact hπ' ((mem_singleton_iff.1 hπ).trans (mem_singleton_iff.1 h0).symm)
  have hpc := CircleTop.isPathConnected_compl isClosed_singleton isPreconnected_singleton
    (singleton_nonempty c) hne
  have hpre : IsPreconnected (h.symm '' {c}ᶜ) :=
    hpc.isConnected.isPreconnected.image _ h.symm.continuous.continuousOn
  have hR : IsPreconnected (((↑) : unitInterval → ℝ) '' (h.symm '' {c}ᶜ)) :=
    hpre.image _ continuous_subtype_val.continuousOn
  have hmem : ∀ t : unitInterval, (t : ℝ) ≠ 1 / 2 → (t : ℝ) ∈ ((↑) : unitInterval → ℝ) ''
      (h.symm '' {c}ᶜ) := fun t ht => ⟨t, ⟨h t, fun hc => ht (by
        have := h.injective (hc.trans rfl); rw [this]), h.symm_apply_apply t⟩, rfl⟩
  have := hR.Icc_subset (hmem 0 (by norm_num)) (hmem 1 (by norm_num))
    (show (1 / 2 : ℝ) ∈ Icc ((0 : unitInterval) : ℝ) ((1 : unitInterval) : ℝ) by
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mem_Icc]; norm_num)
  obtain ⟨t, ⟨y, hy, rfl⟩, ht⟩ := this
  apply hy
  rw [mem_singleton_iff, ← h.apply_symm_apply y]
  congr 1
  exact Subtype.ext ht

/-- **Lemma 7.1 (shared arcs).** Let `X` have circle midsets, let `V ⊆ X` be path connected and
contain a topological circle, and let `C` be a closed arc contained in `M(v, w)` for all distinct
`v, w ∈ V`. Then `X ∖ C` is path connected. -/
theorem lemma_7_1 (hX : HasSphericalMidsets X 2) {V : Set X} (hV : IsPathConnected V)
    (hcirc : ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ V) {C : Set X}
    (hC : Nonempty (C ≃ₜ unitInterval))
    (hCV : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → C ⊆ midset v w) : IsPathConnected Cᶜ := by
  obtain ⟨e, he, heV⟩ := hcirc
  obtain ⟨χ⟩ := hC
  -- Step 0: `V` misses `C`
  have hVC : ∀ v ∈ V, v ∉ C := by
    intro v hv hvC
    have h1 : e 1 ≠ e (-1) := fun h => by
      have := congrArg (fun z : Circle => (z : ℂ)) (he.injective h)
      simp only [Circle.coe_one, Circle.coe_neg] at this
      norm_num [Complex.ext_iff] at this
    obtain ⟨w, hwV, hvw⟩ : ∃ w ∈ V, v ≠ w := by
      by_cases hv1 : v = e 1
      · exact ⟨e (-1), heV ⟨_, rfl⟩, hv1 ▸ h1⟩
      · exact ⟨e 1, heV ⟨_, rfl⟩, hv1⟩
    exact left_notMem_midset hvw (hCV v hv w hwV hvw hvC)
  have hCcpt : IsCompact C := by
    have : CompactSpace C := χ.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  have hCconn : IsPreconnected C := by
    have : ConnectedSpace C := χ.symm.surjective.connectedSpace χ.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hCne : C.Nonempty := ⟨_, (χ.symm 0).2⟩
  -- Step 1: every point off `C` is joined to `V` off `C`
  have key : ∀ z ∉ C, ∃ m ∈ V, JoinedIn Cᶜ z m := by
    intro z hz
    obtain ⟨u, u', huu', hdist⟩ : ∃ u u' : Circle, u ≠ u' ∧ dist z (e u) = dist z (e u') := by
      by_contra hcon
      push Not at hcon
      exact not_injective_circle_real (f := fun u => dist z (e u))
        (continuous_const.dist he.continuous) fun u u' h => by
          by_contra hne; exact hcon u u' hne h
    set v := e u
    set w := e u'
    have hvw : v ≠ w := fun h => huu' (he.injective h)
    have hzK : z ∈ midset v w := hdist
    have hCK : C ⊆ midset v w := hCV v (heV ⟨_, rfl⟩) w (heV ⟨_, rfl⟩) hvw
    obtain ⟨φ⟩ := hX v w hvw
    set ψ := φ.trans sphereTwoHomeomorph
    set C' : Set Circ := ψ '' {k | (k : X) ∈ C}
    have hC'c : IsCompact C' := by
      refine IsCompact.image ?_ ψ.continuous
      exact (isClosed_midset v w).isClosedEmbedding_subtypeVal.isCompact_preimage hCcpt
    have hC'pre : IsPreconnected C' := by
      refine IsPreconnected.image ?_ _ ψ.continuous.continuousOn
      have hemb : IsEmbedding (Subtype.val : midset v w → X) := IsEmbedding.subtypeVal
      have := hCconn
      rw [← image_preimage_eq_of_subset (show C ⊆ range (Subtype.val : midset v w → X) by
        rw [Subtype.range_coe]; exact hCK)] at this
      exact (hemb.isPreconnected_image).1 this
    have hC'ne : C'.Nonempty := by
      obtain ⟨c, hc⟩ := hCne; exact ⟨ψ ⟨c, hCK hc⟩, ⟨c, hCK hc⟩, hc, rfl⟩
    have hC'ne_univ : C' ≠ univ := by
      intro hu
      have hCeq : C = midset v w := Subset.antisymm hCK fun k hk => by
        have : ψ ⟨k, hk⟩ ∈ C' := hu ▸ mem_univ _
        obtain ⟨k', hk', hkk⟩ := this
        rw [ψ.injective hkk] at hk'; exact hk'
      have e1 : C ≃ₜ Circ := (Homeomorph.setCongr hCeq).trans ψ
      exact not_homeomorph_unitInterval_circ (χ.symm.trans e1)
    have hpc := CircleTop.isPathConnected_compl hC'c.isClosed hC'pre hC'ne hC'ne_univ
    -- the arc minus `C`, in `X`
    have hKC : IsPathConnected (midset v w \ C) := by
      have := (hpc.image ψ.symm.continuous).image continuous_subtype_val
      convert this using 1
      ext x
      constructor
      · rintro ⟨hxK, hxC⟩
        refine ⟨ψ.symm (ψ ⟨x, hxK⟩), ⟨ψ ⟨x, hxK⟩, fun h => ?_, rfl⟩, by simp⟩
        obtain ⟨k, hk, hkk⟩ := h
        rw [ψ.injective hkk] at hk; exact hxC hk
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨(ψ.symm y).2, fun h => hy ⟨ψ.symm y, h, by simp⟩⟩
    -- a point of `V` on the midset
    obtain ⟨m, hmV, hmK⟩ := exists_mem_midset_of_joinedIn (hV.joinedIn v (heV ⟨_, rfl⟩) w
      (heV ⟨_, rfl⟩))
    refine ⟨m, hmV, (hKC.joinedIn z ⟨hzK, hz⟩ m ⟨hmK, hVC m hmV⟩).mono fun x hx => hx.2⟩
  obtain ⟨x₀, hx₀⟩ := hV.nonempty
  refine ⟨x₀, hVC x₀ hx₀, fun y hy => ?_⟩
  obtain ⟨m, hmV, hym⟩ := key y hy
  exact ((hV.joinedIn x₀ hx₀ m hmV).mono fun x hx => hVC x hx).trans hym.symm

end SphereMidsets
