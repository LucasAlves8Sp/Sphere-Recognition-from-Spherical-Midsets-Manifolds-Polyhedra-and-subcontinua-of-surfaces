module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Elementary topology of the circle

`AddCircle p` (`p > 0`) as a model circle: removing a point leaves an open interval; the
complement of a proper closed connected subset is path connected; two distinct points cut the
circle into two open arcs; continuous injective maps on open subsets of `ℝ` are open.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

namespace CircleTop

variable {p : ℝ} [hp : Fact (0 < p)]

local notation "𝕋" => AddCircle p

theorem coe_injOn_Ioo (a : ℝ) : InjOn ((↑) : ℝ → 𝕋) (Ioo a (a + p)) := fun _ hx _ hy h =>
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩).1 h

theorem coe_injOn_Ico (a : ℝ) : InjOn ((↑) : ℝ → 𝕋) (Ico a (a + p)) := fun _ hx _ hy h =>
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) hx hy).1 h

theorem coe_surj_Ico (a : ℝ) (z : 𝕋) : ∃ x ∈ Ico a (a + p), (x : 𝕋) = z :=
  ⟨(AddCircle.equivIco p a z : ℝ), (AddCircle.equivIco p a z).2,
    by rw [AddCircle.coe_equivIco]⟩

theorem image_coe_Ioo (a : ℝ) : ((↑) : ℝ → 𝕋) '' Ioo a (a + p) = {(a : 𝕋)}ᶜ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    have := coe_injOn_Ico a ⟨hx.1.le, hx.2⟩ ⟨le_rfl, by linarith [hp.out]⟩ h
    exact absurd this (ne_of_gt hx.1)
  · intro hz
    obtain ⟨x, hx, rfl⟩ := coe_surj_Ico a z
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => hz (by rw [h]; rfl), hx.2⟩, rfl⟩

omit hp in
theorem isOpenMap_coe : IsOpenMap ((↑) : ℝ → 𝕋) := QuotientAddGroup.isOpenMap_coe

omit hp in
theorem continuous_coe : Continuous ((↑) : ℝ → 𝕋) := AddCircle.continuous_mk' p

/-- The complement of a nonempty proper closed preconnected subset of the circle is path
connected. -/
theorem isPathConnected_compl {C : Set 𝕋} (hC : IsClosed C) (hCc : IsPreconnected C)
    (hne : C.Nonempty) (hproper : C ≠ univ) : IsPathConnected Cᶜ := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ C := by
    by_contra h; push Not at h; exact hproper (eq_univ_of_forall h)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hpp := hp.out
  set C' : Set ℝ := Ioo a (a + p) ∩ (↑) ⁻¹' C
  have himg : ((↑) : ℝ → 𝕋) '' C' = C := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun c hc => ?_
    have : c ∈ ((↑) : ℝ → 𝕋) '' Ioo a (a + p) := by
      rw [image_coe_Ioo]; exact fun h => hz (h ▸ hc)
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, ⟨hx, hc⟩, rfl⟩
  have hC'eq : C' = Icc a (a + p) ∩ (↑) ⁻¹' C := by
    ext x
    simp only [C', mem_inter_iff, mem_Ioo, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.le, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩, h3⟩
      · rintro rfl; exact hz h3
      · rintro rfl; rw [AddCircle.coe_add_period] at h3; exact hz h3
  have hC'c : IsCompact C' := by
    rw [hC'eq]; exact isCompact_Icc.inter_right (hC.preimage continuous_coe)
  have hC'ne : C'.Nonempty := by
    obtain ⟨c, hc⟩ := hne; rw [← himg] at hc; obtain ⟨x, hx, -⟩ := hc; exact ⟨x, hx⟩
  -- `C'` is preconnected
  let j : Ioo a (a + p) → 𝕋 := fun x => (x : 𝕋)
  have hjinj : Function.Injective j := fun x y h => Subtype.ext (coe_injOn_Ioo a x.2 y.2 h)
  have hjopen : IsOpenMap j := isOpenMap_coe.comp isOpen_Ioo.isOpenMap_subtype_val
  have hrange : C ⊆ range j := fun c hc => by
    rw [← himg] at hc; obtain ⟨x, hx, rfl⟩ := hc; exact ⟨⟨x, hx.1⟩, rfl⟩
  have hpre := hCc.preimage_of_isOpenMap hjinj hjopen hrange
  have hC'p : IsPreconnected C' := by
    have := hpre.image Subtype.val continuous_subtype_val.continuousOn
    convert this using 1
    ext x; constructor
    · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  set α := sInf C'
  set β := sSup C'
  have hα := hC'c.sInf_mem hC'ne
  have hβ := hC'c.sSup_mem hC'ne
  have hbdd : BddBelow C' := hC'c.bddBelow
  have hbdd' : BddAbove C' := hC'c.bddAbove
  have hC'Icc : C' = Icc α β := Subset.antisymm
    (fun x hx => ⟨csInf_le hbdd hx, le_csSup hbdd' hx⟩) (hC'p.Icc_subset hα hβ)
  have haα : a < α := hα.1.1
  have hαβ : α ≤ β := le_csSup hbdd' hα
  have hβp : β < a + p := hβ.1.2
  have hcompl : Cᶜ = ((↑) : ℝ → 𝕋) '' Ioo β (α + p) := by
    ext w
    constructor
    · intro hw
      by_cases hwa : w = (a : 𝕋)
      · exact ⟨a + p, ⟨by linarith, by linarith⟩, by rw [hwa, AddCircle.coe_add_period]⟩
      · have : w ∈ ((↑) : ℝ → 𝕋) '' Ioo a (a + p) := by rw [image_coe_Ioo]; exact hwa
        obtain ⟨y, hy, rfl⟩ := this
        have hyC : y ∉ Icc α β := fun h => hw (by rw [← hC'Icc] at h; exact h.2)
        rcases not_and_or.1 hyC with h | h
        · refine ⟨y + p, ⟨by linarith [hy.1], by linarith [not_le.1 h]⟩, ?_⟩
          rw [AddCircle.coe_add_period]
        · exact ⟨y, ⟨not_le.1 h, by linarith [hy.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ hxC
      rw [← himg] at hxC
      obtain ⟨y, hy, hyx⟩ := hxC
      have hyI : y ∈ Icc α β := hC'Icc ▸ hy
      by_cases hxp : x < a + p
      · have := coe_injOn_Ioo a hy.1 ⟨by linarith [hx.1], hxp⟩ hyx
        linarith [hx.1, hyI.2]
      · have hxp' : ((x - p : ℝ) : 𝕋) = (x : 𝕋) := by
          rw [← AddCircle.coe_add_period, sub_add_cancel]
        rcases eq_or_lt_of_le (show a ≤ x - p by linarith) with h | h
        · apply hz; rw [h, hxp', ← hyx]; exact hy.2
        · have := coe_injOn_Ioo a hy.1 ⟨h, by linarith [hx.2]⟩ (hyx.trans hxp'.symm)
          linarith [hx.2, hyI.1]
  rw [hcompl]
  exact ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by linarith))).image
    continuous_coe

/-- Two distinct points cut the circle into two disjoint preconnected open arcs, each traversed
(in its interior) by a path from one point to the other. -/
theorem two_arcs {P Q : 𝕋} (hPQ : P ≠ Q) :
    ∃ (S₁ S₂ : Set 𝕋) (γ₁ γ₂ : Path P Q), IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = {P, Q}ᶜ ∧
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → γ₁ t ∈ S₁) ∧
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → γ₂ t ∈ S₂) := by
  have hpp := hp.out
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective P
  obtain ⟨b, hb, rfl⟩ := coe_surj_Ico (p := p) a Q
  have hab : a < b := lt_of_le_of_ne hb.1 fun h => hPQ (by rw [h])
  have hbI : b ∈ Ioo a (a + p) := ⟨hab, hb.2⟩
  let γ₁ : Path (a : 𝕋) (b : 𝕋) :=
    { toFun := fun t => ((a + (t : ℝ) * (b - a) : ℝ) : 𝕋)
      continuous_toFun := continuous_coe.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let γ₂ : Path (a : 𝕋) (b : 𝕋) :=
    { toFun := fun t => ((a + p - (t : ℝ) * (a + p - b) : ℝ) : 𝕋)
      continuous_toFun := continuous_coe.comp (by fun_prop)
      source' := by simp [AddCircle.coe_add_period]
      target' := by simp }
  refine ⟨(↑) '' Ioo a b, (↑) '' Ioo b (a + p), γ₁, γ₂,
    isPreconnected_Ioo.image _ continuous_coe.continuousOn,
    isPreconnected_Ioo.image _ continuous_coe.continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := coe_injOn_Ioo a ⟨hy.1.trans' hab, hy.2⟩ ⟨hx.1, hx.2.trans hb.2⟩ hxy
    linarith [hx.2, hy.1]
  · ext w
    simp only [mem_union, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · have hxI : x ∈ Ioo a (a + p) := ⟨hx.1, hx.2.trans hb.2⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : (x : 𝕋) ∈ (↑) '' Ioo a (a + p) := ⟨x, hxI, rfl⟩
          rw [image_coe_Ioo] at this; exact this h
        · exact absurd (coe_injOn_Ioo a hxI hbI h) (ne_of_lt hx.2)
      · have hxI : x ∈ Ioo a (a + p) := ⟨hab.trans hx.1, hx.2⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : (x : 𝕋) ∈ (↑) '' Ioo a (a + p) := ⟨x, hxI, rfl⟩
          rw [image_coe_Ioo] at this; exact this h
        · exact absurd (coe_injOn_Ioo a hxI hbI h) (ne_of_gt hx.1)
    · rintro ⟨h1, h2⟩
      have : w ∈ (↑) '' Ioo a (a + p) := by rw [image_coe_Ioo]; exact h1
      obtain ⟨y, hy, rfl⟩ := this
      rcases lt_trichotomy y b with h | h | h
      · exact Or.inl ⟨y, ⟨hy.1, h⟩, rfl⟩
      · exact absurd (by rw [h]) h2
      · exact Or.inr ⟨y, ⟨h, hy.2⟩, rfl⟩
  · intro t ht
    refine ⟨a + (t : ℝ) * (b - a), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  · intro t ht
    refine ⟨a + p - (t : ℝ) * (a + p - b), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [ht.2, hb.2]
    · nlinarith [ht.1, hb.2]

end CircleTop

/-- **Invariance of domain in dimension one.** A continuous map injective on an open subset of
`ℝ` maps it onto an open set. -/
theorem isOpen_image_of_injOn_real {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun y hy => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hlt : x - ε / 2 < x + ε / 2 := by linarith
  have hfc : ContinuousOn f (Icc (x - ε / 2) (x + ε / 2)) := hf.mono hsub
  have hfi : InjOn f (Icc (x - ε / 2) (x + ε / 2)) := hinj.mono hsub
  have hxI : x ∈ Ioo (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  rcases hfc.strictMonoOn_of_injOn_Icc' hlt.le hfi with hmono | hanti
  · have h1 : f (x - ε / 2) < f x := hmono ⟨le_rfl, hlt.le⟩ (Ioo_subset_Icc_self hxI) hxI.1
    have h2 : f x < f (x + ε / 2) := hmono (Ioo_subset_Icc_self hxI) ⟨hlt.le, le_rfl⟩ hxI.2
    refine Filter.mem_of_superset (Ioo_mem_nhds h1 h2) fun y hy => ?_
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hlt.le hfc (Ioo_subset_Icc_self hy)
    exact ⟨c, hsub hc, hcy⟩
  · have h1 : f x < f (x - ε / 2) := hanti ⟨le_rfl, hlt.le⟩ (Ioo_subset_Icc_self hxI) hxI.1
    have h2 : f (x + ε / 2) < f x := hanti (Ioo_subset_Icc_self hxI) ⟨hlt.le, le_rfl⟩ hxI.2
    refine Filter.mem_of_superset (Ioo_mem_nhds h2 h1) fun y hy => ?_
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hlt.le hfc (Ioo_subset_Icc_self hy)
    exact ⟨c, hsub hc, hcy⟩

end SphereMidsets
