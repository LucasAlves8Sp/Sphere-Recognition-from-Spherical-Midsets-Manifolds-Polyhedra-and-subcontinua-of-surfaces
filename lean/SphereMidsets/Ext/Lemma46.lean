module

public import SphereMidsets.Ext.Lemma45
public import SphereMidsets.Ext.Lemma71
public import SphereMidsets.Classical.PeanoLPC
public import SphereMidsets.Classical.ArcParam

/-!
# Lemma 4.6: no separation by two points (circle midsets)
-/

@[expose] public section

noncomputable section

open Set Topology

namespace SphereMidsets

universe u

variable {X : Type*} [MetricSpace X]

/-- A subset of `X` homeomorphic to the circle, minus at most one point, is preconnected. -/
theorem isPreconnected_circle_diff {K F : Set X} (ψ : K ≃ₜ Circ) (hF : (F ∩ K).encard ≤ 1) :
    IsPreconnected (K \ F) := by
  rcases encard_le_one_iff_eq.1 hF with h | ⟨p, hp⟩
  · have : K \ F = K := by
      ext x; constructor
      · exact fun h => h.1
      · intro hx; exact ⟨hx, fun hxF => (h ▸ (⟨hxF, hx⟩ : x ∈ F ∩ K) : x ∈ (∅ : Set X))⟩
    rw [this]
    have := isPreconnected_range (continuous_subtype_val.comp ψ.symm.continuous)
    convert this using 1
    ext y; constructor
    · intro hy; exact ⟨ψ ⟨y, hy⟩, by simp⟩
    · rintro ⟨w, rfl⟩; exact (ψ.symm w).2
  · have hpK : p ∈ K := (hp ▸ mem_singleton p : p ∈ F ∩ K).2
    have hne : ({ψ ⟨p, hpK⟩} : Set Circ) ≠ univ := by
      intro hu
      have h0 : ((0 : ℝ) : Circ) ∈ ({ψ ⟨p, hpK⟩} : Set Circ) := hu ▸ mem_univ _
      have hπ : ((Real.pi : ℝ) : Circ) ∈ ({ψ ⟨p, hpK⟩} : Set Circ) := hu ▸ mem_univ _
      have hπ' : ((Real.pi : ℝ) : Circ) ∈ ((↑) : ℝ → Circ) '' Ioo 0 (0 + 2 * Real.pi) :=
        ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩
      rw [CircleTop.image_coe_Ioo] at hπ'
      exact hπ' ((mem_singleton_iff.1 hπ).trans (mem_singleton_iff.1 h0).symm)
    have hpc := CircleTop.isPathConnected_compl isClosed_singleton isPreconnected_singleton
      (singleton_nonempty _) hne
    have := ((hpc.image ψ.symm.continuous).image continuous_subtype_val).isConnected.isPreconnected
    convert this using 1
    ext x; constructor
    · rintro ⟨hxK, hxF⟩
      refine ⟨ψ.symm (ψ ⟨x, hxK⟩), ⟨ψ ⟨x, hxK⟩, fun h => hxF ?_, rfl⟩, by simp⟩
      have := ψ.injective (mem_singleton_iff.1 h)
      have hxp : x = p := congrArg Subtype.val this
      exact (hp ▸ (show p ∈ ({p} : Set X) from rfl) : p ∈ F ∩ K).1 |> fun h => hxp ▸ h
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨(ψ.symm y).2, fun hF' => hy ?_⟩
      have : ((ψ.symm y : K) : X) ∈ F ∩ K := ⟨hF', (ψ.symm y).2⟩
      rw [hp, mem_singleton_iff] at this
      rw [mem_singleton_iff, ← ψ.apply_symm_apply y]
      congr 1; exact Subtype.ext this

/-- Two distinct points `p, q` of a circle `K ⊆ X` cut it into two preconnected arcs, each of
which meets the midset `M(p, q)`. -/
theorem circle_two_arcs {K : Set X} (ψ : K ≃ₜ Circ) {p q : X} (hp : p ∈ K) (hq : q ∈ K)
    (hpq : p ≠ q) : ∃ T₁ T₂ : Set X, IsPreconnected T₁ ∧ IsPreconnected T₂ ∧
      T₁ ∪ T₂ = K \ {p, q} ∧ (T₁ ∩ midset p q).Nonempty ∧ (T₂ ∩ midset p q).Nonempty := by
  have hψ : ψ ⟨p, hp⟩ ≠ ψ ⟨q, hq⟩ := fun h => hpq (congrArg Subtype.val (ψ.injective h))
  obtain ⟨S₁, S₂, γ₁, γ₂, h1, h2, -, h12, hγ₁, hγ₂⟩ := CircleTop.two_arcs hψ
  let T : Set Circ → Set X := fun S => Subtype.val '' (ψ.symm '' S)
  have hT : ∀ S, IsPreconnected S → IsPreconnected (T S) := fun S hS =>
    (hS.image _ ψ.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  have hcross : ∀ (S : Set Circ) (γ : Path (ψ ⟨p, hp⟩) (ψ ⟨q, hq⟩)),
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → γ t ∈ S) → (T S ∩ midset p q).Nonempty := by
    intro S γ hγ
    let f : unitInterval → ℝ := fun t => cmp p q ((ψ.symm (γ t) : K) : X)
    have hf : Continuous f :=
      (continuous_cmp p q).comp (continuous_subtype_val.comp (ψ.symm.continuous.comp γ.continuous))
    have hf0 : f 0 = -dist p q := by simp [f, cmp_left]
    have hf1 : f 1 = dist p q := by simp [f, cmp_right]
    have hd := dist_pos.2 hpq
    have hmem : (0 : ℝ) ∈ Icc (f 0) (f 1) := ⟨by rw [hf0]; linarith, by rw [hf1]; linarith⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf hmem
    have ht0 : t ≠ 0 := by rintro rfl; rw [hf0] at ht; linarith
    have ht1 : t ≠ 1 := by rintro rfl; rw [hf1] at ht; linarith
    have htI : (t : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
        lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩
    exact ⟨_, ⟨ψ.symm (γ t), ⟨γ t, hγ t htI, rfl⟩, rfl⟩, mem_midset.2 ht⟩
  refine ⟨T S₁, T S₂, hT _ h1, hT _ h2, ?_, hcross S₁ γ₁ hγ₁, hcross S₂ γ₂ hγ₂⟩
  ext x
  constructor
  · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩) <;>
    · refine ⟨(ψ.symm y).2, fun hx => ?_⟩
      have hy' : y ∈ ({ψ ⟨p, hp⟩, ψ ⟨q, hq⟩} : Set Circ)ᶜ := h12 ▸ (by simp [hy])
      apply hy'
      rcases hx with hx | hx
      · left; rw [← ψ.apply_symm_apply y]; congr 1; exact Subtype.ext hx
      · right; rw [← ψ.apply_symm_apply y]; congr 1; exact Subtype.ext hx
  · rintro ⟨hxK, hx⟩
    have : ψ ⟨x, hxK⟩ ∈ ({ψ ⟨p, hp⟩, ψ ⟨q, hq⟩} : Set Circ)ᶜ := by
      rintro (h | h)
      · exact hx (Or.inl (congrArg Subtype.val (ψ.injective h)))
      · exact hx (Or.inr (congrArg Subtype.val (ψ.injective h)))
    rw [← h12] at this
    rcases this with h | h
    · exact Or.inl ⟨_, ⟨_, h, rfl⟩, by simp⟩
    · exact Or.inr ⟨_, ⟨_, h, rfl⟩, by simp⟩

/-- In a nontrivial connected T₁ space no point is isolated. -/
theorem not_isOpen_singleton_of_connected {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [ConnectedSpace Y] [Nontrivial Y] (y : Y) : ¬ IsOpen ({y} : Set Y) := by
  intro h
  have := (isClopen_iff.1 ⟨isClosed_singleton, h⟩).resolve_left (singleton_nonempty y).ne_empty
  obtain ⟨z, hz⟩ := exists_ne y
  exact hz (mem_singleton_iff.1 (this ▸ mem_univ z))

variable [CompactSpace X]

/-- **Lemma 4.6, Step 1.** For circle midsets with `X` locally connected: if `V` is a nonempty
connected open set and `z` any point, then `d(z, ·)` is not injective on `V`. -/
theorem exists_pair_midset_of_open [Nontrivial X] [LocallyConnectedSpace X]
    (hX : HasSphericalMidsets X 2) {V : Set X} (hVo : IsOpen V) (hVc : IsConnected V) (z : X) :
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ z ∈ midset a b := by
  have := hX.connectedSpace le_rfl
  have : LocallyPathConnectedSpace X := Peano.locallyPathConnectedSpace_of_compact_metric
  have hVpc : IsPathConnected V := (hVo.isConnected_iff_isPathConnected).1 hVc
  obtain ⟨a₀, ha₀⟩ := hVc.nonempty
  obtain ⟨a₁, ha₁, h01⟩ : ∃ a₁ ∈ V, a₁ ≠ a₀ := by
    by_contra h
    push Not at h
    have : V = {a₀} := Subset.antisymm (fun x hx => h x hx) (singleton_subset_iff.2 ha₀)
    exact not_isOpen_singleton_of_connected a₀ (this ▸ hVo)
  by_contra hinj
  push Not at hinj
  have hinj' : ∀ a ∈ V, ∀ b ∈ V, dist z a = dist z b → a = b := fun a ha b hb h => by
    by_contra hab; exact hinj a ha b hb hab h
  obtain ⟨γ, hγ⟩ := hVpc.joinedIn a₀ ha₀ a₁ ha₁
  obtain ⟨f, hf, hf0, hf1, hfr⟩ := Arc.exists_arc γ h01.symm
  have hfV : ∀ t, f t ∈ V := fun t => by
    obtain ⟨s, hs⟩ := hfr ⟨t, rfl⟩; rw [← hs]; exact hγ s
  set h : unitInterval → ℝ := fun t => dist z (f t)
  have hhc : Continuous h := continuous_const.dist hf.continuous
  have hhi : Function.Injective h := fun t t' htt => hf.injective (hinj' _ (hfV t) _ (hfV t') htt)
  set r₁ := min (h 0) (h 1)
  set r₂ := max (h 0) (h 1)
  have hbetween : ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → h t ∈ Ioo r₁ r₂ := by
    intro t ht0 ht1
    have h0t : (0 : unitInterval) < t := ht0
    have ht1' : t < (1 : unitInterval) := ht1
    rcases hhc.strictMono_of_inj_boundedOrder' hhi with hm | hm
    · have a1 := hm h0t; have a2 := hm ht1'
      exact ⟨lt_of_le_of_lt (min_le_left _ _) a1, lt_of_lt_of_le a2 (le_max_right _ _)⟩
    · have a1 := hm h0t; have a2 := hm ht1'
      exact ⟨lt_of_le_of_lt (min_le_right _ _) a2, lt_of_lt_of_le a1 (le_max_left _ _)⟩
  set Y := V ∩ (fun y => dist z y) ⁻¹' Ioo r₁ r₂
  have hYo : IsOpen Y := hVo.inter (isOpen_Ioo.preimage (continuous_const.dist continuous_id))
  set g : ℝ → X := fun s => f (Set.projIcc 0 1 zero_le_one s)
  have hgc : Continuous g := hf.continuous.comp continuous_projIcc
  have hgY : g '' Ioo 0 1 ⊆ Y := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hfV _, hbetween _ ?_ ?_⟩
    · rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self hs)]; exact hs.1
    · rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self hs)]; exact hs.2
  have hgpre : IsPreconnected (g '' Ioo 0 1) := isPreconnected_Ioo.image _ hgc.continuousOn
  have hhalf : g (1 / 2) ∈ g '' Ioo 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  set W := connectedComponentIn Y (g (1 / 2))
  have hWo : IsOpen W := hYo.connectedComponentIn
  have hWsub : g '' Ioo 0 1 ⊆ W := hgpre.subset_connectedComponentIn hhalf hgY
  have hWY : W ⊆ Y := connectedComponentIn_subset _ _
  have hq1 : g (1 / 4) ∈ W := hWsub ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hq3 : g (3 / 4) ∈ W := hWsub ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hq13 : g (1 / 4) ≠ g (3 / 4) := by
    intro heq
    have := congrArg Subtype.val (hf.injective heq)
    rw [Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩,
      Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩] at this
    norm_num at this
  refine no_open_injective (n := 2) le_rfl hX invarianceOfDomain_one hWo
    isPreconnected_connectedComponentIn hq1 hq3 hq13
    (fun w => euclideanOneHomeomorph.symm (dist z (w : X)))
    (euclideanOneHomeomorph.symm.continuous.comp
      (continuous_const.dist continuous_subtype_val)) ?_
  intro w w' hww
  have := euclideanOneHomeomorph.symm.injective hww
  exact Subtype.ext (hinj' _ (hWY w.2).1 _ (hWY w'.2).1 this)

/-- **Lemma 4.6.** Let `X` be a nondegenerate compact metric space with circle midsets which is
locally connected (the paper obtains this from Loveland's theorem, §2.3). No set of at most two
points disconnects `X`. -/
theorem lemma_4_6 [Nontrivial X] [LocallyConnectedSpace X] (hX : HasSphericalMidsets X 2)
    {E : Set X} (hE : E.encard ≤ 2) : IsPreconnected Eᶜ := by
  have := hX.connectedSpace le_rfl
  have hEc : IsClosed E := (finite_of_encard_le_coe hE).isClosed
  intro u v hu hv hsub hu' hv'
  by_contra hne
  set A := Eᶜ ∩ u
  set B := Eᶜ ∩ v
  have hA : IsOpen A := hEc.isOpen_compl.inter hu
  have hB : IsOpen B := hEc.isOpen_compl.inter hv
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB; exact hne ⟨x, hxA.1, hxA.2, hxB.2⟩
  have hcov : Eᶜ ⊆ A ∪ B := fun x hx => (hsub hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  -- a connected open set in `A` and an observer in `B`
  obtain ⟨a₀, ha₀⟩ := hu'
  obtain ⟨z, hz⟩ := hv'
  set V := connectedComponentIn A a₀
  have hVo : IsOpen V := hA.connectedComponentIn
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.2 ha₀
  have hVA : V ⊆ A := connectedComponentIn_subset _ _
  obtain ⟨a, haV, b, hbV, hab, hzK⟩ := exists_pair_midset_of_open hX hVo hVc z
  have : LocallyPathConnectedSpace X := Peano.locallyPathConnectedSpace_of_compact_metric
  obtain ⟨kA, hkAV, hkAK⟩ := exists_mem_midset_of_joinedIn
    (((hVo.isConnected_iff_isPathConnected).1 hVc).joinedIn a haV b hbV)
  set K := midset a b
  obtain ⟨φ⟩ := hX a b hab
  set ψ := φ.trans sphereTwoHomeomorph
  have hzB : z ∈ B := ⟨hz.1, hz.2⟩
  have hkA : kA ∈ A := hVA hkAV
  -- a preconnected subset of `Eᶜ` cannot meet both `A` and `B`
  have hsplit : ∀ T : Set X, IsPreconnected T → T ⊆ Eᶜ → ∀ x ∈ T, ∀ y ∈ T, x ∈ A → y ∈ B →
      False := by
    intro T hT hTE x hx y hy hxA hyB
    rcases hT.subset_or_subset hA hB hAB (hTE.trans hcov) with h | h
    · exact hAB.ne_of_mem (h hy) hyB rfl
    · exact hAB.ne_of_mem hxA (h hx) rfl
  by_cases hEK : (E ∩ K).encard ≤ 1
  · exact hsplit (K \ E) (isPreconnected_circle_diff ψ hEK) (fun x hx => hx.2) kA
      ⟨hkAK, hkA.1⟩ z ⟨hzK, hzB.1⟩ hkA hzB
  · -- `E = {p, q}` with `p, q` on the circle `K`
    have h2 : (E ∩ K).encard = 2 := le_antisymm ((encard_le_encard inter_subset_left).trans hE)
      (by
        by_contra h; push Not at h
        exact hEK ((ENat.lt_add_one_iff (by decide)).1 (by rwa [one_add_one_eq_two])))
    obtain ⟨p, q, hpq, hEKpq⟩ := encard_eq_two.1 h2
    have hpK : p ∈ K := (hEKpq ▸ (mem_insert p {q}) : p ∈ E ∩ K).2
    have hqK : q ∈ K := (hEKpq ▸ (mem_insert_of_mem p rfl) : q ∈ E ∩ K).2
    have hpE : p ∈ E := (hEKpq ▸ (mem_insert p {q}) : p ∈ E ∩ K).1
    have hqE : q ∈ E := (hEKpq ▸ (mem_insert_of_mem p rfl) : q ∈ E ∩ K).1
    have hE2 : E = {p, q} := by
      refine ((toFinite _).eq_of_subset_of_encard_le
        (insert_subset_iff.2 ⟨hpE, singleton_subset_iff.2 hqE⟩) ?_).symm
      rw [← hEKpq, h2]; exact hE
    obtain ⟨T₁, T₂, hT₁, hT₂, hT, ⟨m₁, hm₁T, hm₁M⟩, ⟨m₂, hm₂T, hm₂M⟩⟩ :=
      circle_two_arcs ψ hpK hqK hpq
    have hTE : ∀ x ∈ T₁ ∪ T₂, x ∈ Eᶜ := by
      intro x hx; rw [hT] at hx; rw [hE2]; exact hx.2
    have hside : ∀ T : Set X, IsPreconnected T → T ⊆ T₁ ∪ T₂ → T ⊆ A ∨ T ⊆ B := fun T hT hT' =>
      hT.subset_or_subset hA hB hAB fun x hx => hcov (hTE x (hT' hx))
    -- `z` and `kA` lie on the arcs
    have hzT : z ∈ T₁ ∪ T₂ := by
      rw [hT]; exact ⟨hzK, fun h => (hE2 ▸ hzB.1 : z ∉ ({p, q} : Set X)) h⟩
    have hkT : kA ∈ T₁ ∪ T₂ := by
      rw [hT]; exact ⟨hkAK, fun h => (hE2 ▸ hkA.1 : kA ∉ ({p, q} : Set X)) h⟩
    -- the midset of `p` and `q` meets `A` and `B`
    have hMpq : IsPreconnected (midset p q) := by
      obtain ⟨φ'⟩ := hX p q hpq
      have := isPreconnected_range (continuous_subtype_val.comp
        (φ'.trans sphereTwoHomeomorph).symm.continuous)
      convert this using 1
      ext y; constructor
      · intro hy; exact ⟨(φ'.trans sphereTwoHomeomorph) ⟨y, hy⟩, by simp⟩
      · rintro ⟨w, rfl⟩; exact ((φ'.trans sphereTwoHomeomorph).symm w).2
    have hME : midset p q ⊆ Eᶜ := by
      intro x hx hxE; rw [hE2] at hxE
      rcases hxE with rfl | rfl
      · exact left_notMem_midset hpq hx
      · exact right_notMem_midset hpq hx
    have h1 := hside T₁ hT₁ subset_union_left
    have h2' := hside T₂ hT₂ subset_union_right
    have hm₁ : m₁ ∈ T₁ ∪ T₂ := Or.inl hm₁T
    rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
    · -- both arcs in `A`: `z` cannot be on them
      rcases hzT with h | h
      · exact hAB.ne_of_mem (h1 h) hzB rfl
      · exact hAB.ne_of_mem (h2' h) hzB rfl
    · exact hsplit _ hMpq hME m₁ hm₁M m₂ hm₂M (h1 hm₁T) (h2' hm₂T)
    · exact hsplit _ hMpq hME m₂ hm₂M m₁ hm₁M (h2' hm₂T) (h1 hm₁T)
    · rcases hkT with h | h
      · exact hAB.ne_of_mem hkA (h1 h) rfl
      · exact hAB.ne_of_mem hkA (h2' h) rfl

/-- **Lemma 4.6**, with local connectedness supplied by Loveland's theorem. -/
theorem lemma_4_6' {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) (hLov : LovelandLocallyConnected.{u}) {E : Set X}
    (hE : E.encard ≤ 2) : IsPreconnected Eᶜ := by
  have := hLov X 2 le_rfl inferInstance hX
  exact lemma_4_6 hX hE

end SphereMidsets
