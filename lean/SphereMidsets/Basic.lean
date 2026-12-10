module

public import SphereMidsets.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Connected.Basic

/-!
# Comparison functions and their stability (paper, §3)

Lemma 3.1: `|f_{(a,b)}(x) − f_{(a',b')}(x)| ≤ d(a,a') + d(b,b')`, and the resulting upper
semicontinuity of midsets and closed sides. Also the grid lemma (Lemma 7.3).
-/

@[expose] public section

open Set Topology Metric

namespace SphereMidsets

section Basic

variable {X : Type*} [MetricSpace X]

theorem continuous_cmp (a b : X) : Continuous (cmp a b) :=
  (continuous_id.dist continuous_const).sub (continuous_id.dist continuous_const)

theorem mem_midset {a b x : X} : x ∈ midset a b ↔ cmp a b x = 0 := by
  simp [midset, cmp, sub_eq_zero]

theorem midset_eq (a b : X) : midset a b = cmp a b ⁻¹' {0} := by
  ext x; simp [mem_midset]

theorem isClosed_midset (a b : X) : IsClosed (midset a b) := by
  rw [midset_eq]; exact isClosed_singleton.preimage (continuous_cmp a b)

theorem isClosed_closedSideNeg (a b : X) : IsClosed (closedSideNeg a b) :=
  isClosed_le (continuous_cmp a b) continuous_const

theorem isClosed_closedSidePos (a b : X) : IsClosed (closedSidePos a b) :=
  isClosed_le continuous_const (continuous_cmp a b)

theorem isOpen_openSideNeg (a b : X) : IsOpen (openSideNeg a b) :=
  isOpen_lt (continuous_cmp a b) continuous_const

theorem isOpen_openSidePos (a b : X) : IsOpen (openSidePos a b) :=
  isOpen_lt continuous_const (continuous_cmp a b)

theorem cmp_left (a b : X) : cmp a b a = -dist a b := by simp [cmp, dist_comm]

theorem cmp_right (a b : X) : cmp a b b = dist a b := by simp [cmp, dist_comm]

theorem cmp_swap (a b x : X) : cmp b a x = -cmp a b x := by simp [cmp]

theorem left_mem_openSideNeg {a b : X} (h : a ≠ b) : a ∈ openSideNeg a b := by
  simp [openSideNeg, cmp_left, dist_pos.2 h]

theorem right_mem_openSidePos {a b : X} (h : a ≠ b) : b ∈ openSidePos a b := by
  simp [openSidePos, cmp_right, dist_pos.2 h]

theorem left_notMem_midset {a b : X} (h : a ≠ b) : a ∉ midset a b := by
  rw [mem_midset, cmp_left]; simpa using h

theorem right_notMem_midset {a b : X} (h : a ≠ b) : b ∉ midset a b := by
  rw [mem_midset, cmp_right]; simpa using h

theorem midset_comm (a b : X) : midset a b = midset b a := by
  ext x; simp [midset, eq_comm]

theorem closedSideNeg_swap (a b : X) : closedSideNeg b a = closedSidePos a b := by
  ext x; show cmp b a x ≤ 0 ↔ 0 ≤ cmp a b x; rw [cmp_swap]; constructor <;> intro h <;> linarith

theorem closedSidePos_swap (a b : X) : closedSidePos b a = closedSideNeg a b := by
  ext x; show 0 ≤ cmp b a x ↔ cmp a b x ≤ 0; rw [cmp_swap]; constructor <;> intro h <;> linarith

theorem openSideNeg_swap (a b : X) : openSideNeg b a = openSidePos a b := by
  ext x; show cmp b a x < 0 ↔ 0 < cmp a b x; rw [cmp_swap]; constructor <;> intro h <;> linarith

theorem openSidePos_swap (a b : X) : openSidePos b a = openSideNeg a b := by
  ext x; show 0 < cmp b a x ↔ cmp a b x < 0; rw [cmp_swap]; constructor <;> intro h <;> linarith

theorem closedSideNeg_union_closedSidePos (a b : X) :
    closedSideNeg a b ∪ closedSidePos a b = univ := by
  ext x; simp only [closedSideNeg, closedSidePos, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

theorem closedSideNeg_inter_closedSidePos (a b : X) :
    closedSideNeg a b ∩ closedSidePos a b = midset a b := by
  ext x; simp only [closedSideNeg, closedSidePos, mem_inter_iff, mem_ofPred_eq, mem_midset]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩

theorem midset_subset_closedSideNeg (a b : X) : midset a b ⊆ closedSideNeg a b := by
  rw [← closedSideNeg_inter_closedSidePos]; exact inter_subset_left

theorem midset_subset_closedSidePos (a b : X) : midset a b ⊆ closedSidePos a b := by
  rw [← closedSideNeg_inter_closedSidePos]; exact inter_subset_right

theorem left_notMem_closedSidePos {a b : X} (h : a ≠ b) : a ∉ closedSidePos a b := by
  simpa [closedSidePos, cmp_left] using h

theorem right_notMem_closedSideNeg {a b : X} (h : a ≠ b) : b ∉ closedSideNeg a b := by
  simpa [closedSideNeg, cmp_right] using h

theorem closedSideNeg_ne_univ {a b : X} (h : a ≠ b) : closedSideNeg a b ≠ univ := fun he =>
  right_notMem_closedSideNeg h (he ▸ mem_univ b)

theorem closedSidePos_ne_univ {a b : X} (h : a ≠ b) : closedSidePos a b ≠ univ := fun he =>
  left_notMem_closedSidePos h (he ▸ mem_univ a)

theorem closedSideNeg_eq_compl_openSidePos (a b : X) :
    closedSideNeg a b = (openSidePos a b)ᶜ := by
  ext x; simp [closedSideNeg, openSidePos]

theorem closedSidePos_eq_compl_openSideNeg (a b : X) :
    closedSidePos a b = (openSideNeg a b)ᶜ := by
  ext x; simp [closedSidePos, openSideNeg]

/-- **Lemma 3.1**, the estimate: `‖f_t − f_s‖_∞ ≤ d(a, a') + d(b, b')`. -/
theorem abs_cmp_sub_cmp_le (a b a' b' x : X) :
    |cmp a b x - cmp a' b' x| ≤ dist a a' + dist b b' := by
  unfold cmp
  have := dist_triangle x a a'; have := dist_triangle x a' a; have := dist_triangle x b b'
  have := dist_triangle x b' b; have := dist_comm a a'; have := dist_comm b b'
  rw [abs_le]; constructor <;> linarith

/-- Strict inequalities of `f` on a compact set persist under small motions of the sites. -/
theorem exists_pos_cmp_of_isCompact {C : Set X} (hC : IsCompact C) {a b : X}
    (h : ∀ x ∈ C, 0 < cmp a b x) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → ∀ x ∈ C, 0 < cmp a' b' x := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne (continuous_cmp a b).continuousOn
  refine ⟨cmp a b x₀, h x₀ hx₀, fun a' b' hd x hx => ?_⟩
  have := abs_cmp_sub_cmp_le a b a' b' x
  have hm : cmp a b x₀ ≤ cmp a b x := hmin hx
  rw [abs_le] at this
  linarith [this.2]

/-- Strict negativity of `f` on a compact set persists under small motions of the sites. -/
theorem exists_neg_cmp_of_isCompact {C : Set X} (hC : IsCompact C) {a b : X}
    (h : ∀ x ∈ C, cmp a b x < 0) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → ∀ x ∈ C, cmp a' b' x < 0 := by
  obtain ⟨ε, hε, H⟩ := exists_pos_cmp_of_isCompact (a := b) (b := a) hC
    (fun x hx => by rw [cmp_swap]; linarith [h x hx])
  refine ⟨ε, hε, fun a' b' hd x hx => ?_⟩
  have := H b' a' (by linarith) x hx
  rw [cmp_swap] at this; linarith

variable [CompactSpace X]

/-- **Lemma 3.1**, upper semicontinuity of midsets. -/
theorem midset_subset_of_near {W : Set X} (hW : IsOpen W) {a b : X} (h : midset a b ⊆ W) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → midset a' b' ⊆ W := by
  have hC : IsCompact Wᶜ := hW.isClosed_compl.isCompact
  have hpos : ∀ x ∈ Wᶜ, 0 < |cmp a b x| := fun x hx =>
    abs_pos.2 fun h0 => hx (h (mem_midset.2 h0))
  rcases (Wᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun _ _ _ x _ => by
      by_contra hx; exact (he ▸ (show x ∈ Wᶜ from hx) : x ∈ (∅ : Set X))⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne (continuous_cmp a b).abs.continuousOn
  refine ⟨|cmp a b x₀|, hpos x₀ hx₀, fun a' b' hd x hx => ?_⟩
  by_contra hxW
  have h1 := abs_cmp_sub_cmp_le a b a' b' x
  have h2 : |cmp a b x₀| ≤ |cmp a b x| := hmin hxW
  rw [mem_midset.1 hx, sub_zero] at h1
  linarith

/-- **Lemma 3.1**, upper semicontinuity of the closed side `D⁻`. -/
theorem closedSideNeg_subset_of_near {W : Set X} (hW : IsOpen W) {a b : X}
    (h : closedSideNeg a b ⊆ W) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → closedSideNeg a' b' ⊆ W := by
  obtain ⟨ε, hε, H⟩ := exists_pos_cmp_of_isCompact hW.isClosed_compl.isCompact (a := a) (b := b)
    (fun x hx => by
      by_contra hle; exact hx (h (show cmp a b x ≤ 0 from not_lt.1 hle)))
  refine ⟨ε, hε, fun a' b' hd x hx => ?_⟩
  by_contra hxW
  exact absurd hx (not_le.2 (H a' b' hd x hxW))

/-- **Lemma 3.1**, upper semicontinuity of the closed side `D⁺`. -/
theorem closedSidePos_subset_of_near {W : Set X} (hW : IsOpen W) {a b : X}
    (h : closedSidePos a b ⊆ W) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → closedSidePos a' b' ⊆ W := by
  obtain ⟨ε, hε, H⟩ := exists_neg_cmp_of_isCompact hW.isClosed_compl.isCompact (a := a) (b := b)
    (fun x hx => by
      by_contra hle; exact hx (h (show 0 ≤ cmp a b x from not_lt.1 hle)))
  refine ⟨ε, hε, fun a' b' hd x hx => ?_⟩
  by_contra hxW
  exact absurd hx (not_le.2 (H a' b' hd x hxW))

end Basic

/-- **Lemma 7.3 (grid lemma).** If `U` and `V` are connected and `E ⊆ U`, `F ⊆ V` are proper
subsets, then `(U × V) \ (E × F)` is connected. (The paper assumes `E`, `F` closed; the proof
does not use it.) -/
theorem isConnected_prod_diff_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {U : Set α} {V : Set β} {E : Set α} {F : Set β} (hU : IsConnected U) (hV : IsConnected V)
    (hE : ¬ U ⊆ E) (hF : ¬ V ⊆ F) : IsConnected ((U ×ˢ V) \ (E ×ˢ F)) := by
  obtain ⟨u₀, hu₀U, hu₀E⟩ := not_subset.1 hE
  obtain ⟨v₀, hv₀V, hv₀F⟩ := not_subset.1 hF
  -- rows `{u} × V` with `u ∉ E` and columns `U × {v}` with `v ∉ F`
  let S : Set (α × β) := (⋃ u ∈ U \ E, ({u} ×ˢ V)) ∪ ⋃ v ∈ V \ F, (U ×ˢ {v})
  have hS : S = (U ×ˢ V) \ (E ×ˢ F) := by
    ext ⟨u, v⟩
    simp only [S, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_diff, exists_prop]
    constructor
    · rintro (⟨u', ⟨hu', hu'E⟩, rfl, hv⟩ | ⟨v', ⟨hv', hv'F⟩, hu, rfl⟩)
      · exact ⟨⟨hu', hv⟩, fun h => hu'E h.1⟩
      · exact ⟨⟨hu, hv'⟩, fun h => hv'F h.2⟩
    · rintro ⟨⟨hu, hv⟩, hne⟩
      by_cases huE : u ∈ E
      · exact Or.inr ⟨v, ⟨hv, fun hvF => hne ⟨huE, hvF⟩⟩, hu, rfl⟩
      · exact Or.inl ⟨u, ⟨hu, huE⟩, rfl, hv⟩
  rw [← hS]
  have hx : (u₀, v₀) ∈ S := Or.inl (mem_biUnion (x := u₀) ⟨hu₀U, hu₀E⟩ ⟨rfl, hv₀V⟩)
  refine ⟨⟨_, hx⟩, isPreconnected_of_forall (u₀, v₀) fun y hy => ?_⟩
  obtain ⟨u, v⟩ := y
  simp only [S, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_diff, exists_prop] at hy
  rcases hy with ⟨u', ⟨hu', hu'E⟩, rfl, hv⟩ | ⟨v', ⟨hv', hv'F⟩, hu, rfl⟩
  · -- the row through `u` together with the column through `v₀`
    refine ⟨({u} ×ˢ V) ∪ (U ×ˢ {v₀}), ?_, Or.inr ⟨hu₀U, rfl⟩, Or.inl ⟨rfl, hv⟩, ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl (mem_biUnion (x := u) ⟨hu', hu'E⟩ ⟨hx, hy⟩)
      · exact Or.inr (mem_biUnion (x := v₀) ⟨hv₀V, hv₀F⟩ ⟨hx, hy⟩)
    · exact (isConnected_singleton.prod hV).isPreconnected.union (u, v₀) ⟨rfl, hv₀V⟩
        ⟨hu', rfl⟩ (hU.prod isConnected_singleton).isPreconnected
  · -- the column through `v` together with the row through `u₀`
    refine ⟨(U ×ˢ {v}) ∪ ({u₀} ×ˢ V), ?_, Or.inr ⟨rfl, hv₀V⟩, Or.inl ⟨hu, rfl⟩, ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inr (mem_biUnion (x := v) ⟨hv', hv'F⟩ ⟨hx, hy⟩)
      · exact Or.inl (mem_biUnion (x := u₀) ⟨hu₀U, hu₀E⟩ ⟨hx, hy⟩)
    · exact (hU.prod isConnected_singleton).isPreconnected.union (u₀, v) ⟨hu₀U, rfl⟩
        ⟨rfl, hv'⟩ (isConnected_singleton.prod hV).isPreconnected

end SphereMidsets
