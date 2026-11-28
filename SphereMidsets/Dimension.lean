module

public import SphereMidsets.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Covering dimension: elementary facts

* `CoveringDimLE` is monotone in `m` and invariant under homeomorphisms;
* the empty space and a point have dimension `0`;
* `coveringDim X ≤ m ↔ CoveringDimLE X m`;
* a compact space admitting a continuous injection into `ℝ` has covering dimension `≤ 1`.
-/

@[expose] public section

open Set Metric

namespace SphereMidsets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem CoveringDimLE.mono {m m' : ℕ} (h : CoveringDimLE X m) (hm : m ≤ m') :
    CoveringDimLE X m' := by
  intro N U hU hcov
  obtain ⟨M, V, hV, hVcov, href, hord⟩ := h N U hU hcov
  exact ⟨M, V, hV, hVcov, href, fun x => (hord x).trans (by omega)⟩

/-- A space with at most one point has covering dimension `0`. -/
theorem CoveringDimLE.of_subsingleton [Subsingleton X] : CoveringDimLE X 0 := by
  intro N U hU hcov
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    obtain ⟨i, hi⟩ : ∃ i, x₀ ∈ U i := by
      have : x₀ ∈ ⋃ i, U i := hcov ▸ mem_univ x₀
      simpa using this
    refine ⟨1, fun _ => univ, fun _ => isOpen_univ, iUnion_const univ, fun _ => ⟨i, fun x _ => ?_⟩,
      fun x => ?_⟩
    · rwa [Subsingleton.elim x x₀]
    · simp
  · have : IsEmpty X := not_nonempty_iff.1 hX
    exact ⟨0, fun _ => ∅, fun _ => isOpen_empty, eq_univ_of_forall fun x => isEmptyElim x,
      fun j => j.elim0, fun x => isEmptyElim x⟩

/-- Covering dimension is a topological invariant. -/
theorem CoveringDimLE.of_homeomorph {m : ℕ} (h : CoveringDimLE X m) (e : X ≃ₜ Y) :
    CoveringDimLE Y m := by
  intro N U hU hcov
  obtain ⟨M, V, hV, hVcov, href, hord⟩ := h N (fun i => e ⁻¹' U i)
    (fun i => (hU i).preimage e.continuous)
    (by rw [← preimage_iUnion, hcov, preimage_univ])
  refine ⟨M, fun j => e.symm ⁻¹' V j, fun j => (hV j).preimage e.symm.continuous,
    by rw [← preimage_iUnion, hVcov, preimage_univ], fun j => ?_, fun y => ?_⟩
  · obtain ⟨i, hi⟩ := href j
    refine ⟨i, fun y hy => ?_⟩
    have := hi hy
    simpa using this
  · simpa using hord (e.symm y)

theorem coveringDim_le_iff {m : ℕ} : coveringDim X ≤ m ↔ CoveringDimLE X m := by
  constructor
  · intro h
    unfold coveringDim at h
    by_contra hm
    have hlt : ∀ k : ℕ, CoveringDimLE X k → m + 1 ≤ k := fun k hk => by
      by_contra hle
      exact hm (hk.mono (by omega))
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : CoveringDimLE X k), (k : ℕ∞) :=
      le_iInf₂ fun k hk => by exact_mod_cast hlt k hk
    have this : (m : ℕ∞) < ⨅ (k : ℕ) (_ : CoveringDimLE X k), (k : ℕ∞) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) h1
    exact absurd h (not_le.2 this)
  · intro h
    exact (iInf₂_le m h)

/-- A compact subset of `ℝ` has covering dimension at most `1`. -/
theorem coveringDimLE_one_of_isCompact {S : Set ℝ} (hS : IsCompact S) : CoveringDimLE S 1 := by
  intro N U hU hcov
  rcases S.eq_empty_or_nonempty with hSe | ⟨s₀, hs₀⟩
  · have : IsEmpty S := by rw [hSe]; infer_instance
    exact ⟨0, fun _ => ∅, fun _ => isOpen_empty, eq_univ_of_forall fun x => isEmptyElim x,
      fun j => j.elim0, fun x => isEmptyElim x⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨i₀, -⟩ : ∃ i, (⟨s₀, hs₀⟩ : S) ∈ U i := by
    have : (⟨s₀, hs₀⟩ : S) ∈ ⋃ i, U i := hcov ▸ mem_univ _
    simpa using this
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := S)) hU
    (by rw [hcov])
  obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ S, |x| ≤ R := by
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
    exact ⟨R, fun x hx => by simpa using hR hx⟩
  set h := δ / 2 with hh
  have hpos : 0 < h := by positivity
  set K : ℕ := ⌈R / h⌉₊ + 1
  -- the interval with index `k` is `((j - 1) h, (j + 1) h)` with `j = k - K`
  let J : Fin (2 * K + 1) → ℤ := fun k => (k : ℤ) - K
  let I : Fin (2 * K + 1) → Set ℝ := fun k => Ioo ((J k - 1) * h) ((J k + 1) * h)
  refine ⟨2 * K + 1, fun k => Subtype.val ⁻¹' I k,
    fun k => isOpen_Ioo.preimage continuous_subtype_val, ?_, fun k => ?_, fun x => ?_⟩
  · -- covering
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    set j₀ : ℤ := ⌊(x : ℝ) / h⌋
    have hx := hR x x.2
    have hj₀ : (j₀ : ℝ) ≤ x / h := Int.floor_le _
    have hj₀' : (x : ℝ) / h < j₀ + 1 := Int.lt_floor_add_one _
    have hRh : |(x : ℝ)| / h ≤ R / h := div_le_div_of_nonneg_right hx hpos.le
    have hceil : R / h ≤ ⌈R / h⌉₊ := Nat.le_ceil _
    have habs := abs_le.1 (le_refl |(x : ℝ)|)
    have hxh1 : -(|(x : ℝ)| / h) ≤ x / h := by
      rw [neg_div', div_le_div_iff_of_pos_right hpos]; exact neg_abs_le _
    have hxh2 : (x : ℝ) / h ≤ |(x : ℝ)| / h := div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have hlo : (-(K : ℤ) : ℝ) ≤ j₀ := by
      have : (-(K : ℝ)) < j₀ + 1 := by
        have : (K : ℝ) = ⌈R / h⌉₊ + 1 := by push_cast [K]; ring
        linarith
      have : -(K : ℤ) < j₀ + 1 := by exact_mod_cast this
      exact_mod_cast (show -(K : ℤ) ≤ j₀ by omega)
    have hhi : (j₀ : ℝ) ≤ K := by
      have : (K : ℝ) = ⌈R / h⌉₊ + 1 := by push_cast [K]; ring
      linarith
    have hlo' : -(K : ℤ) ≤ j₀ := by exact_mod_cast hlo
    have hhi' : j₀ ≤ (K : ℤ) := by exact_mod_cast hhi
    refine ⟨⟨(j₀ + K).toNat, by omega⟩, ?_⟩
    have hJ : J ⟨(j₀ + K).toNat, by omega⟩ = j₀ := by
      simp only [J]; omega
    show (x : ℝ) ∈ I _
    simp only [I, hJ, mem_Ioo]
    constructor
    · have : (j₀ : ℝ) * h ≤ x := by rwa [le_div_iff₀ hpos] at hj₀
      nlinarith
    · rwa [div_lt_iff₀ hpos] at hj₀'
  · -- refinement
    by_cases hne : (Subtype.val ⁻¹' I k : Set S).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨i, hi⟩ := hleb y (mem_univ _)
      refine ⟨i, fun z hz => hi ?_⟩
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [I, mem_preimage, mem_Ioo] at hy hz
      rw [abs_lt]; constructor <;> nlinarith
    · exact ⟨i₀, fun z hz => absurd ⟨z, hz⟩ hne⟩
  · -- order at most `2`
    set j₀ : ℤ := ⌊(x : ℝ) / h⌋
    have hj₀ : (j₀ : ℝ) ≤ x / h := Int.floor_le _
    have hj₀' : (x : ℝ) / h < j₀ + 1 := Int.lt_floor_add_one _
    have hsub : {k | x ∈ Subtype.val ⁻¹' I k} ⊆ {k | J k = j₀} ∪ {k | J k = j₀ + 1} := by
      intro k hk
      simp only [I, mem_preimage, mem_Ioo, mem_setOf_eq] at hk
      have h1 : (J k : ℝ) - 1 < x / h := by rw [lt_div_iff₀ hpos]; linarith
      have h2 : (x : ℝ) / h < J k + 1 := by rw [div_lt_iff₀ hpos]; linarith
      have h3 : J k - 1 < j₀ + 1 := by exact_mod_cast (show (J k : ℝ) - 1 < j₀ + 1 by linarith)
      have h4 : j₀ < J k + 1 := by exact_mod_cast (show (j₀ : ℝ) < J k + 1 by linarith)
      simp only [mem_union, mem_setOf_eq]; omega
    have hinj : ∀ a b : Fin (2 * K + 1), J a = J b → a = b := fun a b hab => by
      simp only [J] at hab; exact Fin.ext (by omega)
    have hsing : ∀ c : ℤ, {k | J k = c}.ncard ≤ 1 := fun c => by
      rw [ncard_le_one_iff_subsingleton]
      exact fun a ha b hb => hinj a b (ha.trans hb.symm)
    calc {k | x ∈ Subtype.val ⁻¹' I k}.ncard
        ≤ ({k | J k = j₀} ∪ {k | J k = j₀ + 1}).ncard := ncard_le_ncard hsub
      _ ≤ {k | J k = j₀}.ncard + {k | J k = j₀ + 1}.ncard := ncard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hsing _) (hsing _)

/-- A compact Hausdorff space with a continuous injection into `ℝ` has covering dimension at
most `1`. -/
theorem coveringDimLE_one_of_injective [CompactSpace X] [T2Space X] {f : X → ℝ}
    (hf : Continuous f) (hinj : Function.Injective f) : CoveringDimLE X 1 := by
  have he := hf.isClosedEmbedding hinj
  have hS : IsCompact (range f) := isCompact_range hf
  exact (coveringDimLE_one_of_isCompact hS).of_homeomorph
    (he.isEmbedding.toHomeomorph).symm

/-- If `dim X ≤ k + 1` but not `≤ k`, then `dim X = k + 1`. -/
theorem coveringDim_eq_succ {k : ℕ} (h1 : CoveringDimLE X (k + 1)) (h2 : ¬ CoveringDimLE X k) :
    coveringDim X = k + 1 := by
  have hle : coveringDim X ≤ ((k + 1 : ℕ) : ℕ∞) := coveringDim_le_iff.2 h1
  have hlt : (k : ℕ∞) < coveringDim X := lt_of_not_ge fun h => h2 (coveringDim_le_iff.1 h)
  have : ((k + 1 : ℕ) : ℕ∞) ≤ coveringDim X := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hlt
  rw [le_antisymm hle this]; push_cast; rfl

end SphereMidsets
