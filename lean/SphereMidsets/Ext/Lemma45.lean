module

public import SphereMidsets.Ext.HypothesesExt
public import SphereMidsets.Ext.CircleTop
public import SphereMidsets.TheoremA

/-!
# Lemma 4.5: no low-dimensional open patches
-/

@[expose] public section

noncomputable section

open Set Topology

namespace SphereMidsets

/-- `EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ`. -/
def euclideanOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

/-- Invariance of domain holds in dimension one. -/
theorem invarianceOfDomain_one : InvarianceOfDomain 1 := by
  intro U f hU hf hinj
  set h := euclideanOneHomeomorph
  set g : ℝ → ℝ := h ∘ f ∘ h.symm
  have hU' : IsOpen (h '' U) := h.isOpenMap U hU
  have hg : ContinuousOn g (h '' U) := by
    refine h.continuous.comp_continuousOn (hf.comp h.symm.continuous.continuousOn ?_)
    rintro _ ⟨u, hu, rfl⟩; simpa using hu
  have hgi : InjOn g (h '' U) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply] at huv
    rw [hinj hu hv (h.injective huv)]
  have := isOpen_image_of_injOn_real hU' hg hgi
  have heq : f '' U = h ⁻¹' (g '' (h '' U)) := by
    ext y
    simp only [mem_image, mem_preimage, g, Function.comp_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨h u, ⟨u, hu, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hy⟩
      simp only [Homeomorph.symm_apply_apply] at hy
      exact ⟨u, hu, h.injective hy⟩
  rw [heq]; exact this.preimage h.continuous

variable {X : Type*} [MetricSpace X]

/-- Zero-padding `ℝʲ → ℝᵐ`. -/
def padEmb (j m : ℕ) (y : EuclideanSpace ℝ (Fin j)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else 0

theorem continuous_padEmb (j m : ℕ) : Continuous (padEmb j m) := by
  unfold padEmb
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
  · exact continuous_const

theorem padEmb_injective {j m : ℕ} (hjm : j ≤ m) : Function.Injective (padEmb j m) := by
  intro y y' h
  ext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v ⟨i, by omega⟩) h
  simpa [padEmb, i.2] using this

/-- **Core of Lemma 4.5.** A preconnected open subset of `X` with two points admits no continuous
injective map into `ℝ^{n−1}`. -/
theorem no_open_injective [CompactSpace X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (hIoD : InvarianceOfDomain (n - 1)) {O : Set X} (hO : IsOpen O) (hOconn : IsPreconnected O)
    {a b : X} (haO : a ∈ O) (hbO : b ∈ O) (hab : a ≠ b)
    (g : O → EuclideanSpace ℝ (Fin (n - 1))) (hgc : Continuous g)
    (hgi : Function.Injective g) : False := by
  classical
  obtain ⟨x, hxO, hx⟩ : ∃ x ∈ O, cmp a b x = 0 := by
    have := hOconn.intermediate_value haO hbO (continuous_cmp a b).continuousOn
    rw [cmp_left, cmp_right] at this
    exact this ⟨by linarith [dist_nonneg (x := a) (y := b)], dist_nonneg⟩
  set K := midset a b
  have hxK : x ∈ K := mem_midset.2 hx
  obtain ⟨φ⟩ := hX a b hab
  obtain ⟨_, _, _, ⟨cK⟩⟩ := isClosedManifold_of_homeomorph_sphere hn (isClosed_midset a b) φ
  set S : Set O := {o | (o : X) ∈ K}
  have hcore : ∀ o ∈ S, g o ∈ interior (g '' S) := by
    intro o ho
    set ko : K := ⟨o, ho⟩
    set e := chartAt (EuclideanSpace ℝ (Fin (n - 1))) ko
    set W : Set K := e.source ∩ {k | (k : X) ∈ O}
    have hWo : IsOpen W := e.open_source.inter (hO.preimage continuous_subtype_val)
    set U := e '' W
    have hUo : IsOpen U := e.isOpen_image_of_subset_source hWo inter_subset_left
    have hUt : ∀ y ∈ U, y ∈ e.target ∧ ((e.symm y : K) : X) ∈ O := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨e.map_source hk.1, by rw [e.left_inv hk.1]; exact hk.2⟩
    let F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun y =>
      if h : ((e.symm y : K) : X) ∈ O then g ⟨_, h⟩ else 0
    have hF : ∀ y (h : ((e.symm y : K) : X) ∈ O), F y = g ⟨_, h⟩ := fun y h => dif_pos h
    have hFc : ContinuousOn F U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict F = fun y : U => g ⟨_, (hUt y y.2).2⟩ := funext fun y => hF _ _
      rw [this]
      refine hgc.comp (Continuous.subtype_mk (continuous_subtype_val.comp ?_) _)
      exact (e.continuousOn_symm.mono fun y hy => (hUt y hy).1).domRestrict
    have hFi : InjOn F U := by
      intro y hy y' hy' hyy
      rw [hF y (hUt y hy).2, hF y' (hUt y' hy').2] at hyy
      have h1 := congrArg Subtype.val (hgi hyy)
      exact e.symm.injOn (by rw [e.symm_source]; exact (hUt y hy).1)
        (by rw [e.symm_source]; exact (hUt y' hy').1) (Subtype.ext h1)
    have hFU := hIoD U F hUo hFc hFi
    have hsub : F '' U ⊆ g '' S := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hF y (hUt y hy).2]
      exact ⟨_, (e.symm y).2, rfl⟩
    have hko : ko ∈ W := ⟨mem_chart_source _ ko, o.2⟩
    have hmem : g o ∈ F '' U := by
      refine ⟨e ko, ⟨ko, hko, rfl⟩, ?_⟩
      rw [hF _ (hUt _ ⟨ko, hko, rfl⟩).2]
      congr 1
      exact Subtype.ext (by simp [e.left_inv hko.1, ko])
    exact interior_mono hsub (mem_interior_iff_mem_nhds.2 ((hFU : IsOpen (F '' U)).mem_nhds hmem))
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro o ho
    refine Filter.mem_of_superset
      ((isOpen_interior.preimage hgc).mem_nhds (hcore o ho)) fun o' ho' => ?_
    obtain ⟨o'', ho'', hg⟩ := interior_subset ho'
    rw [← hgi hg]; exact ho''
  have hSc : IsClosed S := (isClosed_midset a b).preimage continuous_subtype_val
  have hSne : S.Nonempty := ⟨⟨x, hxO⟩, hxK⟩
  have hOc : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOconn
  have hSu := (isClopen_iff.1 ⟨hSc, hSo⟩).resolve_left hSne.ne_empty
  have : (⟨a, haO⟩ : O) ∈ S := hSu ▸ mem_univ _
  exact left_notMem_midset hab this


/-- **Lemma 4.5.** Let `n ≥ 2` and let `X` have spherical midsets of dimension `n − 1`. No open
subset of `X` is homeomorphic to `ℝʲ` with `1 ≤ j ≤ n − 1`.

External hypothesis: invariance of domain in `ℝ^{n−1}` (proved here when `n = 2`). -/
theorem lemma_4_5 [CompactSpace X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (hIoD : InvarianceOfDomain (n - 1)) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) {O : Set X}
    (hO : IsOpen O) (ψ : O ≃ₜ EuclideanSpace ℝ (Fin j)) : False := by
  set v : EuclideanSpace ℝ (Fin j) := EuclideanSpace.single ⟨0, hj1⟩ 1
  have hv : v ≠ 0 := fun h => by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin j) => w ⟨0, hj1⟩) h
    simp [v] at this
  have hab : (ψ.symm 0 : X) ≠ (ψ.symm v : X) := fun h =>
    hv (ψ.symm.injective (Subtype.ext h)).symm
  have hOconn : IsPreconnected O := by
    have := isPreconnected_range (continuous_subtype_val.comp ψ.symm.continuous)
    convert this using 1
    ext y; constructor
    · intro hy; exact ⟨ψ ⟨y, hy⟩, by simp⟩
    · rintro ⟨w, rfl⟩; exact (ψ.symm w).2
  exact no_open_injective hn hX hIoD hO hOconn (ψ.symm 0).2 (ψ.symm v).2 hab
    (fun o => padEmb j (n - 1) (ψ o)) ((continuous_padEmb j _).comp ψ.continuous)
    ((padEmb_injective hj2).comp ψ.injective)

/-- **Lemma 4.5 for circle midsets**, with no external hypothesis: no open subset of `X` is
homeomorphic to `ℝ` (no free arcs). -/
theorem lemma_4_5_two [CompactSpace X] (hX : HasSphericalMidsets X 2) {O : Set X} (hO : IsOpen O)
    (ψ : O ≃ₜ EuclideanSpace ℝ (Fin 1)) : False :=
  lemma_4_5 le_rfl hX invarianceOfDomain_one le_rfl le_rfl hO ψ

end SphereMidsets
