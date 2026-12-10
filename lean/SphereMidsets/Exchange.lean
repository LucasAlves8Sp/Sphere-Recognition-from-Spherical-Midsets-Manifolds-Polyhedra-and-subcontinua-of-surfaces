module

public import SphereMidsets.Cohomology
public import SphereMidsets.Connected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Clopen

/-!
# Exchange vanishing (paper, Lemma 4.2)

If for every pair `t = (a, b)` of distinct sites the restriction
`ρ_t : Ȟ^q(X) → Ȟ^q(D⁻_t) ⊕ Ȟ^q(D⁺_t)` is bijective, then `Ȟ^q(X) = 0`. The hypothesis holds for
`1 ≤ q ≤ n − 2` (closed Mayer–Vietoris), so `Ȟ^q(X; L) = 0` in that range.
-/

@[expose] public section

open Set Topology Metric

namespace SphereMidsets

variable {X : Type*} [MetricSpace X] [CompactSpace X] {R : Type*} [CommRing R]
  {L : Type*} [AddCommGroup L] [Module R L]

namespace CechCohomology

variable (H : CechCohomology X R L)

/-- **Continuity** (C2), derived from tautness and compactness: if a class on a closed set `D`
vanishes on the intersection of a nonempty chain of closed subsets of `D`, it vanishes on some
member of the chain. -/
theorem vanish_of_chain {q : ℕ} {D : Set X} (hD : IsClosed D) (u : H.H q D)
    (𝒴 : Set (Set X)) (hne : 𝒴.Nonempty) (hch : IsChain (· ⊆ ·) 𝒴)
    (hcl : ∀ Y ∈ 𝒴, IsClosed Y) (hsub : ∀ Y ∈ 𝒴, Y ⊆ D) (hI : ⋂₀ 𝒴 ⊆ D)
    (h0 : H.res q hI u = 0) : ∃ (Y : Set X) (hY : Y ∈ 𝒴), H.res q (hsub Y hY) u = 0 := by
  obtain ⟨W, hWo, hIW, hW⟩ := H.taut q hI (isClosed_sInter hcl) hD u h0
  -- some member of the chain lies in `W`
  haveI : Nonempty 𝒴 := hne.to_subtype
  obtain ⟨⟨Y, hY⟩, hYW⟩ := isCompact_univ.elim_directed_family_closed
    (fun Y : 𝒴 => (Y : Set X) ∩ Wᶜ) (fun Y => (hcl Y Y.2).inter hWo.isClosed_compl)
    (by
      rw [Set.univ_disjoint]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      have hxI : x ∈ ⋂₀ 𝒴 := mem_sInter.2 fun Y hY => (hx ⟨Y, hY⟩).1
      exact (hx ⟨_, hne.some_mem⟩).2 (hIW hxI))
    (by
      intro Y₁ Y₂
      rcases hch.total Y₁.2 Y₂.2 with h | h
      · exact ⟨Y₁, le_rfl, fun x hx => ⟨h hx.1, hx.2⟩⟩
      · exact ⟨Y₂, fun x hx => ⟨h hx.1, hx.2⟩, le_rfl⟩)
  refine ⟨Y, hY, hW Y _ (hcl Y hY) fun x hx => ?_⟩
  by_contra hxW
  have : x ∈ (Y : Set X) ∩ Wᶜ := ⟨hx, hxW⟩
  rw [Set.univ_disjoint.1 hYW] at this; exact this

/-- A class on `X` vanishing on a closed set `C` vanishes on `C'` for all closed `C'` in some open
neighbourhood of `C`. -/
theorem vanish_near {q : ℕ} {C : Set X} (hC : IsClosed C) (u : H.H q univ)
    (h0 : H.res q (subset_univ C) u = 0) :
    ∃ W : Set X, IsOpen W ∧ C ⊆ W ∧ ∀ C' : Set X, IsClosed C' → C' ⊆ W →
      H.res q (subset_univ C') u = 0 := by
  obtain ⟨W, hWo, hCW, hW⟩ := H.taut q (subset_univ C) hC isClosed_univ u h0
  exact ⟨W, hWo, hCW, fun C' hC' hC'W => hW C' (subset_univ C') hC' hC'W⟩

/-- Restriction from `X` to a subset `S`. -/
def ru (q : ℕ) (S : Set X) : H.H q univ →ₗ[R] H.H q S := H.res q (subset_univ S)

end CechCohomology

open CechCohomology

variable (H : CechCohomology X R L)

/-- The splitting predicate of Lemma 4.2, step 2: `w` agrees with `v` on `D⁻_{(a,b)}` and vanishes
on `D⁺_{(a,b)}`. -/
def SplitMinus (q : ℕ) (v w : H.H q univ) (a b : X) : Prop :=
  H.ru q (closedSideNeg a b) w = H.ru q (closedSideNeg a b) v ∧ H.ru q (closedSidePos a b) w = 0

/-- Lemma 4.2, step 3: the splitting persists under small motions of the sites. -/
theorem SplitMinus.near {q : ℕ} {v w : H.H q univ} {a b : X} (h : SplitMinus H q v w a b) :
    ∃ ε > 0, ∀ a' b' : X, dist a a' + dist b b' < ε → SplitMinus H q v w a' b' := by
  obtain ⟨hneg, hpos⟩ := h
  -- `w` vanishes near `D⁺`, and `v - w` vanishes near `D⁻`
  obtain ⟨W₁, hW₁o, hW₁, hW₁v⟩ := H.vanish_near (isClosed_closedSidePos a b) w hpos
  obtain ⟨W₂, hW₂o, hW₂, hW₂v⟩ := H.vanish_near (isClosed_closedSideNeg a b) (v - w)
    (by show H.ru q _ (v - w) = 0; rw [map_sub, hneg, sub_self])
  obtain ⟨ε₁, hε₁, H₁⟩ := closedSidePos_subset_of_near hW₁o hW₁
  obtain ⟨ε₂, hε₂, H₂⟩ := closedSideNeg_subset_of_near hW₂o hW₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun a' b' hd => ⟨?_, ?_⟩⟩
  · have := hW₂v _ (isClosed_closedSideNeg a' b')
      (H₂ a' b' (lt_of_lt_of_le hd (min_le_right _ _)))
    rw [map_sub, sub_eq_zero] at this; exact this.symm
  · exact hW₁v _ (isClosed_closedSidePos a' b') (H₁ a' b' (lt_of_lt_of_le hd (min_le_left _ _)))

/-- **Lemma 4.2 (exchange vanishing), general form.** Let `X` be a compact metric space with
spherical midsets of dimension `n − 1`, `n ≥ 2`, and at least two points. If for every pair of
distinct sites the restriction `Ȟ^q(X) → Ȟ^q(D⁻) ⊕ Ȟ^q(D⁺)` is bijective, then `Ȟ^q(X) = 0`. -/
theorem exchange_vanishing [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (q : ℕ) (hρ : ∀ a b : X, a ≠ b → Function.Bijective (fun u : H.H q univ =>
      (H.res q (subset_univ (closedSideNeg a b)) u, H.res q (subset_univ (closedSidePos a b)) u)))
    (v : H.H q univ) : v = 0 := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne X
  obtain ⟨c, d, γ, hγ⟩ := hX.exists_exchange_path hn hab₀
  have hcd : c ≠ d := by simpa using hγ 0
  -- existence and uniqueness of the splitting at every pair
  have hex : ∀ a b : X, a ≠ b → ∃ w, SplitMinus H q v w a b := fun a b hab => by
    obtain ⟨w, hw⟩ := (hρ a b hab).2 (H.res q (subset_univ _) v, 0)
    exact ⟨w, (Prod.ext_iff.1 hw).1, (Prod.ext_iff.1 hw).2⟩
  have huniq : ∀ a b : X, a ≠ b → ∀ w w', SplitMinus H q v w a b → SplitMinus H q v w' a b →
      w = w' := fun a b hab w w' h h' =>
    (hρ a b hab).1 (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))
  obtain ⟨w, hw⟩ := hex c d hcd
  -- along the path the splitting stays `w`
  let S : Set unitInterval := {r | SplitMinus H q v w (γ r).1 (γ r).2}
  have hnear : ∀ (r : unitInterval) (ε : ℝ), 0 < ε →
      ∀ᶠ r' in 𝓝 r, dist (γ r).1 (γ r').1 + dist (γ r).2 (γ r').2 < ε := by
    intro r ε hε
    have hc : Continuous fun r' : unitInterval =>
        dist (γ r).1 (γ r').1 + dist (γ r).2 (γ r').2 :=
      (continuous_const.dist (continuous_fst.comp γ.continuous)).add
        (continuous_const.dist (continuous_snd.comp γ.continuous))
    have : (fun r' : unitInterval => dist (γ r).1 (γ r').1 + dist (γ r).2 (γ r').2) r < ε := by
      simpa using hε
    exact hc.continuousAt.eventually (gt_mem_nhds this)
  have hSopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro r hr
    obtain ⟨ε, hε, hS⟩ := SplitMinus.near H hr
    exact (hnear r ε hε).mono fun r' hr' => hS _ _ hr'
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro r hr
    obtain ⟨w', hw'⟩ := hex _ _ (hγ r)
    obtain ⟨ε, hε, hS⟩ := SplitMinus.near H hw'
    refine (hnear r ε hε).mono fun r' hr' hr'S => hr ?_
    have := huniq _ _ (hγ r') w w' hr'S (hS _ _ hr')
    subst this; exact hw'
  have h0S : (0 : unitInterval) ∈ S := by
    show SplitMinus H q v w (γ 0).1 (γ 0).2
    rw [γ.source]; exact hw
  have hSuniv : S = univ := (isClopen_iff.1 ⟨hSclosed, hSopen⟩).resolve_left
    (Set.nonempty_iff_ne_empty.1 ⟨0, h0S⟩)
  have h1 : SplitMinus H q v w d c := by
    have : (1 : unitInterval) ∈ S := hSuniv ▸ mem_univ _
    simpa [S, γ.target] using this
  -- at the swapped pair the sides are exchanged
  obtain ⟨h1neg, h1pos⟩ := h1
  rw [closedSideNeg_swap] at h1neg
  rw [closedSidePos_swap] at h1pos
  have hw0 : w = 0 := (hρ c d hcd).1 (Prod.ext
    (show H.ru q _ w = H.ru q _ 0 by rw [map_zero]; exact h1pos)
    (show H.ru q _ w = H.ru q _ 0 by rw [map_zero]; exact hw.2))
  subst hw0
  apply (hρ c d hcd).1
  refine Prod.ext ?_ ?_
  · show H.ru q _ v = H.ru q _ 0
    rw [map_zero, ← hw.1, map_zero]
  · show H.ru q _ v = H.ru q _ 0
    rw [map_zero, ← h1neg, map_zero]

namespace CechCohomology

variable {H}

/-- Restriction maps from `X` to a closed cover `A ∪ B = X`: if `δ` vanishes in degree `q − 1`
(for `q ≥ 1`), a class on `X` vanishing on `A` and `B` is zero. -/
theorem rho_injective {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {q : ℕ} (hδ : ∀ q' : ℕ, q = q' + 1 → ∀ w : H.H q' (A ∩ B), H.δ q' A B w = 0)
    (u : H.H q univ) (huA : H.res q (subset_univ A) u = 0)
    (huB : H.res q (subset_univ B) u = 0) : u = 0 := by
  have hsub : (univ : Set X) ⊆ A ∪ B := hAB.symm.subset
  set u' := H.res q (subset_univ (A ∪ B)) u
  have hu : u = H.res q hsub u' := by
    rw [H.res_trans]; exact (H.res_refl q univ u).symm
  have hA' : H.res q subset_union_left u' = 0 := by rw [H.res_trans]; exact huA
  have hB' : H.res q subset_union_right u' = 0 := by rw [H.res_trans]; exact huB
  have hu'0 : u' = 0 := by
    cases q with
    | zero => exact H.mv_exact_union_zero A B hA hB u' hA' hB'
    | succ q' =>
      obtain ⟨w, hw⟩ := H.mv_exact_union q' A B hA hB u' hA' hB'
      rw [← hw, hδ q' rfl w]
  rw [hu, hu'0, map_zero]

/-- Restriction maps from `X` to a closed cover `A ∪ B = X`: if any two classes on `A` and `B`
agree on `A ∩ B`, the pair of restrictions is onto. -/
theorem rho_surjective {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {q : ℕ} (hagree : ∀ (a : H.H q A) (b : H.H q B),
      H.res q inter_subset_left a = H.res q inter_subset_right b)
    (a : H.H q A) (b : H.H q B) :
    ∃ u : H.H q univ, H.res q (subset_univ A) u = a ∧ H.res q (subset_univ B) u = b := by
  have hsub : (univ : Set X) ⊆ A ∪ B := hAB.symm.subset
  obtain ⟨u', hu'A, hu'B⟩ := H.mv_exact_mid q A B hA hB a b (hagree a b)
  refine ⟨H.res q hsub u', ?_, ?_⟩
  · rw [H.res_trans]; convert hu'A using 1
  · rw [H.res_trans]; convert hu'B using 1

end CechCohomology

/-- The midset as the intersection of the closed sides, with its homeomorphism to the sphere. -/
theorem HasSphericalMidsets.homeomorph_inter {n : ℕ} (hX : HasSphericalMidsets X n) {a b : X}
    (hab : a ≠ b) : Nonempty ((closedSideNeg a b ∩ closedSidePos a b : Set X) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨φ⟩ := hX a b hab
  exact ⟨(Homeomorph.setCongr (closedSideNeg_inter_closedSidePos a b)).trans φ⟩

/-- **Lemma 4.2, second part.** With spherical midsets of dimension `n − 1`, `n ≥ 2`, for every
coefficient module `L` and `1 ≤ q ≤ n − 2`: `Ȟ^q(X; L) = 0`. -/
theorem cohomology_vanishing_middle [Nontrivial X] {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ n - 2)
    (v : H.H q univ) : v = 0 := by
  refine exchange_vanishing H hn hX q (fun a b hab => ⟨?_, ?_⟩) v
  · intro u u' huu'
    have h1 := (Prod.ext_iff.1 huu').1
    have h2 := (Prod.ext_iff.1 huu').2
    simp only at h1 h2
    have := CechCohomology.rho_injective (H := H) (isClosed_closedSideNeg a b)
      (isClosed_closedSidePos a b) (closedSideNeg_union_closedSidePos a b) (q := q) ?_ (u - u')
      (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])
    · exact sub_eq_zero.1 this
    · intro q' hq' w
      obtain ⟨φ⟩ := hX.homeomorph_inter hab
      have hK : IsClosed (closedSideNeg a b ∩ closedSidePos a b) :=
        (isClosed_closedSideNeg a b).inter (isClosed_closedSidePos a b)
      rcases Nat.eq_zero_or_pos q' with rfl | hq'pos
      · -- degree zero: `w` is a restriction from `D⁻`, so `δ w = 0`
        have hconn : IsConnected (closedSideNeg a b ∩ closedSidePos a b) := by
          rw [closedSideNeg_inter_closedSidePos]; exact (hX.connected_and_circle hn hab).1
        obtain ⟨c, hc⟩ := H.h0_surj _ _ inter_subset_left hK (isClosed_closedSideNeg a b) hconn w
        have := H.mv_δ_diff 0 _ _ (isClosed_closedSideNeg a b) (isClosed_closedSidePos a b) c 0
        rwa [map_zero, sub_zero, hc] at this
      · rw [H.sphere_vanish n _ q' hn hK ⟨φ⟩ hq'pos (by omega) w, map_zero]
  · intro p
    have hagree : ∀ (c : H.H q (closedSideNeg a b)) (c' : H.H q (closedSidePos a b)),
        H.res q inter_subset_left c = H.res q inter_subset_right c' := by
      intro c c'
      obtain ⟨φ⟩ := hX.homeomorph_inter hab
      have hK : IsClosed (closedSideNeg a b ∩ closedSidePos a b) :=
        (isClosed_closedSideNeg a b).inter (isClosed_closedSidePos a b)
      rw [H.sphere_vanish n _ q hn hK ⟨φ⟩ hq1 (by omega) (H.res q _ c),
        H.sphere_vanish n _ q hn hK ⟨φ⟩ hq1 (by omega) (H.res q _ c')]
    obtain ⟨u, hu1, hu2⟩ := CechCohomology.rho_surjective (H := H) (isClosed_closedSideNeg a b)
      (isClosed_closedSidePos a b) (closedSideNeg_union_closedSidePos a b) hagree p.1 p.2
    exact ⟨u, Prod.ext hu1 hu2⟩

end SphereMidsets
