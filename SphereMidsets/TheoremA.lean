module

public import SphereMidsets.Exchange
public import SphereMidsets.Hypotheses
public import SphereMidsets.Dimension
public import SphereMidsets.Classical.Bump
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Theorem A: covering dimension (paper, Lemma 4.3)

A continuum all of whose midsets are connected closed `k`-manifolds (`k ≥ 1`) has covering
dimension `k + 1`; in particular, a nondegenerate compact metric space with spherical midsets of
dimension `n − 1`, `n ≥ 2`, has covering dimension `n`.

The core (`not_coveringDimLE_of_midsetTop`) is Steps 2–5 of the paper, assuming only that the top
cohomology `Ȟᵏ(K; F₂)` of every midset `K` is `F₂` and that proper closed subsets of midsets have
vanishing `Ȟᵏ`. The paper's Step 3 uses relative cohomology and the local fundamental class; here
the same conclusion (a class detecting `K` but not `K'`) is obtained from closed Mayer–Vietoris
for `K ∪ K'` and the vanishing on the proper closed subset `K ∩ K'` of `K`.
-/

@[expose] public section

open Set Topology Metric

namespace SphereMidsets

universe u

/-- In a one-dimensional `F₂`-vector space, for `y ≠ 0`: `x + y = 0 ↔ x ≠ 0`. -/
theorem zmod2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e : V ≃ₗ[ZMod 2] ZMod 2) {x y : V} (hy : y ≠ 0) : x + y = 0 ↔ x ≠ 0 := by
  have key : ∀ z : V, z ≠ 0 → e z = 1 := fun z hz => by
    have : e z ≠ 0 := fun h => hz (e.injective (h.trans e.map_zero.symm))
    generalize e z = w at this
    fin_cases w
    · exact absurd rfl this
    · rfl
  constructor
  · intro h hx; rw [hx, zero_add] at h; exact hy h
  · intro hx
    apply e.injective
    rw [map_add, key x hx, key y hy, map_zero]; rfl

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- The set of pairs of distinct sites whose midset carries no part of a class `u`. -/
theorem isOpen_midset_zero {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : CechCohomology X R L) {k : ℕ} (u : H.H k univ) :
    IsOpen {p : X × X | p.1 ≠ p.2 ∧ H.ru k (midset p.1 p.2) u = 0} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨a, b⟩ ⟨hab, hu⟩
  obtain ⟨W, hWo, hKW, hW⟩ := H.vanish_near (isClosed_midset a b) u hu
  obtain ⟨ε, hε, hnear⟩ := midset_subset_of_near hWo hKW
  refine ⟨{p | dist a p.1 + dist b p.2 < ε} ∩ {p | p.1 ≠ p.2}, ?_, ?_, ?_⟩
  · rintro ⟨a', b'⟩ ⟨hd, hne⟩
    exact ⟨hne, hW _ (isClosed_midset a' b') (hnear a' b' hd)⟩
  · exact (isOpen_lt ((continuous_const.dist continuous_fst).add
      (continuous_const.dist continuous_snd)) continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_snd)
  · exact ⟨by simpa using hε, hab⟩

variable (H : CechCohomology X (ZMod 2) (ZMod 2))

/-- **Theorem A, core (Steps 2–5 of Lemma 4.3).** Let `X` be a continuum and `k ∈ ℕ`. Suppose the
midset `K` of any two distinct points has `Ȟᵏ(K; F₂) ≅ F₂` and every proper closed subset of `K`
has vanishing `Ȟᵏ`. Then `X` does not have covering dimension `≤ k`. -/
theorem not_coveringDimLE_of_midsetTop [Nontrivial X] [ConnectedSpace X] (k : ℕ)
    (htop : ∀ a b : X, a ≠ b → Nonempty (H.H k (midset a b) ≃ₗ[ZMod 2] ZMod 2))
    (hprop : ∀ a b : X, a ≠ b → ∀ E : Set X, IsClosed E → E ⊆ midset a b → E ≠ midset a b →
      ∀ u : H.H k E, u = 0) :
    ¬ CoveringDimLE X k := by
  intro hdim
  have hdimU : CoveringDimLE (univ : Set X) k := hdim.of_homeomorph (Homeomorph.Set.univ X).symm
  have hsurj : ∀ C : Set X, IsClosed C → Function.Surjective (H.ru k C) := fun C hC =>
    H.dim_surj univ C k (subset_univ C) isClosed_univ hC hdimU
  have hnz : ∀ a b : X, a ≠ b → ∃ g : H.H k (midset a b), g ≠ 0 := fun a b hab => by
    obtain ⟨e⟩ := htop a b hab
    refine ⟨e.symm (1 : ZMod 2), fun h => ?_⟩
    have := congrArg e h
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  -- Step 2: each midset is detected by some class
  have hstep2 : ∀ a b : X, a ≠ b → ∃ α : H.H k univ, H.ru k (midset a b) α ≠ 0 := by
    intro a b hab
    obtain ⟨g, hg⟩ := hnz a b hab
    obtain ⟨α, hα⟩ := hsurj _ (isClosed_midset a b) g
    exact ⟨α, hα ▸ hg⟩
  -- no midset is a proper subset of another
  have hnotsub : ∀ a b a' b' : X, a ≠ b → a' ≠ b' → midset a b ⊆ midset a' b' →
      midset a b = midset a' b' := by
    intro a b a' b' h h' hs
    by_contra hne
    obtain ⟨g, hg⟩ := hnz a b h
    exact hg (hprop a' b' h' _ (isClosed_midset a b) hs hne g)
  -- Step 3: midsets with the same vanishing classes are equal
  have hstep3 : ∀ a b a' b' : X, a ≠ b → a' ≠ b' →
      (∀ u : H.H k univ, H.ru k (midset a b) u = 0 ↔ H.ru k (midset a' b') u = 0) →
      midset a b = midset a' b' := by
    intro a b a' b' h h' hiff
    by_contra hne
    have hKK' : ¬ midset a b ⊆ midset a' b' := fun hs => hne (hnotsub a b a' b' h h' hs)
    have hKc := isClosed_midset a b
    have hK'c := isClosed_midset a' b'
    obtain ⟨g, hg⟩ := hnz a b h
    have hagree : H.res k inter_subset_left g =
        H.res k inter_subset_right (0 : H.H k (midset a' b')) := by
      rw [map_zero]
      exact hprop a b h _ (hKc.inter hK'c) inter_subset_left
        (fun he => hKK' (by rw [← he]; exact inter_subset_right)) _
    obtain ⟨u', hu'1, hu'2⟩ := H.mv_exact_mid k _ _ hKc hK'c g 0 hagree
    obtain ⟨u, hu⟩ := hsurj _ (hKc.union hK'c) u'
    have h1 : H.ru k (midset a b) u = g := by
      rw [← hu'1, ← hu]; unfold CechCohomology.ru; rw [H.res_trans]
    have h2 : H.ru k (midset a' b') u = 0 := by
      rw [← hu'2, ← hu]; unfold CechCohomology.ru; rw [H.res_trans]
    exact hg (h1 ▸ (hiff u).2 h2)
  -- Step 4: Baire category on the space of pairs
  set T : Set (X × X) := {p | p.1 ≠ p.2}
  have hTo : IsOpen T := isOpen_ne_fun continuous_fst continuous_snd
  have : LocallyCompactSpace T := hTo.locallyCompactSpace
  have : Countable (H.H k univ) := H.countable inferInstance k
  obtain ⟨p₁, p₂, hp⟩ := exists_pair_ne X
  have : Nonempty T := ⟨⟨(p₁, p₂), hp⟩⟩
  let F : H.H k univ → Set T := fun α => {t | H.ru k (midset t.1.1 t.1.2) α ≠ 0}
  have hFc : ∀ α, IsClosed (F α) := fun α => by
    rw [← isOpen_compl_iff]
    have := (isOpen_midset_zero H α).preimage
      (continuous_subtype_val : Continuous (fun t : T => (t : X × X)))
    convert this using 1
    ext t
    simp only [F, mem_compl_iff, mem_setOf_eq, not_not, mem_preimage]
    exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩
  have hFU : ⋃ α, F α = univ := eq_univ_of_forall fun t =>
    mem_iUnion.2 (hstep2 t.1.1 t.1.2 t.2)
  obtain ⟨α, t₀, ht₀⟩ := nonempty_interior_of_iUnion_of_closed hFc hFU
  obtain ⟨O, hOF, hOo, ht₀O⟩ := mem_interior.1 ht₀
  obtain ⟨O', hO'o, hO'⟩ := isOpen_induced_iff.1 hOo
  have ht₀O' : t₀.1 ∈ O' := by rw [← hO'] at ht₀O; exact ht₀O
  obtain ⟨r, hr, hrO'⟩ := Metric.isOpen_iff.1 hO'o _ ht₀O'
  set a₀ := t₀.1.1
  set b₀ := t₀.1.2
  have hab₀ : a₀ ≠ b₀ := t₀.2
  have hd₀ : 0 < dist a₀ b₀ := dist_pos.2 hab₀
  set ρ := min r (dist a₀ b₀ / 2)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hrect : ∀ c ∈ ball a₀ ρ, ∀ c' ∈ ball b₀ ρ, c ≠ c' ∧ H.ru k (midset c c') α ≠ 0 := by
    intro c hc c' hc'
    have hcc' : c ≠ c' := by
      rintro rfl
      have h1 := mem_ball.1 hc; have h2 := mem_ball.1 hc'
      have := dist_triangle_left a₀ b₀ c
      have : ρ ≤ dist a₀ b₀ / 2 := min_le_right _ _
      linarith
    refine ⟨hcc', ?_⟩
    have hmem : (c, c') ∈ O' := hrO' (by
      rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_left _ _) hc,
        ball_subset_ball (min_le_left _ _) hc'⟩)
    have : (⟨(c, c'), hcc'⟩ : T) ∈ O := by rw [← hO']; exact hmem
    exact hOF this
  -- a nondegenerate subcontinuum `A` near `a₀`
  set B := ball a₀ (ρ / 2)
  have hBne : B ≠ univ := fun hB => by
    have hb : b₀ ∈ B := hB ▸ mem_univ b₀
    have h1 : dist b₀ a₀ < ρ / 2 := mem_ball.1 hb
    have h2 : ρ ≤ dist a₀ b₀ / 2 := min_le_right _ _
    rw [dist_comm] at h1; linarith
  obtain ⟨y, hyA, hyB⟩ := boundary_bumping isOpen_ball hBne
    (subset_closure (mem_ball_self (half_pos hρ)))
  set A := connectedComponentIn (closure B) a₀
  have hAsub : A ⊆ ball a₀ ρ := fun z hz => by
    have h1 := connectedComponentIn_subset _ _ hz
    have h2 := closure_ball_subset_closedBall h1
    exact mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 h2) (half_lt_self hρ))
  have ha₀A : a₀ ∈ A := mem_connectedComponentIn (subset_closure (mem_ball_self (half_pos hρ)))
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hya₀ : y ≠ a₀ := fun h => hyB.2 (h ▸ mem_ball_self (half_pos hρ))
  have hb₀ : b₀ ∈ ball b₀ ρ := mem_ball_self hρ
  -- every class has constant vanishing behaviour on `A × {b₀}`
  have hconst : ∀ β : H.H k univ, ∀ c ∈ A,
      (H.ru k (midset c b₀) β = 0 ↔ H.ru k (midset a₀ b₀) β = 0) := by
    intro β
    let g : X → X × X := fun c => (c, b₀)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    let u := g ⁻¹' {p | p.1 ≠ p.2 ∧ H.ru k (midset p.1 p.2) β = 0} ∩ ball a₀ ρ
    let v := g ⁻¹' {p | p.1 ≠ p.2 ∧ H.ru k (midset p.1 p.2) (β + α) = 0} ∩ ball a₀ ρ
    have huo : IsOpen u := ((isOpen_midset_zero H β).preimage hg).inter isOpen_ball
    have hvo : IsOpen v := ((isOpen_midset_zero H (β + α)).preimage hg).inter isOpen_ball
    have hkey : ∀ c ∈ ball a₀ ρ,
        (H.ru k (midset c b₀) (β + α) = 0 ↔ H.ru k (midset c b₀) β ≠ 0) := by
      intro c hc
      obtain ⟨hne, hα⟩ := hrect c hc b₀ hb₀
      obtain ⟨e⟩ := htop c b₀ hne
      rw [map_add]; exact zmod2_add_eq_zero_iff e hα
    have hdisj : Disjoint u v := by
      rw [Set.disjoint_left]
      rintro c ⟨⟨-, hcu⟩, hc⟩ ⟨⟨-, hcv⟩, -⟩
      exact (hkey c hc).1 hcv hcu
    have hcov : A ⊆ u ∪ v := fun c hc => by
      have hcb := hAsub hc
      have hne := (hrect c hcb b₀ hb₀).1
      by_cases h0 : H.ru k (midset c b₀) β = 0
      · exact Or.inl ⟨⟨hne, h0⟩, hcb⟩
      · exact Or.inr ⟨⟨hne, (hkey c hcb).2 h0⟩, hcb⟩
    intro c hc
    rcases hcov ha₀A with h₀ | h₀
    · have hA := hAc.subset_left_of_subset_union huo hvo hdisj hcov ⟨a₀, ha₀A, h₀⟩
      exact ⟨fun _ => h₀.1.2, fun _ => (hA hc).1.2⟩
    · have hA := hAc.subset_right_of_subset_union huo hvo hdisj hcov ⟨a₀, ha₀A, h₀⟩
      have hc0 : H.ru k (midset c b₀) β ≠ 0 := (hkey c (hAsub hc)).1 (hA hc).1.2
      have ha0 : H.ru k (midset a₀ b₀) β ≠ 0 :=
        (hkey a₀ (mem_ball_self hρ)).1 h₀.1.2
      exact ⟨fun h => absurd h hc0, fun h => absurd h ha0⟩
  -- hence all pairs `(c, b₀)`, `c ∈ A`, have the same midset
  have hsame : ∀ c ∈ A, midset c b₀ = midset a₀ b₀ := fun c hc =>
    hstep3 c b₀ a₀ b₀ (hrect c (hAsub hc) b₀ hb₀).1 hab₀ (hconst · c hc)
  -- Step 5: the contradiction
  have hK : midset a₀ b₀ ⊆ midset a₀ y := by
    intro z hz
    have h1 : dist z a₀ = dist z b₀ := hz
    have h2 : dist z y = dist z b₀ := by
      have := hsame y hyA; rw [← this] at hz; exact hz
    show dist z a₀ = dist z y; rw [h1, h2]
  have hKeq := hnotsub a₀ b₀ a₀ y hab₀ hya₀.symm hK
  obtain ⟨c, hcA, hc⟩ : ∃ c ∈ A, cmp a₀ y c = 0 := by
    have hI := hAc.intermediate_value ha₀A hyA (continuous_cmp a₀ y).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (cmp a₀ y a₀) (cmp a₀ y y) := by
      rw [cmp_left, cmp_right]; constructor <;> linarith [dist_nonneg (x := a₀) (y := y)]
    obtain ⟨c, hcA, hc⟩ := hI h0
    exact ⟨c, hcA, hc⟩
  have hcK : c ∈ midset c b₀ := by
    rw [hsame c hcA, hKeq]; exact mem_midset.2 hc
  exact left_notMem_midset (hrect c (hAsub hcA) b₀ hb₀).1 hcK

/-- A closed subset of a compact metric space homeomorphic to `S^{n−1} ⊂ ℝⁿ`, `n ≥ 2`, is a closed
connected `(n − 1)`-manifold. -/
theorem isClosedManifold_of_homeomorph_sphere {n : ℕ} (hn : 2 ≤ n) {K : Set X} (hK : IsClosed K)
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : IsClosedManifold K (n - 1) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  refine ⟨isCompact_iff_compactSpace.1 hK.isCompact, inferInstance, ?_, ⟨φ.symm.chartedSpace⟩⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere_fin hn)
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

/-- **Theorem A (Lemma 4.3), general form.** Let `X` be a continuum (a nondegenerate compact
connected metric space) all of whose midsets of distinct points are connected closed `k`-manifolds,
`k ≥ 1` (of possibly varying homeomorphism types). Then the covering dimension of `X` is `k + 1`.

External hypotheses: the Čech cohomology structure `H` with `F₂` coefficients and its property
`ManifoldTop`; the theorem of Janos and Martin; the dimension of manifolds. -/
theorem theorem_A_general [Nontrivial X] [ConnectedSpace X] {k : ℕ} (hk : 1 ≤ k)
    (hmid : ∀ a b : X, a ≠ b → IsClosedManifold (midset a b) k)
    (hMT : H.ManifoldTop) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    coveringDim X = k + 1 := by
  apply coveringDim_eq_succ
  · exact hJM X isCompact_univ.totallyBounded k fun a b hab =>
      coveringDim_le_iff.1 (by rw [hDM _ k (hmid a b hab)])
  · exact not_coveringDimLE_of_midsetTop H k
      (fun a b hab => (hMT k _ hk (isClosed_midset a b) (hmid a b hab)).1)
      (fun a b hab => (hMT k _ hk (isClosed_midset a b) (hmid a b hab)).2)

include H in
/-- **Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space with spherical midsets of
dimension `n − 1` (every midset of two distinct points homeomorphic to `S^{n−1}`) has covering
dimension exactly `n`. (It is connected by Lemma 4.1, so it is a continuum.)

External hypotheses: the Čech cohomology structure `H` with `F₂` coefficients; the theorem of
Janos and Martin; the dimension of manifolds. -/
theorem theorem_A [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) : coveringDim X = n := by
  haveI := hX.connectedSpace hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmanif : ∀ a b : X, a ≠ b → IsClosedManifold (midset a b) k := fun a b hab => by
    obtain ⟨φ⟩ := hX a b hab
    simpa using isClosedManifold_of_homeomorph_sphere hn (isClosed_midset a b) φ
  push_cast
  apply coveringDim_eq_succ
  · exact hJM X isCompact_univ.totallyBounded k fun a b hab =>
      coveringDim_le_iff.1 (by rw [hDM _ k (hmanif a b hab)])
  · refine not_coveringDimLE_of_midsetTop H k (fun a b hab => ?_) (fun a b hab E hE hEK hne => ?_)
    · obtain ⟨φ⟩ := hX a b hab
      simpa using H.sphere_top (k + 1) _ hn (isClosed_midset a b) ⟨φ⟩
    · obtain ⟨φ⟩ := hX a b hab
      simpa using H.sphere_proper (k + 1) _ E hn (isClosed_midset a b) hE hEK hne ⟨φ⟩

end SphereMidsets
