module

public import SphereMidsets.HypothesesPi1
public import SphereMidsets.Pi1Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Neighbourhoods with trivial loops (paper, Lemma 5.1, Step 1)

In a path-connected, locally path-connected, semilocally simply connected Hausdorff space `X`,
a compact, simply connected, locally path-connected subset `K` has arbitrarily small open
path-connected neighbourhoods all of whose loops are null-homotopic in `X`. The proof lifts `K`
to the universal cover (`UniversalCover`), on a neighbourhood of whose lift the covering map is
injective.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

theorem homotopic_refl_of_eq {x x' : X} (h : x' = x) (γ : Path x x) (γ' : Path x' x')
    (hfun : ∀ t, γ t = γ' t) (hγ' : γ'.Homotopic (Path.refl x')) :
    γ.Homotopic (Path.refl x) := by
  subst h
  have : γ = γ' := Path.ext (funext hfun)
  rw [this]; exact hγ'

theorem LoopsTrivial.mono {N N' : Set X} (h : LoopsTrivial N) (hN' : N' ⊆ N) : LoopsTrivial N' :=
  fun x γ hγ => h x γ fun t => hN' (hγ t)

/-- A loop in `O` as a loop in the subtype `O`. -/
def Path.toSub {O : Set X} {x : X} (γ : Path x x) (hγ : ∀ t, γ t ∈ O) :
    Path (⟨x, by simpa using hγ 0⟩ : O) ⟨x, by simpa using hγ 0⟩ where
  toFun t := ⟨γ t, hγ t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

/-- If the inclusion of `O` factors through a simply connected space, all loops in `O` are
null-homotopic in `X`. -/
theorem loopsTrivial_of_factor {O : Set X} {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] (p : C(E, X)) (g : C(O, E)) (hpg : ∀ z : O, p (g z) = z) :
    LoopsTrivial O := by
  intro x γ hγ
  set γO := Path.toSub γ hγ
  have hδ := (SimplyConnectedSpace.paths_homotopic (γO.map g.continuous)
    (Path.refl _)).map p
  exact homotopic_refl_of_eq (hpg _) γ ((γO.map g.continuous).map p.continuous)
    (fun t => (hpg (γO t)).symm) hδ

/-- **Lemma 5.1, Step 1 (core).** A compact, simply connected, locally path-connected subset `K`
has an open neighbourhood all of whose loops are null-homotopic. -/
theorem exists_open_loopsTrivial (hUC : UniversalCover.{u}) [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hSL : SemilocallySimplyConnected X) {K : Set X}
    (hKc : IsCompact K) (hKne : K.Nonempty) [SimplyConnectedSpace K]
    [LocallyPathConnectedSpace K] : ∃ O, IsOpen O ∧ K ⊆ O ∧ LoopsTrivial O := by
  obtain ⟨E, tE, p, hE, cov, hsurj⟩ := hUC X inferInstance inferInstance hSL
  obtain ⟨k₀, hk₀⟩ := hKne
  obtain ⟨e₀, he₀⟩ := hsurj k₀
  obtain ⟨ι, ⟨-, hιp⟩, -⟩ := cov.existsUnique_continuousMap_lifts (incl K) ⟨k₀, hk₀⟩ e₀ he₀
  have hpι : ∀ k : K, p (ι k) = k := fun k => congrFun hιp k
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hS : IsCompact (range ι) := isCompact_range ι.continuous
  set R : Set (E × E) := {q | q.1 ≠ q.2 ∧ p q.1 = p q.2}
  have hRo : IsOpen Rᶜ := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨e1, e2⟩ hq
    by_cases hp : p e1 = p e2
    · have : e1 = e2 := by by_contra hne; exact hq ⟨hne, hp⟩
      subst this
      obtain ⟨U, hUo, heU, hinj⟩ := cov.isLocalHomeomorph.isLocallyInjective e1
      refine ⟨U ×ˢ U, ?_, hUo.prod hUo, ⟨heU, heU⟩⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨hne, hpab⟩
      exact hne (hinj ha hb hpab)
    · obtain ⟨U1, U2, h1, h2, hx1, hx2, hd⟩ := t2_separation hp
      refine ⟨(p ⁻¹' U1) ×ˢ (p ⁻¹' U2), ?_,
        (h1.preimage cov.continuous).prod (h2.preimage cov.continuous), ⟨hx1, hx2⟩⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨-, hpab⟩
      exact hd.ne_of_mem ha hb hpab
  have hSS : range ι ×ˢ range ι ⊆ Rᶜ := by
    rintro ⟨_, _⟩ ⟨⟨k, rfl⟩, ⟨k', rfl⟩⟩ ⟨hne, hp⟩
    apply hne
    have : k = k' := Subtype.ext (by rw [← hpι k, ← hpι k']; exact hp)
    rw [this]
  obtain ⟨V1, V2, hV1, hV2, hSV1, hSV2, hV⟩ := generalized_tube_lemma hS hS hRo hSS
  set V := V1 ∩ V2
  have hVo : IsOpen V := hV1.inter hV2
  have hinjV : InjOn p V := by
    intro a ha b hb hab
    by_contra hne
    exact hV (show (a, b) ∈ V1 ×ˢ V2 from ⟨ha.1, hb.2⟩) ⟨hne, hab⟩
  set q : V → X := p ∘ Subtype.val
  have hemb : IsOpenEmbedding q :=
    .of_continuous_injective_isOpenMap (cov.continuous.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (hinjV a.2 b.2 h))
      (cov.isLocalHomeomorph.isOpenMap.comp hVo.isOpenMap_subtype_val)
  set φ := hemb.isEmbedding.toHomeomorph
  let g : C(range q, E) := ⟨fun z => (φ.symm z : E), continuous_subtype_val.comp φ.symm.continuous⟩
  have hpg : ∀ z : range q, p (g z) = z := by
    intro z
    have := congrArg Subtype.val (φ.apply_symm_apply z)
    exact this
  refine ⟨range q, hemb.isOpen_range, fun k hk => ?_,
    loopsTrivial_of_factor ⟨p, cov.continuous⟩ g hpg⟩
  exact ⟨⟨ι ⟨k, hk⟩, hSV1 ⟨_, rfl⟩, hSV2 ⟨_, rfl⟩⟩, hpι _⟩

/-- **Lemma 5.1, Step 1.** Moreover the neighbourhood can be taken path connected and inside any
prescribed open `W ⊇ K`. -/
theorem exists_admissible (hUC : UniversalCover.{u}) [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hSL : SemilocallySimplyConnected X) {K : Set X}
    (hKc : IsCompact K) (hKne : K.Nonempty) [SimplyConnectedSpace K]
    [LocallyPathConnectedSpace K] {W : Set X} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ N, IsOpen N ∧ IsPathConnected N ∧ K ⊆ N ∧ N ⊆ W ∧ LoopsTrivial N := by
  obtain ⟨O, hO, hKO, hL⟩ := exists_open_loopsTrivial hUC hSL hKc hKne
  obtain ⟨k₀, hk₀⟩ := hKne
  have hKconn : IsConnected K := by
    have : PathConnectedSpace K := inferInstance
    exact isConnected_iff_connectedSpace.2 inferInstance
  have hOW : IsOpen (O ∩ W) := hO.inter hW
  set N := connectedComponentIn (O ∩ W) k₀
  have hNo : IsOpen N := hOW.connectedComponentIn
  have hKN : K ⊆ N :=
    hKconn.isPreconnected.subset_connectedComponentIn hk₀ (subset_inter hKO hKW)
  have hNconn : IsConnected N :=
    isConnected_connectedComponentIn_iff.2 ⟨hKO hk₀, hKW hk₀⟩
  refine ⟨N, hNo, (hNo.isConnected_iff_isPathConnected).1 hNconn, hKN,
    (connectedComponentIn_subset _ _).trans inter_subset_right,
    hL.mono ((connectedComponentIn_subset _ _).trans inter_subset_left)⟩

end SphereMidsets
