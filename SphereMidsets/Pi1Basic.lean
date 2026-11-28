module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental groups of subsets: images, change of base point
-/

@[expose] public section

noncomputable section

open Set CategoryTheory FundamentalGroup

namespace SphereMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The inclusion of a subset as a continuous map. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The image `G(A, x) ≤ π₁(X, x)` of `π₁(A, x)` under the inclusion. -/
def imgSub (A : Set X) (x : X) (hx : x ∈ A) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map (incl A) ⟨x, hx⟩).range

/-- Change of base point along a path. -/
abbrev pe {x y : X} (p : Path x y) : FundamentalGroup X x ≃* FundamentalGroup X y :=
  fundamentalGroupMulEquivOfPath p

theorem pe_apply {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    pe p g = (Groupoid.inv (⟦p⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)) ≫ g ≫
      (⟦p⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) := by
  rfl

theorem grpd_conj_comp {C : Type*} [Groupoid C] {x y z : C} (a : x ⟶ y) (b : y ⟶ z)
    (g : x ⟶ x) :
    Groupoid.inv (a ≫ b) ≫ g ≫ (a ≫ b) = Groupoid.inv b ≫ (Groupoid.inv a ≫ g ≫ a) ≫ b := by
  simp [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]

theorem grpd_map_inv {C D : Type*} [Groupoid C] [Groupoid D] (F : C ⥤ D) {x y : C}
    (a : x ⟶ y) : F.map (Groupoid.inv a) = Groupoid.inv (F.map a) := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]

theorem grpd_map_conj {C D : Type*} [Groupoid C] [Groupoid D] (F : C ⥤ D) {x y : C}
    (a : x ⟶ y) (g : x ⟶ x) :
    F.map (Groupoid.inv a ≫ g ≫ a) = Groupoid.inv (F.map a) ≫ F.map g ≫ F.map a := by
  rw [Functor.map_comp, Functor.map_comp, grpd_map_inv]

theorem pe_refl {x : X} (g : FundamentalGroup X x) : pe (Path.refl x) g = g := by
  rw [pe_apply]
  change Groupoid.inv (𝟙 _) ≫ g ≫ 𝟙 _ = g
  simp [Groupoid.inv_eq_inv]

/-- Change of base point along a loop is conjugation. -/
theorem pe_loop {x : X} (p : Path x x) (g : FundamentalGroup X x) :
    pe p g = (fromPath ⟦p⟧) * g * (fromPath ⟦p⟧)⁻¹ := by
  rw [pe_apply]
  simp only [mul_def, inv_def]
  rfl

theorem pe_trans {x y z : X} (p : Path x y) (q : Path y z) (g : FundamentalGroup X x) :
    pe (p.trans q) g = pe q (pe p g) := by
  rw [pe_apply, pe_apply, pe_apply]
  exact grpd_conj_comp (C := FundamentalGroupoid X)
    (⟦p⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
    (⟦q⟧ : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z) g

/-- Naturality of change of base point under the inclusion of a subset. -/
theorem map_pe (A : Set X) {a b : A} (δ : Path a b) (g : FundamentalGroup A a) :
    FundamentalGroup.map (incl A) b (pe δ g) =
      pe (δ.map (incl A).continuous) (FundamentalGroup.map (incl A) a g) := by
  rw [pe_apply, pe_apply]
  exact grpd_map_conj (FundamentalGroupoid.map (incl A)) _ _

/-- The inclusion `A' ↪ A` of a smaller subset, as a continuous map. -/
def inclSub {A' A : Set X} (h : A' ⊆ A) : C(A', A) := ⟨inclusion h, continuous_inclusion h⟩

theorem imgSub_mono {A' A : Set X} (h : A' ⊆ A) {x : X} (hx : x ∈ A') :
    imgSub A' x hx ≤ imgSub A x (h hx) := by
  rintro _ ⟨γ, rfl⟩
  refine ⟨FundamentalGroup.map (inclSub h) ⟨x, hx⟩ γ, ?_⟩
  induction γ using Quotient.inductionOn
  rfl

theorem imgSub_congr {A A' : Set X} (h : A = A') {x : X} (hx : x ∈ A) :
    imgSub A x hx = imgSub A' x (h ▸ hx) := by
  subst h; rfl

/-- A path in a subset, as a path in the ambient space. -/
def subPath {A : Set X} {x y : X} {hx : x ∈ A} {hy : y ∈ A} (δA : Path (⟨x, hx⟩ : A) ⟨y, hy⟩) :
    Path x y :=
  δA.map (incl A).continuous

theorem map_pe' {A : Set X} {x y : X} {hx : x ∈ A} {hy : y ∈ A}
    (δA : Path (⟨x, hx⟩ : A) ⟨y, hy⟩) (g : FundamentalGroup A ⟨x, hx⟩) :
    (FundamentalGroup.map (incl A) ⟨y, hy⟩ (pe δA g) : FundamentalGroup X y) =
      pe (subPath δA) (FundamentalGroup.map (incl A) ⟨x, hx⟩ g) :=
  map_pe A δA g

/-- Moving the base point inside `A` transports the image subgroup along the path. -/
theorem imgSub_transport {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (δA : Path (⟨x, hx⟩ : A) ⟨y, hy⟩) :
    imgSub A y hy = (imgSub A x hx).map (pe (subPath δA)).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨γ', rfl⟩
    refine ⟨FundamentalGroup.map (incl A) ⟨x, hx⟩ ((pe δA).symm γ'), ⟨_, rfl⟩, ?_⟩
    have := map_pe' δA ((pe δA).symm γ')
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨pe δA γ, map_pe' δA γ⟩

/-- The conjugacy-invariant trace at a fixed base point `xs` of the image subgroup `G(A, x)`:
all `g ∈ π₁(X, xs)` that some change of base point carries into `G(A, x)`. -/
def conjTrace (xs : X) (A : Set X) (x : X) (hx : x ∈ A) : Set (FundamentalGroup X xs) :=
  {g | ∃ β : Path xs x, pe β g ∈ imgSub A x hx}

theorem conjTrace_subset_of_joinedIn {xs : X} {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hj : JoinedIn A x y) : conjTrace xs A x hx ⊆ conjTrace xs A y hy := by
  rintro g ⟨β, hβ⟩
  obtain ⟨δA⟩ := hj.joined_subtype
  refine ⟨β.trans (subPath δA), ?_⟩
  rw [pe_trans, imgSub_transport hx hy δA]
  exact ⟨_, hβ, rfl⟩

theorem conjTrace_eq_of_isPathConnected {xs : X} {A : Set X} (hA : IsPathConnected A) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : conjTrace xs A x hx = conjTrace xs A y hy :=
  (conjTrace_subset_of_joinedIn hx hy (hA.joinedIn x hx y hy)).antisymm
    (conjTrace_subset_of_joinedIn hy hx (hA.joinedIn y hy x hx))

theorem conjTrace_congr {xs : X} {A A' : Set X} (h : A = A') {x : X} (hx : x ∈ A) :
    conjTrace xs A x hx = conjTrace xs A' x (h ▸ hx) := by
  subst h; rfl

theorem conjTrace_eq_of_imgSub_eq {xs : X} {A A' : Set X} {x : X} (hx : x ∈ A) (hx' : x ∈ A')
    (h : imgSub A x hx = imgSub A' x hx') : conjTrace xs A x hx = conjTrace xs A' x hx' := by
  simp only [conjTrace, h]

/-- **Retraction argument** (paper, Lemma 5.1, Step 3). -/
theorem subgroup_eq_of_retraction {G : Type*} [Group G] {P Q P' Q' : Subgroup G}
    (hgen : Subgroup.closure ((P' : Set G) ∪ Q') = ⊤) (hP : P' ≤ P) (hQ : Q' ≤ Q) (r : G →* G)
    (hrP : ∀ g ∈ P, r g = g) (hrQ : ∀ g ∈ Q, r g = 1) : P = P' := by
  refine le_antisymm (fun h hh => ?_) hP
  have key : ∀ g ∈ Subgroup.closure ((P' : Set G) ∪ Q'), r g ∈ P' := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with hg | hg
      · rw [hrP g (hP hg)]; exact hg
      · rw [hrQ g (hQ hg)]; exact P'.one_mem
    | one => rw [map_one]; exact P'.one_mem
    | mul g g' _ _ h1 h2 => rw [map_mul]; exact P'.mul_mem h1 h2
    | inv g _ h1 => rw [map_inv]; exact P'.inv_mem h1
  have := key h (hgen ▸ Subgroup.mem_top h)
  rwa [hrP h hh] at this

/-- **Conjugate factors are trivial** (paper, Lemma 5.1, Step 5). -/
theorem subgroup_eq_bot_of_conj {G : Type*} [Group G] {P Q : Subgroup G} (r : G →* G)
    (hrP : ∀ g ∈ P, r g = g) (hrQ : ∀ g ∈ Q, r g = 1)
    (hconj : ∀ h ∈ P, ∃ c : G, c * h * c⁻¹ ∈ Q) : P = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall P).2 fun h hh => ?_
  obtain ⟨c, hc⟩ := hconj h hh
  have := hrQ _ hc
  rw [map_mul, map_mul, map_inv, hrP h hh] at this
  have h2 : h = (r c)⁻¹ * (r c * h * (r c)⁻¹) * r c := by simp [mul_assoc]
  rw [h2, this]; simp

end SphereMidsets
