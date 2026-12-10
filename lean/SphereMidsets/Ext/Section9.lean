module

public import SphereMidsets.Ext.HypothesesSec10
public import SphereMidsets.Ext.Lemma46
public import SphereMidsets.TheoremB

/-!
# Section 9: Corollary 9.3 and Theorem 9.5 (Theorem C for subcontinua of surfaces)

Both are assembled from results of the paper that are **not formalized** here (Theorems 7.5,
8.1, Proposition 9.1, Lemma 9.4; see `HypothesesPaper`), together with Lemmas 4.5 and 4.6 and
Theorem B (`n = 2`), which are.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

universe u w

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- **Corollary 9.3.** For circle midsets, `dim_F Ȟ¹(X; F) ≤ 1` for every field `F`.
Assembled from the unformalized Theorem 8.1 and Proposition 9.1. -/
theorem cor_9_3 [Nontrivial X] [LocallyConnectedSpace X] {F : Type} [Field F] (H : CechCohomology.{u, 0, 0, w} X F F)
    (hX : HasSphericalMidsets X 2) (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u}) :
    Module.rank F (H.H 1 univ) ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ Module.rank F (H.H 1 univ) := by
    have := Order.succ_le_of_lt (not_le.1 h)
    have h1 : Order.succ (1 : Cardinal) = 2 := by
      have := Cardinal.succ_natCast 1; norm_num at this; exact this
    rwa [h1] at this
  obtain ⟨φ⟩ := h91 X inferInstance inferInstance hX (h81 inferInstance inferInstance hX h2)
  have hv : ∀ v : H.H 1 univ, v = 0 := H.sphere_vanish 3 univ 1 (by norm_num) isClosed_univ
    ⟨(Homeomorph.Set.univ X).trans φ⟩ one_pos (by norm_num)
  have : Subsingleton (H.H 1 univ) := ⟨fun a b => (hv a).trans (hv b).symm⟩
  rw [rank_subsingleton'] at h2
  exact absurd h2 (by norm_num)

/-- **Theorem 9.5 (Theorem C, surface case).** A nondegenerate compact metric space with circle
midsets that embeds in a closed connected surface is homeomorphic to `S²`.

External hypotheses: those of Theorem B for `n = 2`, Loveland's local connectedness theorem, and
the **unformalized results of the paper** Theorem 7.5, Theorem 8.1, Proposition 9.1 and
Lemma 9.4. -/
theorem theorem_9_5 [Nontrivial X] (hX : HasSphericalMidsets X 2) {M : Type u}
    [TopologicalSpace M] (hM : IsClosedSurface M) (e : X → M) (he : IsEmbedding e)
    (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2)) (hMT : H.ManifoldTop)
    (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (hLov : LovelandLocallyConnected.{u}) (h75 : PaperTheorem_7_5.{u})
    (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u}) (h94 : H.PaperLemma_9_4) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hLov X 2 le_rfl inferInstance hX
  have := hX.connectedSpace le_rfl
  have hcut : ∀ z : X, IsPreconnected ({z}ᶜ : Set X) := fun z =>
    lemma_4_6 hX (by rw [encard_singleton]; norm_num)
  have hrank : Module.rank (ZMod 2) (H.H 1 univ) < Cardinal.aleph0 :=
    lt_of_le_of_lt (cor_9_3 H hX h81 h91) Cardinal.one_lt_aleph0
  obtain ⟨_, hT2, _, ⟨cM⟩⟩ := hM
  let := cM
  by_cases hs : Function.Surjective e
  · let φ : X ≃ₜ M := he.continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective e ⟨he.injective, hs⟩)
    let := φ.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 2))
    exact theorem_B_two (m := 2) hX H hMT hSR hJM hDM
  · rcases h94 inferInstance inferInstance inferInstance hcut hrank M ⟨‹_›, hT2, ‹_›, ⟨cM⟩⟩ e he hs
      with ⟨O, hO, ⟨ψ⟩⟩ | ⟨O, hO⟩
    · exact (lemma_4_5_two hX hO ψ).elim
    · exact (h75 X inferInstance inferInstance hX O hO).elim

end SphereMidsets
