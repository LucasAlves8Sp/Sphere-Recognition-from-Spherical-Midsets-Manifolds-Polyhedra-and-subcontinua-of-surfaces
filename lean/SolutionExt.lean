module

public import SphereMidsets

/-!
# Proved solution (extension)

Same names and statements as `ChallengeExt.lean`, proved from the library.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

universe u w

open ContinuousMap

namespace PaperExt

/-- **Lemma 4.4(b)**, paper-faithful (no dimension hypothesis; `dim X ≤ n` is derived from
Theorem A, whose external hypotheses and `F₂` structure `H₂` are therefore needed). -/
theorem lemma_4_4_b {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) :
    Nonempty (H.H (k + 1) univ ≃ₗ[F] F) :=
  _root_.SphereMidsets.carrier_top_equiv' H hk hX H₂ hJM hDM hne

/-- **Lemma 4.4(c)**, paper-faithful (no dimension hypothesis). -/
theorem lemma_4_4_c {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0)
    (v : H.H k univ) : v = 0 :=
  _root_.SphereMidsets.carrier_vanish_below' H hk hX H₂ hJM hDM hne v

/-- Invariance of domain in dimension one (proved, no hypothesis). -/
theorem invarianceOfDomain_one : InvarianceOfDomain 1 :=
  _root_.SphereMidsets.invarianceOfDomain_one

/-- **Lemma 4.5.** Let `n ≥ 2`, spherical midsets of dimension `n − 1`. No open subset of `X` is
homeomorphic to `ℝʲ`, `1 ≤ j ≤ n − 1`. External hypothesis: invariance of domain in `ℝ^{n−1}`. -/
theorem lemma_4_5 {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ} (hn : 2 ≤ n)
    (hX : HasSphericalMidsets X n) (hIoD : InvarianceOfDomain (n - 1)) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) {O : Set X} (hO : IsOpen O) (ψ : O ≃ₜ EuclideanSpace ℝ (Fin j)) : False :=
  _root_.SphereMidsets.lemma_4_5 hn hX hIoD hj1 hj2 hO ψ

/-- **Lemma 4.5, `n = 2`**, with no external hypothesis: circle midsets admit no free arc. -/
theorem lemma_4_5_two {X : Type u} [MetricSpace X] [CompactSpace X]
    (hX : HasSphericalMidsets X 2) {O : Set X} (hO : IsOpen O)
    (ψ : O ≃ₜ EuclideanSpace ℝ (Fin 1)) : False :=
  _root_.SphereMidsets.lemma_4_5_two hX hO ψ

/-- **Lemma 4.6.** Circle midsets, `X` nondegenerate and locally connected (which the paper derives
from Loveland's theorem, §2.3): no set of at most two points disconnects `X`. -/
theorem lemma_4_6 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [LocallyConnectedSpace X] (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) :
    IsPreconnected Eᶜ :=
  _root_.SphereMidsets.lemma_4_6 hX hE

/-- **Lemma 4.6**, with local connectedness from Loveland's theorem (explicit hypothesis). -/
theorem lemma_4_6_loveland {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) (hLov : LovelandLocallyConnected.{u}) {E : Set X}
    (hE : E.encard ≤ 2) : IsPreconnected Eᶜ :=
  _root_.SphereMidsets.lemma_4_6' hX hLov hE

/-- **Lemma 7.1 (shared arcs).** Circle midsets; `V` path connected containing a topological
circle; `C` a closed arc contained in `M(v, w)` for all distinct `v, w ∈ V`. Then `X ∖ C` is path
connected. (No compactness is needed.) -/
theorem lemma_7_1 {X : Type u} [MetricSpace X] (hX : HasSphericalMidsets X 2) {V : Set X}
    (hV : IsPathConnected V) (hcirc : ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ V) {C : Set X}
    (hC : Nonempty (C ≃ₜ unitInterval))
    (hCV : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → C ⊆ midset v w) : IsPathConnected Cᶜ :=
  _root_.SphereMidsets.lemma_7_1 hX hV hcirc hC hCV

/-- **Lemma 7.3 (grid lemma).** For connected `U`, `V` and `E`, `F` with `U ⊄ E`, `V ⊄ F`,
`(U × V) ∖ (E × F)` is connected (closedness of `E`, `F` is not needed). -/
theorem lemma_7_3 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {U : Set α} {V : Set β}
    {E : Set α} {F : Set β} (hU : IsConnected U) (hV : IsConnected V) (hE : ¬ U ⊆ E)
    (hF : ¬ V ⊆ F) : IsConnected ((U ×ˢ V) \ (E ×ˢ F)) :=
  _root_.SphereMidsets.isConnected_prod_diff_prod hU hV hE hF

/-- **Proposition 10.1(a).** `n ≥ 3`, `X` a nondegenerate compact ANR with spherical midsets of
dimension `n − 1`: `X` is simply connected and `Ȟⁱ(X; L) = 0`, `1 ≤ i ≤ n − 2`, for every Čech
structure. (The paper states the second part for integral singular homology.) -/
theorem prop_10_1_a {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)
    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X) (hNice : ANRLocallyNice.{u})
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) :
    SimplyConnectedSpace X ∧
      ∀ {R : Type} [CommRing R] {L : Type} [AddCommGroup L] [Module R L]
        (H : CechCohomology.{u, 0, 0, w} X R L) (i : ℕ), 1 ≤ i → i ≤ n - 2 →
          ∀ v : H.H i univ, v = 0 :=
  _root_.SphereMidsets.prop_10_1_a hn hX hANR hNice hUC hVK hSSC

/-- **Proposition 10.1(b).** If moreover `Ȟⁿ(X; ℚ) ≠ 0` and `Ȟⁿ(X; F_p) ≠ 0` for all primes `p`,
then `X ≃ Sⁿ`. -/
theorem prop_10_1_b {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)
    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X)
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)
    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))
    (hQ : ∃ c : HQ.H n univ, c ≠ 0) (hP : ∀ (p : ℕ) [Fact p.Prime], ∃ c : (HP p).H n univ, c ≠ 0)
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hNice : ANRLocallyNice.{u})
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)
    (hRec : CechCohomology.ANRHomotopySphereRecognition Hfam HQ HP n) :
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  _root_.SphereMidsets.prop_10_1_b hn hX hANR Hfam HQ HP hQ hP hJM hDM hNice hUC hVK hSSC hRec

/-- **Corollary 10.5.** `2 ≤ n ≤ 4`: a nondegenerate compact Busemann G-space with spherical midsets
of dimension `n − 1` is homeomorphic to `Sⁿ`. -/
theorem cor_10_5 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : n ≤ 4) (hX : HasSphericalMidsets X n) (hG : IsBusemannGSpace X)
    (hBM : BusemannManifold.{u} n) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H₂.ManifoldTop) (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  _root_.SphereMidsets.cor_10_5 hn2 hn4 hX hG hBM H₂ hMT hSR hJM hDM Hfam hHSR hUC hVK hSSC hTP

/-- **Corollary 9.3.** Circle midsets: `dim_F Ȟ¹(X; F) ≤ 1`. Assembled from the **unformalized**
paper results Theorem 8.1 and Proposition 9.1. -/
theorem cor_9_3 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] [LocallyConnectedSpace X] {F : Type} [Field F]
    (H : CechCohomology.{u, 0, 0, w} X F F) (hX : HasSphericalMidsets X 2)
    (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u}) :
    Module.rank F (H.H 1 univ) ≤ 1 :=
  _root_.SphereMidsets.cor_9_3 H hX h81 h91

/-- **Theorem 9.5 (Theorem C, surface case).** Circle midsets and an embedding in a closed connected
surface give `X ≅ S²`. Assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,
Proposition 9.1, Lemma 9.4, plus Loveland's theorem and the hypotheses of Theorem B (`n = 2`). -/
theorem theorem_9_5 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)
    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) (hLov : LovelandLocallyConnected.{u})
    (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u})
    (h94 : H.PaperLemma_9_4) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  _root_.SphereMidsets.theorem_9_5 hX hM e he H hMT hSR hJM hDM hLov h75 h81 h91 h94

/-- **Proposition 2.4** (local connectedness from the midsets; for connected midsets due to
Loveland). A compact connected metric space all of whose midsets of two distinct points are
locally connected is locally connected. No external hypothesis. -/
theorem prop_2_4 {X : Type u} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (hmid : ∀ a b : X, a ≠ b → LocallyConnectedSpace (midset a b)) : LocallyConnectedSpace X :=
  _root_.SphereMidsets.locallyConnectedSpace_of_midsets hmid

/-- **Proposition 2.4, spherical case.** A nondegenerate compact metric space with spherical midsets
of dimension `n − 1`, `n ≥ 2`, is locally connected (§2.3 of the paper). No external hypothesis. -/
theorem prop_2_4_spherical {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : LocallyConnectedSpace X :=
  _root_.SphereMidsets.locallyConnectedSpace_of_hasSphericalMidsets hn hX

/-- The former explicit hypothesis `LovelandLocallyConnected` holds (Proposition 2.4). -/
theorem lovelandLocallyConnected_holds : LovelandLocallyConnected.{u} :=
  _root_.SphereMidsets.lovelandLocallyConnected_holds

/-- **Lemma 4.6** with no hypothesis beyond circle midsets: local connectedness is Proposition 2.4. -/
theorem lemma_4_6_unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) : IsPreconnected Eᶜ :=
  _root_.SphereMidsets.lemma_4_6' hX _root_.SphereMidsets.lovelandLocallyConnected_holds hE

/-- **Theorem 9.5 (Theorem C, surface case)** without the Loveland hypothesis (now Proposition 2.4).
Still assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,
Proposition 9.1, Lemma 9.4, and the hypotheses of Theorem B (`n = 2`). -/
theorem theorem_9_5_unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)
    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))
    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1)
    (h91 : PaperProposition_9_1.{u}) (h94 : H.PaperLemma_9_4) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  _root_.SphereMidsets.theorem_9_5 hX hM e he H hMT hSR hJM hDM
    _root_.SphereMidsets.lovelandLocallyConnected_holds h75 h81 h91 h94

end PaperExt

end SphereMidsets
