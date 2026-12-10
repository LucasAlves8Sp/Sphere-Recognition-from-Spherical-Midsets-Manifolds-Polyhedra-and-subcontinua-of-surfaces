module

public import SphereMidsets.Ext.HypothesesSec10
public import SphereMidsets.TheoremB

/-!
# Section 10: consequences under further hypotheses
-/

@[expose] public section

open Set Topology ContinuousMap

namespace SphereMidsets

universe u w

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- **Proposition 10.1(a).** Let `n ≥ 3` and let `X` be a nondegenerate compact ANR with spherical
midsets of dimension `n − 1`. Then `X` is simply connected, and `Ȟⁱ(X; L) = 0` for
`1 ≤ i ≤ n − 2` and every coefficient module (for every Čech structure `H`).

(The paper states the second part for integral singular homology, via Čech = singular on ANRs and
the universal coefficient theorem; that translation is part of `ANRHomotopySphereRecognition` and
is not stated separately here.) -/
theorem prop_10_1_a [Nontrivial X] {n : ℕ} (hn : 3 ≤ n) (hX : HasSphericalMidsets X n)
    (hANR : IsCompactANR X) (hNice : ANRLocallyNice.{u}) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) :
    SimplyConnectedSpace X ∧
      ∀ {R : Type} [CommRing R] {L : Type} [AddCommGroup L] [Module R L]
        (H : CechCohomology.{u, 0, 0, w} X R L) (i : ℕ), 1 ≤ i → i ≤ n - 2 →
          ∀ v : H.H i univ, v = 0 := by
  obtain ⟨hLPC, hSL⟩ := hNice X hANR
  have := hX.connectedSpace (by omega)
  refine ⟨lemma_5_1 hX hn hSL hUC hVK hSSC, fun H i h1 h2 v =>
    cohomology_vanishing_middle H (by omega) hX h1 h2 v⟩

omit [CompactSpace X] in
theorem coveringDimLE_univ {m : ℕ} (h : CoveringDimLE X m) : CoveringDimLE (univ : Set X) m :=
  h.of_homeomorph (Homeomorph.Set.univ X).symm

/-- **Proposition 10.1(b).** Let `n ≥ 3` and let `X` be a nondegenerate compact ANR with
spherical midsets of dimension `n − 1`. If `Ȟⁿ(X; ℚ) ≠ 0` and `Ȟⁿ(X; F_p) ≠ 0` for every prime
`p`, then `X` is homotopy equivalent to `Sⁿ`. -/
theorem prop_10_1_b [Nontrivial X] {n : ℕ} (hn : 3 ≤ n) (hX : HasSphericalMidsets X n)
    (hANR : IsCompactANR X)
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)
    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))
    (hQ : ∃ c : HQ.H n univ, c ≠ 0) (hP : ∀ (p : ℕ) [Fact p.Prime], ∃ c : (HP p).H n univ, c ≠ 0)
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hNice : ANRLocallyNice.{u})
    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)
    (hRec : CechCohomology.ANRHomotopySphereRecognition Hfam HQ HP n) :
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hSC := (prop_10_1_a.{u, w} hn hX hANR hNice hUC hVK hSSC).1
  have hdim : CoveringDimLE X n :=
    coveringDim_le_iff.1 (by rw [theorem_A (HP 2) (by omega) hX hJM hDM])
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hfield : ∀ {F : Type} [Field F] (H : CechCohomology.{u, 0, 0, w} X F F),
      (∃ c : H.H (k + 1) univ, c ≠ 0) →
      (∀ v : H.H (k + 1 - 1) univ, v = 0) ∧ Nonempty (H.H (k + 1) univ ≃ₗ[F] F) ∧
        ∀ q, k + 1 < q → ∀ v : H.H q univ, v = 0 := by
    intro F _ H hne
    refine ⟨fun v => carrier_vanish_below H hk hX hdim hne v,
      carrier_top_equiv H hk hX hdim hne, fun q hq v => ?_⟩
    exact H.dim_vanish univ (k + 1) isClosed_univ (coveringDimLE_univ hdim) q hq v
  obtain ⟨hQ1, hQ2, hQ3⟩ := hfield HQ hQ
  refine hRec hn hANR hSC (fun L _ i h1 h2 v => cohomology_vanishing_middle (Hfam L) (by omega)
    hX h1 h2 v) hQ1 hQ2 hQ3 fun p _ => hfield (HP p) (hP p)

/-- **Corollary 10.5.** Let `2 ≤ n ≤ 4`. A nondegenerate compact Busemann G-space with spherical
midsets of dimension `n − 1` is homeomorphic to `Sⁿ`.

External hypotheses: `BusemannManifold` (G-spaces of dimension ≤ 4 are manifolds) and those of
Theorems A and B. -/
theorem cor_10_5 [Nontrivial X] {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hX : HasSphericalMidsets X n) (hG : IsBusemannGSpace X) (hBM : BusemannManifold.{u} n)
    (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2)) (hMT : H₂.ManifoldTop)
    (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨c⟩ := hBM hn2 hn4 X hG (theorem_A H₂ hn2 hX hJM hDM)
  let := c
  exact theorem_B (m := n) hn2 hX H₂ hMT hSR hJM hDM Hfam hHSR hUC hVK hSSC hTP

end SphereMidsets
