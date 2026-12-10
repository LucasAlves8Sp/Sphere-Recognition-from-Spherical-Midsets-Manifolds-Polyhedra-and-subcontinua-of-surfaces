module

public import SphereMidsets

/-!
# Proved solution

Every theorem below has the same name and statement as its counterpart in `Challenge.lean`; the
proofs are in the library `SphereMidsets`. The definitions used in the statements are those of
the library, which `Challenge.lean` copies verbatim.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

universe u v w w'

open ContinuousMap

namespace Paper

/-- **Example 2.1** (non-vacuity). The round sphere `Sⁿ ⊆ ℝⁿ⁺¹` with the chordal metric has
spherical midsets of dimension `n − 1`: every midset is a great `(n − 1)`-sphere. -/
theorem example_2_1 (n : ℕ) :
    HasSphericalMidsets (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n :=
  _root_.SphereMidsets.roundSphere_hasSphericalMidsets n

/-- **Lemma 4.1** (connectedness). A nondegenerate compact metric space with spherical midsets
of dimension `n − 1 ≥ 1` is connected. -/
theorem lemma_4_1 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : ConnectedSpace X :=
  hX.connectedSpace hn

/-- **Lemma 4.2** (middle cohomology). With spherical midsets of dimension `n − 1`, `n ≥ 2`,
`Ȟ^q(X; L) = 0` for `1 ≤ q ≤ n − 2`, for every Čech cohomology structure (any coefficients). -/
theorem lemma_4_2 {X : Type u} [MetricSpace X] [CompactSpace X] {R : Type v} [CommRing R]
    {L : Type w} [AddCommGroup L] [Module R L] (H : CechCohomology.{u, v, w, w'} X R L)
    [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) {q : ℕ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ n - 2) (v : H.H q univ) : v = 0 :=
  _root_.SphereMidsets.cohomology_vanishing_middle H hn hX hq1 hq2 v

/-- **Lemma 4.4(b)** (carrier lemma). Spherical midsets of dimension `n − 1`, `n = k + 1 ≥ 2`,
`F` a field: if `Ȟⁿ(X; F) ≠ 0` then `Ȟⁿ(X; F) ≅ F`. **Added hypothesis** `hdim : dim X ≤ n`: the
paper has none and obtains `dim X = n` from Theorem A (here: `theorem_A` with `JanosMartin`,
`DimManifold`). -/
theorem lemma_4_4_b {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) : Nonempty (H.H (k + 1) univ ≃ₗ[F] F) :=
  _root_.SphereMidsets.carrier_top_equiv H hk hX hdim hne

/-- **Lemma 4.4(c)** (carrier lemma). Under the same hypotheses, `Ȟ^{n−1}(X; F) = 0`. **Added
hypothesis** `hdim : dim X ≤ n`, as in `lemma_4_4_b`. -/
theorem lemma_4_4_c {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))
    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) (v : H.H k univ) : v = 0 :=
  _root_.SphereMidsets.carrier_vanish_below H hk hX hdim hne v

/-- **Theorem A, general form (Lemma 4.3).** A nondegenerate compact metric space all of whose
midsets of distinct points are closed connected `k`-manifolds, `k ≥ 1`, has covering dimension
`k + 1`. (Connectedness of `X` is assumed here; for spherical midsets it follows from Lemma 4.1.) -/
theorem theorem_A_general {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [ConnectedSpace X] (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) {k : ℕ} (hk : 1 ≤ k)
    (hmid : ∀ a b : X, a ≠ b → IsClosedManifold (midset a b) k)
    (hMT : H.ManifoldTop) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    coveringDim X = k + 1 :=
  _root_.SphereMidsets.theorem_A_general H hk hmid hMT hJM hDM

/-- **Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space with spherical midsets of
dimension `n − 1` has covering dimension exactly `n`. -/
theorem theorem_A {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)
    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) : coveringDim X = n :=
  _root_.SphereMidsets.theorem_A H hn hX hJM hDM

/-- **Lemma 5.1.** Let `n ≥ 3`. A nondegenerate compact metric space with spherical midsets of
dimension `n − 1` which is locally path connected and semilocally simply connected is simply
connected. (The paper obtains local path connectedness from §2.3; here it is a hypothesis.) -/
theorem lemma_5_1 {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [LocallyPathConnectedSpace X] {n : ℕ} (hn : 3 ≤ n) (hX : HasSphericalMidsets X n)
    (hSL : SemilocallySimplyConnected X) (hUC : UniversalCover.{u}) (hVK : VanKampen.{u})
    (hSSC : SphereSimplyConnected) : SimplyConnectedSpace X := by
  have := hX.connectedSpace (by omega)
  exact _root_.SphereMidsets.lemma_5_1 hX hn hSL hUC hVK hSSC

/-- **Theorem B, `n = 2`.** A nondegenerate closed topological manifold of any dimension `m`
(compact, Hausdorff, locally Euclidean; not assumed connected) with a compatible metric all of
whose midsets are circles is homeomorphic to `S²`. -/
theorem theorem_B_two {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X 2)
    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H.ManifoldTop)
    (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  _root_.SphereMidsets.theorem_B_two (m := m) hX H hMT hSR hJM hDM

/-- **Theorem B, `n ≥ 3`.** -/
theorem theorem_B_ge_three {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}
    (hn : 3 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  _root_.SphereMidsets.theorem_B_ge_three (m := m) hn hX H₂ hJM hDM Hfam hHSR hUC hVK hSSC hTP

/-- **Theorem B (Theorem 5.2).** Let `n ≥ 2`. A nondegenerate closed topological manifold `X` of
some dimension `m` (compact, Hausdorff, locally Euclidean; not assumed connected) with a
compatible metric all of whose midsets of distinct points are homeomorphic to `S^{n−1}` is
homeomorphic to `Sⁿ`. -/
theorem theorem_B {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}
    (hn : 2 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)
    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H₂.ManifoldTop)
    (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})
    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  _root_.SphereMidsets.theorem_B (m := m) hn hX H₂ hMT hSR hJM hDM Hfam hHSR hUC hVK hSSC hTP

end Paper

end SphereMidsets
