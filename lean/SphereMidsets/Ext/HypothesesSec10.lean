module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Rat
public import SphereMidsets.Ext.DefsExt
public import SphereMidsets.HypothesesB
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# External theorems used in Section 10, and unformalized results of the paper (Sections 7–9)

Explicit hypotheses, never axioms.
-/

@[expose] public section

open Set ContinuousMap

namespace SphereMidsets

universe u w

/-- **Compact ANRs are locally nice**: a compact ANR is locally path connected and semilocally
simply connected (it is locally contractible).

Source: K. Borsuk, *Theory of Retracts*, 1967, Ch. IV and V; S.-T. Hu, *Theory of Retracts*,
1965, Ch. III (ANRs are locally contractible); a locally contractible space is locally path
connected and semilocally simply connected. -/
def ANRLocallyNice : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y], IsCompactANR Y →
    LocallyPathConnectedSpace Y ∧ SemilocallySimplyConnected Y

/-- **Homotopy-sphere recognition for compact ANRs** (bundled hypothesis, the classical part of
the proof of Proposition 10.1(b) of the paper). Let `n ≥ 3` and let `X` be a simply connected
compact ANR with `Ȟⁱ(X; L) = 0` for `1 ≤ i ≤ n − 2` and all abelian groups `L`, and, for
`F = ℚ` and every `F = F_p`, `Ȟ^{n−1}(X; F) = 0`, `Ȟⁿ(X; F) ≅ F` and `Ȟ^q(X; F) = 0` for `q > n`.
Then `X ≃ Sⁿ`.

True when the structures are Čech cohomology: J. E. West, *Mapping Hilbert cube manifolds to
ANR's*, Ann. of Math. 106 (1977) (a compact ANR has the homotopy type of a finite CW complex, so
its integral homology is finitely generated); Čech = singular cohomology on compact ANRs
(Spanier, Ch. 6 §9); the universal coefficient theorem (Hatcher, Theorem 3.2) gives
`H_{n−1} = 0`, `Hₙ ≅ ℤ`, `H_q = 0` for `q > n` and (with the first hypothesis) `Hᵢ = 0` for
`1 ≤ i ≤ n − 2`; Hurewicz (Hatcher, Theorem 4.32) and Whitehead (Hatcher, Theorem 4.5 and Corollary 4.33). -/
def CechCohomology.ANRHomotopySphereRecognition {X : Type u} [MetricSpace X] [CompactSpace X]
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)
    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)
    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))
    (n : ℕ) : Prop :=
  3 ≤ n → IsCompactANR X → SimplyConnectedSpace X →
    (∀ (L : Type u) [AddCommGroup L] (i : ℕ), 1 ≤ i → i ≤ n - 2 → ∀ v : (Hfam L).H i univ, v = 0) →
    (∀ v : HQ.H (n - 1) univ, v = 0) → Nonempty (HQ.H n univ ≃ₗ[ℚ] ℚ) →
    (∀ q, n < q → ∀ v : HQ.H q univ, v = 0) →
    (∀ (p : ℕ) [Fact p.Prime], (∀ v : (HP p).H (n - 1) univ, v = 0) ∧
      Nonempty ((HP p).H n univ ≃ₗ[ZMod p] ZMod p) ∧ ∀ q, n < q → ∀ v : (HP p).H q univ, v = 0) →
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- **Busemann G-spaces of dimension `2 ≤ n ≤ 4` are manifolds**: a compact Busemann G-space of
covering dimension `n`, `2 ≤ n ≤ 4`, is a topological `n`-manifold without boundary.

Sources: H. Busemann, *The Geometry of Geodesics* (n ≤ 2); B. Krakus, *Any 3-dimensional G-space is
a manifold*, Bull. Acad. Polon. Sci. 16 (1968) (n = 3); P. Thurston, *4-dimensional Busemann
G-spaces are 4-manifolds*, Differential Geom. Appl. 6 (1996) (n = 4); see D. M. Halverson and
D. Repovš, *The Bing–Borsuk and the Busemann conjectures*, Math. Commun. 13 (2008), Theorems 4.1,
4.4, 4.5 (the paper's [13]). -/
def BusemannManifold (n : ℕ) : Prop :=
  2 ≤ n → n ≤ 4 → ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y], IsBusemannGSpace Y →
    coveringDim Y = n → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) Y)

/-! ## Results of the paper itself that are NOT formalized, stated as explicit hypotheses

**Read this first.** Unlike the external hypotheses elsewhere, which are published classical
theorems, the four statements below are results *of the paper being formalized* (Theorem 7.5,
Theorem 8.1, Proposition 9.1, Lemma 9.4). Their proofs need Jordan–Schoenflies, winding numbers,
descriptive set theory (Jankov–von Neumann, Kuratowski–Ulam), Yagasaki's extension theorem, the
van Kampen obstruction, Claytor's planarity theorem and the theory of planar Peano continua, none
of which is in Mathlib, and they are not proved here. A theorem that uses one of them is only a
check that the paper's argument *assembles* correctly from them; it adds no confidence in these
four results themselves.
-/


/-- **[Paper, Theorem 7.5 — not formalized]** For a (locally connected, as in §2.3 of the paper)
nondegenerate compact metric space with circle midsets, `X` contains no boundary chart. -/
def PaperTheorem_7_5 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → ∀ O : Set X, ¬ IsBoundaryChart O

/-- **[Paper, Theorem 8.1 — not formalized]**, for a given Čech structure `H` with field
coefficients: if `dim_F Ȟ¹(X; F) ≥ 2`, then `X` embeds in `S²`. -/
def CechCohomology.PaperTheorem_8_1 {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type}
    [Field F] (H : CechCohomology.{u, 0, 0, w} X F F) : Prop :=
  Nontrivial X → LocallyConnectedSpace X → HasSphericalMidsets X 2 →
    2 ≤ Module.rank F (H.H 1 univ) →
    ∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e

/-- **[Paper, Proposition 9.1 — not formalized]** For circle midsets, if `X` embeds in `S²` then
`X ≅ S²`. -/
def PaperProposition_9_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → (∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e) →
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- **[Paper, Lemma 9.4 — not formalized]**, for a given Čech structure `H` with `F₂`
coefficients on `Z`: let `Z` be a nondegenerate Peano continuum without cut points, embedded as a
proper subset of a closed connected surface `M`, with `dim Ȟ¹(Z; F₂) < ∞`. Then `Z` contains an
open arc or a boundary chart. -/
def CechCohomology.PaperLemma_9_4 {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    (H : CechCohomology.{u, 0, 0, w} Z (ZMod 2) (ZMod 2)) : Prop :=
  Nontrivial Z → ConnectedSpace Z → LocallyConnectedSpace Z →
    (∀ z : Z, IsPreconnected ({z}ᶜ : Set Z)) →
    Module.rank (ZMod 2) (H.H 1 univ) < Cardinal.aleph0 →
    ∀ (M : Type u) [TopologicalSpace M], IsClosedSurface M →
      ∀ e : Z → M, Topology.IsEmbedding e → ¬ Function.Surjective e →
        HasOpenArc Z ∨ ∃ O : Set Z, IsBoundaryChart O

end SphereMidsets
