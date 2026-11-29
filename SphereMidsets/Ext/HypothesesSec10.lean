module

public import SphereMidsets.Ext.DefsExt
public import SphereMidsets.HypothesesB

/-!
# External theorems used in Section 10 (consequences under further hypotheses)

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
`1 ≤ i ≤ n − 2`; Hurewicz (Hatcher, Theorem 4.32) and Whitehead (Hatcher, Theorem 4.5). -/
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

end SphereMidsets
