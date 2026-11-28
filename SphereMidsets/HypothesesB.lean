module

public import SphereMidsets.Hypotheses
public import SphereMidsets.HypothesesPi1
public import Mathlib.Topology.Homotopy.Equiv

/-!
# External theorems used in Theorem B for `n ≥ 3`

* `CechCohomology.HomotopySphereRecognition` (**bundled**): Steps 2 (second half) to 4 of the
  proof of Theorem 5.2 in the paper — universal coefficients, Poincaré duality, CW homotopy type,
  Hurewicz and Whitehead, and the agreement of Čech and singular cohomology on manifolds — packaged
  as one statement about a family of Čech cohomology structures.
* `TopPoincare`: the topological generalized Poincaré conjecture (a theorem: Perelman, Freedman,
  Newman), in the form of Mathlib's `proof_wanted ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere`
  (restricted to compact manifolds of dimension `≥ 3`).
-/

@[expose] public section

open Set ContinuousMap

namespace SphereMidsets

universe u w

/-- **Homotopy-sphere recognition from cohomology** (bundled hypothesis). Let `n ≥ 3` and let `X`
be a closed connected `n`-manifold which is simply connected and has `Ȟⁱ(X; L) = 0` for
`1 ≤ i ≤ n − 2` and every abelian group `L`. Then `X` is homotopy equivalent to `Sⁿ`.

True when `Hfam L` is Čech cohomology with coefficients in `L`; this is Steps 2–4 of the proof of
Theorem 5.2 in the paper: Čech and singular cohomology agree on manifolds (E. H. Spanier,
*Algebraic Topology*, Corollary 6.9.5 and Theorem 6.9.1); taking `L = Hᵢ(X; ℤ)` (a countable
group, hence realised in every universe) the universal coefficient theorem (Hatcher, Theorem 3.2)
gives `Hᵢ(X; ℤ) = 0` for `1 ≤ i ≤ n − 2`; `X` is orientable (Hatcher, Proposition 3.25), so
Poincaré duality (Hatcher, Theorem 3.30, Proposition 3.29) gives `H_{n−1}(X; ℤ) = 0`,
`Hₙ(X; ℤ) ≅ ℤ`, `Hᵢ = 0` for `i > n`; a compact manifold has the homotopy type of a CW complex
(Hatcher, Corollary A.12), and the Hurewicz theorem (Hatcher, Theorem 4.32) and Whitehead's
theorem (Hatcher, Corollary 4.33) give `X ≃ Sⁿ`. -/
def CechCohomology.HomotopySphereRecognition {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L) (n : ℕ) : Prop :=
  3 ≤ n → IsClosedManifold X n → SimplyConnectedSpace X →
    (∀ (L : Type u) [AddCommGroup L] (i : ℕ), 1 ≤ i → i ≤ n - 2 → ∀ v : (Hfam L).H i univ, v = 0) →
    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- **Topological Poincaré conjecture** in dimension `n ≥ 3`: a compact Hausdorff topological
`n`-manifold homotopy equivalent to `Sⁿ` is homeomorphic to `Sⁿ`.

Sources: M. H. A. Newman, *The engulfing theorem for topological manifolds*, Ann. of Math. 84
(1966), Theorem 7 (`n ≥ 5`); M. H. Freedman, *The topology of four-dimensional manifolds*,
J. Differential Geom. 17 (1982), Theorem 1.6 (`n = 4`); G. Perelman (2002–2003), see J. Morgan and
G. Tian, *Ricci flow and the Poincaré conjecture*, Corollary 0.2(a), together with E. Moise's
triangulation theorem (`n = 3`). This is Mathlib's
`proof_wanted ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere`
(`Wanted/Geometry/Manifold/PoincareConjecture.lean`), restricted to compact `M` and `n ≥ 3`. -/
def TopPoincare (n : ℕ) : Prop :=
  3 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end SphereMidsets
