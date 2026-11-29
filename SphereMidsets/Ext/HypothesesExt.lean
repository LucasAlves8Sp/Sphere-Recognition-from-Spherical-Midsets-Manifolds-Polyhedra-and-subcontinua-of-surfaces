module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# External theorems used by the extension (Lemmas 4.5, 4.6, Sections 6–10)

Every one is an explicit hypothesis of the theorems that use it, never an axiom.
-/

@[expose] public section

open Set

namespace SphereMidsets

/-- **Brouwer's invariance of domain** in `ℝᵐ`: a continuous map that is injective on an open set
`U ⊆ ℝᵐ` maps `U` onto an open set.

Source: L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebietes*, Math. Ann. 71
(1912), 305–313; A. Hatcher, *Algebraic Topology*, Theorem 2B.3. Proved here for `m = 1`
(`invarianceOfDomain_one`). -/
def InvarianceOfDomain (m : ℕ) : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
    IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)

end SphereMidsets
