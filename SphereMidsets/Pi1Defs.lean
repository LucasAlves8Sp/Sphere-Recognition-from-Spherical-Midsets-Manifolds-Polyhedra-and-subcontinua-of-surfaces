module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Fundamental-group definitions used in the statements

The inclusion of a subset, the inclusion of a smaller subset into a larger one, and the image of
`π₁(A, x)` in `π₁(X, x)`. They are copied verbatim into `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open Set

namespace SphereMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The inclusion of a subset as a continuous map. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The image `G(A, x) ≤ π₁(X, x)` of `π₁(A, x)` under the inclusion. -/
def imgSub (A : Set X) (x : X) (hx : x ∈ A) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map (incl A) ⟨x, hx⟩).range

/-- The inclusion `A' ↪ A` of a smaller subset, as a continuous map. -/
def inclSub {A' A : Set X} (h : A' ⊆ A) : C(A', A) := ⟨inclusion h, continuous_inclusion h⟩

end SphereMidsets
