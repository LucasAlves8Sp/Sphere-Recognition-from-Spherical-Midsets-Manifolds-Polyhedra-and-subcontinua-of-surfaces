module

public import SphereMidsets.Defs

/-!
# Definitions used in the statements of Section 10

Compact absolute neighbourhood retracts and Busemann G-spaces. They are copied verbatim into the
extension's challenge file.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

universe u

/-- A compact metric space `X` is an **ANR** (absolute neighbourhood retract for metric spaces)
if whenever it is embedded as a closed subset of a metric space `Y`, it is a retract of an open
neighbourhood (Borsuk, *Theory of Retracts*, 1967, Ch. IV; for a compact space it suffices to
test one embedding into the Hilbert cube, so quantifying over `Y` in the universe of `X` loses
nothing). -/
def IsCompactANR (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (i : X → Y), IsClosedEmbedding i →
    ∃ U : Set Y, IsOpen U ∧ range i ⊆ U ∧
      ∃ r : U → X, Continuous r ∧ ∀ (x : X) (hx : i x ∈ U), r ⟨i x, hx⟩ = x

/-- A **Busemann G-space** (H. Busemann, *The Geometry of Geodesics*, 1955, §8): a finitely
compact (proper) metric space that is Menger convex, in which segments can be prolonged locally,
and in which prolongations are unique. -/
def IsBusemannGSpace (X : Type u) [MetricSpace X] : Prop :=
  ProperSpace X ∧
  (∀ x z : X, x ≠ z → ∃ y : X, x ≠ y ∧ y ≠ z ∧ dist x y + dist y z = dist x z) ∧
  (∀ p : X, ∃ ρ > 0, ∀ x z : X, dist x p < ρ → dist z p < ρ → x ≠ z →
    ∃ y : X, z ≠ y ∧ dist x z + dist z y = dist x y) ∧
  (∀ x z y₁ y₂ : X, x ≠ z → dist x z + dist z y₁ = dist x y₁ → dist x z + dist z y₂ = dist x y₂ →
    dist z y₁ = dist z y₂ → y₁ = y₂)

end SphereMidsets
