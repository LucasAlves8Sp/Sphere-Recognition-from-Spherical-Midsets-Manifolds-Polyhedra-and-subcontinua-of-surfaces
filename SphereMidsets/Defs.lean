module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Basic definitions

The definitions of the paper used in the statements: midsets, comparison functions, the two
sides of a pair of sites, spherical midsets, closed manifolds and Lebesgue covering dimension.
They are copied verbatim into `Challenge.lean`.
-/

@[expose] public section

open Set

namespace SphereMidsets

section Metric

variable {X : Type*} [MetricSpace X]

/-- The **midset** `M(a, b) = {x | d(x, a) = d(x, b)}` of two points (paper, §1.1). -/
def midset (a b : X) : Set X := {x | dist x a = dist x b}

/-- The **comparison function** `f_{(a,b)}(x) = d(x, a) − d(x, b)` (paper, §2.1). -/
def cmp (a b : X) (x : X) : ℝ := dist x a - dist x b

/-- The closed side `D⁻_{(a,b)} = {x | f_{(a,b)}(x) ≤ 0}`, which contains the site `a`. -/
def closedSideNeg (a b : X) : Set X := {x | cmp a b x ≤ 0}

/-- The closed side `D⁺_{(a,b)} = {x | f_{(a,b)}(x) ≥ 0}`, which contains the site `b`. -/
def closedSidePos (a b : X) : Set X := {x | 0 ≤ cmp a b x}

/-- The open side `U⁻_{(a,b)} = {x | f_{(a,b)}(x) < 0}`. -/
def openSideNeg (a b : X) : Set X := {x | cmp a b x < 0}

/-- The open side `U⁺_{(a,b)} = {x | f_{(a,b)}(x) > 0}`. -/
def openSidePos (a b : X) : Set X := {x | 0 < cmp a b x}

end Metric

/-- `(X, d)` has **spherical midsets of dimension `n − 1`**: the midset of any two distinct points,
with the subspace topology, is homeomorphic to the unit sphere `S^{n−1}` of `ℝⁿ`
(paper, §1.2). For `n = 2` these are *circle midsets*. -/
def HasSphericalMidsets (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ a b : X, a ≠ b →
    Nonempty (midset a b ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `K` is a **closed connected topological `k`-manifold**: a compact, connected (in particular
nonempty) Hausdorff space that is locally homeomorphic to `ℝᵏ`, i.e. it admits an atlas of charts
to `EuclideanSpace ℝ (Fin k)`. Manifolds are without boundary; compact Hausdorff locally Euclidean
spaces are second countable and metrizable. -/
def IsClosedManifold (K : Type*) [TopologicalSpace K] (k : ℕ) : Prop :=
  CompactSpace K ∧ T2Space K ∧ ConnectedSpace K ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) K)

/-- **Lebesgue covering dimension at most `m`**: every finite open cover of `X` has a finite open
refinement of order at most `m + 1`, i.e. each point lies in at most `m + 1` of its members
(Engelking, *Dimension Theory*, 1.6.7 and 3.1.1; Hurewicz–Wallman, Ch. V). This is the standard
Lebesgue covering dimension for normal spaces, in particular for the compact metric spaces used
here; the empty space gets dimension `0` rather than `−1`. -/
def CoveringDimLE (X : Type*) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ (N : ℕ) (U : Fin N → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ (M : ℕ) (V : Fin M → Set X), (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ ∀ x, {j | x ∈ V j}.ncard ≤ m + 1

/-- The **Lebesgue covering dimension** of `X`, in `ℕ∞` (`⊤` if there is no finite bound). -/
noncomputable def coveringDim (X : Type*) [TopologicalSpace X] : ℕ∞ :=
  ⨅ (m : ℕ) (_ : CoveringDimLE X m), (m : ℕ∞)

end SphereMidsets
