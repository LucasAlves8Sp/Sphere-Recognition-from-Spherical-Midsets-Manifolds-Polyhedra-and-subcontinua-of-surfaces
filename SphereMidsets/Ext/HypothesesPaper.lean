module

public import SphereMidsets.Ext.DefsExt
public import SphereMidsets.Cohomology
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Results of the paper itself that are NOT formalized, stated as explicit hypotheses

**Read this first.** Unlike the external hypotheses elsewhere, which are published classical
theorems, the four statements below are results *of the paper being formalized* (Theorem 7.5,
Theorem 8.1, Proposition 9.1, Lemma 9.4). Their proofs need Jordan–Schoenflies, winding numbers,
descriptive set theory (Jankov–von Neumann, Kuratowski–Ulam), Yagasaki's extension theorem, the
van Kampen obstruction, Claytor's planarity theorem and the theory of planar Peano continua, none
of which is in Mathlib, and they are not proved here. A theorem that uses one of them is only a
check that the paper's argument *assembles* correctly from them; it adds no confidence in these
four results themselves.
-/

@[expose] public section

open Set

namespace SphereMidsets

universe u w

/-- **[Paper, Theorem 7.5 — not formalized]** For circle midsets, `X` contains no boundary chart.
(The paper proves it for a continuum with circle midsets; it uses local connectedness from §2.3.)
-/
def PaperTheorem_7_5 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → HasSphericalMidsets X 2 →
    ∀ O : Set X, ¬ IsBoundaryChart O

/-- **[Paper, Theorem 8.1 — not formalized]**, for a given Čech structure `H` with field
coefficients: if `dim_F Ȟ¹(X; F) ≥ 2`, then `X` embeds in `S²`. -/
def CechCohomology.PaperTheorem_8_1 {X : Type u} [MetricSpace X] [CompactSpace X] {F : Type}
    [Field F] (H : CechCohomology.{u, 0, 0, w} X F F) : Prop :=
  HasSphericalMidsets X 2 → 2 ≤ Module.rank F (H.H 1 univ) →
    ∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e

/-- **[Paper, Proposition 9.1 — not formalized]** For circle midsets, if `X` embeds in `S²` then
`X ≅ S²`. -/
def PaperProposition_9_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → HasSphericalMidsets X 2 →
    (∃ e : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding e) →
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
