module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Rat
public import SphereMidsets.Defs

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

universe u

/-- **Loveland's local connectedness theorem**, in the form used in §2.3 of the paper: a
nondegenerate compact metric space whose midsets are all homeomorphic to `S^{n−1}`, `n ≥ 2`, is
locally connected (hence a Peano continuum).

Source: L. D. Loveland, *Metric spaces with connected midsets*, Houston J. Math. 3 (1977),
495–501, Theorems 2.2–2.3, which the paper applies to midsets that are nondegenerate,
path-connected, locally connected continua. Only the case of spherical midsets is stated here.

**Now a theorem**: `SphereMidsets.lovelandLocallyConnected_holds`
(`SphereMidsets/Ext/LocallyConnected.lean`, Proposition 2.4 of the paper), so the theorems that
still take it as a hypothesis (`lemma_4_6_loveland`, `theorem_9_5`) have unconditional versions
(`lemma_4_6_unconditional`, `theorem_9_5_unconditional`). -/
def LovelandLocallyConnected : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] (n : ℕ), 2 ≤ n → Nontrivial Y →
    HasSphericalMidsets Y n → LocallyConnectedSpace Y

end SphereMidsets
