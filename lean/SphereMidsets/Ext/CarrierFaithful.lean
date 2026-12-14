module

public import SphereMidsets.Carrier
public import SphereMidsets.TheoremA

/-!
# Lemma 4.4(b,c) without the added dimension hypothesis

The paper's Lemma 4.4 has no hypothesis `dim X ≤ n`; it obtains `dim X = n` from Lemma 4.3. These
wrappers do the same: the bound comes from Theorem A (with its external hypotheses and an `F₂`
Čech structure `H₂`), so the only change from `carrier_top_equiv` / `carrier_vanish_below` is
that `hdim` is derived instead of assumed.
-/

@[expose] public section

open Set

namespace SphereMidsets

universe u v w w'

variable {X : Type u} [MetricSpace X] [CompactSpace X]

theorem carrier_dim_le [Nontrivial X] {k : ℕ} (hk : 1 ≤ k) (hX : HasSphericalMidsets X (k + 1))
    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})
    (hDM : DimManifold.{u}) : CoveringDimLE X (k + 1) :=
  coveringDim_le_iff.1 (by rw [theorem_A H₂ (by omega) hX hJM hDM])

/-- **Lemma 4.4(b)**, paper-faithful: no dimension hypothesis. -/
theorem carrier_top_equiv' [Nontrivial X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) :
    Nonempty (H.H (k + 1) univ ≃ₗ[F] F) :=
  carrier_top_equiv H hk hX (carrier_dim_le hk hX H₂ hJM hDM) hne

/-- **Lemma 4.4(c)**, paper-faithful: no dimension hypothesis. -/
theorem carrier_vanish_below' [Nontrivial X] {F : Type v} [Field F]
    (H : CechCohomology.{u, v, v, w} X F F) {k : ℕ} (hk : 1 ≤ k)
    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2))
    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0)
    (v : H.H k univ) : v = 0 :=
  carrier_vanish_below H hk hX (carrier_dim_le hk hX H₂ hJM hDM) hne v

end SphereMidsets
