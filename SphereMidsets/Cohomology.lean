module

public import SphereMidsets.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Topology.Metrizable.Basic

/-!
# The Čech cohomology hypothesis (paper, §2.2)

Mathlib has no Čech cohomology. The cohomological arguments of the paper are therefore carried out
relative to an explicit structure `CechCohomology X R L`. It records groups `H q C` (standing for
`Ȟ^q(C; L)` for closed `C ⊆ X`), restriction maps, Mayer–Vietoris connecting maps, and exactly the
properties (C1)–(C4) of the paper that the proofs use, each stated only for **closed** subsets of a
compact metrizable space `X`, together with normalizations for spheres.

**Satisfiability.** Čech cohomology (equivalently Alexander–Spanier cohomology, Spanier,
*Algebraic Topology*, 6.8–6.9) of a compact metrizable space with coefficients in an `R`-module `L`
satisfies every field; the docstring of each field gives the reference. This is a literature fact,
not checked in Lean. **Non-degeneracy.** The fields `sphere_top` (the top cohomology of a sphere is
`L`) exclude the all-zero "cohomology", so no theorem whose conclusion is not itself about `H`
can become vacuous through a degenerate instance.

Further properties that hold for Čech cohomology but are only needed by some theorems are stated
as separate hypotheses (`CechCohomology.ManifoldTop`, etc.) in `SphereMidsets/Hypotheses.lean`;
every theorem takes exactly the ones it uses.
-/

@[expose] public section

open Set

namespace SphereMidsets

universe u v w w'

/-- **Čech cohomology data and properties** for closed subsets of a compact metrizable space `X`,
with coefficients in an `R`-module `L` (paper, §2.2, properties (C1)–(C4)). -/
structure CechCohomology (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (R : Type v) [CommRing R]
    (L : Type w) [AddCommGroup L] [Module R L] where
  /-- `H q C` is the Čech cohomology group `Ȟ^q(C; L)` of a closed subset `C ⊆ X`. On non-closed
  sets only `res`, `res_refl`, `res_trans` and `δ` mention `H`; no property is required there, so
  any value (e.g. the Čech cohomology of `closure C`) satisfies the structure. -/
  H : ℕ → Set X → Type w'
  /-- The group structure on `Ȟ^q(C; L)`. -/
  [addCommGroup : ∀ q C, AddCommGroup (H q C)]
  /-- The `R`-module structure on `Ȟ^q(C; L)`. -/
  [module : ∀ q C, Module R (H q C)]
  /-- Restriction `Ȟ^q(D) → Ȟ^q(C)` along an inclusion `C ⊆ D`. -/
  res : ∀ (q : ℕ) {C D : Set X}, C ⊆ D → H q D →ₗ[R] H q C
  /-- Restriction along the identity is the identity. -/
  res_refl : ∀ (q : ℕ) (C : Set X) (u : H q C), res q (subset_refl C) u = u
  /-- Restrictions compose. -/
  res_trans : ∀ (q : ℕ) {C D E : Set X} (h₁ : C ⊆ D) (h₂ : D ⊆ E) (u : H q E),
    res q h₁ (res q h₂ u) = res q (h₁.trans h₂) u
  /-- The Mayer–Vietoris connecting map `δ : Ȟ^q(A ∩ B) → Ȟ^{q+1}(A ∪ B)`. -/
  δ : ∀ (q : ℕ) (A B : Set X), H q (A ∩ B) →ₗ[R] H (q + 1) (A ∪ B)
  /-- (C1) closed Mayer–Vietoris: `δ` followed by restriction to `A` is zero
  (exactness of the Mayer–Vietoris sequence of two closed subsets of a compact space for
  Čech = Alexander–Spanier cohomology: Spanier, *Algebraic Topology*, Chapter 6, §§6.1 and 6.6;
  Eilenberg–Steenrod, *Foundations*, Chapters I §15 and X; citation at section level). -/
  mv_res_δ_left : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    res (q + 1) subset_union_left (δ q A B w) = 0
  /-- (C1) `δ` followed by restriction to `B` is zero. -/
  mv_res_δ_right : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    res (q + 1) subset_union_right (δ q A B w) = 0
  /-- (C1) exactness at `Ȟ^{q+1}(A ∪ B)`: a class restricting to zero on `A` and on `B` is in the
  image of `δ`. -/
  mv_exact_union : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ u : H (q + 1) (A ∪ B),
    res (q + 1) subset_union_left u = 0 → res (q + 1) subset_union_right u = 0 →
      ∃ w : H q (A ∩ B), δ q A B w = u
  /-- (C1) exactness at `Ȟ⁰(A ∪ B)`: a degree-0 class restricting to zero on `A` and `B` is zero. -/
  mv_exact_union_zero : ∀ (A B : Set X), IsClosed A → IsClosed B → ∀ u : H 0 (A ∪ B),
    res 0 subset_union_left u = 0 → res 0 subset_union_right u = 0 → u = 0
  /-- (C1) exactness at `Ȟ^q(A) ⊕ Ȟ^q(B)`: classes agreeing on `A ∩ B` come from `A ∪ B`. -/
  mv_exact_mid : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ (a : H q A) (b : H q B),
    res q inter_subset_left a = res q inter_subset_right b →
      ∃ u : H q (A ∪ B), res q subset_union_left u = a ∧ res q subset_union_right u = b
  /-- (C1) exactness at `Ȟ^q(A ∩ B)`: the kernel of `δ` consists of the differences of
  restrictions. -/
  mv_exact_inter : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ w : H q (A ∩ B),
    δ q A B w = 0 → ∃ (a : H q A) (b : H q B), w = res q inter_subset_left a - res q inter_subset_right b
  /-- (C1) `δ` vanishes on differences of restrictions. -/
  mv_δ_diff : ∀ (q : ℕ) (A B : Set X), IsClosed A → IsClosed B → ∀ (a : H q A) (b : H q B),
    δ q A B (res q inter_subset_left a - res q inter_subset_right b) = 0
  /-- (C2) **Tautness** of closed subsets (Spanier 6.6.2–6.6.3): if a class on a closed set `D`
  restricts to zero on a closed `C ⊆ D`, it restricts to zero on every closed subset of `D` inside
  some open neighbourhood `W` of `C`. -/
  taut : ∀ (q : ℕ) {C D : Set X} (hCD : C ⊆ D), IsClosed C → IsClosed D → ∀ u : H q D,
    res q hCD u = 0 → ∃ W : Set X, IsOpen W ∧ C ⊆ W ∧
      ∀ (N : Set X) (hN : N ⊆ D), IsClosed N → N ⊆ W → res q hN u = 0
  /-- (C3) **Vanishing above the covering dimension** (Hurewicz–Wallman, Ch. VIII): if `C` has
  covering dimension `≤ m`, then `Ȟ^q(C) = 0` for `q > m`. -/
  dim_vanish : ∀ (C : Set X) (m : ℕ), IsClosed C → CoveringDimLE C m → ∀ q : ℕ, m < q →
    ∀ u : H q C, u = 0
  /-- (C3) if `C` has covering dimension `≤ m`, restriction `Ȟ^m(C) → Ȟ^m(C')` is onto for closed
  `C' ⊆ C` (from `Ȟ^{m+1}(C, C') = 0` and the exact sequence of the pair). -/
  dim_surj : ∀ (C C' : Set X) (m : ℕ) (h : C' ⊆ C), IsClosed C → IsClosed C' →
    CoveringDimLE C m → Function.Surjective (res m h)
  /-- Normalization: for a closed `K ⊆ X` homeomorphic to the sphere `S^{n−1} ⊂ ℝⁿ`, `n ≥ 2`,
  `Ȟ^{n−1}(K; L) ≅ L` (Spanier 6.9 and the cohomology of spheres). -/
  sphere_top : ∀ (n : ℕ) (K : Set X), 2 ≤ n → IsClosed K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → Nonempty (H (n - 1) K ≃ₗ[R] L)
  /-- Normalization: for `K ≅ S^{n−1}`, `Ȟ^q(K; L) = 0` for `0 < q ≠ n − 1`. -/
  sphere_vanish : ∀ (n : ℕ) (K : Set X) (q : ℕ), 2 ≤ n → IsClosed K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → 0 < q → q ≠ n - 1 →
      ∀ u : H q K, u = 0
  /-- (C4) A proper closed subset `E` of a closed `K ≅ S^{n−1}`, `n ≥ 2`, has `Ȟ^{n−1}(E; L) = 0`
  (Alexander duality, Spanier 6.2; or directly: `E` misses a point, so it embeds in a cube
  `I^{n−1}` and `Ȟ^{n−1}(I^{n−1}) = 0 → Ȟ^{n−1}(E)` is onto because `dim I^{n−1} = n − 1`). -/
  sphere_proper : ∀ (n : ℕ) (K E : Set X), 2 ≤ n → IsClosed K → IsClosed E → E ⊆ K → E ≠ K →
    Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → ∀ u : H (n - 1) E, u = 0
  /-- Degree zero: for closed `C ⊆ D` with `C` connected, restriction `Ȟ⁰(D) → Ȟ⁰(C)` is onto
  (constant classes restrict to all of `Ȟ⁰(C) = L`; Spanier 6.4). -/
  h0_surj : ∀ (C D : Set X) (h : C ⊆ D), IsClosed C → IsClosed D → IsConnected C →
    Function.Surjective (res 0 h)
  /-- Countability: with countable coefficients, the Čech cohomology of the compact metrizable
  space `X` is countable (direct limit over a countable cofinal sequence of finite open covers;
  Eilenberg–Steenrod, Ch. IX). -/
  countable : Countable L → ∀ q : ℕ, Countable (H q univ)

attribute [instance] CechCohomology.addCommGroup CechCohomology.module

end SphereMidsets
