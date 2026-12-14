#!/usr/bin/env python3
"""Generate Challenge.lean and Solution.lean.

The definitions in Challenge.lean are copied verbatim from the statement-layer library files
listed in DEF_FILES (the text between `namespace SphereMidsets` and the final `end SphereMidsets`,
each inside its own section with the file's own `open` line). The theorem statements are written
once below and used for both files: Challenge closes each by `sorry`, Solution by a proof from the
library `SphereMidsets`.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
DEF_FILES = ["Defs", "Cohomology", "Hypotheses", "Pi1Defs", "HypothesesPi1", "HypothesesB"]

def body(name):
    s = (root / "SphereMidsets" / f"{name}.lean").read_text(encoding="utf-8")
    opens = re.findall(r"^open .*$", s, re.M)
    nc = "noncomputable section" in s.split("namespace SphereMidsets")[0]
    i = s.index("namespace SphereMidsets\n") + len("namespace SphereMidsets\n")
    j = s.rindex("end SphereMidsets")
    inner = s[i:j].strip("\n")
    out = [f"/-! ### Copied verbatim from `SphereMidsets/{name}.lean` -/", "",
           f"section {name}", ""]
    if nc:
        out += ["noncomputable section", ""]
    out += opens + ["", inner, ""]
    if nc:
        out += ["end", ""]
    out += [f"end {name}", ""]
    return "\n".join(out)

IMPORTS = """public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Metrizable.Basic
"""

# (name, docstring, statement, proof)
THMS = [
("example_2_1",
 "**Example 2.1** (non-vacuity). The round sphere `Sⁿ ⊆ ℝⁿ⁺¹` with the chordal metric has\nspherical midsets of dimension `n − 1`: every midset is a great `(n − 1)`-sphere.",
 "(n : ℕ) :\n    HasSphericalMidsets (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n",
 "  _root_.SphereMidsets.roundSphere_hasSphericalMidsets n"),
("lemma_4_1",
 "**Lemma 4.1** (connectedness). A nondegenerate compact metric space with spherical midsets\nof dimension `n − 1 ≥ 1` is connected.",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}\n    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : ConnectedSpace X",
 "  hX.connectedSpace hn"),
("lemma_4_2",
 "**Lemma 4.2** (middle cohomology). With spherical midsets of dimension `n − 1`, `n ≥ 2`,\n`Ȟ^q(X; L) = 0` for `1 ≤ q ≤ n − 2`, for every Čech cohomology structure (any coefficients).",
 "{X : Type u} [MetricSpace X] [CompactSpace X] {R : Type v} [CommRing R]\n    {L : Type w} [AddCommGroup L] [Module R L] (H : CechCohomology.{u, v, w, w'} X R L)\n    [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) {q : ℕ} (hq1 : 1 ≤ q)\n    (hq2 : q ≤ n - 2) (v : H.H q univ) : v = 0",
 "  _root_.SphereMidsets.cohomology_vanishing_middle H hn hX hq1 hq2 v"),
("lemma_4_4_b",
 "**Lemma 4.4(b)** (carrier lemma). Spherical midsets of dimension `n − 1`, `n = k + 1 ≥ 2`,\n`F` a field: if `Ȟⁿ(X; F) ≠ 0` then `Ȟⁿ(X; F) ≅ F`. **Added hypothesis** `hdim : dim X ≤ n`: the\npaper has none and obtains `dim X = n` from Theorem A (here: `theorem_A` with `JanosMartin`,\n`DimManifold`).",
 "{X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]\n    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)\n    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))\n    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) : Nonempty (H.H (k + 1) univ ≃ₗ[F] F)",
 "  _root_.SphereMidsets.carrier_top_equiv H hk hX hdim hne"),
("lemma_4_4_c",
 "**Lemma 4.4(c)** (carrier lemma). Under the same hypotheses, `Ȟ^{n−1}(X; F) = 0`. **Added\nhypothesis** `hdim : dim X ≤ n`, as in `lemma_4_4_b`.",
 "{X : Type u} [MetricSpace X] [CompactSpace X] {F : Type v} [Field F]\n    (H : CechCohomology.{u, v, v, w'} X F F) [Nontrivial X] {k : ℕ} (hk : 1 ≤ k)\n    (hX : HasSphericalMidsets X (k + 1)) (hdim : CoveringDimLE X (k + 1))\n    (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) (v : H.H k univ) : v = 0",
 "  _root_.SphereMidsets.carrier_vanish_below H hk hX hdim hne v"),
("theorem_A_general",
 "**Theorem A, general form (Lemma 4.3).** A nondegenerate compact metric space all of whose\nmidsets of distinct points are closed connected `k`-manifolds, `k ≥ 1`, has covering dimension\n`k + 1`. (Connectedness of `X` is assumed here; for spherical midsets it follows from Lemma 4.1.)",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]\n    [ConnectedSpace X] (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) {k : ℕ} (hk : 1 ≤ k)\n    (hmid : ∀ a b : X, a ≠ b → IsClosedManifold (midset a b) k)\n    (hMT : H.ManifoldTop) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :\n    coveringDim X = k + 1",
 "  _root_.SphereMidsets.theorem_A_general H hk hmid hMT hJM hDM"),
("theorem_A",
 "**Theorem A.** Let `n ≥ 2`. A nondegenerate compact metric space with spherical midsets of\ndimension `n − 1` has covering dimension exactly `n`.",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {n : ℕ}\n    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n)\n    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})\n    (hDM : DimManifold.{u}) : coveringDim X = n",
 "  _root_.SphereMidsets.theorem_A H hn hX hJM hDM"),
("lemma_5_1",
 "**Lemma 5.1.** Let `n ≥ 3`. A nondegenerate compact metric space with spherical midsets of\ndimension `n − 1` which is locally path connected and semilocally simply connected is simply\nconnected. (The paper obtains local path connectedness from §2.3; here it is a hypothesis.)",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]\n    [LocallyPathConnectedSpace X] {n : ℕ} (hn : 3 ≤ n) (hX : HasSphericalMidsets X n)\n    (hSL : SemilocallySimplyConnected X) (hUC : UniversalCover.{u}) (hVK : VanKampen.{u})\n    (hSSC : SphereSimplyConnected) : SimplyConnectedSpace X",
 "  have := hX.connectedSpace (by omega)\n  exact _root_.SphereMidsets.lemma_5_1 hX hn hSL hUC hVK hSSC"),
("theorem_B_two",
 "**Theorem B, `n = 2`.** A nondegenerate closed topological manifold of any dimension `m`\n(compact, Hausdorff, locally Euclidean; not assumed connected) with a compatible metric all of\nwhose midsets are circles is homeomorphic to `S²`.",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m : ℕ}\n    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X 2)\n    (H : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H.ManifoldTop)\n    (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)",
 "  _root_.SphereMidsets.theorem_B_two (m := m) hX H hMT hSR hJM hDM"),
("theorem_B_ge_three",
 "**Theorem B, `n ≥ 3`.**",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}\n    (hn : 3 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)\n    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hJM : JanosMartin.{u})\n    (hDM : DimManifold.{u})\n    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)\n    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})\n    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)",
 "  _root_.SphereMidsets.theorem_B_ge_three (m := m) hn hX H₂ hJM hDM Hfam hHSR hUC hVK hSSC hTP"),
("theorem_B",
 "**Theorem B (Theorem 5.2).** Let `n ≥ 2`. A nondegenerate closed topological manifold `X` of\nsome dimension `m` (compact, Hausdorff, locally Euclidean; not assumed connected) with a\ncompatible metric all of whose midsets of distinct points are homeomorphic to `S^{n−1}` is\nhomeomorphic to `Sⁿ`.",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {m n : ℕ}\n    (hn : 2 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] (hX : HasSphericalMidsets X n)\n    (H₂ : CechCohomology.{u, 0, 0, w'} X (ZMod 2) (ZMod 2)) (hMT : H₂.ManifoldTop)\n    (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u}) (hDM : DimManifold.{u})\n    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)\n    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})\n    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)",
 "  _root_.SphereMidsets.theorem_B (m := m) hn hX H₂ hMT hSR hJM hDM Hfam hHSR hUC hVK hSSC hTP"),
]

def thm_block(name, doc, stmt, proof):
    p = proof if proof.lstrip().startswith(("have", "exact")) or "\n" in proof else proof
    if "\n" in proof or proof.lstrip().startswith("have"):
        prf = " := by\n" + proof
    else:
        prf = " :=\n" + proof
    return f"/-- {doc} -/\ntheorem {name} {stmt}{prf}\n"

def thm_sorry(name, doc, stmt):
    return f"/-- {doc} -/\ntheorem {name} {stmt} := by\n  sorry\n"

HEADER_C = '''module

{imports}
/-!
# Sphere recognition from spherical midsets — statement surface

Statements of the results of the paper *Sphere recognition from spherical midsets: closed
manifolds, finite polyhedra, and subcontinua of surfaces* (Lucas Alves de Almeida) that this
project formalizes: Theorem A (both forms), Theorem B for every `n ≥ 2`, and the lemmas they rest
on (Example 2.1, Lemma 4.1 in its sphere form, Lemmas 4.2, 4.4(b,c) — with the added hypothesis
`dim X ≤ n` — and Lemma 5.1 — with the added hypothesis of local path connectedness, which the
paper derives in §2.3). Every theorem below is closed by `sorry` **in
this file only**; it is proved, under the same name and with the same statement, in
`Solution.lean` from the library `SphereMidsets`. The definitions are copied verbatim from the
library (see the section headers).

**External theorems are explicit hypotheses, never axioms.** Mathlib lacks Čech cohomology,
covering-dimension theory, the universal cover, van Kampen, `π₁(Sⁿ) = 0` and the Poincaré
conjecture. They enter as:

* the structure `CechCohomology X R L` (properties (C1)–(C4) of the paper and normalizations);
* `Prop`s about all spaces: `JanosMartin`, `DimManifold`, `UniversalCover`, `VanKampen`,
  `SphereSimplyConnected`, `TopPoincare`;
* `Prop`s about a given Čech structure: `CechCohomology.ManifoldTop`,
  `CechCohomology.SurfaceRecognition`, and the **bundled** `CechCohomology.HomotopySphereRecognition`
  (universal coefficients, Poincaré duality, CW type, Hurewicz, Whitehead).

Each is a published theorem (true for actual Čech cohomology when it is about `H`); the docstrings
give sources. Lean does not check these facts.

`LoopsTrivial` is copied with its file but used in no statement. Not formalized **in this file
(part 1)**: Theorem C, Theorem D, Sections 6–10, Lemmas 4.5, 4.6, 7.1. Part of that material is
in `ChallengeExt.lean` (part 2); see `README.md` for what remains unformalized.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

'''

def main():
    defs = "\n".join(body(n) for n in DEF_FILES)
    univ = "universe u v w w'\n\nopen ContinuousMap\n\nnamespace Paper\n\n"
    ch = HEADER_C.format(imports=IMPORTS) + defs + "\n" + univ + "\n".join(
        thm_sorry(n, d, s) for (n, d, s, _) in THMS) + "\nend Paper\n\nend SphereMidsets\n"
    so = ('''module

public import SphereMidsets

/-!
# Proved solution

Every theorem below has the same name and statement as its counterpart in `Challenge.lean`; the
proofs are in the library `SphereMidsets`. The definitions used in the statements are those of
the library, which `Challenge.lean` copies verbatim.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

''' + univ + "\n".join(thm_block(*t) for t in THMS) + "\nend Paper\n\nend SphereMidsets\n")
    (root / "Challenge.lean").write_text(ch, encoding="utf-8")
    (root / "Solution.lean").write_text(so, encoding="utf-8")
    names = [f"SphereMidsets.Paper.{t[0]}" for t in THMS]
    import json
    cfg = {"challenge_module": "Challenge", "solution_module": "Solution",
           "theorem_names": names, "definition_names": [],
           "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "enable_nanoda": True}
    (root / "comparator.json").write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")

main()
