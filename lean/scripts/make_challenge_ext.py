#!/usr/bin/env python3
"""Generate ChallengeExt.lean, SolutionExt.lean and comparator-ext.json (the extension:
Lemmas 4.5, 4.6, 7.1, 7.3, Section 10, Corollary 9.3, Theorem 9.5).

Definitions are copied verbatim from the statement-layer files listed in DEF_FILES."""
import json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
DEF_FILES = ["Defs", "Cohomology", "Hypotheses", "Pi1Defs", "HypothesesPi1", "HypothesesB",
             "Ext/DefsExt", "Ext/HypothesesExt", "Ext/HypothesesSec10"]

def body(name):
    s = (root / "SphereMidsets" / f"{name}.lean").read_text(encoding="utf-8")
    opens = re.findall(r"^open .*$", s.split("namespace SphereMidsets")[0], re.M)
    nc = "noncomputable section" in s.split("namespace SphereMidsets")[0]
    i = s.index("namespace SphereMidsets\n") + len("namespace SphereMidsets\n")
    j = s.rindex("end SphereMidsets")
    sec = name.replace("/", "_")
    out = [f"/-! ### Copied verbatim from `SphereMidsets/{name}.lean` -/", "", f"section {sec}", ""]
    if nc: out += ["noncomputable section", ""]
    out += opens + ["", s[i:j].strip("\n"), ""]
    if nc: out += ["end", ""]
    out += [f"end {sec}", ""]
    return "\n".join(out)

def mathlib_imports():
    imps = set()
    for n in DEF_FILES:
        s = (root / "SphereMidsets" / f"{n}.lean").read_text(encoding="utf-8")
        imps |= set(re.findall(r"^public import (Mathlib\.\S+)$", s, re.M))
    imps |= {"Mathlib.Algebra.Module.LinearMap.Defs", "Mathlib.Topology.UnitInterval",
             "Mathlib.Analysis.Complex.Circle", "Mathlib.Topology.Homotopy.Equiv",
             "Mathlib.Data.Set.Card", "Mathlib.Topology.Metrizable.Basic",
             "Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected",
             "Mathlib.Topology.Covering.Basic", "Mathlib.Data.ENat.Lattice"}
    return "".join(f"public import {m}\n" for m in sorted(imps))

C = "{X : Type u} [MetricSpace X] [CompactSpace X]"
THMS = [
("lemma_4_4_b",
 "**Lemma 4.4(b)**, paper-faithful (no dimension hypothesis; `dim X ≤ n` is derived from\nTheorem A, whose external hypotheses and `F₂` structure `H₂` are therefore needed).",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]\n    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)\n    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))\n    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0) :\n    Nonempty (H.H (k + 1) univ ≃ₗ[F] F)",
 "  _root_.SphereMidsets.carrier_top_equiv' H hk hX H₂ hJM hDM hne"),
("lemma_4_4_c",
 "**Lemma 4.4(c)**, paper-faithful (no dimension hypothesis).",
 "{X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X] {F : Type} [Field F]\n    (H : CechCohomology.{u, 0, 0, w} X F F) {k : ℕ} (hk : 1 ≤ k)\n    (hX : HasSphericalMidsets X (k + 1)) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))\n    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hne : ∃ c : H.H (k + 1) univ, c ≠ 0)\n    (v : H.H k univ) : v = 0",
 "  _root_.SphereMidsets.carrier_vanish_below' H hk hX H₂ hJM hDM hne v"),
("invarianceOfDomain_one",
 "Invariance of domain in dimension one (proved, no hypothesis).",
 ": InvarianceOfDomain 1", "  _root_.SphereMidsets.invarianceOfDomain_one"),
("lemma_4_5",
 "**Lemma 4.5.** Let `n ≥ 2`, spherical midsets of dimension `n − 1`. No open subset of `X` is\nhomeomorphic to `ℝʲ`, `1 ≤ j ≤ n − 1`. External hypothesis: invariance of domain in `ℝ^{n−1}`.",
 C + " {n : ℕ} (hn : 2 ≤ n)\n    (hX : HasSphericalMidsets X n) (hIoD : InvarianceOfDomain (n - 1)) {j : ℕ} (hj1 : 1 ≤ j)\n    (hj2 : j ≤ n - 1) {O : Set X} (hO : IsOpen O) (ψ : O ≃ₜ EuclideanSpace ℝ (Fin j)) : False",
 "  _root_.SphereMidsets.lemma_4_5 hn hX hIoD hj1 hj2 hO ψ"),
("lemma_4_5_two",
 "**Lemma 4.5, `n = 2`**, with no external hypothesis: circle midsets admit no free arc.",
 C + "\n    (hX : HasSphericalMidsets X 2) {O : Set X} (hO : IsOpen O)\n    (ψ : O ≃ₜ EuclideanSpace ℝ (Fin 1)) : False",
 "  _root_.SphereMidsets.lemma_4_5_two hX hO ψ"),
("lemma_4_6",
 "**Lemma 4.6.** Circle midsets, `X` nondegenerate and locally connected (which the paper derives\nfrom Loveland's theorem, §2.3): no set of at most two points disconnects `X`.",
 C + " [Nontrivial X]\n    [LocallyConnectedSpace X] (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) :\n    IsPreconnected Eᶜ",
 "  _root_.SphereMidsets.lemma_4_6 hX hE"),
("lemma_4_6_loveland",
 "**Lemma 4.6**, with local connectedness from Loveland's theorem (explicit hypothesis).",
 C + " [Nontrivial X]\n    (hX : HasSphericalMidsets X 2) (hLov : LovelandLocallyConnected.{u}) {E : Set X}\n    (hE : E.encard ≤ 2) : IsPreconnected Eᶜ",
 "  _root_.SphereMidsets.lemma_4_6' hX hLov hE"),
("lemma_7_1",
 "**Lemma 7.1 (shared arcs).** Circle midsets; `V` path connected containing a topological\ncircle; `C` a closed arc contained in `M(v, w)` for all distinct `v, w ∈ V`. Then `X ∖ C` is path\nconnected. (No compactness is needed.)",
 "{X : Type u} [MetricSpace X] (hX : HasSphericalMidsets X 2) {V : Set X}\n    (hV : IsPathConnected V) (hcirc : ∃ e : Circle → X, IsEmbedding e ∧ range e ⊆ V) {C : Set X}\n    (hC : Nonempty (C ≃ₜ unitInterval))\n    (hCV : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → C ⊆ midset v w) : IsPathConnected Cᶜ",
 "  _root_.SphereMidsets.lemma_7_1 hX hV hcirc hC hCV"),
("lemma_7_3",
 "**Lemma 7.3 (grid lemma).** For connected `U`, `V` and `E`, `F` with `U ⊄ E`, `V ⊄ F`,\n`(U × V) ∖ (E × F)` is connected (closedness of `E`, `F` is not needed).",
 "{α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {U : Set α} {V : Set β}\n    {E : Set α} {F : Set β} (hU : IsConnected U) (hV : IsConnected V) (hE : ¬ U ⊆ E)\n    (hF : ¬ V ⊆ F) : IsConnected ((U ×ˢ V) \\ (E ×ˢ F))",
 "  _root_.SphereMidsets.isConnected_prod_diff_prod hU hV hE hF"),
("prop_10_1_a",
 "**Proposition 10.1(a).** `n ≥ 3`, `X` a nondegenerate compact ANR with spherical midsets of\ndimension `n − 1`: `X` is simply connected and `Ȟⁱ(X; L) = 0`, `1 ≤ i ≤ n − 2`, for every Čech\nstructure. (The paper states the second part for integral singular homology.)",
 C + " [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)\n    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X) (hNice : ANRLocallyNice.{u})\n    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) :\n    SimplyConnectedSpace X ∧\n      ∀ {R : Type} [CommRing R] {L : Type} [AddCommGroup L] [Module R L]\n        (H : CechCohomology.{u, 0, 0, w} X R L) (i : ℕ), 1 ≤ i → i ≤ n - 2 →\n          ∀ v : H.H i univ, v = 0",
 "  _root_.SphereMidsets.prop_10_1_a hn hX hANR hNice hUC hVK hSSC"),
("prop_10_1_b",
 "**Proposition 10.1(b).** If moreover `Ȟⁿ(X; ℚ) ≠ 0` and `Ȟⁿ(X; F_p) ≠ 0` for all primes `p`,\nthen `X ≃ Sⁿ`.",
 C + " [Nontrivial X] {n : ℕ} (hn : 3 ≤ n)\n    (hX : HasSphericalMidsets X n) (hANR : IsCompactANR X)\n    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)\n    (HQ : CechCohomology.{u, 0, 0, w} X ℚ ℚ)\n    (HP : ∀ (p : ℕ) [Fact p.Prime], CechCohomology.{u, 0, 0, w} X (ZMod p) (ZMod p))\n    (hQ : ∃ c : HQ.H n univ, c ≠ 0) (hP : ∀ (p : ℕ) [Fact p.Prime], ∃ c : (HP p).H n univ, c ≠ 0)\n    (hJM : JanosMartin.{u}) (hDM : DimManifold.{u}) (hNice : ANRLocallyNice.{u})\n    (hUC : UniversalCover.{u}) (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected)\n    (hRec : CechCohomology.ANRHomotopySphereRecognition Hfam HQ HP n) :\n    Nonempty (X ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)",
 "  _root_.SphereMidsets.prop_10_1_b hn hX hANR Hfam HQ HP hQ hP hJM hDM hNice hUC hVK hSSC hRec"),
("cor_10_5",
 "**Corollary 10.5.** `2 ≤ n ≤ 4`: a nondegenerate compact Busemann G-space with spherical midsets\nof dimension `n − 1` is homeomorphic to `Sⁿ`.",
 C + " [Nontrivial X] {n : ℕ} (hn2 : 2 ≤ n)\n    (hn4 : n ≤ 4) (hX : HasSphericalMidsets X n) (hG : IsBusemannGSpace X)\n    (hBM : BusemannManifold.{u} n) (H₂ : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))\n    (hMT : H₂.ManifoldTop) (hSR : H₂.SurfaceRecognition) (hJM : JanosMartin.{u})\n    (hDM : DimManifold.{u})\n    (Hfam : ∀ (L : Type u) [AddCommGroup L], CechCohomology.{u, 0, u, w} X ℤ L)\n    (hHSR : CechCohomology.HomotopySphereRecognition Hfam n) (hUC : UniversalCover.{u})\n    (hVK : VanKampen.{u}) (hSSC : SphereSimplyConnected) (hTP : TopPoincare.{u} n) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)",
 "  _root_.SphereMidsets.cor_10_5 hn2 hn4 hX hG hBM H₂ hMT hSR hJM hDM Hfam hHSR hUC hVK hSSC hTP"),
("cor_9_3",
 "**Corollary 9.3.** Circle midsets: `dim_F Ȟ¹(X; F) ≤ 1`. Assembled from the **unformalized**\npaper results Theorem 8.1 and Proposition 9.1.",
 C + " [Nontrivial X] [LocallyConnectedSpace X] {F : Type} [Field F]\n    (H : CechCohomology.{u, 0, 0, w} X F F) (hX : HasSphericalMidsets X 2)\n    (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u}) :\n    Module.rank F (H.H 1 univ) ≤ 1",
 "  _root_.SphereMidsets.cor_9_3 H hX h81 h91"),
("theorem_9_5",
 "**Theorem 9.5 (Theorem C, surface case).** Circle midsets and an embedding in a closed connected\nsurface give `X ≅ S²`. Assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,\nProposition 9.1, Lemma 9.4, plus Loveland's theorem and the hypotheses of Theorem B (`n = 2`).",
 C + " [Nontrivial X]\n    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)\n    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))\n    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})\n    (hDM : DimManifold.{u}) (hLov : LovelandLocallyConnected.{u})\n    (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1) (h91 : PaperProposition_9_1.{u})\n    (h94 : H.PaperLemma_9_4) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)",
 "  _root_.SphereMidsets.theorem_9_5 hX hM e he H hMT hSR hJM hDM hLov h75 h81 h91 h94"),
("prop_2_4",
 "**Proposition 2.4** (local connectedness from the midsets; for connected midsets due to\nLoveland). A compact connected metric space all of whose midsets of two distinct points are\nlocally connected is locally connected. No external hypothesis.",
 C + " [ConnectedSpace X]\n    (hmid : ∀ a b : X, a ≠ b → LocallyConnectedSpace (midset a b)) : LocallyConnectedSpace X",
 "  _root_.SphereMidsets.locallyConnectedSpace_of_midsets hmid"),
("prop_2_4_spherical",
 "**Proposition 2.4, spherical case.** A nondegenerate compact metric space with spherical midsets\nof dimension `n − 1`, `n ≥ 2`, is locally connected (§2.3 of the paper). No external hypothesis.",
 C + " [Nontrivial X] {n : ℕ}\n    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : LocallyConnectedSpace X",
 "  _root_.SphereMidsets.locallyConnectedSpace_of_hasSphericalMidsets hn hX"),
("lovelandLocallyConnected_holds",
 "The former explicit hypothesis `LovelandLocallyConnected` holds (Proposition 2.4).",
 ": LovelandLocallyConnected.{u}",
 "  _root_.SphereMidsets.lovelandLocallyConnected_holds"),
("lemma_4_6_unconditional",
 "**Lemma 4.6** with no hypothesis beyond circle midsets: local connectedness is Proposition 2.4.",
 C + " [Nontrivial X]\n    (hX : HasSphericalMidsets X 2) {E : Set X} (hE : E.encard ≤ 2) : IsPreconnected Eᶜ",
 "  _root_.SphereMidsets.lemma_4_6' hX _root_.SphereMidsets.lovelandLocallyConnected_holds hE"),
("theorem_9_5_unconditional",
 "**Theorem 9.5 (Theorem C, surface case)** without the Loveland hypothesis (now Proposition 2.4).\nStill assembled from the **unformalized** paper results Theorem 7.5, Theorem 8.1,\nProposition 9.1, Lemma 9.4, and the hypotheses of Theorem B (`n = 2`).",
 C + " [Nontrivial X]\n    (hX : HasSphericalMidsets X 2) {M : Type u} [TopologicalSpace M] (hM : IsClosedSurface M)\n    (e : X → M) (he : IsEmbedding e) (H : CechCohomology.{u, 0, 0, w} X (ZMod 2) (ZMod 2))\n    (hMT : H.ManifoldTop) (hSR : H.SurfaceRecognition) (hJM : JanosMartin.{u})\n    (hDM : DimManifold.{u}) (h75 : PaperTheorem_7_5.{u}) (h81 : H.PaperTheorem_8_1)\n    (h91 : PaperProposition_9_1.{u}) (h94 : H.PaperLemma_9_4) :\n    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)",
 "  _root_.SphereMidsets.theorem_9_5 hX hM e he H hMT hSR hJM hDM\n    _root_.SphereMidsets.lovelandLocallyConnected_holds h75 h81 h91 h94"),

]

HEADER = '''module

{imports}
/-!
# Sphere recognition from spherical midsets — extension statement surface

Statements of the parts of the paper added by the extension: Proposition 2.4, Lemma 4.4(b,c)
without the added dimension hypothesis, Lemmas 4.5, 4.6, 7.1, 7.3, Proposition 10.1, Corollary 10.5, Corollary 9.3 and Theorem 9.5 (Theorem C, surface
case). Each
theorem is closed by `sorry` **in this file only** and proved, with the same name and statement,
in `SolutionExt.lean`. Definitions are copied verbatim from the library.

External theorems are explicit hypotheses, never axioms (see the docstrings). **Four results of
the paper itself — Theorem 7.5, Theorem 8.1, Proposition 9.1, Lemma 9.4 — are not formalized and
enter Corollary 9.3 and Theorem 9.5 as explicitly labelled hypotheses** (`PaperTheorem_7_5`, …);
those two theorems only check that the paper's argument assembles from them.

Not formalized at all: Lemma 6.1, Corollaries 6.2, 7.6, 7.7 and hence Theorem C for polyhedra;
Lemmas 7.2, 7.4; Corollaries 10.2–10.4 (homology manifolds, Bredon cohomology manifolds and
resolvability are not developed here, and neither is the theory those corollaries need). The
integral singular-homology conclusion of Proposition 10.1(a) is not formalized either.
Conjecture 1.1 (open) appears nowhere.
-/

@[expose] public section

open Set Topology

namespace SphereMidsets

'''

def thm(n, d, s, p, sorry):
    sep = " " if not s.startswith(":") else " "
    body = " := by\n  sorry\n" if sorry else " :=\n" + p + "\n"
    return f"/-- {d} -/\ntheorem {n}{sep}{s}{body}"

def main():
    univ = "universe u w\n\nopen ContinuousMap\n\nnamespace PaperExt\n\n"
    ch = HEADER.format(imports=mathlib_imports()) + "\n".join(body(n) for n in DEF_FILES) + "\n" + \
        univ + "\n".join(thm(*t, True) for t in THMS) + "\nend PaperExt\n\nend SphereMidsets\n"
    so = ("module\n\npublic import SphereMidsets\n\n/-!\n# Proved solution (extension)\n\nSame "
          "names and statements as `ChallengeExt.lean`, proved from the library.\n-/\n\n"
          "@[expose] public section\n\nopen Set Topology\n\nnamespace SphereMidsets\n\n" + univ +
          "\n".join(thm(*t, False) for t in THMS) + "\nend PaperExt\n\nend SphereMidsets\n")
    (root / "ChallengeExt.lean").write_text(ch, encoding="utf-8")
    (root / "SolutionExt.lean").write_text(so, encoding="utf-8")
    cfg = {"challenge_module": "ChallengeExt", "solution_module": "SolutionExt",
           "theorem_names": [f"SphereMidsets.PaperExt.{t[0]}" for t in THMS],
           "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "enable_nanoda": True}
    (root / "comparator-ext.json").write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")

main()
