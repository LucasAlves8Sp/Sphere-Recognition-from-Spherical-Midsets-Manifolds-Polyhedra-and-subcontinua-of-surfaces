# REVIEW-EXT-1: adversarial review of statements and hypotheses in `ChallengeExt.lean`

Scope: `/home/claude/sphere/review-ext/ChallengeExt.lean` (statements only, every proof is `sorry`)
compared with `paper.txt`/`paper.pdf` ("Sphere recognition from spherical midsets"). I skimmed the
material carried over from the earlier round (lines 47–403) and checked it only where the new
statements use it.

Literature checked online:
- Halverson–Repovš, *The Bing–Borsuk and the Busemann conjectures* (ar5iv 0811.0886): Def. 4.3 and Thms 4.1, 4.4, 4.5.
- *On betweenness and equidistance in metric spaces* (mssc.mu.edu preprint, Remark 6.3): confirms Loveland 1977, Thm 2.1.
- Hattori, *Special metrics* (arXiv math/0204130): Loveland's Theorems 3.1/3.2.

**Loveland 1977 (Houston J. Math. 3, 495–501) could not be read.** The PDF is in HJM's restricted
archive (`math.uh.edu/~hjm/restricted/...` and `whjm.math.uzh.ch/restricted/...` both refused the
request). No secondary source I found states his Theorems 2.2–2.3.

---

## 1. New definitions

| Definition | Verdict | Notes |
|---|---|---|
| `IsCompactANR` | VALID | This is the standard ANR(metric) property: every closed embedding into a metric space is a neighbourhood retract (`r ⟨i x, hx⟩ = x`). Restricting `Y` to `Type u` loses nothing for compact `X`, because `ULift` of the Hilbert cube lives in `Type u` and a compact image is closed. Compactness of `X` is not part of the definition; it is always supplied separately by `[CompactSpace X]`. The definition is not trivially true: it needs a genuine retraction. |
| `IsBusemannGSpace` | VALID | Matches Busemann's axioms (H–R Def. 4.3): finite compactness (`ProperSpace`), Menger convexity, local prolongability, and global uniqueness of prolongation. H–R require the prolonged point `z` to lie in the ball; the Lean version does not. In a proper Menger-convex (hence geodesic) space the two are equivalent: cut the extension back along a segment from `z` to `y`, and the triangle inequality keeps betweenness. In the uniqueness axiom the degenerate case `y₁ = z` forces `y₂ = z`, so dropping "distinct" is harmless. |
| `IsBoundaryChart` | VALID | `O` is open and `O ≃ₜ U ∩ {y₁ ≥ 0}` with `U` open in ℝ² containing an edge point. That is exactly "homeomorphic to a relatively open neighbourhood of a boundary point in the closed half-plane" (§7, l. 920). It is also the notion the paper uses in Prop. 9.1 Step 1 and Lemma 9.4 Step 4 ("small disc … fills one of its halves"). `O` is automatically nonempty. |
| `HasOpenArc` | VALID | An open set homeomorphic to ℝ, automatically nonempty. Same shape as `lemma_4_5_two`. |
| `IsClosedSurface` | VALID | `IsClosedManifold M 2`, i.e. compact, T2, connected and charted on ℝ². This matches "closed connected surface". |
| `InvarianceOfDomain m` | VALID | Brouwer / Hatcher Thm 2B.3, stated correctly. The case `m = 0` is trivially true. |

## 2. New external hypotheses

### 2.1 `InvarianceOfDomain m`: VALID
This is a correct statement of Brouwer's theorem, and the citation (Hatcher 2B.3; Brouwer 1912) is right.
It is used as `InvarianceOfDomain (n - 1)` with `2 ≤ n`, so there is no truncation issue.

### 2.2 `LovelandLocallyConnected`: UNSURE (the primary source could not be checked)
The Lean statement says: every compact metric `Y` with `Nontrivial Y` and `HasSphericalMidsets Y n`
for some `n ≥ 2` is `LocallyConnectedSpace`.

- It is a *special case* of what the paper says Loveland proves (§1.3, §2.3): midsets that are
  nondegenerate, path-connected, locally connected continua give X path connected (Thm 2.2) and
  locally connected (Thm 2.3). So if the paper's citation is right, the Lean statement is right.
  Compactness, nondegeneracy and connectedness (Lemma 4.1 / Loveland Thm 2.1) are all available.
  `LocallyConnectedSpace` (a basis of open connected neighbourhoods) is equivalent to
  "connected im kleinen at every point", so the form of the conclusion is not a concern.
- I confirmed only Loveland's Thm 2.1 independently: E-connected plus nondegenerate equisets
  implies connected. I could not confirm 2.2–2.3. One more reason for caution: the author's own earlier
  preprint [1] listed local connectedness as an *open question* (§1.3(b)), and the paper says it
  only later noticed the result in Loveland. That is the classic pattern behind a mis-citation (for
  example, extra hypotheses such as convexity, local compactness or uniform local connectedness of
  the midsets).
- I also tried to prove the statement directly from circle midsets, using convergence continua and
  upper semicontinuity of midsets. I did not succeed, so I have no independent confirmation and no
  counterexample.
- Consequences if it were false: it is a hypothesis, so nothing becomes unsound. But
  `lemma_4_6_loveland` and `theorem_9_5` would become vacuous. More importantly, the paper's own
  proofs of Theorems 7.5 and 8.1 and Proposition 9.1 depend on it (§2.3, l. 270), and those three
  are assumed verbatim (see §3 and finding S2).

### 2.3 `ANRLocallyNice`: VALID
Compact ANRs are locally contractible (Borsuk; Hu). Locally contractible implies path connected im
kleinen at every point, hence `LocallyPathConnectedSpace`. It also implies semilocally simply
connected with the file's definition (loops in `U` are null in `X`). The citation is fine.

### 2.4 `CechCohomology.ANRHomotopySphereRecognition`: VALID (for genuine Čech structures)
I checked the argument against genuine Čech cohomology:
- **Finite generation and coefficients:** West: a compact ANR has the homotopy type of a finite CW complex, so `H_*(X;ℤ)` is finitely generated. Čech cohomology equals singular cohomology on HLC spaces (Spanier 6.9).
- **Degrees 1 to n−2:** take `L := ULift (H_i(X;ℤ))`, which is countable and so exists in `Type u`. The surjection in the universal coefficient theorem gives `H_i = 0`.
- **Degree n−1:** `Hom(H_{n-1}, F) = 0` for `F = ℚ` and every `F_p` gives `H_{n-1} = 0`, because the group is finitely generated.
- **Degree n:** `H^n ≅ Hom(H_n, F)` since `H_{n-1} = 0`. Then `≅ ℚ` gives rank 1, and `≅ F_p` for every `p` gives no torsion, so `H_n = ℤ`.
- **Degrees q > n:** `Hom(H_q, F) = 0` for all these `F` gives `H_q = 0`.
- **Conclusion:** `SimplyConnectedSpace` includes nonempty and path connected, so `H_0 = ℤ`. Hurewicz plus the homology Whitehead theorem give `X ≃ Sⁿ`.

Edge cases: `n - 1`, `n - 2` cause no trouble under `3 ≤ n`. The `n ≥ 3` guard only restricts the
statement, and the statement would also be true for `n = 2`. Only `univ`, which is closed, is
mentioned, so the free behaviour of `H` on non-closed sets plays no role. For fake structures the
hypothesis may fail, but then the theorem that assumes it is merely vacuous, not unsound.

Nit: the docstring cites Hatcher Thm 4.5 for Whitehead. The homology form actually used is
Cor. 4.33, which `HomotopySphereRecognition` already cites correctly.

### 2.5 `BusemannManifold`: VALID
H–R Thm 4.1 (Busemann, dimensions 1 and 2), Thm 4.4 (Krakus, dimension 3) and Thm 4.5 (Thurston,
dimension 4) say "G-spaces of dimension n are manifolds". Thurston's Thm 4.5 adds that every point
has local homology dimension n. G-spaces are homogeneous and have extendable geodesics, so there
is no boundary, and a compact G-space is connected because it is geodesic. So
`ChartedSpace (EuclideanSpace ℝ (Fin n)) Y` (charts with open source and target, i.e. no boundary)
is correct. Restricting to compact `Y` only weakens the statement. The references match the
paper's [13, 18, 35].

## 3. Unformalized results of the paper, stated as hypotheses

All four are clearly labelled: the section banner says "Read this first", each docstring says
"[Paper, … — not formalized]", and the module docstring names them.

| Hypothesis | Faithful to the paper's statement? | Stronger than proved? |
|---|---|---|
| `PaperTheorem_7_5` | Yes: n = 2, X compact metric, nondegenerate, circle midsets implies no `IsBoundaryChart`. This is exactly Thm 7.5 under the standing hypotheses of §2.1/§7. | Not stronger than the *statement*. But the paper's proof uses local connectedness from §2.3, i.e. Loveland, and the Lean statement does not assume it (the docstring says so). See S2. |
| `CechCohomology.PaperTheorem_8_1` | Yes, it states only the consequence ("X embeds in S²"), which is weaker than Thm 8.1. `Nontrivial X` is missing, which is harmless: for a genuine `H` on a point or the empty set, `Ȟ¹ = 0`, so the rank hypothesis fails. `F : Type` restricts to fields in universe 0 (nit). | Same Loveland dependency (Step 6 uses Lemma 4.6 and §2.3 for Claytor). S2. |
| `PaperProposition_9_1` | Yes: compact, nondegenerate, circle midsets, embeds in S², implies `≅ S²`. | Same Loveland dependency (Lemma 4.6, the Peano facts of [14]). S2. |
| `CechCohomology.PaperLemma_9_4` | Yes: Z is a nondegenerate Peano continuum (`Nontrivial`, `ConnectedSpace`, `LocallyConnectedSpace`, compact metric) with no cut points (`IsPreconnected {z}ᶜ`), properly embedded (`¬ Surjective e`) in a closed connected surface, with `rank Ȟ¹(Z;F₂) < ℵ₀`. The conclusion is open arc ∨ boundary chart. This is a purely topological lemma with no midset hypothesis, as in the paper. I sanity-checked it on a closed arc, a circle, discs with holes, and two discs tangent along a Cantor set; no counterexample. | No. |

None of them is phrased so as to imply Conjecture 1.1. The two global ones (7.5 and 9.1) are
consistent (S² satisfies both), and 8.1 and 9.1 together only give `rank ≤ 1`.

## 4. Theorems in `SphereMidsets.PaperExt`

| Theorem | Paper | Verdict |
|---|---|---|
| `invarianceOfDomain_one` | — | Fine (true; claimed proved). |
| `lemma_4_5` | Lemma 4.5 | Faithful. The paper uses dimension theory for `j < n−1`; the Lean version assumes only `InvarianceOfDomain (n-1)`, which suffices (an open (n−1)-ball of K∩O would embed in ℝʲ×0 ⊂ ℝ^{n−1}, which has empty interior). So the statement is true and the hypothesis is honest. Nonemptiness of O is automatic. |
| `lemma_4_5_two` | Lemma 4.5, n = 2 | Faithful, with no hypothesis. |
| `lemma_4_6` | Lemma 4.6 | Assumes `[LocallyConnectedSpace X]` (disclosed). `E.encard ≤ 2` is correct (infinite sets have `encard = ⊤`), and `IsPreconnected Eᶜ` means "does not disconnect". |
| `lemma_4_6_loveland` | Lemma 4.6 | Faithful to the paper's dependency on §2.3. Inherits the risk of §2.2. |
| `lemma_7_1` | Lemma 7.1 | Faithful, and compactness is dropped (disclosed). I re-checked the paper's proof without compactness: it goes through. "Closed arc" is rendered as `C ≃ₜ unitInterval`, which is compact and therefore closed. |
| `lemma_7_3` | Lemma 7.3 | A generalisation: arbitrary `E`, `F` with `¬ U ⊆ E`, `¬ V ⊆ F`. Still true by the row/column argument. `IsConnected` includes nonempty, so it is not vacuous. Fine. |
| `prop_10_1_a` | Prop 10.1(a) | The π₁ part is faithful. The second clause is **Čech cohomology vanishing**, which is just Lemma 4.2 and does not use the ANR hypothesis. It is not the paper's `H_i(X;ℤ) = 0`, which is formalized only inside the bundle of §2.4. The docstring discloses this. `R L : Type` (universe 0) only is undisclosed (nit N2). |
| `prop_10_1_b` | Prop 10.1(b) | Faithful: nondegenerate compact ANR with spherical midsets, `n ≥ 3`, a nonzero top class over ℚ and every `F_p`, gives `X ≃ Sⁿ`. Connectedness comes from Lemma 4.1. Not vacuous for genuine Čech structures when `w ≥ u`. |
| `cor_10_5` | Cor 10.5 | Faithful (2 ≤ n ≤ 4, nondegenerate compact G-space). All the extra hypotheses are the Theorem B hypotheses from round 1. For `n = 2` the `n ≥ 3` ones are vacuously true. It is non-vacuous: Sⁿ with the angular metric is an example. |
| `cor_9_3` | Cor 9.3 | Faithful, for each given structure `H`. The step `Ȟ¹(S²) = 0` is available from `sphere_vanish` (n = 3, q = 1). The field is restricted to `Type` (nit). |
| `theorem_9_5` | Thm 9.5 | Faithful. All hypotheses are listed, labelled and true for S². `M : Type u` is in the same universe as `X` (nit: harmless, because a closed surface is second countable and has a homeomorphic copy in every universe, but it is a formal restriction). |

Lean traps checked:
- `encard` is correct. `ncard` appears only in the round-1 `CoveringDimLE`.
- Every `n - 1` and `n - 2` is guarded (`2 ≤ n` or `3 ≤ n`).
- `Module.rank` comparisons with `2`, `1` and `Cardinal.aleph0` are in `Cardinal.{w}` and correct.
- No hypothesis becomes unsatisfiable through a universe choice for genuine data, apart from N3.

Conjecture 1.1 is assumed nowhere.

---

## 5. Findings

### Blocking
None.

### Should-fix

**S1. `LovelandLocallyConnected`: verify the citation against the primary text.** I could not
access Loveland 1977, and the paper's history (it first posed the result as an open question, then
attributed it to Loveland) makes a hypothesis mismatch plausible. Action: obtain the paper, quote
Theorems 2.2–2.3 verbatim in the docstring (including all hypotheses on X: compact? complete?
locally compact? convex?), and confirm that circle/sphere midsets with X compact meet them. Until
that is done, mark the docstring "citation unverified by review". This is the single external
input whose correctness I could not establish.

**S2. Isolate the Loveland dependency of the unformalized paper results.** The paper proves Theorems
7.5 and 8.1 and Proposition 9.1 *using* local connectedness from §2.3 (l. 270). The Lean statements
assume them without it:
```lean
def PaperTheorem_7_5 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → HasSphericalMidsets X 2 →
    ∀ O : Set X, ¬ IsBoundaryChart O
```
As transcriptions of the paper's *statements* they are faithful. But if S1 failed, they would be
assumed claims that the paper does not actually prove. Fix: add `LocallyConnectedSpace X →` to
`PaperTheorem_7_5`, `PaperTheorem_8_1` and `PaperProposition_9_1`, for example
```lean
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X], Nontrivial X → LocallyConnectedSpace X →
    HasSphericalMidsets X 2 → ∀ O : Set X, ¬ IsBoundaryChart O
```
Then supply local connectedness in `theorem_9_5` from `hLov` (already a hypothesis), and in
`cor_9_3` either from a new `hLov` argument or from `[LocallyConnectedSpace X]`. This strictly
reduces the unproved content assumed and makes every use of Loveland visible.

### Nits

- **N1.** `ANRHomotopySphereRecognition` docstring: cite Hatcher Cor. 4.33 (homology Whitehead), not Thm 4.5.
- **N2.** `prop_10_1_a` quantifies only over `{R : Type} … {L : Type}`, and `PaperTheorem_8_1` / `cor_9_3` only over `{F : Type}`. The paper says "every abelian group / every field". Either generalise to `Type*` or say "coefficients in `Type`" in the docstrings. Also say explicitly that the second clause of `prop_10_1_a` is Lemma 4.2, which needs no ANR hypothesis, and that the paper's `H_i(X;ℤ) = 0` lives only inside the bundled `ANRHomotopySphereRecognition`.
- **N3.** The universe `w` of `Hfam : ∀ L : Type u, CechCohomology.{u,0,u,w} X ℤ L` (in `prop_10_1_b`, `cor_10_5`) is unconstrained. For `w < u` no genuine Čech family exists (`Ȟ⁰(X; L) ≅ L` may not fit in `Type w`), so those theorems are vacuous at such levels. They are sound and non-vacuous at `w = u`. Document this, or fix `w := u` for `Hfam`.
- **N4.** `theorem_9_5` / `PaperLemma_9_4` require `M : Type u` in the same universe as `X`. This is harmless but could be `Type*`.
- **N5.** `PaperTheorem_8_1` omits `Nontrivial X`. Harmless for genuine `H`, but adding it would mirror the paper's standing hypothesis and the other three.
- **N6.** The `IsBusemannGSpace` docstring could note that its local-prolongation clause omits "y in the ball" (Busemann's original form) and that this is equivalent in proper Menger-convex spaces.

## 6. Overall verdict

**ACCEPT WITH SHOULD-FIXES.**
- **Definitions:** all new definitions match the standard notions and the paper's usage.
- **External hypotheses:** `InvarianceOfDomain`, `ANRLocallyNice`, `ANRHomotopySphereRecognition` and `BusemannManifold` are correct published results, correctly stated and cited.
- **Paper results:** the four unformalized ones are faithfully transcribed, clearly labelled, and no stronger than the paper's statements.
- **Theorems:** the `PaperExt` theorems match Lemmas 4.5, 4.6, 7.1, 7.3, Prop. 10.1, Cor. 10.5, Cor. 9.3 and Thm 9.5. Every weakening is disclosed apart from the universe restrictions (N2–N4). None is vacuous, and Conjecture 1.1 is not assumed.
- **Remaining risk:** the Loveland citation (S1), which also stands silently behind the assumed Theorems 7.5, 8.1 and Proposition 9.1 (S2).
