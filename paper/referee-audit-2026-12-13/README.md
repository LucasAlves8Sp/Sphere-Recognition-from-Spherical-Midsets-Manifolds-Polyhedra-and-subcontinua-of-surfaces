# Referee audit, 13 December 2026

Audit of the paper *Sphere recognition from spherical midsets* (34-page PDF of v5) and of its Lean
formalization (`lean/`). Four AI agents worked independently. Each was given the paper (and, for
the Lean referee, the code), but not the other agents' reports or the coordinator's notes. They are
AI reviews, not a human refereeing.

| Report | Role | Scope |
|---|---|---|
| `referee-1A.md` | Referee 1, adversarial proof audit | Sections 1–6, 10, 11 (Theorems A, B; Prop. 2.4; Lemmas 3.1–6.1; Cor. 6.2; Section 10) |
| `referee-1B.md` | Referee 1, adversarial proof audit | Sections 7–9 (Lemmas 7.1–7.4, Thm 7.5, Cors 7.6–7.7, Thm 8.1, Prop. 9.1, Lemma 9.2, Cor. 9.3, Lemma 9.4, Thm 9.5) |
| `referee-2-exposition.md` | Referee 2, exposition and fragility | whole paper: grades, dense passages, fragile arguments, typos, literature |
| `referee-2-lean.md` | Referee 2, Lean and proof checking | all 30 compared statements, `LocallyConnected.lean` line by line, library, tooling, docs |

Referee 1 was told to treat every result as false until each step was checked, and to vouch for a
proof or reject it with a reason. **Neither half of Referee 1 rejected any proof.** Every result of
the paper is *VOUCHED* or *VOUCHED WITH MINOR GAP*. There is no FATAL finding and no SERIOUS GAP,
so no result is blocked. Both routes to Theorem C were checked end to end:

* Theorem 7.5 → Cor. 7.6 (polyhedra);
* Theorems 7.5 and 8.1, with Lemma 9.2 → Prop. 9.1 → Cor. 9.3 → Lemma 9.4 → Theorem 9.5 (surfaces).

The coordinator also read the whole paper and re-checked every finding listed below against the
text and page images before accepting it.

## Accepted findings (all minor)

Each finding was checked against the paper by the coordinator. Status: **applied** means changed in
this repository; **to apply** means the text is only in the main LaTeX source, which is not in the
repository (see `CORRECTIONS.md`, which gives the exact text).

| # | Where | Finding | Found by | Status |
|---|---|---|---|---|
| 1 | §2.3 vs Lemma 7.4 | §2.3 says Section 7 does not use local connectedness, but Lemma 7.4 needs connected neighbourhoods of arbitrary sites. Harmless: Prop. 2.4 is unconditional, and in Theorem 7.5 both sites lie in a plane chart. | all four | applied in `proposition-2-4/edits-to-existing-text.tex`, `pdf-splice/sub23_new.tex`; PDF to regenerate |
| 2 | Thm 5.2 (n ≥ 3), item 3 | Hatcher Prop. 3.29 is about *noncompact* manifolds; for H_i = 0, i > n, cite Lemma 3.27(a) | 1A | to apply |
| 3 | Thm 7.5 Step 7 | "only finitely many components meet Θ" is not justified (it follows from Step 8's diameter argument) | 1B, 2 | to apply |
| 4 | Thm 7.5 Step 7 | the taming citation [26, §§9–10] is applied to a noncompact 1-manifold; use compact subarcs instead | 1B | to apply |
| 5 | Thm 7.5 Step 7 | the PL arc must start at the slit ends l′, p′, which need not be PL in the tamed coordinates | 1B | to apply |
| 6 | Thm 7.5 Step 6 | the proof that the pocket Q lies in O is incomplete (convex hull argument) | 2 | to apply |
| 7 | §9.1 | Hruska–Walsh only state "hole boundary ⇒ non-separating"; the converse needs one line, given | 1B, 2 | to apply |
| 8 | Lemma 9.4, Thm 9.5, Lemma 4.6 | "contains an open arc" is trivially true as written; it must say *free arc* (an open subset homeomorphic to ℝ) | 2 | to apply |
| 9 | Lemma 5.1 Step 3 | "admissible" as defined (a component of π(V) ∩ W) is not obviously closed under taking the component of an intersection; define it by its properties | 2 | to apply |
| 10 | §11(5) | overstates how little Lemma 5.1 uses | 1A | to apply |
| 11 | Cor. 10.2 | Bredon citations "Chapter V, Section 16" too coarse | 1A | to apply |
| 12 | Lemma 4.3 Step 3 | ε_K written for a functional defined on pairs | 2 | to apply |
| 13 | Figure 1 | no node for Prop. 2.4 (nor Lemmas 3.2, 4.1, Cor. 6.2) | 1A, 2 | to apply |
| 14 | §2.5 Role | "the only source" → "within this paper … its only source" | 2 | applied in the two `.tex` files of Subsection 2.5 |
| 15 | typos, bibliography | see `CORRECTIONS.md` part B | 2 | to apply |

Not checkable by any referee (sources unavailable): Loveland 1977 Theorems 2.1–2.3, 3.1–3.2, in
particular whether Theorem 2.1 really assumes only "nondegenerate connected midsets"; Newman
"Theorem 7"; Nadler Exercise 5.22; Bredon Theorem V.16.32; Kechris 8.38, 8.41, 18.1; Coste 3.12. No
proof in the paper depends on Loveland 1977.

## Lean (static review only; nothing compiled)

The Mathlib cache host was unreachable from the audit environment, so the Lean referee reviewed the
code statically. It checked every Mathlib name against the source at the pinned commit, and ran tiny
Mathlib-free test files through the pinned `lean`.

* **Statements.** All 30 compared statements match the paper, with disclosed divergences. None is
  wrong. No hypothesis bundle is inconsistent or false, and no theorem is vacuous. Two divergences
  were undisclosed; the universe restriction is now disclosed in `lean/README.md`, and the Section 7
  one is resolved by finding 1.
* **`SphereMidsets/Ext/LocallyConnected.lean` (Prop. 2.4).** Mathematically correct; every name
  exists with the assumed signature. One certain warning: `dif_pos` is deprecated since Lean
  4.35 (2026-07-21). It was replaced by `dite_eq_left`, which is the same lemma with the same
  signature. The referee's other optional changes are in `LocallyConnected.proposed.lean` and
  `LocallyConnected.diff`, **not applied**, because they could not be compiled. The referee's
  estimate: about 80% chance the module builds unchanged.
* **CI bug (fixed).** `.github/workflows/ci.yml` passed the part-2 axiom file through an
  `AXIOMS_FILE` variable that `scripts/check_axioms.py` no longer reads, so the part-2 axiom audit
  always failed against the part-1 list. It now passes the file as an argument, as
  `verify_all.sh` and `verify_ext.sh` do.
* **Docs.** Page count (32 → 34) and library size (about 5,400 lines) corrected.
* **Suggested next statements (not done).** Paper-form Lemma 5.1 and Corollary 9.3 without the extra
  local-connectedness hypotheses, now derivable from Prop. 2.4.

Before any of this can be claimed as built, `lake build`, `scripts/verify_all.sh` and
`scripts/verify_ext.sh` still have to be run (see `lean/VERIFICATION.md`, Parts 3–4).

## Exposition (Referee 2)

Overall grade **B**; recommendation **minor revision**:

* Organisation B+; introduction A−; literature claims B; notation C+; proofs' readability B−
  (Sections 3–6 and 8 good, Section 7 and §9.1 weak); figures B+; Role/Idea paragraphs A−;
  Section 11 B.
* Main request: restructure Section 7. Split Theorem 7.5's Steps 6–8 into lemmas, define "strand",
  split out the parts of Lemma 7.4, and extract an equivariant-nerve lemma from Theorem 8.1 Step 4
  for reuse in Lemma 9.2.
* Most fragile arguments, in the order a hostile reader would attack them:
  1. Lemma 7.4 with Lemma 7.2;
  2. Theorem 7.5, Steps 6–8;
  3. the planar-continuum facts in §9.1, cited through a 2023 group-theory paper;
  4. the equivariant nerve map and the K5/K3,3 obstruction citation;
  5. the dependence of Theorem A on Janos–Martin.
* Missing midset literature is also listed in its section 6.
