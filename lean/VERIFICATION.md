# Verification record

## Part 1 (`Challenge.lean`, `comparator.json`)

All runs: 2026-11-28, Linux x86_64 cloud container (7.6 GB RAM), Lean `v4.35.0-rc2`, Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, source commit `45e0545` (history of branch `master`; files were later moved under `lean/`). Full logs:
`logs/verify-20261128T233337Z/` (`steps.tsv` has exit codes and times, `provenance.txt` the tool
hashes). Script: `ALLOW_NO_SANDBOX=1 SCHEMA_DIR=… bash scripts/verify_all.sh`.

**No sandbox.** bubblewrap is not installed here, so every Comparator / `lake check` run used
`--inadvisably-no-sandbox`. Comparator prints "Sandbox disabled, this run is not trustworthy".
Palomar runs its own sandboxed check; the sandboxed steps are recorded as **not run**.

| Step | Result |
|---|---|
| 00 static source checks (`module` headers, ≤ 10,000 lines per file, no symlinks, one lakefile, manifest and toolchain present, no `sorry`/`admit`/`axiom`/`native_decide`/… outside `Challenge.lean`, Challenge imports only Mathlib) | **pass**. One warning: `Challenge.lean` is 523 lines / 30 KB, over the 300-line review preference but under the 1,000-line / 100 KiB limit |
| 00 `formalization.yaml` against `formalization.schema.json` and `v0.4.schema.json` (local checkout of mathlib-initiative/formalization.yaml at `99c678e`) | **pass** |
| 01 clean build of the project (`rm -rf .lake/build; lake build`), and `lake build Challenge` | **pass** (Challenge: one `sorry` warning per statement, as intended) |
| 02 `#print axioms` for the 11 compared theorems and 15 library theorems (`scripts/axioms.lean`) | **pass**: every one uses only `propext`, `Classical.choice`, `Quot.sound` |
| 03 Comparator, `comparator.json` (11 theorems), unsandboxed | **pass** (Lean kernel and nanoda accept) |
| 04 `lake check`, unsandboxed | **pass** (Lean kernel) |
| 05 `lake check --paranoid` on the whole export (361,230 declarations, Mathlib and Lean core included), unsandboxed | **fail, out of memory**: Lean paranoid kernel, lean4lean and con-leche accepted; nanoda exited 137 and con-ron was killed by the out-of-memory killer (`dmesg`: "Memory cgroup out of memory: Killed process … (con-ron)"). Not a rejection of the proofs, but not a pass either |
| 06 Comparator `--paranoid` (closure of the compared theorems through every kernel), unsandboxed | **pass**: Lean, Lean paranoid, lean4lean, nanoda, con-leche, con-ron all accept |
| 07 Comparator with Palomar's template configuration (external kernels nanoda and con-ron), unsandboxed | **pass** |
| 08 negative control: one Solution proof replaced by `sorry` | **rejected as expected** ("Illegal axiom detected: 'sorryAx'") |
| 09 negative control: `HasSphericalMidsets` changed in Challenge (`Fin n` → `Fin (n + 1)`) | **rejected as expected** ("Const does not match … 'SphereMidsets.HasSphericalMidsets'") |

The script's overall exit status is 1 because of step 05.

### Statement reviews (part 1)

Two fresh agents, given only `Challenge.lean` and the paper (not the proofs), reviewed every
statement and were told explicitly about each hypothesis that Palomar would not accept, and asked
to check that each is a valid published theorem / true for actual Čech cohomology. Reports:
`reports/reviews/REVIEW-1.md`, `reports/reviews/REVIEW-2.md`.

* Both: no blocking finding. All ten hypotheses judged VALID; reviewer 1 rates the bundled
  `HomotopySphereRecognition` VALID-WITH-CAVEAT (true and consistent, but a large bundle that Lean
  does not tie to real cohomology). Neither found the open Conjecture 1.1 assumed anywhere.
* Should-fix (both): Lemma 4.4(b,c) carry an added hypothesis `dim X ≤ n` that the paper does not
  state. **Fixed** by labelling it in the docstrings as an added hypothesis (Theorem A supplies
  it); the statements are unchanged.
* Nits fixed: module header now states the added hypotheses of Lemmas 4.4 and 5.1 and that
  Lemma 4.1 is in sphere form; the `H` field docstring no longer claims non-closed values are
  unused; the `ManifoldTop` justification goes through components of neighbourhoods and says why
  the coefficients are `F₂`; `sphere_proper` gets the elementary justification; `CoveringDimLE`
  says it is the definition for normal spaces; citations the reviewers could not confirm
  (Hatcher Cor. 3A.6, Spanier 6.9.5/6.9.1, Engelking theorem numbers) were replaced by
  chapter/section-level citations.
* Not changed: reviewer 2's suggestion to split `HomotopySphereRecognition` into two hypotheses;
  `theorem_B` requiring the hypotheses of both cases; `LoopsTrivial` being copied into the
  Challenge though no statement uses it.

The reviews were run before these docstring edits; Comparator and the axiom audit above were run
after them.

### What was not checked (part 1)

* That the hypotheses are true: Lean cannot check this. The reviews are AI reviews, not a human
  audit.
* A sandboxed Comparator run, and the full-export paranoid check through nanoda and con-ron
  (insufficient memory).

## Part 2 (`ChallengeExt.lean`, `comparator-ext.json`)

Run 2026-11-29 on the same container and toolchain as `VERIFICATION.md` (Lean v4.35.0-rc2,
Mathlib 0653561), source commit `21f287e`. Logs: `logs/verify-ext-20261129T092814Z/`. Script:
`ALLOW_NO_SANDBOX=1 bash scripts/verify_ext.sh`. **Unsandboxed** (no bubblewrap here), as before.

| Step | Result |
|---|---|
| 00 static source checks (all 41 Lean files; `ChallengeExt.lean` imports only Mathlib) | **pass**; warning: `ChallengeExt.lean` is 699 lines / 39 KB (limit 1,000 / 100 KiB, preference 300) |
| 01 `lake build` (incremental; every extension module was compiled from scratch in this session) and `lake build ChallengeExt` | **pass** |
| 02 `#print axioms`, 12 compared + 11 library theorems (`scripts/axioms_ext.lean`) | **pass**: only `propext`, `Classical.choice`, `Quot.sound` |
| 03 Comparator, main `comparator.json` (unchanged 11 theorems) | **pass** |
| 03 Comparator, `comparator-ext.json` (12 theorems) | **pass** |
| 06 Comparator `--paranoid`, extension | **pass**: Lean, Lean paranoid, lean4lean, nanoda, con-leche, con-ron accept |
| 08 negative control: `lemma_7_1` proof replaced by `sorry` | rejected as expected ("Illegal axiom detected: 'sorryAx'") |
| 09 negative control: `LovelandLocallyConnected` changed in ChallengeExt (`2 ≤ n` → `3 ≤ n`) | rejected as expected ("Const does not match") |
| `formalization.yaml` against schema v0.4 | **pass** |

Not run for the extension: `lake check --paranoid` on the whole export (ran out of memory on the
main project; see `VERIFICATION.md`), and any sandboxed run.

### Statement reviews (part 2)

Two fresh agents, given only `ChallengeExt.lean` and the paper, were told about every new
classical hypothesis and every labelled unformalized paper result and asked to check each.
Reports: `reports/reviews/REVIEW-EXT-1.md`, `REVIEW-EXT-2.md`.

* No blocking findings. All new definitions and classical hypotheses judged valid, except
  `LovelandLocallyConnected`, which both could not check against Loveland's paper (reviewer 1:
  UNSURE). Marked "citation not verified" in its docstring.
* Should-fix (both): the paper-result hypotheses 7.5, 8.1, 9.1 did not assume local
  connectedness, which the paper's proofs use (§2.3), making them formally stronger than the
  paper. **Fixed**: each now assumes `LocallyConnectedSpace X`; 8.1 also `Nontrivial X`;
  `cor_9_3` takes `[LocallyConnectedSpace X]`; `theorem_9_5` supplies it from Loveland.
* Nits fixed: Whitehead citation (Hatcher Thm 4.5 and Cor. 4.33); universe restrictions and the
  Čech-vs-singular form of Prop. 10.1(a) are disclosed in `README.md` (Part 2, "Caveats found in review").
* The reviews ran before these fixes; the Comparator runs above ran after them.

## Part 3 (Proposition 2.4, added 2026-12-10): NOT YET BUILT

New module `SphereMidsets/Ext/LocallyConnected.lean` (imported by `SphereMidsets.lean`) proves
Proposition 2.4 of the paper with no hypothesis:

* `SphereMidsets.locallyConnectedSpace_of_midsets`: a compact connected metric space whose midsets
  are all locally connected is locally connected;
* `SphereMidsets.locallyConnectedSpace_of_hasSphericalMidsets`: the spherical case, `n ≥ 2`;
* `SphereMidsets.lovelandLocallyConnected_holds : LovelandLocallyConnected`.

Five compared statements were added to `scripts/make_challenge_ext.py` and the generated
`ChallengeExt.lean`, `SolutionExt.lean`, `comparator-ext.json` (now 17 theorems): `prop_2_4`,
`prop_2_4_spherical`, `lovelandLocallyConnected_holds`, `lemma_4_6_unconditional`,
`theorem_9_5_unconditional`. Existing statements are unchanged; only two docstrings changed
(the header and `LovelandLocallyConnected`). `scripts/axioms_ext.lean` audits the new
declarations.

**Status.** The module was written in a session with no Lean toolchain (no network to install
one), following the idioms of the already-verified modules (`TheoremA`, `Lemma51`, `Bump`,
`Lift`). It has **not been compiled**. Done so far: `scripts/check_sources.py` passes (0 errors);
the regenerated challenge differs from the verified one only by the additions and the two
docstrings. The mathematics was checked by one fresh AI reviewer (verdict: correct, with minor
fixes to the surrounding text, applied); see `paper/proposition-2-4/REVIEW.md`.

**To do before claiming it:** `lake build`, then `ALLOW_NO_SANDBOX=1 bash scripts/verify_ext.sh`
(or the sandboxed CI), and record the results here. Expect possibly small fixes to Mathlib lemma
names or elaboration details; the proof structure is in the module docstring.


## Part 4 (audit fixes, re-applied 2026-12-12): NOT YET BUILT

The adversarial AI audit of 29 November 2026 (`reports/audits/AUDIT-2026-11-29.md`) found no
proof defect but four defects in the verification scripts and several documentation
inaccuracies. The fixes (`reports/audits/RESPONSE.md`) were made and verified on 29 November in a
version of this repository that was later lost; the v4 snapshot was built from the earlier,
unfixed version, so they were re-applied on 2026-12-12 on top of v4:

* hardened `scripts/check_axioms.py`, `check_sources.py`, `verify_all.sh`, `verify_ext.sh`; the CI
  now supplies `SCHEMA_DIR`; the Mathlib `inputRev` in `lake-manifest.json` is the pinned commit;
* paper-form Lemma 4.4(b,c) (`SphereMidsets/Ext/CarrierFaithful.lean`; compared statements
  `PaperExt.lemma_4_4_b`, `PaperExt.lemma_4_4_c`; part 2 now has 19 statements);
* documentation corrections.

**What was verified on 29 November (lost version, same code for these items):** the full
`verify_all.sh` (schema check, clean build, axiom audit of 26 declarations each exactly once,
Comparator, `lake check`, Comparator `--paranoid` through six kernels, Palomar template
configuration, both negative controls rejected for the expected reason) and `verify_ext.sh` with
the 14 part-2 statements of that version (all passed, both negative controls rejected for the
expected reason). Those logs are not in this repository.

**What has been checked in this snapshot (2026-12-12, no Lean toolchain with Mathlib available):**
`check_sources.py` (0 errors); the generators reproduce `Challenge.lean` (header changed only),
`Solution.lean` and `comparator.json` (unchanged) and the part-2 files; the hardened scripts
reject the audit's attack fixtures (duplicate axiom lines; an extra token on an import line; a
negative control failing for an unrelated reason or exiting 0); `formalization.yaml` passes the
schema check.

**To do before claiming Parts 3 and 4:**
`lake exe cache get && lake build`, then
`ALLOW_NO_SANDBOX=1 SKIP_FULL_EXPORT_PARANOID=1 SCHEMA_DIR=<schema dir> bash scripts/verify_all.sh`
and `ALLOW_NO_SANDBOX=1 bash scripts/verify_ext.sh` (or the sandboxed CI); record the results here.
