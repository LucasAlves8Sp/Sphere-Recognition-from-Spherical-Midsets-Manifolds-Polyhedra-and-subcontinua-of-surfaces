# Verification record

All runs: 2026-11-28, Linux x86_64 cloud container (7.6 GB RAM), Lean `v4.35.0-rc2`, Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, source commit `45e0545` (the commit after it adds
only this file, the logs and `PUSH_INSTRUCTIONS.md`). Full logs:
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

## Statement reviews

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

## What was not checked

* That the hypotheses are true: Lean cannot check this. The reviews are AI reviews, not a human
  audit.
* A sandboxed Comparator run, and the full-export paranoid check through nanoda and con-ron
  (insufficient memory).
