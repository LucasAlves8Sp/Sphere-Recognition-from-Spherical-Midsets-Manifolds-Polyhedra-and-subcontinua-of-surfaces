# Response to the adversarial audit of 29 November 2026

The audit (`AUDIT-2026-11-29.md`, an AI audit of `sphere-recognition-spherical-midsets.zip`) found
no hidden axiom, admitted proof, definition substitution or assumption of Conjecture 1.1. It
reported four defects in the verification scripts and several documentation inaccuracies.
The changes below were first made on 29 November; that version was lost, and they were
re-applied on 12 December 2026 on top of the v4 snapshot (which adds Proposition 2.4).

## Verification scripts

| Finding | Change | Tested by |
|---|---|---|
| **F1** CI skips `00-yaml` (no `SCHEMA_DIR`) and then rejects its own run | `.github/workflows/ci.yml` checks out `mathlib-initiative/formalization.yaml` at the pinned commit `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, installs `jsonschema referencing pyyaml`, and sets `SCHEMA_DIR`. The rule that only step 05 may be skipped is kept. | Not run on GitHub (the CI has never run). |
| **F2** extension negative controls accept any nonzero exit | `scripts/verify_ext.sh` `neg()` requires a successful mutation, a nonzero exit **and** the expected diagnostic in the log, restores the file through a `trap` (also on interruption) and checks the restoration. `scripts/verify_all.sh` also fails when a negative step exits 0, and restores sources through a `trap`. | Fixture: unrelated failure (exit 127) → rejected; expected diagnostic with exit 1 → accepted; expected diagnostic with exit 0 → rejected. |
| **F3** axiom-log check counts lines only | `scripts/check_axioms.py` takes the axioms file as argument and requires every `#print axioms` declaration exactly once, no duplicates, no unexpected names and no Lean `error:` in the log. Its name pattern accepts names ending in a prime (the stricter check exposed that the old pattern misread `carrier_top_equiv'`). | Fixture: 26 copies of one clean line → rejected. |
| **F4** import scan reads only the first token | `scripts/check_sources.py` accepts only lines `[public] import Mathlib.X.Y` (one module, nothing else) in the challenge files, on comment-stripped text; the import check now runs before errors are printed (its errors used to be counted but not shown). | Fixture: `public import Mathlib.Algebra.Module.LinearMap.Defs Solution` → rejected. |
| Lake "manifest out of date" warning | Mathlib `inputRev` set to the pinned commit `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`rev` unchanged). | — |
| `verify_all.sh` ran step 05 unsandboxed even with `SKIP_FULL_EXPORT_PARANOID=1` | The skip now applies to the unsandboxed branch too. | — |

## Documentation

1. Proposition 10.1(a): only the Čech-cohomological precursor is formalized; the integral
   singular-homology conclusion is not, and the bundled hypothesis is no longer said to contain
   `Hᵢ(X; ℤ) = 0`.
2. "The paper's own arguments are proved" is scoped to Theorems A and B.
3. "Mathlib cannot define …" is replaced by "not developed here (nor available in Mathlib in the
   required form)".
4. The coverage rows for Proposition 10.1 keep the cohomology-versus-homology qualification.
5. `Challenge.lean` says "not formalized **in this file (part 1)**"; the header of
   `SphereMidsets/Classical/PeanoLPC.lean` no longer names declarations it lacks.
6. Reviews are described as separate AI reviews, not independent human validation; the AI
   disclosure was completed with the author's text.

## Formalization improvement (audit recommendation 4)

Paper-form Lemma 4.4(b,c): `SphereMidsets.PaperExt.lemma_4_4_b` and `lemma_4_4_c` (library
`SphereMidsets/Ext/CarrierFaithful.lean`) drop the added hypothesis `dim X ≤ n` and derive it from
Theorem A.

## Later developments

The audit's open point on the Loveland citation is resolved mathematically by Proposition 2.4
(added 10 December 2026; `SphereMidsets/Ext/LocallyConnected.lean`), which proves the needed local
connectedness directly; that module has not yet been compiled.

## Not addressed

* The four unformalized results of the paper (Theorems 7.5, 8.1, Proposition 9.1, Lemma 9.4), the
  polyhedral case of Theorem C and the integral-homology bridge for Proposition 10.1(a).
* Decomposing the bundled recognition hypotheses (optional per the audit).
* A sandboxed run.
