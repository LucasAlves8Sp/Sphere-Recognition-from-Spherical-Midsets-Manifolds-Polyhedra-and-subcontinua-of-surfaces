# Verification record — extension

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

## Statement reviews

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
  Čech-vs-singular form of Prop. 10.1(a) are disclosed in `README-EXT.md`.
* The reviews ran before these fixes; the Comparator runs above ran after them.
