# Push instructions

Branch `main` was pushed on 14 December 2026 to
https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces
(the repository was empty before). Nothing has been submitted anywhere (no Palomar submission,
no arXiv, no Zenodo release).

## State of the repository

* Branch `main` (renamed from `master`). The merge of branch `extension` is **committed**,
  together with the reorganisation into `paper/` and `lean/`, Proposition 2.4 (revised paper
  PDF, paste-in LaTeX, Lean module `lean/SphereMidsets/Ext/LocallyConnected.lean`) and the
  updated documentation.
* **Committed on top of it (14 December 2026, together with the referee audit of 13 December):** the audit fixes re-applied (they had been lost:
  v4 was built from the version before the audit), paper-form Lemma 4.4(b,c), the completed AI
  disclosure (`AI_DISCLOSURE.md`, `paper/ai-disclosure-section.tex`, `lean/formalization.yaml`),
  the rewritten `README.md` and the audit report with its response (`lean/reports/audits/`).
* Branch `extension` still exists and is fully merged (`git branch -d extension` removes it).

## Before or right after pushing

1. Insert `paper/ai-disclosure-section.tex` into the paper's LaTeX source (after the build of
   step 3 has passed; see the comment at its top) and rebuild the PDF.
2. Add the paper's public location (arXiv, Zenodo DOI, …) to `lean/formalization.yaml`
   (`sources[0].location`), `CITATION.cff` and `README.md` once it exists.
3. **Build and verify first** (in a chat or machine where `lakecache.blob.core.windows.net` is
   reachable, so `lake exe cache get` works): Proposition 2.4 and paper-form Lemma 4.4 (Parts 3
   and 4 of `lean/VERIFICATION.md`). For Proposition 2.4 (`lean/SphereMidsets/Ext/LocallyConnected.lean`,
   written 2026-12-10 without a Lean toolchain): run `lake build` and
   `ALLOW_NO_SANDBOX=1 bash scripts/verify_ext.sh` in `lean/` (or let CI run it), fix any compile
   errors, then record the run in `lean/VERIFICATION.md`, Part 3. Until then do not describe
   `prop_2_4`, `lovelandLocallyConnected_holds`, `lemma_4_6_unconditional` or
   `theorem_9_5_unconditional` as checked. Then update `.zenodo.json` and the README badge text.
   The PDF in `paper/` already contains Proposition 2.4 (spliced in without the LaTeX source; see
   `paper/proposition-2-4/README.md`). Before arXiv, paste
   `paper/proposition-2-4/section-2-5-local-connectedness.tex` and the edits in
   `paper/proposition-2-4/edits-to-existing-text.tex` into the paper's LaTeX source and rebuild
   the PDF from source (arXiv requires the source; this also numbers the new figure).
4. Optional: check the Loveland citation (`LovelandLocallyConnected`, Theorems 2.2–2.3 of
   Houston J. Math. 3 (1977)) against the original; no reviewer could obtain it. This now only
   affects the attribution in Subsection 2.5 (whether Loveland assumes connected midsets), not
   any proof.

## Push

Done on 14 December 2026:

```
git remote add origin https://github.com/LucasAlves8Sp/Sphere-Recognition-from-Spherical-Midsets-Manifolds-Polyhedra-and-subcontinua-of-surfaces.git
git push -u origin main
```

Only `main` was pushed. Branch `extension` is fully merged and stays local
(`git branch -d extension` removes it). The commits carry the identity configured in this repository
(`Claude <noreply@anthropic.com>`).

The CI workflow (`.github/workflows/ci.yml`) runs on every push. The first push is its first run.
It builds the whole Lean project, including the module `LocallyConnected.lean`, which has not yet
been compiled. If that module needs small fixes, the run fails and shows the errors.

## Palomar

The project does not satisfy Palomar's rule against material hypotheses (see `README.md`). Only
`example_2_1`, `lemma_4_1`, `lemma_4_5_two`, `invarianceOfDomain_one`, `lemma_7_1` and `lemma_7_3`
are free of such hypotheses.

Never commit Palomar status links or private e-mail addresses.
