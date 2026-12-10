# Push instructions (merge committed; nothing pushed or submitted)

The repository is local only: no remote, nothing pushed, nothing submitted anywhere.

## State of the repository

* Branch `main` (renamed from `master`). The merge of branch `extension` is **committed**,
  together with the reorganisation into `paper/` and `lean/`, Proposition 2.4 (revised paper
  PDF, paste-in LaTeX, Lean module `lean/SphereMidsets/Ext/LocallyConnected.lean`) and the
  updated documentation. The working tree is clean (`git status`).
* Branch `extension` still exists and is fully merged (`git branch -d extension` removes it).

## Before or right after pushing

1. Fill the placeholders `TODO(Lucas): describe the roles of AI and of human review` in
   `AI_DISCLOSURE.md` and in `lean/formalization.yaml` (`automation.notes`, `review.notes`).
2. Add the paper's public location (arXiv, Zenodo DOI, …) to `lean/formalization.yaml`
   (`sources[0].location`), `CITATION.cff` and `README.md` once it exists.
3. **Build and verify Proposition 2.4 first** (`lean/SphereMidsets/Ext/LocallyConnected.lean`,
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

```
gh repo create LucasAlves8Sp/sphere-recognition-spherical-midsets --public \
  --description "Sphere recognition from spherical midsets: paper and Lean 4 formalization"
git remote add origin https://github.com/LucasAlves8Sp/sphere-recognition-spherical-midsets.git
git push -u origin main
git branch -d extension   # optional: it is fully merged
```

To have the commits under your own name instead of the identity configured in this repository
(`Claude <noreply@anthropic.com>`), set `git config user.name` / `user.email` and run
`git commit --amend --reset-author --no-edit` before pushing (this changes only the last commit).

The CI workflow (`.github/workflows/ci.yml`) is adapted from the author's previous repository and
has **not been run**; the first push will be its first run. It builds the whole Lean project,
including the new, not yet compiled module `LocallyConnected.lean`: if that module needs small
fixes, the first CI run will fail and show the errors.

## Palomar

The project does not satisfy Palomar's rule against material hypotheses (see `README.md`). Only
`example_2_1`, `lemma_4_1`, `lemma_4_5_two`, `invarianceOfDomain_one`, `lemma_7_1` and `lemma_7_3`
are free of such hypotheses.

Never commit Palomar status links or private e-mail addresses.
