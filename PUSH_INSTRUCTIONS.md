# Push instructions (nothing has been pushed or submitted)

This repository exists only locally: it has **no remote**, nothing was pushed, and nothing was
submitted to Palomar or anywhere else.

## Before pushing

1. Fill the two placeholders in `formalization.yaml`:
   * `automation.notes`: `TODO(Lucas): describe the roles of AI and of human review`
   * `review.notes`: `TODO(Lucas): describe the roles of AI and of human review`
2. Check `sources[0].location` in `formalization.yaml` and add the public location of the paper
   (arXiv, Zenodo DOI, …) once it is posted.
3. Optionally rerun `scripts/verify_all.sh` on a machine with bubblewrap, so that Comparator runs
   sandboxed (see `VERIFICATION.md`).

## Push to GitHub

```
gh repo create LucasAlves8Sp/sphere-recognition-spherical-midsets --public \
  --description "Lean 4 formalization of Theorems A and B of 'Sphere recognition from spherical midsets'"
git remote add origin https://github.com/LucasAlves8Sp/sphere-recognition-spherical-midsets.git
git push -u origin main
```

(If the local branch is called `master`, use `git branch -M main` first.)

## Palomar

As it stands the project does **not** satisfy Palomar's rule against material hypotheses: Theorems
A and B, Lemma 4.2, Lemma 4.4 and Lemma 5.1 take explicit hypotheses standing for published
results missing from Mathlib (the `CechCohomology` structure, `JanosMartin`, `DimManifold`,
`ManifoldTop`, `SurfaceRecognition`, `UniversalCover`, `VanKampen`, `SphereSimplyConnected`, the
bundled `HomotopySphereRecognition`, `TopPoincare`). Only `example_2_1` and `lemma_4_1` are free of
such hypotheses. A Palomar submission would have to either restrict `comparator.json` to those two
or wait until the missing theory is in Mathlib.

Never commit Palomar status links or private e-mail addresses to this repository.
