# Independent review of Proposition 2.4 (10 December 2026)

A fresh AI reviewer (Claude, general-purpose agent with no access to the drafting reasoning) was
given the new subsection, the replacement wording and the text of the whole paper, and asked to
act as an adversarial referee: check every step, try to find a counterexample, check Example 2.5,
check the claims about where local connectedness is used, and check citations.

## Verdict

**Correct with fixes.** No fatal error and no gap in Steps 1–4; all findings concerned the
surrounding text.

## Points checked and confirmed

* Step 1: from "not locally connected" to a point `p` and `ε₀` such that the component of `p` in
  `N_{ε₀}(p)` is not a neighbourhood of `p`; monotonicity in `ε`; existence of `xₖ → p` outside
  `E(p)`.
* Step 2: the boundary of `N_r(p)` lies in the sphere `d(p,·) = r`; boundary bumping applies to
  the nonempty proper closed subset `N_{ε/2}(p)` of a continuum.
* Step 3: sign change of `f_(p,y)` on `Kₖ`, existence of `mₖ`, closedness of the midset,
  `d(p, m) ≤ ε/2 < ε`.
* Step 4: `V ⊂ E(m)`, `xₖ ∈ E(m)`, closedness of `E(m)`, `E(m) = E(p)`, contradiction.
* No circularity: the proof of Lemma 4.1 does not use local connectedness.
* Connectedness of `X` is necessary: `{0} ∪ {1/k}` has midsets with at most one point but is
  not locally connected.
* Theorem B and the polyhedral case of Theorem C do not need Proposition 2.4; Theorem 9.5 and
  Corollary 9.3 do.

## Findings (all minor) and what was done

1. The closing remark said "fails to be locally connected at `p`"; the proof needs "connected im
   kleinen at `p`". **Fixed.**
2. Example 2.5 said its points "are exactly" the `mₖ` and `m` of the proof, but its pair of sites
   is not the one the proof constructs. **Fixed**: "play the role of", and the proof's own pair
   (`p = (0,0)`, `y = (0,½)`) is given.
3. Citations made precise: Nadler Theorem 5.6 (boundary bumping for any proper subset; Theorem 5.4
   covers only closures of open sets), Exercise 5.22, Theorem 8.26. **Fixed** (please check the
   numbers against your copy).
4. Attribution: Loveland's theorems may assume connected midsets, so Proposition 2.4 may be
   slightly more general. **Fixed**: attributed "for nondegenerate, connected and locally
   connected midsets".
5. "Sections 7 to 9": Section 7 works in plane and boundary charts and does not use local
   connectedness of `X`. **Fixed** to "Sections 8 and 9", in the new subsection and in the new
   wording of Subsection 2.3.
6. The new bullet of Subsection 1.3 should say the proof also uses that `X` is a continuum.
   **Fixed.**
7. Forward reference to Lemma 4.1: harmless, now stated once explicitly. **Fixed.**
8. Subsequence bookkeeping: now stated that each passage to a subsequence re-indexes all
   sequences together. **Fixed.**

## Note on the Lean proof

The Lean proof (`lean/SphereMidsets/Ext/LocallyConnected.lean`) follows the same argument but
uses the closure of the open ball `B(p, ε/2)` instead of the closed ball, which matches the
library's existing `boundary_bumping` lemma; the argument is otherwise identical. It was not
compiled; see `lean/VERIFICATION.md`, Part 3.
