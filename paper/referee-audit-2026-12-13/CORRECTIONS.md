# Corrections to make in the paper's main LaTeX source

The main `.tex` source is not in this repository: the paper exists here only as the 34-page PDF.
These corrections are therefore given as text to paste into the source. Two corrections were
already made in the source files that are here (Subsections 2.3 and 2.5, under
`paper/proposition-2-4/`):

* A1 (§2.3);
* the §2.5 wording ("within this paper … its only source").

The PDF has not been regenerated.

Page numbers refer to the current 34-page PDF. Each item says what to replace and what to replace it
with. Part A changes or completes an argument. Part B is typos and references.

## A. Mathematical completions (minor gaps, citations)

**A1. §2.3 (p. 6). Applied in `proposition-2-4/edits-to-existing-text.tex` and
`pdf-splice/sub23_new.tex`.**

* Replace: "(Section 7 works in plane and boundary charts and does not use it)"
* With: "(Section 7 uses it only in Lemma 7.4, for small connected neighbourhoods of the two sites;
  in its application in Theorem 7.5 both sites lie in a plane chart, where this is automatic)".
* Reason: Lemma 7.4 is stated for arbitrary t ∈ G, and Step 1 takes a rectangle R = U × V with
  connected factors around the sites.

**A2. Theorem 5.2, case n ≥ 3, item 3 (p. 16).**

* Replace: "and H_i(X;ℤ) = 0 for i > n [11, Proposition 3.29]"
* With: "and H_i(X;ℤ) = 0 for i > n [11, Lemma 3.27(a), with A = X]".
* Reason: Hatcher's Prop. 3.29 is about noncompact manifolds.

**A3. Theorem 7.5, Step 7 (p. 23): finiteness.**

* After "only finitely many of them meet Θ", insert: "(each has its endpoints on ∂H, so its diameter
  is at least d(Θ, ∂H) > 0, and a circle contains only finitely many pairwise disjoint arcs of
  diameter bounded below; cf. Step 8)".

**A4. Theorem 7.5, Step 7 (p. 23): taming.**

* Replace: "Their union is a properly embedded 1-manifold with finitely many components in the plane
  domain O, hence tame: some homeomorphism of O carries it onto a PL 1-submanifold [26, Sections
  9–10]."
* With: "Each of them meets the compact set Θ in a compact set, which lies in a compact subarc of
  it. The finitely many disjoint compact arcs so obtained are tame in the plane [26, Sections 9–10]:
  some homeomorphism of O carries their union onto a PL 1-complex, and they contain K ∩ Θ."

**A5. Theorem 7.5, Step 7 (p. 23): ends of the PL arc.**

* Replace: "join l′ to p′ by a simple PL arc in int Θ"
* With: "extend the two vertical segments slightly upwards to points l″, p″ ∈ int Θ (still missing
  K, since K is closed and l′, p′ ∉ K), and join l″ to p″ by a simple PL arc in int Θ".
* Then use l″, p″ in place of l′, p′ in the rest of the step.

**A6. Theorem 7.5, Step 6 (p. 23): the pocket lies in O.**

* Replace: "lies in O, because the lower half-plane and B ∖ [c₁, c₂] lie in the unbounded domain"
* With: "lies in O: the complement of the convex hull of C ∪ [c₁, c₂] is connected, unbounded and
  misses the curve, so Q lies in that convex hull, which is contained in the convex set H. As Q is
  open, Q ⊂ int H = O."

**A7. §9.1 (p. 27): peripheral circles.**

* After "they are exactly the embedded circles in Z whose removal does not disconnect Z [14, proof
  of Proposition 8.6]", add: "(The direction we need beyond [14] is elementary: if a circle J ⊂ Z
  does not separate Z, then Z ∖ J lies in one component of S² ∖ J. The other component misses Z,
  so it lies in a hole, and that hole, being connected in S² ∖ J, equals it. Hence J is a hole
  boundary.)"
* The exposition referee also recommends citing primary sources for the planar facts: Torhorst and
  Whyburn, *Analytic Topology*, Ch. VI.

**A8. Lemma 9.4 (p. 29), Theorem 9.5 (p. 31), Lemma 4.6 Step 1 (p. 14).**

* Lemma 9.4 statement: replace "Then Z contains an open arc or a boundary chart" with "Then Z
  contains a free arc (an open subset of Z homeomorphic to ℝ) or a boundary chart".
* Make the same change at the end of Step 4 of Lemma 9.4, in Theorem 9.5 ("an open arc or a
  boundary chart") and in Lemma 4.6 Step 1 ("This is an open arc in X").
* Optionally define *free arc* once, in §2.1.

**A9. Lemma 5.1, Step 1 (p. 15).**

* Replace: "Call such an N admissible for t."
* With: "Call any open, path-connected N ⊃ K_t all of whose loops are trivial in G admissible for t.
  We have shown that every open W ⊃ K_t contains one. If N, N′ are admissible, the component of
  N ∩ N′ containing K_t is again admissible: it is open because X is locally connected, path
  connected by Section 2.3, and its loops lie in N."
* Reason: Step 3 uses this property.

**A10. §11(5) (p. 33).**

* Replace: "The fundamental-group argument uses only that the midsets are simply connected, that X is
  a Peano continuum (Section 2.3), and that X is semilocally simply connected."
* With: "The fundamental-group argument uses only that the midsets are simply connected and locally
  path connected and that one of them contains a circle (for Lemma 3.2), that X is a Peano
  continuum (Section 2.3), and that X is semilocally simply connected."

**A11. Corollary 10.2 (p. 32).**

* Give exact theorem numbers in Bredon, *Sheaf Theory*, for two facts:
  * (a) a finite-dimensional, locally contractible space with the local singular homology of ℝⁿ is
    an n-cm over ℤ;
  * (b) a cm over ℤ is a cm over every field, and is orientable if it is orientable over ℤ.
* Alternatively, take the shorter route in `referee-1A.md`, finding F4.

**A12. Lemma 4.3, Step 3 (p. 11).**

* Replace: "and ε_K(u) ≠ ε_{K′}(u)"
* With: "so ε_t(u) ≠ ε_{t′}(u) whenever K_t = K and K_{t′} = K′".

**A13. Figure 1 (p. 5).**

* Add a node "local connectedness, Proposition 2.4", with arrows to Lemma 4.6, Lemma 5.1,
  Theorem 8.1, Proposition 9.1 and Theorem 9.5.
* Add to the caption that Lemmas 3.2 and 4.1 are also used in places not drawn.

## B. Typos, wording, references

B1. **Lemma 4.6 proof (p. 14).**

* Merge the first two sentences into: "Suppose E has at most two points and X ∖ E = A ⊔ B with A, B
  nonempty and open in X ∖ E; since X ∖ E is open in X, A and B are open in X."

B2. **Prop. 9.1, Step 3 (p. 28).**

* Replace "points y_i ∈ h_i ∩ int N_{p or q}"
* With "points y₁ ∈ h₁ ∩ int N_p, y₂ ∈ h₂ ∩ int N_p, y₃ ∈ h₃ ∩ int N_q, y₄ ∈ h₄ ∩ int N_q".

B3. **Lemma 7.1, Role (p. 19).**

* Replace "along the free boundary of a half-plane chart"
* With "along the free edge of a boundary chart".

B4. **Cor. 6.2, item 6 (p. 18).**

* Replace "every vertex has degree two"
* With "by items 2–4, every vertex of this graph has degree two".

B5. **Theorem 8.1, Step 3 (p. 26).**

* After "Order labels by extension of maps.", add "The rank of a label is the dimension of its
  domain."
* Define "active vertex" where Lemma 9.2 first uses it: "a vertex whose member of the cover
  contains the point".

B6. **Comment after Prop. 10.1 (p. 31).**

* Add a citation for "Borsuk's theorem that a finite-dimensional locally contractible compactum is
  an ANR", for example K. Borsuk, *Theory of Retracts* (1967), Ch. V.

B7. **Organization paragraph (p. 4).**

* Section 3 is not mentioned. Add: "Section 3 proves the stability of comparisons and constructs
  exchange paths."

B8. **References.**

* [24] Massey is never cited: cite it (for example, at the classification of surfaces in
  Theorem 5.2) or delete it.
* [6] Coste: give a full bibliographic entry, and check the theorem number 3.12 against that
  version.
* [32] Richter–Thomassen: check "Theorem 6" (secondary sources cite the main theorem as Theorem 2).

B9. **[1] (p. 33).**

* "preprint (2026), hexagon:2611.00899v1": check the repository prefix. If the preprint is on arXiv,
  write "arXiv:2611.00899".

B10. **Figure 12 (p. 24).**

* The label r is hidden behind "B (free edge)".

B11. **Unnumbered figure in §2.5 (p. 7).**

* Number it (Figure 2) and renumber Figures 2–17 when merging into the source, as
  `proposition-2-4/README.md` plans.

B12. **Loveland 1977 [20].**

* Check the numbering and hypotheses of Theorems 2.1–2.3 and 3.1–3.2 against the paper. None of the
  referees could obtain it. In particular, check whether Theorem 2.1 really needs only
  "nondegenerate connected midsets", as §1.3 says.
