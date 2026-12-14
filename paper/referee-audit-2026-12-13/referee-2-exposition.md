# Referee 2 (exposition): "Sphere recognition from spherical midsets: closed manifolds, finite polyhedra, and subcontinua of surfaces" (34 pp., v5 PDF with spliced Subsection 2.5)

I read every proof in the PDF. I checked figures, formulas and typography on the page images p-01 to p-34. I also checked several cited statements on the web (Janos–Martin, Hattori's survey, Hruska–Walsh §8, Yagasaki's abstract, Halverson–Repovš, Richter–Thomassen) and say below where I could not verify one. Page numbers are those printed in the PDF.

**Summary verdict.** I found no fatal error and no serious gap. The mathematics holds together. Its load-bearing wall is Section 7 (Lemma 7.2 → Lemma 7.4 → Theorem 7.5). Everything in the surface case of Theorem C goes through that wall, and so does the rank bound, Corollary 9.3 (via Proposition 9.1 Step 1). That is where a hostile expert will attack, and it is also the densest part of the paper. On exposition grounds I recommend **minor revision**. Most of the work is restructuring Section 7, fixing terminology ("strand", "open arc"), and replacing secondary citations in §9.1.

---

## 1. Mathematical scrutiny

### 1(i) Most fragile arguments, ranked

**F1. Local rigidity, Lemma 7.4 (pp. 20–22), together with Lemma 7.2.** This one lemma stacks five things:
- a descriptive-set-theoretic parametrization that is continuous only on a dense G_δ (Lemma 7.2, Step 1: Jankov–von Neumann, then Baire measurability, then Kechris 8.38);
- an external ambient-extension theorem (Yagasaki [37, Thm 1.1]);
- a category argument on "generic observers";
- the grid lemma;
- a mod-2 winding invariant computed through the quotient X/(X∖O).

Specific points of attack:
- *Step 1, Yagasaki.* The text paraphrases [37, Thm 1.1] as "for every embedding of the segment close to the inclusion an ambient homeomorphism of O realizing it, depending continuously on the embedding and equal to the identity at the inclusion". The arXiv abstract says the theorem is that the restriction map H(M) → E(X, M) is a *principal bundle*, for M a PL 2-manifold and X a compact subpolyhedron, in the compact-open topology. The author should derive the needed statement in two lines:
  - a principal bundle has a local section σ near the inclusion i;
  - the normalized map s(f) = σ(f)∘σ(i)^{-1} satisfies s(f)|_X = f and s(i) = id;
  - continuity in the compact-open topology on H(O) gives h_s → id uniformly on compact sets.

  The author should also say explicitly that e_s∘(e_t|_J)^{-1} → incl in E(e_t(J), O) as s → t in G (this is where continuity of s ↦ e_s on G is used). As written, a reader has to trust a paraphrase of a 2000 paper at exactly the point that carries the lemma.
- *Step 1, order of choices.* D₀ is "cut into two halves by the strand" *before* the straightening coordinates are chosen. Choose the straightening first, then take D₀ to be a round disc centred at x of which e_t(J) ∩ D₀ is a diameter.
- *Step 1, connected factors.* R = U × V needs connected open neighbourhoods of both sites. For arbitrary t ∈ G this uses local connectedness of X (see 1(ii), G1).
- *Step 4, index jump.* "Changes by one across any strand" is standard plane topology but is proved in a compressed way (straightening disc, crosscut replaced by a boundary arc, the "projected loop"). It deserves to be a separate lemma with its own figure, or a precise citation (for example Moise [26] on the mod-2 index of a closed curve).
- *Missing definition.* "Strand" is never defined (see §4).

*What to add:*
- (a) a stand-alone statement "Lemma (arc-following homeomorphisms)" with the derivation from [37] above;
- (b) a definition of strand and local sides that fixes the straightening disc;
- (c) a figure showing D₀, h_s(D₀) and W;
- (d) the index-jump fact as a numbered lemma;
- (e) a one-sentence warning about why only *generic* observers can be used: for them E and F are nowhere dense, so the grid lemma applies.

**F2. Theorem 7.5, Steps 6–8 (pp. 23–24).** Each step is correct, but the argument hides several small claims:
- *Step 7, finiteness.* "Only finitely many of them meet Θ" is given no reason at that point. The reason (each component meeting Θ reaches ∂H, so has diameter ≥ d(Θ, ∂H) > 0) only appears, in another form, in Step 8.
- *Step 7, taming.* The taming homeomorphism of O is applied, and then "vertical slits" are still used. After taming they are only arcs. The argument survives because a homeomorphism preserves connectedness of int Θ minus the slits, and because the tip of an arc in the plane is accessible from its complement. Neither point is said.
- *Step 7, transversality.* "Crosses K transversally" is meant topologically: in a chart, K and γ are locally two crossing lines. That is the only property used for the jump of ω.
- *Step 6, Q ⊂ O.* The justification ("the lower half-plane and B∖[c₁,c₂] lie in the unbounded domain") does not deal with S. A cleaner reason: Q is open in ℝ² and lies in the convex hull of C ∪ [c₁,c₂] ⊂ H, so Q ⊂ int H = O.
- *Step 6, choosing b_l, b_r.* The choice must avoid countably many nowhere dense sets. This relies on Step 4 (countably many collected arcs) being stated for *all* b ∈ G_a ∩ (L ∪ L′) simultaneously. It is, but the reader has to notice it.

*What to add:* split the proof into three lemmas (§3, D1). In particular, isolate a **Parity lemma**: in a half-disc chart, if f has opposite strict signs at l, p ∈ B ∖ K, then for every small η some same-sign component of K ∩ O meets the η-strip over [l, p]. Give its finiteness and transversality hypotheses explicitly.

**F3. Section 9.1 and Proposition 9.1, Step 2: planar Peano continuum facts.** The facts are cited through a 2023 geometric group theory paper, [14, Thm 8.5] and "[14, proof of Proposition 8.6]".
- What Hruska–Walsh actually state (as far as I could check): Thm 8.5(1) null family, attributed to Schönflies via Wilder [Wil49, IV.7.7]; (2) Jordan hole boundaries for M without cut points, attributed to Torhorst via Wilder [IV.6.12]; (3) two hole boundaries meet in at most one point. The proof of Prop. 8.6 shows that *a hole boundary does not separate M*.
- The paper states more: "the hole boundaries are … *exactly* the embedded circles in Z whose removal does not disconnect Z". Step 2 of Proposition 9.1 needs both directions:
  - *hole boundary ⇒ nonseparating*, applied in the new embedding of X ⊂ Y;
  - *nonseparating ⇒ hole boundary*, applied in the old embedding, to conclude that p and q lie on a common hole boundary.
- The second direction is elementary and should simply be proved in one line. If J ⊂ Z is a circle with Z ∖ J connected and nonempty, then by the Jordan curve theorem Z ∖ J lies in one complementary disc of J. The other open disc misses Z, has frontier J ⊂ Z, and so is a hole with boundary J.
- For the first direction, cite a primary source or prove it. Alternatively, replace the whole "intrinsic" discussion with Richter–Thomassen [32]: a compact, locally connected, 3-connected (no cut point, no separating pair) planar space embeds uniquely in S², i.e. every self-homeomorphism extends. Secondary sources cite this as [32, Theorem 2]; the paper cites "[32, Theorem 6]", and the number should be checked.
- Primary sources for the classical facts: Torhorst's theorem and the null-sequence theorem in Whyburn, *Analytic Topology* (1942), Ch. VI, or Wilder (1949), IV.6.12 and IV.7.7; Kuratowski, *Topology II*, §61.

**F4. Theorem 8.1 and Lemma 9.2: equivariant maps, the van Kampen obstruction, Claytor.**
- The construction of the equivariant map T → Γ (Step 4) is correct but terse:
  - W_i ∩ W_k = ∅ follows from the d_T/3 trick, but this is not said;
  - O_j ∩ O_k = ∅ because labels are unique, also not said;
  - in Lemma 9.2 "active vertex" is undefined;
  - a rank-one label cannot carry requirements in both coordinates, so the "open quarter-circle" case never arises for rank-one endpoints. This is harmless.
- The key topological input, "no equivariant map D(K₅) → S¹ or D(K₃,₃) → S¹", is cited through the w₁(ξ)² formulation [25, §3], [4, proof of Thm 6.2]. A hostile reader will want one precise statement. Suggested: Matoušek, *Using the Borsuk–Ulam Theorem*, §5.8 (deleted products of K₅ and K₃,₃ have Z₂-index 2), or a precise numbered statement in Melikhov [25].
- Claytor [5] is stated in 1934 for *cyclicly connected* Peano continua. Add a sentence that for Peano continua this is equivalent to having no cut points (Whyburn).

**F5. Theorem A, Step 1: the upper bound dim X ≤ k+1 rests entirely on Janos–Martin [16].** I checked the statement via Hattori's survey: a separable metrizable X has dim X ≤ n iff X admits a totally bounded metric all of whose midsets have dim ≤ n−1. The direction used ("if X admits such a metric") does apply to the *given* metric. A sceptical reader will ask exactly this, so say it in one clause: "the 'if' direction applies to any totally bounded metric with this property, in particular to d". Without that bound, Theorem A, the carrier lemma 4.4(a) (second clause), Corollary 6.2 and everything downstream fall. A one-paragraph sketch of the Janos–Martin argument, or at least a pointer to the relevant lemma, would make the paper self-sufficient at its foundation.

Lower-risk but technical arguments, for completeness:
- Lemma 6.1 Step 1: the Alexander-duality computation. It is correct; the reader must check E′ ∩ B ⊂ {y′} and the direction of naturality.
- Lemma 5.1: correct; see G3 for the definition of "admissible".
- Lemma 9.4 Step 2: correct.
- Proposition 2.4: correct and well written; I re-derived Steps 1–4 independently.

### 1(ii) Errors and gaps

I tried to refute each item below before listing it. **None is FATAL and none is a SERIOUS GAP.**

| # | Location | Severity | Issue and fix |
|---|---|---|---|
| G1 | §2.3 (p. 6), §2.5 Role (p. 6–7), Lemma 7.4 Step 1 | MINOR GAP (inaccurate claim) | §2.3 says "Section 7 … does not use [local connectedness]", and REVIEW.md changed "Sections 7 to 9" to "Sections 8 and 9" on that basis. As stated, Lemma 7.4 applies to *any* t ∈ G and chooses "an open rectangle R = U × V ∋ t with connected factors", so it needs connected neighbourhoods of both sites. In its only application (Theorem 7.5) both sites lie in the plane chart O, so Theorem 7.5 does not need Proposition 2.4. Fix: either add to Lemma 7.4 "and suppose both sites of t have arbitrarily small connected neighbourhoods (e.g. they lie in plane charts)", or change the parenthesis in §2.3 to "(Section 7 uses it only through Lemma 7.4, and not at all in Theorem 7.5, where both sites lie in a plane chart)". |
| G2 | Theorem 7.5 Step 7 (p. 23) | MINOR GAP | "only finitely many of them meet Θ" is unjustified at that point. Add: "(each component meeting Θ has its endpoints on ∂H, hence diameter ≥ d(Θ, ∂H) > 0, and a circle contains only finitely many pairwise disjoint arcs of diameter bounded below; cf. Step 8)". |
| G3 | Lemma 5.1 Steps 1 and 3 (p. 15) | MINOR GAP | "Admissible" is defined as *the component of π(V) ∩ W containing K_t*. Step 3 then asserts that the component of the intersection of two admissible sets containing K_t "is admissible", which does not follow from that definition. Only the properties (open, path connected, contains K_t, all loops trivial in G) are used. Define admissibility by those properties (exact text in §4). |
| G4 | §9.1 and Proposition 9.1 Step 2 (p. 27–28) | MINOR GAP (citation) | See F3: the "exactly the nonseparating circles" characterization is not stated as such in [14], and its converse direction is needed. Supply the Jordan-curve argument and a primary citation, or use Richter–Thomassen. |
| G5 | Lemma 9.4 statement (p. 29) and Theorem 9.5 (p. 31) | MINOR GAP (statement as written is trivially true) | "Then Z contains an open arc or a boundary chart." Every nondegenerate Peano continuum contains a subspace homeomorphic to (0,1), so as written the conclusion is vacuous. The proof produces a **free arc**, an *open subset* of Z homeomorphic to ℝ, which is what Lemma 4.5 excludes. The same ambiguity occurs in Lemma 4.6 Step 1 ("This is an open arc in X") and in §11(1). Fix in §4/§5. |
| G6 | Lemma 9.2 "The map" (p. 28) | MINOR GAP | "each active vertex" is undefined. Define: a vertex C is *active* at t if ψ_C(t) > 0; then t maps into the closed simplex spanned by its active vertices. |
| G7 | Theorem 7.5 Step 6 (p. 23) | MINOR GAP | Q ⊂ O is not fully justified (S is not addressed). Replacement in §5. |
| G8 | Lemma 4.3 Step 3 (p. 11) | notation slip | ε_K(u) ≠ ε_{K′}(u) uses ε indexed by midsets although ε_t was defined on pairs. Replacement in §5. |

Checked and found correct, though a referee might query them:
- Lemma 4.1.
- Lemma 4.2 (Steps 1–4).
- Lemma 4.4. The Zorn step uses (C2) for arbitrary chains. Part (a), second clause, uses dim X = n.
- Lemma 4.5 and Lemma 4.6, including the case |E| ≤ 1.
- Lemma 6.1. The overlines Π̄± are present in the PDF; the text extraction drops them.
- Corollary 6.2: Euler-characteristic count and the link argument.
- Lemma 7.1.
- Lemma 7.2, Steps 2–3. The odd-degree map g makes both parity loci open.
- Grid lemma.
- Theorem 7.5, Steps 1–5 and 8. The level-δ/2 arithmetic: h_a < δ/8 + δ/8 at the base, h_a > δ − δ/8 on S.
- Theorem 8.1, Steps 1–5. Free action; W_i pairwise disjoint; ψ_C equivariant and subordinate.
- Proposition 9.1 Steps 1, 3–5 (strict favouring; v₁ vanishing on X ∖ int N_p via naturality).
- Lemma 9.4.
- Theorem 9.5.
- Proposition 10.1(b): UCT bookkeeping with F = ℚ and all 𝔽_p.
- Corollaries 10.2–10.5. "Busemann G-spaces are homogeneous" is a known fact; Halverson–Repovš [13] state it.
- Example 2.2 (the supporting-plane argument), Example 2.3, Example 2.5.

---

## 2. Readability and exposition grades

| Aspect | Grade | Justification |
|---|---|---|
| Overall organisation | **B+** | The logical order is sound and the dependency figure (Fig. 1) is genuinely useful. Problems: <br>• The new §2.5 makes §2 heavy and creates a forward reference to Lemma 4.1 that must be defended ("citing it here is not circular"). Proposition 2.4 belongs in §4, right after Lemma 4.1, as a new §4.2 "Local connectedness". The forward reference then disappears, and §2.3 and the §2.5 Role (which overlap almost entirely) merge into one paragraph. <br>• §7 mixes four lemmas of very different nature with a long theorem. <br>• §9 mixes planar continuum theory, the rank bound and the surface case. <br>• Fig. 1 has no node for Proposition 2.4, which feeds Lemma 4.6, Lemma 5.1, Theorem 8.1 and Theorem 9.5. |
| Introduction and statement of results | **A−** | Clear and honest; "We stress what is *not* proved" is exemplary. Theorems A–D are cleanly stated and point to the body. The five mechanisms in §1.4 are a good map. Defects: <br>• §1.4(4) uses "strand" and "plane chart" before definition; "strand" is never defined anywhere. <br>• The Organization paragraph skips §3 and does not mention §2.5. <br>• The §1.3 bullet on local connectedness does not mention Proposition 2.4 (the README acknowledges this). <br>• The grid lemma is described as concerning "closed nowhere dense subsets", while Lemma 7.3 only needs proper subsets. |
| Accuracy of claims about literature / what is proved | **B** | What is and is not proved is stated accurately throughout (§1.2, §1.3, §11). Literature issues: <br>• Key planar facts are cited through a 2023 group-theory paper, including a "proof of" citation for a statement not made there (F3). <br>• Loveland's 1977 theorem numbers and hypotheses (Thms 2.1–2.3, 3.1–3.2) could not be verified here; the author should check them against the paper. <br>• Relevant midset literature is missing (§6). <br>• Reference [1] has an odd identifier ("hexagon:…"); [24] Massey is never cited; [6] Coste has no publisher. |
| Notation and conventions | **C+** | The basic notation (f_t, K_t, U_t^±, D_t^±, τ, T) is excellent and used consistently. But letters are heavily overloaded: <br>• G: dense G_δ set, fundamental group, subdivided graph; <br>• H: half-disc and Ȟ¹(X;F); <br>• D: closed disc, and the open domain of q in Lemma 7.2; <br>• B: base, disc in Lemma 4.3, part of X∖E in Lemma 4.6, set in Lemma 6.1, union of simplices in Prop 9.1; <br>• S: semicircle, supporting plane, resolved surface; <br>• also A, V, N, E, K. <br>Terminology has gaps: "strand" undefined; "touching strand" vs "same-sign strand"; "half-plane chart" vs "boundary chart"; "open arc" in two senses (an open subset homeomorphic to ℝ, or any copy of (0,1)), which makes Lemma 9.4 literally trivial (G5); "free arc" defined only in a Role paragraph; "rank" of a label implicit; "active vertex" undefined. Standing hypotheses (§2.1) are silently overridden by the more general hypotheses of Proposition 2.4 and Lemma 4.3. |
| Proofs' readability | **B−** | §§3–6 and §8 Steps 1–3 are models of clear, stepwise proof with descriptive step titles. Proposition 2.4 is very well done. §7 (Lemmas 7.2, 7.4, Theorem 7.5) is the weak point: single paragraphs carry several independent claims, there are implicit choices (taming, generic points), and justifications are deferred to later steps. §9.1 relies on facts the reader cannot check from the cited source. Lemma 9.2 is understandable only if the reader rebuilds Theorem 8.1 Step 4 in their head. |
| Figures | **B+** | Seventeen figures plus one unnumbered, most of them well chosen and helpful (Figs. 3, 5, 7, 12, 14, 16, 17 especially). Defects: <br>• the unnumbered "Figure for Proposition 2.4", whose caption refers forward to Fig. 2; <br>• Fig. 6 (right) draws A and B as *overlapping* regions; they are disjoint and meet only at p, q; <br>• Fig. 12: the label of r is hidden under "B (free edge)", and the level set h_a = δ/2 is drawn at roughly the scale of [l, r], whereas l, r are within δ/8 of p (add "not to scale"); <br>• Fig. 11 (right): full red lines suggest whole rows and columns are removed, but only the red dots E × F are; <br>• Fig. 3: the right panel labels the moving sites, so the point marked "a" sits where b started, which clashes with τt = (b, a); <br>• Fig. 4: the thick green edge of the rectangle (presumably the slice A × {b}) is unexplained; <br>• Fig. 8 (right): I is not labelled; <br>• Fig. 1: Proposition 2.4 is missing. |
| "Role/Idea/Origin" paragraphs | **A−** | A real strength: they tell the reader what each lemma is for before the details. Minor issues: <br>• some repeat §1.4 almost verbatim; <br>• some use terms before they are defined ("touching strand" in §7.2 Idea; "quarter planes" and "c" in §9.1 Idea); <br>• labels are used unevenly ("Origin" once; "Where the argument stops", "What fails without Step 6", "Comment"). The variety is fine but could be explained once in §1.4. |
| Section 11 | **B** | Useful and candid. Item (1) is a good "anatomy of a counterexample". Items (2)–(3) duplicate §1.4 and Remark 10.6. Item (5) is good. Missing: <br>• a list of concrete open problems suggested by the methods, e.g. (a) must a counterexample contain a plane chart? (b) must Ȟ²(X; 𝔽₂) ≠ 0? (c) does the midset hypothesis help with resolvability or DDP (already in 10.6)? <br>• that a counterexample also embeds in no closed surface and is not a polyhedron, together with the carrier-lemma consequences (proper closed subsets have Ȟ² = 0; Ȟ¹ = 0 whenever Ȟ² ≠ 0). |
| **Overall** | **B** | A well-motivated paper written with evident care for the reader in §§1–6 and §8. Section 7 and §9.1 fall short of that standard. |

**Recommendation (exposition grounds only): minor revision.** Restructuring §7 (D1–D3 below) is the most important change; it is still a local rewrite, not a reorganisation of the paper.

---

## 3. Dense passages (ranked), with proposals

**D1. Theorem 7.5, Steps 6–8 (pp. 23–24).** Step 7 is one paragraph of about 25 lines. In it the reader has to absorb: strip Ω, slits, Θ, finiteness, taming, a PL arc in general position, a mirror strip in a fictitious doubled chart, ω, transversal crossings, and parity. Step 6 interleaves a separation proof with a category choice.

*Proposal:* split the proof into three numbered lemmas and a 10-line proof.
- **Lemma 7.5a (collected arcs).** For a ∈ A and the collected arcs of all b ∈ G_a ∩ (L ∪ L′): (i) two collected arcs are disjoint or equal; (ii) there are countably many; (iii) h_a is injective on their union. These are current Steps 3–5.
- **Lemma 7.5b (pockets).** If C is the closure of a collected arc with both ends on B, then X ∖ C is disconnected, and {b : C ⊂ M(a, b)} is nowhere dense. This is current Step 6, first half, plus Lemma 7.1.
- **Lemma 7.5c (parity).** Let K be a circle midset whose intersection with O consists of crosscuts. Let l, p ∈ B ∖ K have opposite strict signs. Then every strip Ω_η over [l, p] meets a same-sign component of K ∩ O. This is current Step 7; state the transversality and finiteness hypotheses.
- Then Step 8 is the proof.

Move "What fails without Step 6" before Lemma 7.5b as its Role paragraph. Add a figure for Step 7 showing Θ, the slits and l′, p′; Fig. 14 does not show them.

**D2. Lemma 7.4 (pp. 21–22).** *Proposal:*
- define "strand" and "local sides" once, before Lemma 7.1, fixing the straightening disc;
- split out Step 1 as "Lemma 7.4a (one-sided inequality): for t ∈ G and a same-sign strand through x there are W ∋ x and R = U × V ∋ t with connected factors such that (1) holds";
- split out the index-jump fact of Step 4 as a separate lemma about mod-2 winding numbers of a loop that is an embedded arc near a point;
- add a figure with D₀, h_s(D₀), W and w;
- shorten Step 3 by first defining the collapse map π : X → O⁺ and the plane coordinate on O⁺ ∖ {π(w)}.

**D3. Lemma 7.2 (p. 20).** Three unrelated statements are packed into one lemma: continuous parametrizations on a dense G_δ, openness of even degree, and the odd map g. *Proposal:* make three items (a), (b), (c), and say what each is used for. In Step 1, state explicitly:
- ℰ is Polish (a G_δ in the Polish space C(S¹, X));
- the relation is closed, hence analytic, in T × ℰ, so Jankov–von Neumann applies;
- the uniformization is σ(Σ¹₁)-measurable, hence Baire measurable, hence continuous on a comeagre set, which contains a dense G_δ.

Say why one cannot simply parametrize all midsets continuously: midsets vary only upper semicontinuously.

**D4. Theorem 8.1 Step 4 (p. 26) and Lemma 9.2 "The map" (pp. 28–29).** *Proposal:* extract a general **equivariant nerve lemma**: "Let T be a metrizable space with a free involution, Γ a graph with a free simplicial involution, and t ↦ ℓ(t) an equivariant labelling such that labels near t extend ℓ(t). Then there is an equivariant map T → Γ sending each t into the closed star of ℓ(t), in fact into the closed simplex spanned by labels extending ℓ(t)." Then Theorem 8.1 Step 4 is one line. Lemma 9.2 becomes: "apply the nerve lemma on T′; map each vertex into the arc of S¹ allowed by its requirements; the image of {p} × B lies in the stars of labels requiring a negative first coordinate". Define "rank" and "active".

**D5. Proposition 9.1 Steps 2–5 (pp. 27–28).** *Proposal:*
- put the non-planarity of Y = X ∪ e in its own lemma, with the Jordan-curve proof of "nonseparating circle ⇒ hole boundary" (F3);
- put the extension over e × B (Step 5) in its own lemma ("extension across an added edge");
- write out y₁, …, y₄ explicitly (typo in §5).

**D6. Lemma 5.1, Steps 1–3 (pp. 14–15).** *Proposal:* move Step 1 to a separate lemma: "In a semilocally simply connected Peano continuum, every compact simply connected, locally path-connected set K has arbitrarily small open path-connected neighbourhoods all of whose loops are null-homotopic in X." Define "admissible" by properties (G3). Steps 2–5 then read cleanly.

**D7. Lemma 6.1 Step 1 (p. 17).** *Proposal:* add one sentence of strategy before the construction: "We cap D to a sphere Σ and compare the complements of E = ∂D ∪ (D ∩ K) and of the smaller set E′ obtained by deleting a short arc of K through I. Alexander duality shows they have the same components, which is impossible since removing the arc joins the two signs." Label I in Fig. 8 (right).

**D8. §2.3 together with §2.5 Role (pp. 6–7).** These are two overlapping explanations of where local connectedness is used. *Proposal:* keep one, inside the new §4.2 (see grade "organisation").

---

## 4. Specific exposition fixes

**Terminology**
1. **Strand (undefined).** Insert before Lemma 7.1, after "local sides of the arc": "For x ∈ K_t ∩ O, a *strand* of K_t through x is a subarc of K_t ∩ O containing x in its interior that is a diameter of a disc D ⊂ O with D ∩ K_t equal to that diameter; its *local sides* are the two halves of D. Being same-sign does not depend on the choice of D."
2. **Touching vs same-sign.** §1.4(4) heading "Local rigidity of a touching strand" → "Local rigidity of a same-sign strand". §7.2 Idea: "a touching (same-sign) strand" → "a same-sign strand"; "observers on touching strands" → "observers on same-sign strands"; "Two touching strands" → "Two same-sign strands". Keep "touch" only in the sentence that refers to [1, Def. 5.3].
3. **Plane chart / boundary chart.** §1.4(4): add "(an open subset of X homeomorphic to ℝ², Section 7)" after "plane chart". Lemma 7.1 Role: "along the free boundary of a half-plane chart" → "along the free edge of a boundary chart".
4. **Free arc vs open arc.** In Lemma 4.5 Role, define once: "a *free arc* is an open subset of X homeomorphic to ℝ". Then:
   - Lemma 4.6 Step 1: "This is an open arc in X" → "This is a free arc of X";
   - Lemma 9.4: "Then Z contains an open arc or a boundary chart" → "Then Z contains a free arc (an open subset of Z homeomorphic to ℝ) or a boundary chart";
   - Lemma 9.4 Step 4: "so Z is locally that arc: an open arc in Z" → "so near that point Z is the arc: a free arc of Z";
   - Theorem 9.5: "would give an open arc or a boundary chart in X" → "would give a free arc or a boundary chart in X".
5. **Label rank.** Theorem 8.1 Step 3, after "Order labels by extension of maps": add "The *rank* of a label is the dimension of its domain."
6. **Active vertex.** Lemma 9.2: after "each active vertex" insert "(a vertex C is *active* at t if ψ_C(t) > 0)".
7. **Admissible.** Lemma 5.1, end of Step 1: replace "Call such an N admissible for t." with "Call an open, path-connected set N ⊃ K_t all of whose loops are trivial in G *admissible* for t. We have shown that every open W ⊃ K_t contains one, and the component containing K_t of the intersection of two admissible sets is again admissible."
8. **U^± in the Prop. 2.4 figure.** The figure writes U^± without subscript. Write U^±_{(p,y)} (left) and U^±_{(a,b)} (right), or say so in the caption.
9. **Collected arcs** are defined relative to the fixed site a; say "(for the site a fixed in Step 1)".

**Forward references and undefined terms at first use**
- §1.4(3): "slice" is used without definition; add "(a set A × {b})".
- §1.4(4): "plane chart", "strand": see above.
- §9.1 Idea: "quarter planes" and "the point c" appear before Step 5; add "(Step 5)".
- The "Figure for Proposition 2.4" caption: "The sides U^± are shaded as in Fig. 2": Fig. 2 is two pages later. Once the figure is numbered (as Fig. 2, renumbering the rest), this becomes a backward reference.
- §2.1 fixes the standing hypothesis "spherical midsets". Proposition 2.4 and Lemma 4.3 use weaker hypotheses. Add to §2.1: "Results whose hypotheses are stated explicitly (Proposition 2.4, Lemmas 4.1 and 4.3) do not use this standing assumption."

**Claims in §§1.2–1.4 versus the body**
- §1.3, third bullet: add the sentence from `edits-to-existing-text.tex` (Proposition 2.4 gives a short self-contained proof using only that X is a continuum with locally connected midsets).
- §1.4 "What carries over": "removing from a product of two connected spaces the product of two closed nowhere dense subsets leaves a connected set" → "removing from a product of two connected spaces the product of two proper subsets leaves a connected set". In Lemma 7.3 either drop "closed" or keep it; it is unused in the proof.
- §1.4 Organization: "Section 2 fixes conventions and gives examples. Section 4 proves …" → "Section 2 fixes conventions, gives examples and proves that X is a Peano continuum (Proposition 2.4). Section 3 proves the stability of comparisons and constructs exchange paths. Section 4 proves …".
- §2.3: see G1. Suggested: "This is used in Lemma 4.6, in Lemma 5.1 and in Sections 8 and 9; Lemma 7.4 uses connected neighbourhoods of the sites, which exist in the only application (Theorem 7.5) because both sites lie in a plane chart."
- §2.5 Role: "and Proposition 2.4 below is the only source" → "and within this paper Proposition 2.4 is its only source".
- Fig. 1: add a node "Peano (Prop. 2.4)", with arrows to Lemma 4.6, Lemma 5.1, Theorem 8.1 and Theorem 9.5.

**Quantifier order and ambiguity**
- Lemma 7.2, "Moreover": make the uniformity explicit: "Moreover, the same R works for every q: for any map q : D → S¹ …".
- Theorem 7.5 Step 1: "Choose disjoint open discs A, L, L′ ⊂ O near p, l, r" → "… ⊂ O close to the points p, l, r of B (which lie outside O)".
- Corollary 6.2, step 6: "every vertex has degree two" → "by 2–4, every vertex of this graph has degree two".
- Lemma 6.1 statement: "no compact subset of X is a three-page book" → "no subset of X is homeomorphic to a three-page book".
- Theorem 7.5: "an artificial semicircle S" → "an inner semicircle S". Also consider renaming S, which collides with S¹ and S².
- Claytor (Thm 8.1 Step 6, Prop 9.1 Step 2): add "(stated in [5] for cyclicly connected Peano continua, which for Peano continua is the same as having no cut points)".

**Letter overloading (recommend renaming)**
- G for the dense G_δ set → 𝒢.
- G for the graph in Proposition 9.1 → P, matching Theorem 8.1 Step 6.
- H = Ȟ¹(X; F) in §8 → 𝐇 or Ȟ, since H is the half-disc in §7.
- D, the domain of q in Lemma 7.2 → Ω_q or 𝒟.
- B in Proposition 9.1 → B_L.

**Figures**
- Number the Proposition 2.4 figure.
- Fig. 6 right: draw A and B as disjoint regions meeting only at p and q.
- Fig. 12: move the label r clear of "B (free edge)" and add "(not to scale)".
- Fig. 11 right: draw only the dots E × F in red; keep the lines grey.
- Fig. 3: add to the caption "Points are labelled by the moving sites: at the end the first site a sits where b started, so the left-hand region of the right panel is D⁻_{τt}."
- Fig. 4: explain the thick green edge, e.g. "the slice A × {b}".
- Fig. 8 right: label I.

---

## 5. Typos and small errors (current → corrected)

1. p. 14, Lemma 4.6 proof. Current: "Suppose E has at most two points and X ∖ E = A ⊔ B with A, B nonempty and open. [new paragraph] Since X ∖ E is open in X, so are A and B." → "Suppose E has at most two points and X ∖ E = A ⊔ B with A, B nonempty and open in X ∖ E; since X ∖ E is open in X, A and B are open in X." (Merge into one paragraph.)
2. p. 28, Prop. 9.1 Step 3. "points y_i ∈ h_i ∩ int N_{p or q}" → "points y₁ ∈ h₁ ∩ int N_p, y₂ ∈ h₂ ∩ int N_p, y₃ ∈ h₃ ∩ int N_q and y₄ ∈ h₄ ∩ int N_q".
3. p. 11, Lemma 4.3 Step 3. "and ε_K(u) ≠ ε_{K′}(u)." → "and ε_t(u) ≠ ε_{t′}(u) whenever K_t = K and K_{t′} = K′."
4. p. 7, Prop. 2.4 proof. "We may assume that X has at least two points." → delete: continua are nondegenerate by the convention of §1.2.
5. p. 23, Thm 7.5 Step 6. "lies in O, because the lower half-plane and B ∖ [c₁, c₂] lie in the unbounded domain." → "lies in O: it is open in ℝ² and contained in the convex hull of C ∪ [c₁, c₂] ⊂ H, hence in int H = O."
6. p. 23, Thm 7.5 Step 7. "only finitely many of them meet Θ." → "only finitely many of them meet Θ, since each has its endpoints on ∂H and so has diameter at least d(Θ, ∂H) > 0 (cf. Step 8)."
7. p. 19, Lemma 7.1 Role. "along the free boundary of a half-plane chart." → "along the free edge of a boundary chart."
8. p. 29, Lemma 9.4 statement. "Then Z contains an open arc or a boundary chart." → "Then Z contains a free arc (an open subset of Z homeomorphic to ℝ) or a boundary chart." Corresponding changes in Lemma 9.4 Step 4, Theorem 9.5 and Lemma 4.6 Step 1 (§4, item 4).
9. p. 4, Organization. Add §3 (exact text in §4).
10. p. 4, "What carries over". "the product of two closed nowhere dense subsets" → "the product of two proper subsets".
11. p. 7, §2.5 Role. "and Proposition 2.4 below is the only source." → "and within this paper Proposition 2.4 is its only source."
12. p. 18, Cor. 6.2 item 6. "every vertex has degree two" → "by 2–4 every vertex of this graph has degree two".
13. p. 21, Lemma 7.4 Step 1. Reorder: "Arcs in the plane are tame, so we may choose the homeomorphism O ≅ ℝ² so that e_t(J) is a straight segment; let D₀ be a small closed round disc centred at x, disjoint from e_t(S¹ ∖ int J), of which e_t(J) ∩ D₀ is a diameter."
14. p. 22, Thm 7.5 heading text. "an artificial semicircle S" → "an inner semicircle S".
15. p. 31, Comment after Prop. 10.1. "Borsuk's theorem that a finite-dimensional locally contractible compactum is an ANR" needs a citation, e.g. K. Borsuk, *Theory of Retracts* (1967), Ch. V.
16. p. 33, Ref. [1]. "preprint (2026), hexagon:2611.00899v1." Unless "hexagon" is the actual repository, this is a typo. Write the identifier the server actually uses, e.g. "arXiv:2611.00899".
17. p. 33, Ref. [24] (Massey) is never cited: delete it, or cite it.
18. p. 33, Ref. [6]. "M. Coste, An Introduction to Semialgebraic Geometry, lecture notes, 2002, author's notes." → give a real bibliographic entry, e.g. "Dottorato di Ricerca in Matematica, Dip. Mat. Univ. Pisa, Istituti Editoriali e Poligrafici Internazionali, Pisa, 2000". Check the year and the theorem number 3.12 against the version used.
19. p. 26, Thm 8.1 Step 6, and p. 27, §9.1: "[14, proof of Proposition 8.6]" → replace with primary sources (§6). Check "[32, Theorem 6]"; secondary literature cites the main theorem of [32] as Theorem 2.
20. p. 24, Fig. 12: the label r is obscured by the text "B (free edge)".
21. p. 7, unnumbered figure: number it (Figure 2) and renumber Figures 2–17, as the README plans.
22. p. 26, Thm 8.1 Step 3: after "Order labels by extension of maps." add "The rank of a label is the dimension of its domain."
23. p. 11/12, Lemma 4.3 Step 4 and p. 30, Lemma 9.4: "[30, Chapter V]" → give a precise theorem number for "a nonempty proper open subset of a continuum contains a nondegenerate subcontinuum" (in Nadler this is a corollary of the boundary-bumping theorem) and for "cik everywhere ⇒ locally connected" (Exercise 5.22, as already cited in Proposition 2.4).

---

## 6. Literature

**Possible misattributions or weak sourcing**
- **Planar Peano continua (§9.1).** Hruska–Walsh [14] is a 2023 paper on boundaries of relatively hyperbolic groups. It attributes the facts to Schönflies and Torhorst via Wilder (1949), IV.7.7 and IV.6.12, and proves the "at most one common point" and "hole boundaries are nonseparating" statements itself. The classical facts should be cited to their primary sources:
  - M. Torhorst, *Über den Rand der einfach zusammenhängenden ebenen Gebiete*, Math. Z. 9 (1921);
  - G. T. Whyburn, *Analytic Topology* (1942), Ch. VI;
  - R. L. Wilder, *Topology of Manifolds* (1949), IV.6.12 and IV.7.7;
  - K. Kuratowski, *Topology II*, §61;
  - G. T. Whyburn, *Topological characterization of the Sierpiński curve*, Fund. Math. 45 (1958), for intrinsic peripheral circles;
  - Richter–Thomassen [32] for unique embeddability of 3-connected Peano continua.

  The "exactly the nonseparating circles" statement should be proved (one direction is a 2-line Jordan argument) or cited precisely (F3).
- **Loveland 1977 [20].** Section 1.3 and §2.5 attribute to it: Thm 2.1 (connectedness), Thm 2.2 (path connectedness), Thm 2.3 (local connectedness), and Thms 3.1–3.2 (contains S², or every simple closed curve separates). Hattori's survey confirms only the content of Thms 3.1–3.2 (as "Theorem 8(a),(b)" with reference [16] = Loveland 1977). I could not access [20] to confirm the numbering or hypotheses of Thms 2.1–2.3. In particular, check whether they assume nondegenerate connected midsets, or also local connectedness or compactness. The phrase "for midsets that are nondegenerate, connected and locally connected" should match his hypotheses exactly.
- **Janos–Martin [16].** The statement matches Hattori's Theorem 1, but add that the "if" direction applies to the given metric (F5).
- **Claytor [5].** It is correct to cite Thomassen [34] for a short proof. Add the cyclic-connectedness remark (F4).
- **Yagasaki [37].** State what Theorem 1.1 asserts (a principal bundle) and derive the local section (F1).
- **van Kampen obstruction.** Add a precise reference for "the deleted products of K₅ and K₃,₃ admit no equivariant map to S¹", e.g. J. Matoušek, *Using the Borsuk–Ulam Theorem* (2003), Ch. 5.

**Missing references** (all on midsets / equidistant sets and directly relevant to §1.1)
- L. D. Loveland, *When midsets are manifolds*, Proc. Amer. Math. Soc. 61 (1976), 353–360. Directly relevant to manifold midsets and Theorem A.
- L. D. Loveland, *A metric characterization of a simple closed curve*, General Topology Appl. 6 (1976), 309–313: double midset property (DMP) with a continuous midset function.
- L. D. Loveland, *The double midset conjecture for continua in the plane*, Topology Appl. 40 (1991), 117–129.
- L. D. Loveland and S. M. Loveland, *Equidistant sets in plane triodic continua*, Proc. Amer. Math. Soc. 115 (1992), 553–562.
- L. D. Loveland and J. E. Valentine, *Convex metric spaces with 0-dimensional midsets*, Proc. Amer. Math. Soc. 37 (1973), 568–571.
- A. D. Berard Jr., *Characterizations of metric spaces by the use of their midsets: Intervals*, Fund. Math. 73 (1971/72), 1–7 (and the one-spheres sequel).
- S. B. Nadler Jr., *An embedding theorem for certain spaces with an equidistant property*, Proc. Amer. Math. Soc. 59 (1976), 179–183.
- J. B. Wilker, *Equidistant sets and their connectivity properties*, Proc. Amer. Math. Soc. 47 (1975), 446–452. On connectedness of equidistant sets; relevant to Lemma 4.1.
- L. Janos, *Dimension theory via bisector chains*, Canad. Math. Bull. 20 (1977), 313–317. The precursor of [16].
- M. Ponce and P. Santibáñez, *On equidistant sets and generalized conics: the old and the new*, Amer. Math. Monthly 121 (2014), 18–32. A survey.

The history of the double midset conjecture in §1.1 (Loveland–Wayment, then Loveland–Valentine, then [1]) should mention the partial results Loveland 1976 (continuous midset function), Loveland–Wayment's case of continua containing a continuum without cut points, and Loveland 1991 (planar continua). Hattori lists these as Theorem 6(a)–(c).

---
