# Referee report 1B — Sections 7, 8, 9

**Paper:** "Sphere recognition from spherical midsets: closed manifolds, finite polyhedra, and subcontinua of surfaces" (34 pp.)
**Scope:** Lemma 7.1 through Theorem 9.5, with each use of earlier results checked against what those results state.
**Method:** I worked through every step with the aim of breaking it. Every formula-level reading was checked against the page images (pp. 19–31). I checked these external sources directly:
- Yagasaki, arXiv:math/0010222, Thm 1.1.
- Hruska–Walsh, arXiv:2008.07639, Thm 8.5 and the proof of Prop. 8.6.
- Kechris 21.6, through a secondary source that cites it for exactly this fact.

The van Kampen input (no equivariant map from D(K5) or D(K3,3) to S^1) I verified independently by a computation, described under Theorem 8.1.

---

## 1. Summary verdict

**There are no FATAL and no SERIOUS GAP findings in Sections 7–9.** I tried to break every step:
- the generic observers;
- local constancy of the winding parity;
- finiteness of the components meeting Θ;
- the disjoint-or-equal property of collected arcs;
- pockets that end at corners;
- that Γ is a graph and the swap acts freely on it;
- equivariance of the partition of unity;
- the forcing of e ⊂ G;
- compatibility of the requirements;
- gluing over e×B;
- the absence of cut points in Z′;
- that the holes of Z′ are components of M∖Z.

Every step either held or could be repaired in one or two sentences, which I supply below. No result in scope is BLOCKED.

The remaining points are minor:
- **(F1) Statement mismatch on local connectedness.** Section 2.3 says Section 7 does not use local connectedness. Lemma 7.4 as stated does use it: its rectangle R = U×V must have connected factors at arbitrary sites. No logical harm follows, because Prop. 2.4 is unconditional and Theorem 7.5 applies Lemma 7.4 only with both sites in a plane chart.
- **(F2) Missing finiteness argument.** In Theorem 7.5 Step 7, the claim that "only finitely many components meet Θ" is asserted without proof.
- **(F3) Taming citation.** In Theorem 7.5 Step 7, the taming citation is for a non-compact properly embedded 1-manifold. A compact-subarc version avoids any doubt about it.
- **(F4) Endpoint accessibility.** In Theorem 7.5 Step 7, starting a PL arc at l′ and p′ in tamed coordinates needs a sentence.
- **(F5) Intrinsic hole boundaries.** In Prop. 9.1, the direction "non-separating circle ⇒ hole boundary" is asserted in Hruska–Walsh with almost no justification. It has a one-line proof, supplied below.

Two results in scope depend on Sections 4–6, which Referee 1A audits: Cor 7.6 uses Cor 6.2 and Lemma 6.1, and everything uses Lemmas 3.1, 4.5 and 4.6. Here I treated those as given and checked only that the uses stay within their statements. They do.

## 2. Verdict table

| Result | Verdict | One-line reason |
|---|---|---|
| Lemma 7.1 (shared arcs) | VOUCHED | M(v,w)∖C is an open arc through z that meets V; V∩C=∅ because sites are not on their own midsets. |
| Lemma 7.2 (parametrizations, g, parity) | VOUCHED | J–vN → σ(Σ¹₁)-measurable → Baire-measurable → continuous on a dense G_δ (Kechris 18.1, 21.6, 8.38), used only relative to G. The even locus is open via a square root plus Tietze; g makes the odd locus open on all of R. |
| Lemma 7.3 (grid) | VOUCHED | Rows and columns argument; the "closed" hypothesis is not even needed. |
| Lemma 7.4 (local rigidity) | VOUCHED WITH MINOR GAP | Correct. The connected factors of R need local connectedness at the sites (F1). Yagasaki Thm 1.1 is about topological embeddings with the compact-open topology, as required. |
| Theorem 7.5 (no boundary chart) | VOUCHED WITH MINOR GAP | All 8 steps check. Step 7 needs the finiteness argument (F2), a compact form of taming (F3) and endpoint accessibility (F4); all are supplied. |
| Corollary 7.6 | VOUCHED (given Cor 6.2, Lemma 6.1) | A free edge gives an open star that is a boundary chart; every edge then has degree 2, which gives a 2-cycle. |
| Corollary 7.7 | VOUCHED (Coste theorem number not re-checked) | Compact semialgebraic sets are triangulable. |
| Theorem 8.1 (exchange graph) | VOUCHED | Labels, Γ, freeness, equivariant partition of unity and weak-topology continuity all check. The van Kampen input was independently verified. Claytor's theorem is stated with the correct hypotheses (Peano, no cut points). |
| Proposition 9.1 (planar case) | VOUCHED WITH MINOR GAP | Correct. The intrinsic-peripheral-circle direction needs one line (F5). The argument forcing e ⊂ G and the gluing over e×B both check. |
| Lemma 9.2 (constrained map) | VOUCHED | Requirements are consistent, monotone and swap-reversing. The shrinking of W_i is equivariant, and edge targets are path connected. |
| Corollary 9.3 | VOUCHED | Theorem 8.1 → Prop 9.1. There is no circularity: Prop 9.1 does not use Cor 9.3. |
| Lemma 9.4 (capping) | VOUCHED | Z′ is a Peano continuum without cut points. Holes of Z′ meeting D′ either touch ∂D (finitely many, by the null family) or are components of M∖Z (finitely many, by Step 1). |
| Theorem 9.5 (Theorem C, surface case) | VOUCHED | Lemma 4.6, Cor 9.3 and Lemma 9.4 exclude a proper embedding (via Lemma 4.5 and Thm 7.5); then Thm 5.2 applies. |

Dependency chains, none blocked:
- Thm 7.5 → Cor 7.6 → Theorem C, polyhedral case.
- Thm 7.5 + Thm 8.1 + Lemma 9.2 → Prop 9.1 → Cor 9.3 → Thm 9.5 → Theorem C, surface case.

---

## 3. Detailed audit

### Lemma 7.1 (p. 19)
**Statement.** n=2. V ⊂ X is path connected and contains a circle, C is a closed arc, and C ⊂ M(v,w) for all distinct v,w ∈ V. Then X∖C is path connected.

**Check.**
- V∩C=∅, because v ∈ V is not on M(v,w) for any w ∈ V∖{v}. This needs |V| ≥ 2, which holds since V contains a circle.
- Take z ∉ C. Since d(z,·) is not injective on the circle in V, z ∈ M(v,w) for some distinct v,w ∈ V.
- M(v,w) is a circle containing the arc C, so M(v,w)∖C is an open arc containing z.
- On a path in V from v to w, f_(v,w) changes sign. The resulting zero lies in V, hence not in C.
- So z is joined to V inside X∖C, and V is path connected.

**Verdict:** VOUCHED.

### Lemma 7.2 (p. 20)
**Statement.**
- There is a dense G_δ set G ⊂ T and homeomorphisms e_t : S¹→K_t that depend continuously on t ∈ G. "Continuous on G" means the restriction to G is continuous, and that is all that is used.
- For each t ∈ G there are an open rectangle R ∋ t, an open set N ⊃ ⋃_{s∈R} K_s, and a map g : N→S¹ of odd degree on every K_s, s ∈ R.
- For every q : D→S¹ with D open, the parity of deg(q|K_s) is locally constant on {s ∈ R : K_s ⊂ D}.

**Step 1.**
- Embeddings form a G_δ in the Polish space C(S¹,X), which is correct.
- The relation {(t,e) : e(S¹) ⊂ K_t} is closed: if t_k→t and e_k→e uniformly, then f_t(e(θ)) = lim f_{t_k}(e_k(θ)) = 0, using Lemma 3.1 and uniform convergence.
- A circle contained in a circle equals it, by invariance of domain.
- Jankov–von Neumann (Kechris 18.1) applies to a Σ¹₁ (here closed) subset of T×E with standard Borel factors. It gives a σ(Σ¹₁)-measurable uniformizing function on proj_T = T.
- Analytic sets have the Baire property (Kechris 21.6, Lusin–Sierpiński; confirmed via a secondary source that cites [Kechris, 21.6] for exactly this), and BP sets form a σ-algebra. So the function is Baire measurable.
- Kechris 8.38: a Baire-measurable map into a second-countable space is continuous on a comeagre set, and in Polish T that set contains a dense G_δ.

The paper uses continuity only relative to G. In Step 3 it uses it at t through s ∈ G∩R. Lemma 7.4 Step 1 uses s ∈ G near t and then passes to an open rectangle by a closed-condition-plus-density argument. That is legitimate, and there is no illegitimate generalisation of 8.38.

**Step 2.**
- deg(q|K_s) even means the induced map on Ȟ¹(·;F₂) is zero. For K_s ≅ S¹ this means the integer degree is even, so a square root exists by lifting.
- Tietze extension plus normalisation gives r̃ on an open W.
- On W′ ⊂ W∩D, the maps r̃² and q are never antipodal, so they are homotopic there.
- Lemma 3.1 gives K_{s′} ⊂ W′ for s′ near s, and then deg(q|K_{s′}) = 2·deg(r̃|K_{s′}) is even. Correct.

**Step 3.**
- Choose N₁ with K_t ⊂ N₁ ⊂ N̄₁ ⊂ N, and use Lemma 3.1 to get K_s ⊂ N₁ for s ∈ R.
- g is uniformly continuous on the compact set N̄₁, and e_s → e_t uniformly on G. So g∘e_s is uniformly close to g∘e_t = id, which is non-antipodal and hence of degree 1.
- The even locus of g in R is open (Step 2) and misses G∩R, which is dense in R. So it is empty.
- The odd locus of q equals the even locus of q·ḡ, because degrees in the group S¹ add. That locus is open by Step 2 applied on D∩N.

**Verdict:** VOUCHED.

### Lemma 7.3 (p. 20)
(U×V)∖(E×F) is the union of the rows {u}×V (u∉E) and the columns U×{v} (v∉F). These are connected, every row meets every column, and the union is nonempty because E≠U and F≠V.

**Verdict:** VOUCHED. Closedness of E and F is not used.

### Lemma 7.4 (pp. 21–22)
**Statement.**
- t ∈ G, O is a plane chart, x ∈ K_t∩O, and the strand of K_t through x is same-sign.
- Then there are W ∋ x and R ∋ t with K_s∩W = K_t∩W for all s ∈ R.
- Implicit: R lies inside the Lemma 7.2 rectangle at t.

**Step 1.**
- Straighten e_t(J) by Schoenflies. Choose a round D₀ whose intersection with K_t is a diameter.
- **Yagasaki Thm 1.1, as checked in arXiv:math/0010222.** M is a PL 2-manifold and X ⊂ M a compact subpolyhedron. E_K(X,M) is the space of *topological* embeddings with the compact-open topology. For every neighbourhood U of X there are a neighbourhood 𝒰 of the inclusion and a continuous φ : 𝒰 → H_{M∖U}(M)₀ with φ(g)|_X = g and φ(i_X) = id. Since ∂O = ∅, all embeddings into O are proper. Taking U with compact closure, h_s = φ(e_s∘(e_t|_J)⁻¹) → id uniformly. This is the hypothesis and conclusion the paper uses, so there is no PL-versus-topological issue.
- e_s(S¹∖int J) stays away from h_s(D₀). Hence K_s∩h_s(D₀) = h_s(diameter).
- The open halves are connected and avoid K_s, and the witnesses w± force a negative sign there. So f_s ≤ 0 on h_s(D₀), which contains a fixed W for s ∈ G near t.
- {s : f_s ≤ 0 on W} is closed, so it contains every open R₀ ∋ t in which G is dense. This gives (1) on R = U×V with **connected** U and V; see F1.
- The choice of w is legitimate: take w ∉ W̄∪K_t; then f_t(w) ≠ 0, and this persists for s near t.

**Step 2.**
- The observers z ∈ W with d(z,·) constant on a basic open set B form a closed subset of M(b₁,b₂) for distinct b₁,b₂ ∈ B. That is a circle, which is nowhere dense in the planar open set W.
- So the generic observers are residual in W. They are therefore nonempty and dense in every open subset of W, in particular on both sides of any strand. **The attack "generic observers might be empty or one-sided" fails.**
- From (1), sup_U d(z,·) ≤ inf_V d(z,·). So the equality locus {s ∈ R : z ∈ K_s} is exactly E×F, where E is the set of maximizers on U and F the set of minimizers on V (both empty if sup < inf).
- For generic z, E has empty interior in the nonempty open U, so E ≠ U; likewise F ≠ V. Lemma 7.3 then makes R∖(E×F) connected. Correct.

**Step 3.**
- X/(X∖O) ≅ O⁺ ≅ S²; this is the standard one-point compactification of an open subset of a compact Hausdorff space.
- The direction map q_z : X∖{w,z} → S¹, y ↦ direction from π(z) to π(y), is continuous. It is well defined because π is injective on O and π(X∖O) = ∞ ∉ {π(z), w}.
- π(K_s) need not be an embedded loop, because points of K_s∖O collapse to ∞. This does not matter: i_s(z) is defined as the parity of deg(q_z|K_s), which is exactly the setting of the last clause of Lemma 7.2, with D = X∖{w,z} and {s ∈ R : K_s ⊂ D} = {s ∈ R : z ∉ K_s}.
- So i_s(z) is locally constant there, and constant for generic z. **The attack "winding parity is only locally constant on G" fails**, because the clause holds on all of R thanks to g.

**Step 4.**
- For fixed s (any s, using any parametrisation of K_s), i_s jumps across each strand of K_s in W. This is the crosscut-replacement argument: the mod-2 1-cycles differ by a Jordan curve whose index is 1 on one side and 0 on the other.
- If y ∈ K_s∖K_t, then on a small disc around y missing K_t, i_t is constant while i_s jumps.
- Generic z on either side satisfy z ∉ K_s and z ∉ K_t, so s, t ∈ R∖(E_z×F_z), which is connected. Hence i_s(z) = i_t(z), a contradiction.

**Verdict:** VOUCHED WITH MINOR GAP (F1, a dependency statement only).

### Theorem 7.5 (pp. 22–24)
**Statement.** If n=2, X has no boundary chart. The standing hypotheses are circle midsets and compactness; Lemma 7.4 needs connectedness of nbhds only at sites lying in O.

**Setup.**
- O = H∖(B∪S) is open in X and ≅ R².
- The frontier of O in X is B∪S, because H is compact and therefore closed.
- δ = d(p,S) > 0.

**Step 1.**
- f_(p,l)(p) = −d(p,l) < 0 < f_(p,l)(l), and Lemma 3.1 gives the signs on A×L. The same holds for (p,r).
- Kuratowski–Ulam (Kechris 8.41(iii)) applies to the G_δ set G∩(A×L), which is comeagre in A×L. It yields comeagre many a ∈ A with G_a∩L comeagre in L, and likewise for L′. The two comeagre sets intersect. Correct.

**Step 2.**
- The intermediate value theorem on each of the two arcs of the circle ∂H between the opposite-sign points gives |K∖O| ≥ 2.
- So the components of the open subset K∩O of the circle K are open arcs with distinct endpoints. They are closed in O, and their endpoints lie in H̄∖O = ∂H. So each is a crosscut.
- Same-sign versus sign-changing is constant along a component, because the side-signs are locally constant and the component is connected.

**Step 3.**
- Apply Lemma 7.4 with t = (a,b) ∈ G (since b ∈ G_a) and both sites in O.
- R ⊃ A_j×{b} for large j. For z ∈ K_t∩W and a′ ∈ A_j, d(z,a′) = d(z,b) = d(z,a). So z ∈ P_j(a).
- P_j(a) ⊂ J_j, where J_j = M(a₁,a₂) for a fixed pair in A_j.

**Step 4.**
- A subarc of a collected arc around y lies in a circle J_j and contains y in its arc-interior. By invariance of domain in dimension 1 it is a neighbourhood of y in J_j.
- So α∩β is open in α and in β. It is closed in each because α and β are closed in O. Connectedness gives α = β. This works for arcs coming from different b, as needed.
- Countability: each collected arc contains an open subarc of some J_j, and each circle contains only countably many disjoint open arcs. Correct.

**Step 5.** If z ≠ z′ and h_a(z) = h_a(z′), then for large j the open set A_j lies in the circle M(z,z′). A circle has empty interior in the plane, so this is a contradiction. Correct.

**Step 6.** I tried hard here, including arcs that end at corners.
- C ∪ [c₁,c₂] is a Jordan curve, since C meets B only at c₁ and c₂.
- The bounded domain Q is contained in O:
  - R²∖H is connected, unbounded and misses the curve.
  - Points of B∖[c₁,c₂] and of S∖{c₁,c₂} are adjacent to R²∖H.
  - So Q misses ∂H. When c_i is a corner it is on C, which is harmless.
- Q∪(c₁,c₂) is open in X: at x ∈ (c₁,c₂), a small half-disc misses C (C is compact and x∉C), and its upper half lies in Q because the curve is locally the base segment there.
- Its closure Q∪C∪[c₁,c₂] is compact and meets X∖C in Q∪(c₁,c₂). So the set is clopen in X∖C.
- Points of O near S∖C lie outside it, so C separates X.
- The set {b : C ⊂ M(a,b)} is closed in L∪L′. If it contained a disc V₀, Lemma 7.1 with V = V₀ (path connected, contains a circle) would make X∖C path connected. So the set is nowhere dense.
- Only countably many C occur (Step 4), so b_l and b_r exist in the comeagre remainder of G_a.
- For these, a same-sign component with both endpoints in B (corners included) would be one of the removed C's and would contain b_l in its bad set. So every same-sign component reaches S∖{corners}. Correct.

**Step 7.**
- (i) *Finitely many components meet Θ.* The paper asserts this without proof (F2). Here is the proof. Each component meeting Θ is a crosscut whose closure reaches ∂H, so its diameter is at least dist(Θ,∂H) > 0. Pairwise disjoint subarcs of the circle K with diameters bounded below are finite in number, by uniform continuity of a parametrisation. This is the argument the paper itself gives in Step 8.
- (ii) *Taming.* [26, Sections 9–10] is cited for a properly embedded *non-compact* 1-manifold with finitely many components in O. I could not confirm that Moise states this form (F3). A compact variant avoids the question:
  - Each α_i∩Θ is compact inside the open arc α_i, so it lies in a compact subarc β_i ⊂ α_i.
  - ⋃β_i is a finite disjoint union of arcs in the plane, which is tame by the Schoenflies theorem / Moise Ch. 9–10.
  - K∩int Θ ⊂ ⋃β_i, so general position with respect to ⋃β_i suffices.
- (iii) *Endpoints.* The PL arc must start at l′ and p′, which are endpoints of the slits. In tamed coordinates the slits are no longer straight (F4). Fix: extend each slit a short distance straight up in the original coordinates to l″ and p″. This is possible because l′,p′ ∉ K and K is closed. Then run the PL general-position arc from l″ to p″ in int Θ minus the extended slits, which is connected and open.
- (iv) *Parity.* Λ is a simple closed curve in the doubled chart, and K∩Λ = K∩γ because the return arc lies outside X.
  - ω is locally constant on K∖γ: points of K outside the chart are far from Ω̄.
  - ω flips at each transverse crossing, so the number of crossings is even.
  - f flips exactly at sign-changing crossings, and f(l), f(p) have opposite signs, so the number of sign-changing crossings is odd.
  - Hence there is at least one same-sign crossing. Transversality in tamed coordinates means passing from one local side to the other. The germs of local sides are intrinsic, so "same-sign" is the same notion in both coordinate systems.

**Step 8.**
- Each component crossed has diameter at least d([l,p],S) − ε_k. Only finitely many such disjoint arcs exist, so one component is crossed for infinitely many k, and its closure meets [l,p].
- It meets [l,p] at an endpoint in (l,p), since l,p ∉ K and the open arc lies in O. The other endpoint is on S∖{corners}, by Step 6 with corners counted as B.
- The two arcs (for b_l and b_r) have different base endpoints, so they are distinct and hence disjoint (Step 4).
- h_a < δ/8 + δ/8 at the base endpoint and h_a ≥ δ − δ/8 at the S endpoint. By the intermediate value theorem the level δ/2 is attained at interior points, which lie in ⋃P_j(a). This contradicts Step 5.

**Verdict:** VOUCHED WITH MINOR GAP (F2–F4; all repairs supplied).

### Corollary 7.6 (p. 24)
- Steps 1–3 of Cor 6.2 hold without the Ȟ² hypothesis:
  - dim = 2 by Lemma 4.3;
  - there is no maximal edge (Lemma 4.5 with j=1) and no maximal vertex;
  - no edge lies in ≥3 triangles (Lemma 6.1).
- If an edge lies in exactly one triangle, the open star int e ∪ int T of an interior point is open in X and is a boundary chart, which Thm 7.5 excludes.
- So every edge lies in exactly two triangles. The sum of all triangles is a nonzero 2-cycle, so Ȟ²(X;F₂) ≠ 0 by step 4 of Cor 6.2. Then Cor 6.2 applies.

Earlier lemmas are used within their statements.

**Verdict:** VOUCHED, conditional on Cor 6.2 and Lemma 6.1, which are Referee 1A's scope.

### Corollary 7.7 (p. 24)
Compact semialgebraic sets are homeomorphic to finite polyhedra (the triangulation theorem), so Cor 7.6 applies.

**Verdict:** VOUCHED. The theorem number in [6] was not re-checked, and the bibliographic entry for [6] is informal; see the appendix.

### Theorem 8.1 (pp. 25–26)
**Statement.** n=2, F a field, H = Ȟ¹(X;F), dim_F H ≥ 2. Then there is an equivariant map T→S¹ (swap on T, antipodal map on S¹), and X embeds in S².

**Step 1.** K_t is connected, so Ȟ⁰ of the sides maps onto Ȟ⁰(K_t). (C1) then gives injectivity of ρ_t, with image the kernel of the difference map. If v|K_t = 0, the pair (v|D⁻, 0) lies in that kernel. P_{τt} = id − P_t because D^±_{τt} = D^∓_t.

**Step 2.**
- dim Ȟ¹(K_t;F) = 1, so dim E_t ∈ {1,2}.
- P_t(v) vanishes on D⁺_t and v − P_t(v) vanishes on D⁻_t. Tautness (C2) extends the vanishing to closed neighbourhoods, and Lemma 3.1 gives vanishing on D^±_s for s near t.
- Then v|K_s = 0 (K_s lies in both closed sides) and P_t(v)|D⁻_s = v|D⁻_s, so P_s(v) = P_t(v) by uniqueness.
- Using a finite basis, the label at s extends the label at t. Correct.

**Step 3.**
- Equal domains force equal labels, so a strict chain has at most two elements, and Γ is a graph.
- The swap preserves order. A fixed label would give a class P(v) vanishing on both sides, which by injectivity forces v = 0.
- Ranks are preserved, so no edge is fixed or inverted, and the action on |Γ| is free.

**Step 4.**
- The rank-2 locus is open, so Λ is closed.
- Near a rank-1 pair t, the only rank-1 label that occurs is label(t). So {Λ_i} is discrete and each Λ_i is closed.
- O_j is open, because a rank-2 label has no proper extension.
- Ext_i = {s : label(s) ⪰ i} is open.
- With the d_T/3 formula, the sets W_i are open and pairwise disjoint (two strict inequalities with factor 1/3 are incompatible) and contain Λ_i. Their choice is equivariant because d_T is swap-invariant and τ(Ext_i) = Ext_{τi}.
- Cover properties: each point lies in at most one W_i and at most one O_j, and W_i∩O_j ≠ ∅ implies j ⪰ i.
- ψ_C(τt) = ψ_{τC}(t), Σψ_C = 1, and supp ψ_C ⊂ C. So the partition of unity is equivariant and locally finite.
- The nerve's simplices are vertices or pairs {W_i, O_j} with j ⪰ i, which are edges of Γ.
- Locally the map lands in a finite subcomplex, so it is continuous in the weak topology. It is equivariant by the computation above.

**Step 5.** The vertex and edge orbits are free, so a choice on orbit representatives together with the antipodal map on their partners gives a well-defined equivariant map Γ → S¹.

**Step 6.**
- **Independent check of the van Kampen input.** I computed the cell complexes D(K5) and D(K3,3) in Python. Both have every 1-cell in exactly two 2-cells, b₀ = 1 and b₂(Q) = 1, so they are connected, closed and orientable. Their Euler characteristics are −10 and −6. The quotients therefore have χ = −5 and −3. These are odd, so the quotients are non-orientable, and the double cover is the orientation cover. Hence w₁(ξ) = w₁(N) and ⟨w₁(ξ)²,[N]⟩ = ⟨w₂(N),[N]⟩ = χ(N) mod 2 = 1 ≠ 0 (Wu's formula on a surface).
- An equivariant map to S¹ would make w₁(ξ) the pullback of the generator of H¹(RP¹), whose square is zero. So no such map exists.
- Restriction from the deleted product of a subdivision to the deleted product of the original graph is valid.
- Claytor (1934; Thomassen 2004) is quoted with the correct hypotheses: a Peano continuum without cut points that contains no homeomorph of K5 or K3,3 embeds in S². Those hypotheses come from Prop 2.4 and Lemma 4.6.

**Verdict:** VOUCHED.

### Proposition 9.1 (pp. 27–28)
**Cited facts (Hruska–Walsh Thm 8.5, checked).**
- (1) The complementary components of a planar Peano continuum form a null family.
- (2) With no cut points, each boundary is a Jordan curve.
- (3) With no cut points and no cut pairs, two boundaries meet in at most one point.
- Proof of Prop. 8.6, checked: a hole boundary does not separate Z, under the hypotheses "no cut points, no cut pairs".

The converse, "non-separating ⇒ hole boundary", is stated there with little justification (F5). It has a one-line proof. Let J ⊂ Z be a circle. If both components of S²∖J met Z, then Z∖J would be separated. So one component D misses Z. D is connected, open and closed in S²∖Z, because its frontier is J ⊂ Z. So D is a hole and J = ∂D.

**Step 1.**
- With finitely many holes, choose a point p on exactly one boundary J = ∂U. p is not in the closure of any other hole.
- A small disc in Schoenflies coordinates meets U in exactly one half, because U is a whole component of S²∖J. So X∩disc is a boundary chart, which Thm 7.5 excludes.
- Holes are countable, so the exceptional points on ∂U are countable, and p, q with the stated properties exist.
- Near p infinitely many holes accumulate, by the same argument.

**Step 2.**
- Y is a Peano continuum without cut points.
- Non-planarity: in any embedding φ, int e lies in a hole h′ of φ(X). φ(p) and φ(q) lie on ∂h′, which is intrinsic, so p and q lie on a common hole boundary of the original X. That boundary would be ∂U = ∂V. But ∂U ≠ ∂V, since distinct boundaries share at most one point.
- Claytor gives G ⊂ Y with G ≅ subdivided K5 or K3,3, and G ⊄ X because X is planar.
- Points of G∩int e have an interval neighbourhood, so they are not branch points (a triod does not embed in R). Also G has no vertex of degree one. So G∩int e is open in int e, and it is closed. Hence e ⊂ G, and e lies inside one edge-arc of G.
- With p and q as vertices, D(G) = D(L) ∪ e×B ∪ B×e.

**Step 3.**
- Strict favouring: d(z,x) ≥ d(p,x) − d(z,p) > (2/3)d(p,B) > d(z,p). Correct.
- Duality (C4): v₁ and v₂ are independent.
- By naturality (C4), v₁ vanishes on X∖int N_p, because y₁ and y₂ are joined inside int N_p, which misses X∖int N_p.

**Steps 4–5.**
- At (p,x) and (q,x) the first and second coordinates respectively are negative, and c = (−1,−1)/√2 shares both signs. So the normalised segments avoid 0.
- e×B meets D(L) exactly in {p,q}×B, where the definitions agree.
- e∩B = ∅, so e×B and B×e are disjoint.
- The map on B×e is the antipodal transpose of the map on e×B, so the glued map is continuous and equivariant on D(G).
- This contradicts Step 6 of Theorem 8.1.

No dependence on Cor 9.3.

**Verdict:** VOUCHED WITH MINOR GAP (F5, citation precision only).

### Lemma 9.2 (pp. 28–29)
- T′ = D(L) is compact, swap-invariant and contained in T. Every local statement in Theorem 8.1 refers to nearby pairs, so it restricts to T′.
- **Requirements.**
  - A label cannot require both signs of one coordinate: P(v_i) = v_i = 0 is impossible.
  - Extension preserves requirements, and the swap (P ↦ id−P) reverses them.
  - At (p,x), D⁺ misses N_p∩X, so v₁|D⁺ = 0 and P(v₁) = v₁.
- **Shrinking.**
  - If i lacks the "negative-first" requirement, then Λ_i ∩ ({p}×B) = ∅. So W_i ∖ ({p}×B) is still an open set containing Λ_i inside Ext_i.
  - Equivariance holds because τ({p}×B) = B×{p}, and τi lacks "positive-first" exactly when i lacks "negative-first".
  - At t ∈ {p}×B the active members are W_{label(t)} (rank 1), or O_{label(t)} together with possibly W_i for i ⪯ label(t) that carries the requirement. In every case all active vertices require a negative first coordinate.
- **Edge targets.** For an edge (i, j), the set of points meeting the requirements of i is the circle, an open semicircle or an open quarter-circle. It is path connected and contains the images of both i and j.

**Verdict:** VOUCHED.

### Corollary 9.3 (p. 29)
If dim ≥ 2, then Thm 8.1 gives X ⊂ S², Prop 9.1 gives X ≅ S², and Ȟ¹(S²;F) = 0, a contradiction. Prop 9.1 uses F₂ internally, which is independent of F.

**Verdict:** VOUCHED.

### Lemma 9.4 (pp. 29–30)
**Step 1.**
- Ȟ²(M,Z) ≅ H²_c(M∖Z) for closed Z in compact M (Spanier Ch. 6 §6; Čech = Alexander–Spanier on paracompact spaces).
- H²_c of a disjoint union is the direct sum over components.
- On manifolds the Alexander–Spanier and singular compactly supported theories agree, and Z₂-Poincaré duality for non-compact surfaces (Hatcher Thm 3.35) gives H²_c(W;F₂) ≅ H₀(W;F₂) = F₂.
- Exactness then bounds the number of components by 1 + dim Ȟ¹(Z). Correct.

**Step 2.**
- Connected im kleinen at x ∈ Z∩∂D: take an arc in N to the first point of ∂D, then a short arc of ∂D inside D_out.
- No cut points: for w ∈ Z′, every point of Z∩int D∖{w} reaches ∂D∖{w} along an arc in the arcwise-connected open set Z∖{w}. This arc exists because Z ⊄ D. D_out∖{w} is connected.

**Step 3.**
- Holes of Z′ lie in int D∖Z.
- Holes meeting D′ whose closure reaches ∂D have diameter at least dist(D′,∂D), so there are finitely many by the null-family property.
- The other holes have compact closure in int D and frontier in Z, so they are clopen in M∖Z and connected, i.e. components of M∖Z. There are finitely many by Step 1.
- The centre is a limit of points of finitely many holes, so it lies on one boundary J.

**Step 4.**
- **Shared arc.** The two holes fill opposite local sides, so Z near the point is the arc. A third boundary cannot pass through such a point, because h₁∪h₂∪J covers a disc around it.
- **Otherwise.** The other boundaries meet α in a closed set with empty interior in α. Off that set a small disc meets only h₁, which gives a boundary chart.

**Verdict:** VOUCHED.

### Theorem 9.5 (pp. 30–31)
- Lemma 4.6 (with Prop 2.4) makes X a Peano continuum without cut points.
- Cor 9.3 gives dim Ȟ¹(X;F₂) ≤ 1 < ∞.
- If the embedding were not onto, Lemma 9.4 would give an open arc (excluded by Lemma 4.5 with j=1) or a boundary chart (excluded by Thm 7.5).
- So X = M is a closed surface, and Thm 5.2 (n=2) applies.

**Verdict:** VOUCHED.

---

## 4. Findings

**F1.** Section 2.3 (p. 6) versus Lemma 7.4 (p. 21). Severity: **STATEMENT-MISMATCH (minor)**.
- **Problem.** Section 2.3 says "Section 7 works in plane and boundary charts and does not use [local connectedness]". But Lemma 7.4 is stated for an arbitrary t ∈ G, and its proof needs R = U×V with *connected* U and V around arbitrary sites a, b. That requires local connectedness at a and b.
- **Why harmless.** Prop 2.4 is unconditional, and in its only application (Thm 7.5 Step 3) both sites lie in the plane chart O. For polyhedra local connectedness is automatic anyway.
- **Fix.** Either add to Lemma 7.4 the hypothesis "and both sites of t lie in plane charts" (which is all Theorem 7.5 needs), or change the parenthesis in Section 2.3 to: "(Section 7 uses it only through the connected rectangles of Lemma 7.4, and in its application in Theorem 7.5 both sites lie in a plane chart, where connected neighbourhoods are immediate)".

**F2.** Theorem 7.5 Step 7 (p. 23), "only finitely many of them meet Θ". Severity: **MINOR GAP**.
- **Problem.** The claim is asserted without justification.
- **Fix.** Insert: "(each such component is a crosscut whose closure reaches ∂H, so its diameter is at least dist(Θ,∂H) > 0, and a circle contains only finitely many pairwise disjoint arcs of diameter bounded below; cf. Step 8)".

**F3.** Theorem 7.5 Step 7 (p. 23), taming citation [26, Sections 9–10]. Severity: **CITATION (minor)**.
- **Problem.** The cited statement is for a non-compact properly embedded 1-manifold in O. I could not confirm that Moise states this form.
- **Fix.** Use the compact version: "Each component α_i meeting Θ meets it in a compact set, contained in a compact subarc β_i ⊂ α_i. The finite union ⋃β_i of disjoint arcs is tame in the plane, and K∩int Θ ⊂ ⋃β_i." Alternatively, cite a source that explicitly treats properly embedded 1-submanifolds of surfaces; Epstein, Acta Math. 115 (1966), appendix, may do so, but I have not checked it.

**F4.** Theorem 7.5 Step 7 (p. 23), the PL arc must start at l′ and p′. Severity: **MINOR GAP**.
- **Problem.** l′ and p′ are endpoints of slits that are not PL in the tamed coordinates.
- **Fix.** "Extend the two vertical segments slightly upward to l″ and p″ (still missing K, as l′,p′ ∉ K), and join l″ to p″ by a PL arc in general position in int Θ minus the extended slits."

**F5.** Prop 9.1 preamble (p. 27), "hole boundaries are exactly the embedded circles whose removal does not disconnect Z [14, proof of Prop 8.6]". Severity: **CITATION (minor)**.
- **Problem.** Hruska–Walsh prove "hole boundary ⇒ non-separating" and only assert the converse.
- **Fix.** Add: "Conversely, if a circle J ⊂ Z does not separate Z, then Z∖J lies in one component of S²∖J, and the other component is a hole with boundary J."

Not counted as a finding: the cited theorem numbers Kechris 18.1, 8.38 and 8.41 and Coste 3.12 were not re-checked against the books. Kechris 21.6 is confirmed by a secondary citation. Melikhov §3 and Cairns–Groves–Nikolayevsky (proof of Thm 6.2) were not opened. The fact they support was verified independently (see Theorem 8.1).

## 5. Considered and dismissed

1. *Lemma 7.2 uses continuity of the uniformising function as if it held on an open set.* No: it is used only at points of G and for s ∈ G. Open sets are reached by a closed condition plus density, and by the degree-parity openness of Step 2.
2. *Generic observers could be empty or dense on one side only.* No: the non-generic observers form a countable union of closed nowhere dense sets in the Baire space W.
3. *The winding parity could be locally constant only on G.* No: Lemma 7.2's g makes both parity loci open on all of R.
4. *Yagasaki is about PL embeddings.* No: E_K(X,M) consists of topological embeddings with the compact-open topology (checked).
5. *π(K_s) is not an embedded loop.* Irrelevant: the parity is defined through the degree of the direction map.
6. *Step 4 of Lemma 7.4: a jump of i_s only for s ∈ G.* No: the jump holds for every s, using any parametrisation.
7. *Collected arcs from different b might cross without coinciding.* No: both are locally equal to the same circle J_j near a common point.
8. *Step 6 fails for pockets ending at corners.* No: the corners lie on C, Q ⊂ O still holds, and the clopen argument is unchanged.
9. *Step 8's two arcs might coincide, or one might end at a corner.* No: they have distinct base endpoints, and a corner endpoint would put both endpoints in B, which Step 6 excludes.
10. *The parity of crossings depends on the coordinates.* No: the germs of local sides are intrinsic.
11. *Γ might not be a graph, or the swap might fix an edge.* No: chains have length at most 2, and ranks are preserved.
12. *ψ_C might not be a partition of unity, or not equivariant.* Both were verified by computation.
13. *The nerve might contain {W_i, W_k} or {O_j, O_k}.* No: these members are pairwise disjoint.
14. *Theorem 8.1 on T′ = D(L), which is not open.* No: only "nearby pairs" arguments are used, and they restrict.
15. *Requirements could be contradictory.* No: P(v_i) = v_i and P(v_i) = 0 together force v_i = 0.
16. *e×B could overlap D(L) beyond {p,q}×B, or overlap B×e.* No: D(L) ⊂ L×L and e∩B = ∅.
17. *Prop 9.1 might use Cor 9.3.* No.
18. *Two distinct holes might share the whole boundary.* No: then X would be a circle, which has cut pairs; and Hruska–Walsh 8.5(3) excludes it anyway.
19. *Lemma 9.4: a third boundary through a point of a shared arc.* No: h₁∪h₂ fill a disc around the point.
20. *Lemma 9.4: holes of Z′ touching ∂D are not components of M∖Z.* Correct, which is why they are counted separately by the null-family property.
21. *The van Kampen obstruction might be wrongly attributed.* The fact itself was verified independently: both deleted products are closed orientable surfaces whose quotients have odd Euler characteristic, so w₁² ≠ 0.
22. *Theorem 7.5 Step 3: the Lemma 7.4 rectangle might not contain A_j×{b}.* No: R is an open neighbourhood of (a,b), and the A_j form a neighbourhood base at a.
23. *Theorem 7.5 Step 1: Kuratowski–Ulam requires the Baire property.* G is G_δ, so it has it.

## 6. Appendix: cosmetic issues (not mathematical)

1. Lemma 7.3: the hypothesis "closed" is never used; it could be dropped or remarked on.
2. Letter collisions:
   - J: parameter interval in Lemma 7.4, circles J_j in Thm 7.5, hole boundary in §9.
   - Λ: closed curve in Thm 7.5, rank-one locus in Thm 8.1.
   - B: base in Thm 7.5, subcomplex in Prop 9.1.
   - V: subspace in Thm 8.1, hole in Prop 9.1, set in Lemma 7.1.
   - U: coordinate neighbourhood in Lemma 9.4, hole in Prop 9.1.
   - D: domain in Lemma 7.2, disc in Lemma 9.4.
   - w: site in Lemma 7.1, observer in Lemma 7.4.
3. Thm 8.1 Step 2: "the label of t is the linear map P_t : E_t → H" should be "P_t|_{E_t}".
4. Thm 8.1 Step 4: "the nerve is a subcomplex of Γ" should be "is identified with a subcomplex of Γ via W_i ↦ i, O_j ↦ j".
5. Thm 7.5 Step 6: "relatively closed" should be "closed in L∪L′".
6. Lemma 9.4 Step 4: "a subarc α ⊂ J∩int D′" should be "a nondegenerate subarc".
7. Prop 9.1 Step 3: "y_i ∈ h_i ∩ int N_p or q" should be written out as "y₁,y₂ ∈ int N_p, y₃,y₄ ∈ int N_q".
8. Thm 8.1 Step 6: "contains a subdivision of K5" should be "contains a subspace homeomorphic to K5 (triangulated via the homeomorphism)".
9. Ref. [6] (Coste) is given as "lecture notes, 2002, author's notes"; a stable bibliographic entry would help.
10. Lemma 7.4 Step 1: say explicitly that the straightening is chosen first and D₀ is then a round disc centred at x of radius smaller than the distance to e_t(∂J) and to e_t(S¹∖int J).
