# Referee report 1A — "Sphere recognition from spherical midsets" (L. Alves de Almeida, 34 pp.)

Scope: Sections 1–6, Section 10, Section 11 claims; Proposition 2.4 / Example 2.5 (new Subsection 2.5, also checked against the LaTeX source `proposition-2-4/section-2-5-local-connectedness.tex`). Sections 7–9 were consulted only where a claim in scope refers to them.

Method: I checked each result step by step. Where the text extraction was ambiguous (closures in Lemma 6.1, Figure 1 arrows, Theorem D typesetting) I looked at the page images (p-03, p-05, p-17) and re-rendered Figure 1 at 220 dpi. I checked cited statements on the web where I could: Janos–Martin Theorem 1 (as quoted in Hattori's survey), Hatcher Prop. 3.29, Freedman Thm 1.6, Morgan–Tian Cor. 0.2(a), Halverson–Repovš Thms 4.1/4.4/4.5, and Nadler Thm 5.6.

---

## 1. Summary verdict

**No FATAL finding and no SERIOUS GAP in my scope.** I tried to break every proof in Sections 1–6 and 10, including Proposition 2.4. They hold up. The key points of each are verified below.

- The main mechanisms are correct as written:
  - semicontinuity (Lemma 3.1) combined with tautness;
  - the exchange argument for cohomology (Lemma 4.2) and for π₁ (Lemma 5.1, including base points and the free-product retraction);
  - the Baire/rectangle argument for dimension (Lemma 4.3);
  - the Zorn "minimal carrier" argument (Lemma 4.4);
  - the disc observation and the three-page book (Lemma 6.1);
  - the pseudo-surface Euler-characteristic count (Corollary 6.2).
- The remaining findings are minor:
  - one inaccurate meta-claim in Section 2.3: Lemma 7.4 as stated *does* need local connectedness at the sites (harmless, because Proposition 2.4 is proved independently and the only application has its sites in a chart);
  - one wrong theorem number (Hatcher Prop. 3.29 in Theorem 5.2);
  - an overstated remark in Section 11(5);
  - imprecise Bredon citations in Corollary 10.2;
  - Figure 1 omits Proposition 2.4.
- Not checkable (attributions only; no proof depends on them except as noted): Loveland [20] Thms 2.1–2.3, 3.1–3.2; Newman [31] "Theorem 7"; Nadler Exercise 5.22; Bredon Thm V.16.32 (Corollary 10.4 depends on its *content*, which is the classical Wilder theorem that cohomology 2-manifolds over ℤ are 2-manifolds).

Nothing is BLOCKED.

---

## 2. Verdict table

| Result | Verdict | One-line reason |
|---|---|---|
| Thm A–D statements (§1.2) | VOUCHED | Each matches the result it cites (4.3; 5.2; 7.6+9.5; 10.1–10.5), hypotheses included |
| §1.3 claims (b),(c) settled | VOUCHED (attribution NOT CHECKABLE) | (c) is Lemma 4.1, dimension is Thm A, local connectedness is Prop 2.4. The Loveland theorem numbers are unverified |
| §2.2 (C1)–(C4) as used | VOUCHED | Standard Čech/Alexander–Spanier facts, used within their hypotheses (compact pairs, directed families, arbitrary coefficients in C4) |
| §2.3 meta-claims | VOUCHED WITH MINOR GAP | "Section 7 does not use it" is false for Lemma 7.4 as stated (connected factors); harmless (F1) |
| Example 2.1 | VOUCHED | |x−a|² = |x−b|² ⟺ x·(a−b)=0 |
| Example 2.2 | VOUCHED | Supporting-plane argument correct; the relative boundary of a planar convex body is a circle |
| Example 2.3 | VOUCHED | min{|x∓a|}² = 2−2|x·a|; the two planes have orthogonal normals; midset is a wedge of two circles |
| Proposition 2.4 | VOUCHED | Comb argument correct; boundary bumping (Nadler 5.6) applied to a proper closed ball; uses only "cik at m" of one midset |
| Example 2.5 | VOUCHED | sin(1/x)=0 ⟺ x=1/(kπ); illustrative pair also correct |
| Lemma 3.1 | VOUCHED | Triangle inequality plus positive min of |f_t| on a compact set |
| Lemma 3.2 | VOUCHED | γ(1) = (c(π), c(2π)) = τγ(0); entries distinct |
| Lemma 4.1 | VOUCHED | No continuous injection S¹ → ℝ |
| Lemma 4.2 | VOUCHED | MV degrees checked for q=1 and 2≤q≤n−2; uniqueness of splitting; local constancy via tautness + Lemma 3.1 |
| Lemma 4.3 (Thm A, both forms) | VOUCHED | Janos–Martin direction correct (an elementary proof is supplied below); functionals are canonically F₂-valued; boundary bumping gives A without local connectedness |
| Lemma 4.4 (a),(b),(c) | VOUCHED | Zorn via continuity for chains; Y∩K_t a proper compact subset of S^{n−1}; MV exactness |
| Lemma 4.5 | VOUCHED | Subset theorem + invariance of domain |
| Lemma 4.6 | VOUCHED | Uses Prop 2.4 and Lemma 4.5 (j=1); circle-minus-point argument |
| Lemma 5.1 | VOUCHED | Lift and injectivity neighbourhood; van Kampen kernel identification; retraction kills conjugate factor; base points handled |
| Theorem 5.2, n=2 | VOUCHED | Carrier lemma kills Ȟ¹(·;F₂); classification |
| Theorem 5.2, n≥3 | VOUCHED (CITATION F2) | Hurewicz/Whitehead/PD fine; Hatcher Prop 3.29 is the wrong result for H_i=0, i>n |
| Lemma 6.1 | VOUCHED | Closures (checked on p-17) make Step 2 correct; Step 1 Mayer–Vietoris + Alexander duality checked |
| Corollary 6.2 | VOUCHED | Pseudo-surface resolution is a genuine simplicial surface; χ count |
| Proposition 10.1 | VOUCHED | West ⇒ finitely generated homology; UCT with ℚ and all F_p ⇒ H_*(S^n) |
| Corollary 10.2 | VOUCHED WITH MINOR GAP | Correct; Bredon citations need exact theorem numbers, or replace with the PD route (F4) |
| Corollary 10.3 | VOUCHED | ENR via embedding in ℝ^{2n+1}; Edwards (Daverman §24, Daverman–Halverson n=5) |
| Corollary 10.4 | VOUCHED (citation content classical; number NOT CHECKABLE) | Wilder: cm_ℤ of dimension 2 is a 2-manifold |
| Corollary 10.5 | VOUCHED | Halverson–Repovš 4.1/4.4/4.5 verified; homogeneity of G-spaces stated there |
| §11 claims | VOUCHED except (5) MINOR | (5) understates the hypotheses used by Lemma 5.1 (F3) |

---

## 3. Detailed audit

Standing hypotheses (§2.1): (X,d) is a nondegenerate compact metric space in which every midset M(a,b), a≠b, is homeomorphic to S^{n−1}, n ≥ 2; T = X²∖Δ; f_t = d(·,a) − d(·,b); K_t = f_t⁻¹(0); U_t^± and D_t^± are the open and closed sides.

### 3.1 Section 1 statements

- **Theorem A** = Lemma 4.3 verbatim, including "connected closed k-manifolds, k ≥ 1, varying types". OK.
- **Theorem B** = Theorem 5.2. "Dimension not assumed": Theorem 5.2 derives it from Lemma 4.3 plus dim of an m-manifold = m. OK.
- **Theorem C**: refers to 7.6/9.5, out of my scope. The statement matches those results.
- **Theorem D**:
  - (i) = Prop 10.1(a),(b) exactly.
  - (ii) = Cor 10.2 + Cor 10.3. Cor 10.3 needs only n≥5; D(ii) phrases this as "moreover n≥5". OK.
  - (iii) = Cor 10.4 + 10.5. OK.
- **§1.2 paragraph on Lemma 4.2/4.4**: matches the statements.
- **§1.3**:
  - (c) affirmative via Lemma 4.1 (correct). Loveland's Thm 2.1 under "nondegenerate and connected" midsets could not be checked: Hattori's survey quotes only Loveland's Thm 3.1/3.2 content.
  - (b) dimension = Theorem A; local connectedness = Prop 2.4, attributed to Loveland Thms 2.2–2.3 (unverified).
  - "Part (a) remains open" is correctly stated.
- **§1.4** heuristics: consistent with the proofs. Mechanism (3) describes the Lemma 4.3 argument accurately.

### 3.2 Section 2.2, (C1)–(C4)

- (C1) Closed Mayer–Vietoris for compact X = A∪B, A, B closed: valid for Čech/Alexander–Spanier (tautness of closed subsets of paracompact spaces). Every use in scope is for compact pieces: Lemmas 4.2, 4.4, 6.1; Example 2.3.
- (C2) Tautness: for compact C in compact Hausdorff X, Ȟ(C) = colim over neighbourhoods. Continuity for chains of compacta (Spanier 6.6) holds for any downward-directed family; chains are directed. In Lemma 4.4 an element of a direct limit is zero iff it is zero at some stage. This is exactly what is used.
- (C3) dim X ≤ m ⇒ Ȟ^q(X,C) = 0 for q > m, for any coefficients (nerves of covers of order ≤ m+1). The surjectivity corollary follows from the exact sequence of the pair. OK.
- (C4) A proper compact E ⊂ S^m has Ȟ^m(E;L) = 0 for any L: Alexander duality Ȟ^m(E) ≅ H̃_{−1}(S^m∖E) = 0, or directly since E ⊂ ℝ^m. The F₂ duality H̃₀(S²∖E) ≅ Ȟ¹(E) is natural for E′ ⊂ E. OK.
- The comparison Čech = singular on compact ANRs/manifolds/polyhedra (HLC paracompact spaces) is correct.

### 3.3 Section 2.3 (meta-claims) — VOUCHED WITH MINOR GAP

- Claims that Lemmas 4.1–4.5, 6.1 and the n=2 case of Theorem 5.2 do not use local connectedness: verified.
  - Lemma 4.3 Step 4 gets the subcontinuum A ⊂ U by boundary bumping, not from local connectedness.
  - Lemma 4.5 uses connectedness of O ≅ ℝ^j only.
- "Section 7 … does not use it": **inaccurate for Lemma 7.4 as stated** (p. 21, Step 1). There t = (a,b) ∈ G is an arbitrary pair, and the proof chooses "an open rectangle R = U × V ∋ t with connected factors". It then needs U, V connected in Step 2, for the grid Lemma 7.3. That requires small connected open neighbourhoods of a and b in X, i.e. local connectedness at the sites.
  - In the only application (Theorem 7.5, Step 3) both sites lie in the plane chart O, so connected factors exist there.
  - Proposition 2.4 is in any case proved independently, and finite polyhedra are locally connected.
  - So there is no logical gap, only a false meta-statement. See F1.
- "Lemma 4.1 is proved without this subsection, so citing it here is not circular": true.

### 3.4 Examples 2.1–2.3 — VOUCHED

- **2.1**: immediate.
- **2.2**:
  - M(a,b) = X∩P, where P is the bisector plane.
  - The perturbed points (1−ε)a+εo and (1−ε)b+εo stay strictly on opposite sides of P, so P ∩ int Q ≠ ∅.
  - The relative boundary of the 2-dimensional compact convex set P∩Q is a circle.
  - P∩∂Q = rel∂(P∩Q): a relative-interior point p ∈ ∂Q would force a supporting plane through p to contain a disc of P centred at p. A disc centred at p on one closed side of a plane through p lies in that plane, so S = P, contradicting P ∩ int Q ≠ ∅. The converse direction is also checked.
- **2.3**:
  - d is the quotient (orbit) metric of the chordal metric, hence a metric.
  - min{|x−a|,|x+a|}² = 2−2|x·a| is correct, and |x·a| = |x·b| ⟺ (x·(a−b))(x·(a+b)) = 0.
  - a±b are orthogonal and nonzero, so the two planes are distinct and meet in one projective point.
  - Ȟ¹(K_t;F₂) ≅ F₂², and the injectivity remark is correct.

### 3.5 Proposition 2.4 and Example 2.5 — VOUCHED

Statement: X a continuum with all midsets locally connected ⇒ X locally connected. The spherical corollary uses Lemma 4.1 for connectedness.

Steps:
- **(i)** Connected im kleinen at every point ⇒ locally connected. The closed-ball criterion is right: if the component C_r of p in N_r(p) is a neighbourhood of p for all r, then p ∈ int C_r ⊂ any prescribed open set. Contrapositive used correctly.
- **Step 1**: monotonicity in ε is correct. Choosing ε with X ⊄ N_{ε/2}(p) is possible since X is nondegenerate. x_k → p with x_k ∉ E(p) exists because E(p) is not a neighbourhood.
- **Step 2**: N_{ε/2}(p) is a nonempty proper closed set. Boundary bumping (Nadler Thm 5.6, checked: for a proper subset E of a continuum, each component of E meets Bd E; components of closed sets are closed) gives y_k ∈ K_k with d(p,y_k) = ε/2. Bd N_r(p) ⊂ {d(p,·) = r}. Correct.
- **Step 3**: f(x_k) → −ε/2 and f(y_k) = ε/2 − d(y_k,y) → ε/2, so m_k ∈ K_k ∩ M(p,y) exists by connectedness of K_k. m ∈ M(p,y) and d(p,m) ≤ ε/2.
- **Step 4**: V is a connected neighbourhood of m in M(p,y) inside the open ε-ball, so V ⊂ E(m). For large k, m_k ∈ V, and K_k ⊂ N_ε(p) is connected and contains m_k and x_k, so x_k ∈ E(m). E(m) is closed, so p ∈ E(m) = E(p). Contradiction. Every inference is valid.
- The closing remark ("cik at m suffices") is correct: Step 4 needs only a connected V with m ∈ int_{M}V and V inside the ball.
- Counterexample attempts:
  - disconnected X: excluded by hypothesis; the author's example {0}∪{1/k} is correct (midsets in ℝ are at most one point);
  - X with an isolated-point-like structure: impossible in a continuum;
  - the case where y_k does not converge: a subsequence is taken jointly.
- **Example 2.5**: X ∩ {y=0} = {(0,0)} ∪ {(1/(kπ),0)}; the second pair gives X ∩ {y=1/4}, also a convergent sequence plus its limit. Correct. Wording issue only: cosmetic 1.

### 3.6 Lemma 3.1 — VOUCHED

‖f_t − f_s‖∞ ≤ d(a,a′) + d(b,b′) by the triangle inequality. Upper semicontinuity of K_t and D_t^± follows by taking the positive minimum of |f_t| (resp. negative maximum of f_t, or of −f_t) on the compact X∖W. The "C ⊂ U_t^± compact" assertion is proved the same way. No gaps.

### 3.7 Lemma 3.2 — VOUCHED

γ(0) = (c(0), c(π)) and γ(1) = (c(π), c(0)). Entries are distinct by injectivity of c. The only hypothesis used is a circle inside one midset (n ≥ 2).

### 3.8 Lemma 4.1 — VOUCHED

- C is the component containing the connected nondegenerate M(a₀,b₀).
- For a≠a′ in C, f_{(a,a′)} changes sign on C, so M(a,a′) meets C and, being connected, lies in C.
- For x ∉ C, d(x,·) is injective on C ⊃ circle: impossible.
- Valid for any metric space with ≥ 2 points; this covers the "not assumed connected" clause of Theorem 5.2, including finite (0-manifold) X.

### 3.9 Lemma 4.2 — VOUCHED

- **Step 1**:
  - 2 ≤ q ≤ n−2: Ȟ^{q−1}(S^{n−1}) = Ȟ^q(S^{n−1}) = 0, since 1 ≤ q−1 and q ≤ n−2 < n−1.
  - q = 1 ≤ n−2: Ȟ¹(S^{n−1}) = 0 for n ≥ 3, and Ȟ⁰(D^−) ⊕ Ȟ⁰(D^+) → Ȟ⁰(K_t) ≅ L is onto via constants.
  - In both cases ρ_t is an isomorphism, for any abelian group L.
- **Step 2**: uniqueness characterisation checked.
- **Step 3**: tautness gives closed neighbourhoods N^±. Lemma 3.1 applied to int N^± gives D_s^± ⊂ N^±. Then v_t^∓ satisfies the characterisation at s, so v_s^± = v_t^±.
- **Step 4**: constancy along γ, and v_{τt}^− = v_t^+ since ρ_t(v_{τt}^−) = (0, v|D_t^+). Injectivity gives 0.
- Implicit hypotheses: only the standing ones (for γ and Lemma 3.1).
- The paragraph "Where the argument stops" is also correct: injectivity in degree n−1 for n=2 and n≥3.

### 3.10 Lemma 4.3 (Theorem A) — VOUCHED

**Step 1.** Janos–Martin Thm 1: a separable metrizable X has dim ≤ m iff it admits a totally bounded metric all of whose midsets have dim ≤ m−1. I verified this statement via Hattori's survey. The "if" direction applies to *any* such metric, hence to d.

For independence from the source, an elementary proof of dim X ≤ k+1 when all midsets have dim ≤ k (compact X):
- Given x and ε, let b₁,…,b_N be an ε/2-net of X∖B(x,ε).
- Then W = ⋂_i U^−_{(x,b_i)} is an open set with x ∈ W ⊂ B(x,ε): a point y with d(y,x) ≥ ε has some d(y,b_i) < ε/2 ≤ d(y,x).
- Also Bd W ⊂ ⋃_i M(x,b_i), which has dim ≤ k by the sum theorem.
- Hence ind X ≤ k+1, so dim X ≤ k+1.

dim X ≥ k holds because X contains a closed k-manifold.

**Step 2.** Ȟ^k(K;F₂) ≅ F₂ for a closed connected k-manifold, and Čech = singular there. (C3) gives surjectivity of restriction, so ε_t ≠ 0. The identification with F₂ is canonical (F₂ has a unique automorphism), so comparing ε_t across different midsets is legitimate.

**Step 3.**
- K ⊊ K′ is impossible by invariance of domain plus connectedness.
- B ⊂ K∖K′ is a coordinate disc. q is continuous by the pasting lemma: K∖B̊ is closed because B̊ is open in K, and B ∩ ((K∖B̊) ∪ K′) = ∂B.
- Ȟ^k(K, K∖B̊) ≅ F₂ → Ȟ^k(K) is onto because Ȟ^k(K∖B̊) = 0. Every component of K∖B̊ has nonempty boundary, since K is connected. So the map is an isomorphism.
- The extension to u ∈ V follows from (C3) for the closed set K∪K′.

**Step 4.**
- V is countable.
- Z_α is closed via tautness + Lemma 3.1, and the Z_α cover T.
- T is Baire (locally compact). Some int Z_α ⊃ U × U′ with U, U′ disjoint.
- On int Z_α, {ε(β)=1} = {ε(β+α)=0} is open, so ε(β) is locally constant.
- A ⊂ U is a nondegenerate subcontinuum by boundary bumping in a small closed ball inside U ≠ X. **No local connectedness needed.**
- All (c,b), c ∈ A, give the same functional, hence the same midset K (Step 3).

**Step 5.** K ⊂ M(a,a′), so K = M(a,a′) (Step 3 argument). A ∩ K = ∅, yet f_{(a,a′)} changes sign on A. Contradiction.

**Counterexample attempts:**
- k=1 (arcs as "discs"): fine.
- Varying homeomorphism types: Step 3 needs only the same dimension k.
- Midsets meeting: q is defined on K∪K′ regardless.

### 3.11 Lemma 4.4 (carrier lemma) — VOUCHED

- **(a)**:
  - The family {Y ⊂ C closed : c|Y ≠ 0} is nonempty. A chain has intersection Y_∞ with c|Y_∞ ≠ 0 by continuity (C2), so it is a lower bound. Zorn gives a minimal Y.
  - For z ∉ Y, d(z,·) is non-injective on Y: otherwise Y ↪ ℝ, dim Y ≤ 1 < n, contradicting c|Y ≠ 0 via (C3).
  - With t = (a,b), Y∩D_t^∓ are proper (they miss b, resp. a), so c vanishes on them.
  - Y∩K_t ⊊ K_t (it misses z). (C4) with m = n−1 ≥ 1 gives Ȟ^{n−1}(Y∩K_t) = 0.
  - MV then forces c|Y = 0. So Y = X = C.
  - Proper closed C has Ȟ^n(C) = 0 because restriction from X is onto (dim X = n from Lemma 4.3, plus (C3)) and zero.
  - Valid for any coefficient group, as remarked.
- **(b)**: δ: Ȟ^{n−1}(K_t) ≅ F → Ȟ^n(X) is onto (next map zero by (a)) with nonzero target, hence an isomorphism.
- **(c)**: δ injective ⇒ previous map zero ⇒ restriction onto. Injectivity comes from Ȟ^{n−2}(K_t) = 0 (n ≥ 3), or from Ȟ⁰ surjectivity (n = 2). Lemma 4.2 with q = n−1 then gives vanishing.
- No dependence on local connectedness. Uses Lemma 4.3 only for dim X ≤ n.

### 3.12 Lemma 4.5 — VOUCHED

O ≅ ℝ^j, 1 ≤ j ≤ n−1, and a≠b ∈ O, so K meets O. dim(K∩O) = n−1.
- j < n−1: contradicts the subset theorem, dim(K∩O) ≤ dim O = j (separable metric).
- j = n−1: by invariance of domain K∩O is open in O. It is closed, so K∩O = O ∋ a. Contradiction.

### 3.13 Lemma 4.6 — VOUCHED

- A and B are open in X.
- V ⊂ A is connected, open and nondegenerate (Prop 2.4).
- If d(z,·) were injective on V: an arc α ⊂ V (Nadler 8.26), and V ∩ d(z,·)⁻¹((r₁,r₂)) = int α is open in X and ≅ ℝ, contradicting Lemma 4.5 with n=2, j=1.
- The circle M(a,b) meets A (inside V) and B (at z), so it meets E in ≥ 2 points. Hence E = {p,q} ⊂ M(a,b).
- The two open arcs lie in B and A respectively. The midset points in V are not p, q and not in the B-arc.
- f_{(p,q)} vanishes in the interior of each closed arc, so the connected M(p,q) ⊂ A⊔B meets both parts. Contradiction.
- E with ≤ 1 point is excluded by Step 2.

### 3.14 Lemma 5.1 — VOUCHED

- Universal cover: connected, locally path connected (Peano), semilocally simply connected.
- **Step 1**:
  - The lift ι of K_t ≅ S^{n−1} (n ≥ 3: simply connected, locally path connected) is injective, hence an embedding onto compact S.
  - R is closed (both cases of the complement checked).
  - Generalised tube lemma gives V with π|V injective. π is open, so π|V is a homeomorphism.
  - Loops in π(V) lift to closed loops, hence are null in X.
  - N is open (local connectedness) and path connected.
- **Step 2**:
  - A^± = N ∪ U_t^± are open, cover X, meet in N, and are path connected (first-zero argument).
  - Van Kampen kernel: K₀ = ⟨⟨i^−(ω)i^+(ω)^{−1}⟩⟩. Each i^±(ω) maps to 1 in G, hence lies in the kernel K₀. So K₀ = ⟨⟨i^−(Ω) ∪ i^+(Ω)⟩⟩.
  - Hence G ≅ Q^− * Q^+, and factors embed: internal free product.
- **Step 3**: the retraction argument is correct. The component of N₁∩N₂ containing K_t is admissible (V = V₁, W = N₁∩N₂).
- **Step 4**:
  - (X∖N)∩D_t^± ⊂ U_t^± are compact, so for s near t they lie in U_s^± and K_s ⊂ N.
  - Hence U_s^± ⊂ N ∪ U_t^±. N_s is admissible with W = N.
  - The base point x₀ ∈ N_s ⊂ N is common, so G_s^± ⊂ G_t^±, with equality by Step 3.
  - This gives equality of actual subgroups at a common base point, stronger than equality of conjugacy classes.
- **Step 5**:
  - At τt with the same N and x₀, G_{τt}^∓ = G_t^±. Constancy of conjugacy classes gives gG_t^−g^{−1} = G_t^+.
  - r^−(g) h r^−(g)^{−1} = r^−(ghg^{−1}) = 1 for h ∈ G_t^−, so G_t^− = 1 = G_t^+.
- Base-point independence of conjugacy classes of subgroups is correctly invoked.
- Counterexample attempts (non-normal factors, base points off N_s, N not containing x₀) all fail.

### 3.15 Theorem 5.2 — VOUCHED (citation slip F2)

- Connected (4.1); dim n (4.3); a topological m-manifold has dim m; so X is a connected closed n-manifold.
- **n = 2**: H₂(X;F₂) ≅ F₂ (Hatcher 3.26), so Ȟ²(X;F₂) ≠ 0. Lemma 4.4(c) gives Ȟ¹(X;F₂) = 0, and classification gives S². Does not use π₁ or Prop 2.4.
- **n ≥ 3**:
  1. π₁ = 1 by 5.1 (manifolds are locally contractible), so X is orientable (Hatcher 3.25).
  2. Lemma 4.2 for all L. UCT with L = H_i(X;ℤ) gives H_i = 0 for 1 ≤ i ≤ n−2.
  3. PD: H_{n−1} ≅ H¹ = Hom(H₁,ℤ) = 0, and H_n ≅ ℤ. For H_i = 0 for i > n the cited Hatcher Prop 3.29 is the *noncompact* statement (confirmed); the right reference is Hatcher Lemma 3.27(a) with A = M, or PD itself (F2).
  4. Hatcher Cor A.12 (CW type), Hurewicz 4.32, Whitehead 4.33: correct.
  5. Freedman Thm 1.6 (verified: "a topological 4-manifold homotopy equivalent to S⁴ is homeomorphic to S⁴"). Morgan–Tian Cor 0.2(a) (verified: closed simply connected 3-manifold ≅ S³), via Moise triangulation and smoothing of PL 3-manifolds. Newman (n ≥ 5): content correct; theorem number unverified.

### 3.16 Lemma 6.1 — VOUCHED

- **Step 1** (disc observation). Closures checked on p-17: J̄∩∂D = ∅, V̄, Π̄^±.
  - E = E′ ∪ B. E′∩B = D∩(V̄∖V) ⊂ {y′}, since y ∉ D. Ȟ¹(B) = 0 because B is a compact subset of an arc.
  - MV gives Ȟ¹(E) ≅ Ȟ¹(E′). Naturality of (C4) gives H̃₀(Σ∖E) → H̃₀(Σ∖E′) an isomorphism, in particular injective.
  - I ⊂ Σ∖E′, and the component of Σ∖E′ containing I is open in Σ. So it contains x_± ∈ int D∖K. These are not in E, hence lie in one component of Σ∖E.
  - Σ∖E = (Σ∖D) ⊔ (int D∖K), both open. So x_± are joined in int D∖K, where φ ≠ 0. Contradiction.
- **Step 2**:
  - With closures: if Π̄⁺ ∩ Π̄⁻ ≠ ∅, the common point is a zero approached by both signs.
  - Otherwise: a ∉ Π̄⁺, so p₀ > a. n₀ < p₀, and f(n₀) = f(p₀) = 0 (all four cases checked). f ≡ 0 on [n₀,p₀]. Accumulation is one-sided as claimed, so I is a component.
  - In both cases I ⊂ (a,b).
- **Step 3**: the three two-page discs have pairwise intersection σ. A neighbourhood of I in K_t lies in σ, so an arc J₀ ⊂ σ of zeros strictly contains I in its interior. This contradicts maximality.
- No local connectedness used.

### 3.17 Corollary 6.2 — VOUCHED

1. dim 2.
2. A maximal edge has open interior ≅ ℝ, excluded by 4.5 (j=1). A maximal vertex would be isolated.
3. Three triangles on an edge contain a three-page book (thin rectangles along a sub-segment), excluded by 6.1.
4. Over F₂, Ȟ² = H₂*. The support of a nonzero cycle is a subcomplex with H₂ ≠ 0, so it is all of X by 4.4(a) (second clause, which needs no top-class hypothesis). Each edge lies in exactly 2 triangles.
5. Adjacency classes are cycles, so there is one class.
6. Link of a vertex: a simplicial 2-regular graph, i.e. disjoint cycles.
   - The split complex S is a genuine simplicial complex: vertex pairs of distinct edges remain distinct, and the attachments of a triangle and its edges at v are consistent because e ∈ T makes them adjacent in the link.
   - S is a closed connected surface, and χ(S) = χ(X) + Σ(c_v−1).
7. b₀ = 1, b₁ = 0, b₂ = 1 (4.4(b),(c)), so χ(X) = 2 ≥ χ(S) = 2 + Σ(c_v−1). Hence all c_v = 1 and X = S ≅ S².

### 3.18 Proposition 10.1 — VOUCHED

- **(a)**: a compact ANR is locally contractible, so semilocally simply connected and locally path connected. Lemma 5.1 applies. Čech = singular, and Lemma 4.2 + UCT give the homology vanishing.
- **(b)**:
  - West ⇒ finite CW homotopy type, so finitely generated integral homology.
  - For F = ℚ, F_p: Ȟ^{n−1}(X;F) = 0 and Ȟ^n(X;F) ≅ F (4.4), and Ȟ^q = 0 for q > n.
  - UCT deductions checked:
    - Hom(H_{n−1},ℚ) = 0 kills the rank, and Hom(H_{n−1},F_p) = 0 kills p-torsion.
    - Hom(H_n,F_p) ≅ F_p for all p plus rank one gives H_n ≅ ℤ (the finite torsion T has T/pT = 0 for all p).
    - Hom(H_q,F) = 0 for q > n kills H_q.
  - Simply connected + homology of S^n + CW type: Hurewicz/Whitehead.
- The comment that ANR may be replaced by local contractibility (Borsuk: a finite-dimensional locally contractible compactum is an ANR, with dim from Theorem A) is correct.

### 3.19 Corollary 10.2 — VOUCHED WITH MINOR GAP (citation precision)

The chain is: ANR homology n-manifold, finite-dimensional ⇒ Bredon n-cm_ℤ ⇒ locally constant orientation sheaf (Bredon 1969) ⇒ constant (simply connected, locally path connected, so étalé-space coverings are trivial) ⇒ orientable over ℤ and over every field ⇒ PD ⇒ H^n(X;F) ≅ F ⇒ Prop 10.1(b).

Each link is standard, but the references "[2, Chapter V, Section 16]" for two distinct facts are too coarse. These facts are (i) singular local homology + HLC + finite dimension ⇒ n-cm_ℤ, and (ii) cm_ℤ ⇒ cm_F with orientability transfer. Exact theorem numbers are needed.

A shorter route avoids most of Bredon: a compact connected ENR homology n-manifold satisfies (twisted) Poincaré duality; π₁ = 1 makes it ℤ-orientable, so H_n(X;ℤ) ≅ ℤ. Then Hom(H_n,F) ≠ 0, so H^n(X;F) ≠ 0 for every field F. Not a mathematical gap. See F4.

### 3.20 Corollary 10.3 — VOUCHED

- dim n, so X embeds in ℝ^{2n+1}. An ANR closed in ℝ^{2n+1} is a neighbourhood retract, i.e. an ENR.
- Edwards' cell-like approximation theorem: Daverman §24 (n ≥ 6) and Daverman–Halverson (n = 5) is the correct division of credit.
- Compact + local homology of ℝ^n ⇒ closed manifold (no boundary points). Theorem 5.2 applies.

### 3.21 Corollary 10.4 — VOUCHED (citation number not checkable)

- Locally compact metrizable cm_ℤ of dimension 2 is a 2-manifold (Wilder; Bredon V.16.32 as cited).
- Without boundary, because local cohomology is that of ℝ².
- Connected (4.1); Theorem 5.2.

### 3.22 Corollary 10.5 — VOUCHED

- dim n by 4.1 + 4.3.
- Halverson–Repovš: Thm 4.1 (Busemann, n=1,2), Thm 4.4 (Krakus, n=3), Thm 4.5 (Thurston, n=4) are verified. "Every G-space is homogeneous" is also stated there, so the parenthetical about no boundary is sound.
- The round sphere with the angular metric is a compact G-space with great-sphere midsets (the angular metric is a monotone function of the chordal one). Non-vacuous.

### 3.23 Section 11 claims

- **(1)**: the list of properties of a counterexample matches Lemmas 4.3, 4.5, 4.6, 6.1, Prop 2.4, Theorem 7.5 and Cor 9.3. OK.
- **(3)**: OK.
- **(5)**: "The fundamental-group argument uses only that the midsets are simply connected, that X is a Peano continuum, and that X is semilocally simply connected." This is overstated. Lemma 5.1 also uses:
  - (i) that midsets are compact, path connected and **locally path connected** (the lifting criterion, Hatcher 1.33, fails for simply connected but non-locally-path-connected compacta such as the Warsaw circle);
  - (ii) the **exchange path** of Lemma 3.2, which uses a circle inside some midset. If all midsets were, say, dendrites, an exchange path need not exist;
  - (iii) compactness of X (Lemma 3.1).
  
  MINOR (F3).

---

## 4. Findings

**F1.** §2.3 (PDF p. 6) vs Lemma 7.4 Step 1 (p. 21). Severity: STATEMENT-MISMATCH (minor).
- *What*: §2.3 says "Section 7 works in plane and boundary charts and does not use [local connectedness]". Lemma 7.4 is stated for arbitrary t = (a,b) ∈ G, and its proof requires "an open rectangle R = U×V ∋ t with connected factors" (used again in Step 2 via the grid Lemma 7.3). That needs arbitrarily small connected open neighbourhoods of a and b, i.e. local connectedness at the sites.
- *Impact*: none. Proposition 2.4 is proved independently of Section 7. The only application (Thm 7.5 Step 3) has a ∈ A ⊂ O and b ∈ L∪L′ ⊂ O inside a plane chart. Finite polyhedra are locally connected.
- *Fix* (either):
  - Replace in §2.3: "(Section 7 works in plane and boundary charts and does not use it)" → "(Section 7 uses it only in Lemma 7.4, for small connected neighbourhoods of the two sites; in its application in Theorem 7.5 both sites lie in a plane chart, where this is automatic)".
  - Or add to Lemma 7.4: "Assume moreover that a and b have arbitrarily small connected open neighbourhoods (e.g. a, b lie in a chart; in general this holds by Proposition 2.4)."

**F2.** Theorem 5.2, case n ≥ 3, item 3 (p. 16). Severity: CITATION.
- *What*: "H_i(X;ℤ) = 0 for i > n [11, Proposition 3.29]". Hatcher Prop 3.29 states vanishing in degrees ≥ n for *connected noncompact* manifolds. For closed manifolds the correct reference is Hatcher Lemma 3.27(a) (with A = M), or it follows from PD.
- *Fix*: "…; and H_i(X;ℤ) = 0 for i > n [11, Lemma 3.27(a) with A = X]."

**F3.** §11(5) (p. 33). Severity: STATEMENT-MISMATCH (minor; remark only).
- *What*: overstates how little Lemma 5.1 uses (see 3.23).
- *Fix*: "The fundamental-group argument uses only that the midsets are simply connected, locally path connected and that some midset contains a circle (for Lemma 3.2), that X is a Peano continuum (Section 2.3), and that X is semilocally simply connected."

**F4.** Corollary 10.2 (p. 32). Severity: CITATION (minor gap in referencing, not in mathematics).
- *What*: two distinct facts are attributed to "[2, Chapter V, Section 16]" without theorem numbers:
  - (a) a finite-dimensional locally contractible space with singular local homology of ℝ^n is an n-cm over ℤ in Bredon's sense;
  - (b) a cm_ℤ is a cm_F for every field F, orientable if orientable over ℤ.
- *Fix*: give exact theorem numbers. Alternatively replace the middle of the proof by: "Since X is a compact connected ENR homology n-manifold with π₁(X) = 1 (Proposition 10.1(a)), it is ℤ-orientable and Poincaré duality gives H_n(X;ℤ) ≅ ℤ; hence Hom(H_n(X;ℤ),F) ≠ 0 and Ȟ^n(X;F) ≠ 0 for every field F (Čech = singular on ANRs). Apply Proposition 10.1(b)." (This needs a citation for PD of ENR homology manifolds, e.g. Bredon V.9 with the exact number.)

**F5.** Figure 1 (p. 5). Severity: STATEMENT-MISMATCH (minor/presentation).
- *What*: Proposition 2.4 is absent, although §2.5 calls it "the only source" of local connectedness for Lemma 4.6, Lemma 5.1, Thm 8.1, Prop 9.1, Cor 9.3 and Thm 9.5. Lemma 4.1 (used by 4.3, 4.4 and 5.2) and Lemma 3.2 (used by 4.2 and 5.1) are also absent. Corollary 6.2 has no node of its own (merged into "polyhedra, Corollary 7.6"), so the arrow 4.3→6.2 is not visible.
- *Fix*: add a node "local connectedness, Proposition 2.4" with arrows to 4.6, 5.1, 8.1 and 9.5 (and 9.1). Mention in the caption that Lemmas 3.2 and 4.1 are also used in places not drawn.

**F6.** §1.3 and §2.5 (pp. 3, 6–7), §4.6 "Origin". Severity: CITATION / NOT CHECKABLE.
- *What*: Loveland [20] Theorems 2.1, 2.2, 2.3, 3.1, 3.2 and "proof of Theorem 3.2": I could not access the paper. Hattori's survey only gives the content of Loveland's 3.1/3.2 (its Theorem 8(a),(b)), without Loveland's numbering. In particular I could not confirm that Loveland's Theorem 2.1 has the hypothesis "every midset nondegenerate and connected". This is not obvious: the Lemma 4.1 argument needs a circle.
- No proof in the paper depends on [20]: Lemma 4.1 and Prop 2.4 are self-contained.
- *Fix*: the author should double-check these theorem numbers and hypotheses against [20].

**F7.** Theorem 5.2 item 5 (p. 16); Prop 2.4 (i) (p. 7); Cor 10.4 (p. 32). Severity: CITATION / NOT CHECKABLE.
- *What*: Newman [31, "Theorem 7"], Nadler [30, "Exercise 5.22"] and Bredon [2, "Theorem V.16.32"] could not be verified. Their *contents* are classical and correct: the topological Poincaré conjecture for n ≥ 5; cik everywhere ⇒ locally connected; cm_ℤ of dimension ≤ 2 is a manifold.
- Verified: Nadler Thm 5.6 (boundary bumping), Nadler Thm 8.26 (by standard knowledge), Freedman Thm 1.6, Morgan–Tian Cor 0.2(a), Halverson–Repovš 4.1/4.4/4.5, Janos–Martin Thm 1.

No FATAL or SERIOUS GAP findings, so nothing is BLOCKED.

---

## 5. Considered and dismissed

- Lemma 6.1 Step 2 "Π⁺ ∩ Π⁻ ≠ ∅, p₀ = min Π⁺": the extraction lost overlines. The PDF has closures (p-17), and with closures every case is correct.
- Lemma 4.3: ε_t takes values in different groups Ȟ^k(K_t;F₂). Dismissed: each is canonically F₂, which has a unique automorphism.
- Lemma 4.3 Step 4 needs a subcontinuum A ⊂ U, which might require local connectedness. Dismissed: boundary bumping in a small closed ball suffices.
- Lemma 4.3 Step 1, Janos–Martin direction. Dismissed: the "if" direction holds for any totally bounded metric with small midsets. An independent proof is given in 3.10.
- Lemma 4.4 Zorn with chains rather than sequences. Dismissed: (C2) continuity holds for directed families, and zero in a direct limit means zero at some stage.
- Lemma 4.4: a chain might have empty intersection. Dismissed: it is a chain of nonempty compacta (c|∅ = 0 would make some member zero anyway).
- Lemma 4.2 Step 1 for n = 3, q = 1. Dismissed: Ȟ¹(S²) = 0, and Ȟ⁰ surjectivity holds. For n = 2 the range is empty.
- Lemma 5.1 base-point issues in Steps 3–5. Dismissed: Step 4 gives equality of actual subgroups at a common base point, and conjugacy classes are base-point free.
- Lemma 5.1 van Kampen kernel "normal closure of all i^±(ω)". Dismissed: the i^±(ω) lie in the kernel because they die in G.
- Lemma 5.1: is the component of N₁∩N₂ admissible? Yes: take V = V₁ and W = N₁∩N₂.
- Lemma 6.1 Step 1: E′∩B might have two points. Dismissed: y ∉ D.
- Corollary 6.2 step 6: S might be only a Δ-complex. Dismissed: it is simplicial, and χ counts cells anyway.
- Corollary 6.2 step 4 uses 4.4(a) with no top class assumed. Dismissed: the second clause of 4.4(a) needs only dim X = n.
- Theorem 5.2 "not assumed connected" with X a finite 0-manifold. Dismissed: Lemma 4.1 applies to any metric space with ≥ 2 points; the hypothesis is unsatisfiable there anyway.
- (C4) with arbitrary coefficient groups. Dismissed: Alexander duality holds for any G, or directly in ℝ^m.
- Prop 10.1(b): the torsion of H_n is not killed. Dismissed: dim(H_n⊗F_p) = 1 for all p plus rank 1 gives T/pT = 0, and T is finite.
- Cor 10.3: is an ANR of dimension n an ENR? Yes: embed in ℝ^{2n+1}; an ANR closed in ℝ^m is a neighbourhood retract.
- Cor 10.5: "no boundary from homogeneity of G-spaces". Dismissed: Halverson–Repovš state that every G-space is homogeneous.
- Example 2.3: is d a metric? Yes: it is the orbit metric of an isometric ℤ/2 action.
- Prop 2.4: d(p,m) < ε needed for V inside the ball. Dismissed: d(p,m) ≤ ε/2.
- Lemma 4.5: dim(K∩O) ≤ dim O uses the subset theorem. Dismissed: valid for separable metric spaces.

---

## 6. Appendix: cosmetic issues

1. Example 2.5 (p. 8): "one on each oscillation of the graph". The points (1/(kπ),0) are the zeros of sin(1/x), where the graph crosses the axis. Suggest "one at each zero of sin(1/x)".
2. Proposition 2.4 proof (p. 7): "We may assume that X has at least two points" is redundant; a continuum is nondegenerate by convention (§1.2).
3. §2.2 (C2): "(or any chain)" would be better as "(or any family directed downward by inclusion)", which is what Spanier proves and what Lemma 4.4 uses.
4. Lemma 5.1 Step 2: the homomorphisms i^±: π₁(N,x₀) → π₁(A^±,x₀) are used without being named.
5. Lemma 4.3 Step 4: "[30, Chapter V]" could be "[30, Theorem 5.6]", consistent with Prop 2.4(ii).
6. Lemma 4.2 statement: say explicitly that X satisfies the standing hypotheses of §2.1 (needed for Lemma 3.2); the hypothesis on ρ_t alone does not provide the exchange path.
7. Figure 1: "polyhedra, Corollary 7.6" should read "Corollaries 6.2, 7.6", since 6.2 has no node.
8. Theorem 5.2 n = 2: Lemma 4.4(c) presupposes 4.4(b)'s hypothesis Ȟ²(X;F₂) ≠ 0; the text establishes this, but the phrase "with n = 2 and F = F₂" could add "and Ȟ²(X;F₂) ≠ 0".
