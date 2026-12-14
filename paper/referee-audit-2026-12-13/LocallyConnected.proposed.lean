module

public import SphereMidsets.TheoremA
public import SphereMidsets.Classical.Bump
public import SphereMidsets.Ext.HypothesesExt

/-!
# Proposition 2.4: local connectedness from the midsets

A continuum whose midsets are all locally connected is locally connected (paper, Proposition 2.4;
for connected midsets due to Loveland, Houston J. Math. 3 (1977)). In particular a nondegenerate
compact metric space with spherical midsets of dimension `n − 1 ≥ 1` is locally connected, so the
explicit hypothesis `LovelandLocallyConnected` of the extension is now a theorem
(`lovelandLocallyConnected_holds`).

Proof (paper, Subsection 2.5). If `X` is not connected im kleinen at `p`, the component `E(p)` of
`p` in a closed ball `N_ε(p)` is not a neighbourhood of `p`; take `xₖ → p` outside `E(p)`. The
component `Kₖ` of `xₖ` in the closure of `B(p, ε/2)` reaches the sphere of radius `ε/2`
(boundary bumping) at `yₖ`; along a subsequence `yₖ → y ≠ p`. The comparison function of `(p, y)`
changes sign on `Kₖ`, so `Kₖ` meets `M(p, y)` at `mₖ`; along a further subsequence `mₖ → m`. A
connected neighbourhood of `m` in `M(p, y)` puts `mₖ`, hence `xₖ`, into the component of `m` in
`N_ε(p)`, which is closed; so it contains `p` and equals `E(p)`, a contradiction.

No hyperspace (Hausdorff limit of continua) is needed: only boundary bumping, sequential
compactness and closedness of components of closed sets.

(Referee-2 proposed revision, 2026-12-13: static review only, not compiled. Changes from the
original: `dif_pos` (deprecated in core Lean 4.35) replaced by `dite_eq_left`; the
intermediate-value step states `0 ∈ Icc _ _` explicitly, as in the compiled `TheoremA`;
`have` → `haveI` for instance hypotheses; `Filter.Eventually.of_forall` fully qualified.)
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace SphereMidsets

universe u

variable {X : Type*} [MetricSpace X]

/-- In a locally connected subspace `S`, a point `m ∈ S` and an open `O ∋ m` of the ambient space,
there is a preconnected `V ∋ m` inside `O ∩ S` that is a neighbourhood of `m` relative to `S`,
in the form: some open `O' ∋ m` has `O' ∩ S ⊆ V`. -/
theorem exists_preconnected_relNhds {S : Set X} [LocallyConnectedSpace S] {m : X} (hm : m ∈ S)
    {O : Set X} (hO : IsOpen O) (hmO : m ∈ O) :
    ∃ V : Set X, IsPreconnected V ∧ m ∈ V ∧ V ⊆ O ∧
      ∃ O' : Set X, IsOpen O' ∧ m ∈ O' ∧ O' ∩ S ⊆ V := by
  have hU : IsOpen ((Subtype.val : S → X) ⁻¹' O) := hO.preimage continuous_subtype_val
  have hmU : (⟨m, hm⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' O := hmO
  have hWo : IsOpen (connectedComponentIn ((Subtype.val : S → X) ⁻¹' O) ⟨m, hm⟩) :=
    hU.connectedComponentIn
  have hmW : (⟨m, hm⟩ : S) ∈ connectedComponentIn ((Subtype.val : S → X) ⁻¹' O) ⟨m, hm⟩ :=
    mem_connectedComponentIn hmU
  obtain ⟨O', hO', hO'W⟩ := isOpen_induced_iff.1 hWo
  refine ⟨Subtype.val '' connectedComponentIn ((Subtype.val : S → X) ⁻¹' O) ⟨m, hm⟩,
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn,
    ⟨⟨m, hm⟩, hmW, rfl⟩, ?_, O', hO', ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset _ _ hz
  · have h : (⟨m, hm⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' O' := by rw [hO'W]; exact hmW
    exact h
  · rintro z ⟨hzO', hzS⟩
    refine ⟨⟨z, hzS⟩, ?_, rfl⟩
    have h : (⟨z, hzS⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' O' := hzO'
    rwa [hO'W] at h

/-- **Proposition 2.4** (local connectedness from the midsets). A compact connected metric space
all of whose midsets of two distinct points are locally connected is locally connected. -/
theorem locallyConnectedSpace_of_midsets [CompactSpace X] [ConnectedSpace X]
    (hmid : ∀ a b : X, a ≠ b → LocallyConnectedSpace (midset a b)) :
    LocallyConnectedSpace X := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  by_contra hcon
  push_neg at hcon
  -- `hcon : ∀ V ∈ 𝓝 p, IsPreconnected V → ¬ V ⊆ U`
  -- a second point
  obtain ⟨q, hqp⟩ : ∃ q : X, q ≠ p := by
    by_contra h
    push_neg at h
    refine hcon univ univ_mem isPreconnected_univ fun z _ => ?_
    rw [h z]
    exact mem_of_mem_nhds hU
  have hqp' : 0 < dist q p := dist_pos.2 hqp
  -- Step 1: the radii
  obtain ⟨ε₀, hε₀, hε₀U⟩ := nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨ε, hε, hεε₀, hεq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ dist q p :=
    ⟨min ε₀ (dist q p), lt_min hε₀ hqp', min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r = ε := ⟨ε / 2, by linarith, by ring⟩
  have hFU : closedBall p ε ⊆ U := (closedBall_subset_closedBall hεε₀).trans hε₀U
  have hBne : ball p r ≠ univ := by
    intro h
    have hq : q ∈ ball p r := by rw [h]; exact mem_univ q
    rw [mem_ball] at hq
    linarith
  -- the component `E(p)` of `p` in `N_ε(p)` is not a neighbourhood of `p`
  have hEn : connectedComponentIn (closedBall p ε) p ∉ 𝓝 p := fun h =>
    hcon _ h isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans hFU)
  -- points `xₙ → p`, `d(p, xₙ) < r / 2`, outside `E(p)`
  have hpcl : p ∈ closure (ball p (r / 2) \ connectedComponentIn (closedBall p ε) p) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hnot : ¬ ball p (min δ (r / 2)) ⊆ connectedComponentIn (closedBall p ε) p := fun h =>
      hEn (mem_of_superset (ball_mem_nhds p (lt_min hδ (half_pos hr))) h)
    obtain ⟨b, hb, hbE⟩ := not_subset.1 hnot
    rw [mem_ball] at hb
    refine ⟨b, ⟨mem_ball.2 (lt_of_lt_of_le hb (min_le_right _ _)), hbE⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hb (min_le_left _ _)
  obtain ⟨x, hxs, hxt⟩ := mem_closure_iff_seq_limit.1 hpcl
  -- Step 2: the pieces `Kₙ` reach the sphere of radius `r`
  have hKsub : ∀ z : X, connectedComponentIn (closure (ball p r)) z ⊆ closedBall p r :=
    fun z w hw => closure_ball_subset_closedBall (connectedComponentIn_subset _ _ hw)
  have hxB : ∀ n, x n ∈ closure (ball p r) := fun n =>
    subset_closure (ball_subset_ball (by linarith) (hxs n).1)
  have hbump : ∀ n, ∃ y ∈ connectedComponentIn (closure (ball p r)) (x n), y ∉ ball p r := by
    intro n
    obtain ⟨y, hyK, hyB⟩ := boundary_bumping isOpen_ball hBne (hxB n)
    exact ⟨y, hyK, hyB.2⟩
  choose y hyK hyB using hbump
  have hyr : ∀ n, r ≤ dist (y n) p := fun n => by
    have h := hyB n
    rw [mem_ball, not_lt] at h
    exact h
  obtain ⟨y₀, -, φ, hφ, hyt⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (y n))
  have hy₀r : r ≤ dist y₀ p := by
    have hcl : IsClosed {z : X | r ≤ dist z p} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    exact hcl.mem_of_tendsto hyt (Filter.Eventually.of_forall fun n => hyr (φ n))
  have hpy : p ≠ y₀ := by
    intro h
    rw [← h, dist_self] at hy₀r
    linarith
  -- Step 3: the midset `M(p, y₀)` crosses `Kₙ` for large `n`
  have hex : ∀ n, dist (y (φ n)) y₀ < r →
      ∃ z ∈ connectedComponentIn (closure (ball p r)) (x (φ n)), z ∈ midset p y₀ := by
    intro n hn
    have hK : IsPreconnected (connectedComponentIn (closure (ball p r)) (x (φ n))) :=
      isPreconnected_connectedComponentIn
    have hxK : x (φ n) ∈ connectedComponentIn (closure (ball p r)) (x (φ n)) :=
      mem_connectedComponentIn (hxB _)
    have hneg : cmp p y₀ (x (φ n)) ≤ 0 := by
      have h1 : dist (x (φ n)) p < r / 2 := mem_ball.1 (hxs (φ n)).1
      have h2 : dist y₀ p ≤ dist y₀ (x (φ n)) + dist (x (φ n)) p := dist_triangle _ _ _
      rw [dist_comm y₀ (x (φ n))] at h2
      show dist (x (φ n)) p - dist (x (φ n)) y₀ ≤ 0
      linarith
    have hpos : 0 ≤ cmp p y₀ (y (φ n)) := by
      have h1 := hyr (φ n)
      show 0 ≤ dist (y (φ n)) p - dist (y (φ n)) y₀
      linarith
    have hI := hK.intermediate_value hxK (hyK (φ n)) (continuous_cmp p y₀).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (cmp p y₀ (x (φ n))) (cmp p y₀ (y (φ n))) := ⟨hneg, hpos⟩
    obtain ⟨z, hzK, hz⟩ := hI h0
    exact ⟨z, hzK, mem_midset.2 hz⟩
  let m : ℕ → X := fun n =>
    if h : ∃ z ∈ connectedComponentIn (closure (ball p r)) (x (φ n)), z ∈ midset p y₀ then
      h.choose else p
  have hm : ∀ᶠ n in atTop,
      m n ∈ connectedComponentIn (closure (ball p r)) (x (φ n)) ∧ m n ∈ midset p y₀ := by
    filter_upwards [Metric.tendsto_nhds.1 hyt r hr] with n hn
    have h := hex n hn
    have hmn : m n = h.choose := dite_eq_left h
    rw [hmn]
    exact h.choose_spec
  obtain ⟨m₀, -, ψ, hψ, hmt⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (m n))
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hmψ : ∀ᶠ n in atTop, m (ψ n) ∈ connectedComponentIn (closure (ball p r)) (x (φ (ψ n))) ∧
      m (ψ n) ∈ midset p y₀ := hψt.eventually hm
  have hm₀M : m₀ ∈ midset p y₀ :=
    (isClosed_midset p y₀).mem_of_tendsto hmt (hmψ.mono fun _ hn => hn.2)
  have hm₀r : m₀ ∈ closedBall p r :=
    isClosed_closedBall.mem_of_tendsto hmt (hmψ.mono fun _ hn => hKsub _ hn.1)
  have hm₀F : m₀ ∈ closedBall p ε := closedBall_subset_closedBall (by linarith) hm₀r
  have hm₀ε : m₀ ∈ ball p ε := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hm₀r) (by linarith))
  -- Step 4: a connected neighbourhood of `m₀` in the midset
  haveI := hmid p y₀ hpy
  obtain ⟨V, hVc, hm₀V, hVO, O', hO', hm₀O', hO'V⟩ :=
    exists_preconnected_relNhds hm₀M isOpen_ball hm₀ε
  have hVF : V ⊆ closedBall p ε := hVO.trans ball_subset_closedBall
  have hVE : V ⊆ connectedComponentIn (closedBall p ε) m₀ :=
    hVc.subset_connectedComponentIn hm₀V hVF
  have hO'ev : ∀ᶠ n in atTop, m (ψ n) ∈ O' := hmt (hO'.mem_nhds hm₀O')
  have hev : ∀ᶠ n in atTop, x (φ (ψ n)) ∈ connectedComponentIn (closedBall p ε) m₀ := by
    filter_upwards [hmψ, hO'ev] with n hn hnO
    have hmV : m (ψ n) ∈ V := hO'V ⟨hnO, hn.2⟩
    have hmE : m (ψ n) ∈ connectedComponentIn (closedBall p ε) m₀ := hVE hmV
    have hKF : connectedComponentIn (closure (ball p r)) (x (φ (ψ n))) ⊆ closedBall p ε :=
      fun z hz => closedBall_subset_closedBall (by linarith) (hKsub _ hz)
    have hUc : IsPreconnected (connectedComponentIn (closedBall p ε) m₀ ∪
        connectedComponentIn (closure (ball p r)) (x (φ (ψ n)))) :=
      isPreconnected_connectedComponentIn.union (m (ψ n)) hmE hn.1
        isPreconnected_connectedComponentIn
    have hsub := hUc.subset_connectedComponentIn
      (mem_union_left _ (mem_connectedComponentIn hm₀F))
      (union_subset (connectedComponentIn_subset _ _) hKF)
    exact hsub (mem_union_right _ (mem_connectedComponentIn (hxB _)))
  -- `E(m₀)` is closed and contains `x (φ (ψ n)) → p`, so it is `E(p)`
  have hxψ : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 p) :=
    hxt.comp (hφ.tendsto_atTop.comp hψt)
  have hpcl' : p ∈ closure (connectedComponentIn (closedBall p ε) m₀) :=
    mem_closure_of_tendsto hxψ hev
  have hEcl : closure (connectedComponentIn (closedBall p ε) m₀) ⊆
      connectedComponentIn (closedBall p ε) m₀ :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hm₀F))
      (closure_minimal (connectedComponentIn_subset _ _) isClosed_closedBall)
  have hEq : connectedComponentIn (closedBall p ε) m₀ = connectedComponentIn (closedBall p ε) p :=
    connectedComponentIn_eq (hEcl hpcl')
  obtain ⟨n, hn⟩ := hev.exists
  rw [hEq] at hn
  exact (hxs (φ (ψ n))).2 hn

/-- **Proposition 2.4, spherical case.** A nondegenerate compact metric space with spherical
midsets of dimension `n − 1`, `n ≥ 2`, is locally connected. -/
theorem locallyConnectedSpace_of_hasSphericalMidsets [CompactSpace X] [Nontrivial X] {n : ℕ}
    (hn : 2 ≤ n) (hX : HasSphericalMidsets X n) : LocallyConnectedSpace X := by
  haveI := hX.connectedSpace hn
  refine locallyConnectedSpace_of_midsets fun a b hab => ?_
  obtain ⟨φ⟩ := hX a b hab
  obtain ⟨_, _, _, ⟨c⟩⟩ := isClosedManifold_of_homeomorph_sphere hn (isClosed_midset a b) φ
  haveI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (n - 1))) (midset a b)
  first
    | infer_instance
    | exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (n - 1))) (midset a b)

/-- The former explicit hypothesis `LovelandLocallyConnected` is a theorem. -/
theorem lovelandLocallyConnected_holds : LovelandLocallyConnected.{u} := by
  intro Y _ _ n hn hY hX
  haveI := hY
  exact locallyConnectedSpace_of_hasSphericalMidsets hn hX

end SphereMidsets
