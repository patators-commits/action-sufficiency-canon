module

public import ActionSufficiency.Defs
public import ActionSufficiency.Part1
public import ActionSufficiency.Part2
public import ActionSufficiency.Conjectures
public import ActionSufficiency.CanonDefs
public import ActionSufficiency.CanonProofs
public import ActionSufficiency.AuditRepProofs

@[expose] public section

namespace ActionSufficiency

open scoped BigOperators Classical

/-! ### 1. Structural Isomorphisms to Compiled Canon Proof Modules -/

private def toPart1Tree {X : Type} [LinearOrder X] : MonotoneTree X → Part1.T26.Tree X
  | .leaf a => .leaf a
  | .fork q hq l r => .fork q hq (toPart1Tree l) (toPart1Tree r)

private def ofPart1Tree {X : Type} [LinearOrder X] : Part1.T26.Tree X → MonotoneTree X
  | .leaf a => .leaf a
  | .fork q hq l r => .fork q hq (ofPart1Tree l) (ofPart1Tree r)

private lemma toPart1Tree_answer {X : Type} [LinearOrder X] (T : MonotoneTree X) (x : X) :
    (toPart1Tree T).answer x = T.answer x := by
  induction T with
  | leaf a => rfl
  | fork q hq l r ihl ihr => simp [toPart1Tree, Part1.T26.Tree.answer, MonotoneTree.answer, ihl, ihr]

private lemma toPart1Tree_depth {X : Type} [LinearOrder X] (T : MonotoneTree X) (x : X) :
    (toPart1Tree T).depth x = T.depth x := by
  induction T with
  | leaf a => rfl
  | fork q hq l r ihl ihr => simp [toPart1Tree, Part1.T26.Tree.depth, MonotoneTree.depth, ihl, ihr]

private lemma toPart1Tree_height {X : Type} [LinearOrder X] (T : MonotoneTree X) :
    (toPart1Tree T).height = T.height := by
  induction T with
  | leaf a => rfl
  | fork q hq l r ihl ihr => simp [toPart1Tree, Part1.T26.Tree.height, MonotoneTree.height, ihl, ihr]

private lemma ofPart1Tree_answer {X : Type} [LinearOrder X] (U : Part1.T26.Tree X) (x : X) :
    (ofPart1Tree U).answer x = U.answer x := by
  induction U with
  | leaf a => rfl
  | fork q hq l r ihl ihr => simp [ofPart1Tree, Part1.T26.Tree.answer, MonotoneTree.answer, ihl, ihr]

private lemma ofPart1Tree_depth {X : Type} [LinearOrder X] (U : Part1.T26.Tree X) (x : X) :
    (ofPart1Tree U).depth x = U.depth x := by
  induction U with
  | leaf a => rfl
  | fork q hq l r ihl ihr => simp [ofPart1Tree, Part1.T26.Tree.depth, MonotoneTree.depth, ihl, ihr]

private def toPart2Buyer {ι : Type} [Fintype ι] {G L c : ℝ}
    (s : BuyerSupport ι G L c) : Part2.T29.BuyerSupport ι G L c where
  good := s.good
  bad := s.bad
  bill := s.bill
  extra := s.extra
  good_nonneg := s.good_nonneg
  bad_nonneg := s.bad_nonneg
  extra_nonneg := s.extra_nonneg
  massA := s.massA
  searchCost := s.searchCost
  acceptOption := s.acceptOption

private def ofPart2Buyer {ι : Type} [Fintype ι] {G L c : ℝ}
    (s : Part2.T29.BuyerSupport ι G L c) : BuyerSupport ι G L c where
  good := s.good
  bad := s.bad
  bill := s.bill
  extra := s.extra
  good_nonneg := s.good_nonneg
  bad_nonneg := s.bad_nonneg
  extra_nonneg := s.extra_nonneg
  massA := s.massA
  searchCost := s.searchCost
  acceptOption := s.acceptOption

private def toPart2BoolTree {I : Type} : BoolTree I → Part2.T30B.Tree I
  | .leaf b => .leaf b
  | .ask i l r => .ask i (toPart2BoolTree l) (toPart2BoolTree r)

private def ofPart2BoolTree {I : Type} : Part2.T30B.Tree I → BoolTree I
  | .leaf b => .leaf b
  | .ask i l r => .ask i (ofPart2BoolTree l) (ofPart2BoolTree r)

private lemma toPart2BoolTree_out {I : Type} (a : I → Bool) (t : BoolTree I) :
    Part2.T30B.out a (toPart2BoolTree t) = treeOut a t := by
  induction t with
  | leaf b => rfl
  | ask i l r ihl ihr => simp [toPart2BoolTree, Part2.T30B.out, treeOut, ihl, ihr]

private lemma toPart2BoolTree_depth {I : Type} (a : I → Bool) (t : BoolTree I) :
    Part2.T30B.depth a (toPart2BoolTree t) = treeDepth a t := by
  induction t with
  | leaf b => rfl
  | ask i l r ihl ihr => simp [toPart2BoolTree, Part2.T30B.depth, treeDepth, ihl, ihr]

private lemma ofPart2BoolTree_out {I : Type} (a : I → Bool) (t : Part2.T30B.Tree I) :
    treeOut a (ofPart2BoolTree t) = Part2.T30B.out a t := by
  induction t with
  | leaf b => rfl
  | ask i l r ihl ihr => simp [ofPart2BoolTree, Part2.T30B.out, treeOut, ihl, ihr]

private lemma ofPart2BoolTree_depth {I : Type} (a : I → Bool) (t : Part2.T30B.Tree I) :
    treeDepth a (ofPart2BoolTree t) = Part2.T30B.depth a t := by
  induction t with
  | leaf b => rfl
  | ask i l r ihl ihr => simp [ofPart2BoolTree, Part2.T30B.depth, treeDepth, ihl, ihr]

private lemma toPart2_correct {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) :
    Part2.T30B.Correct f (toPart2BoolTree t) ↔ CorrectTree f t := by
  unfold Part2.T30B.Correct CorrectTree Part2.T30B.zeroAnswer zeroAnswer Part2.T30B.state activeState
  simp [toPart2BoolTree_out]

private lemma ofPart2_correct {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : Part2.T30B.Tree I) :
    CorrectTree f (ofPart2BoolTree t) ↔ Part2.T30B.Correct f t := by
  unfold Part2.T30B.Correct CorrectTree Part2.T30B.zeroAnswer zeroAnswer Part2.T30B.state activeState
  simp [ofPart2BoolTree_out]

private lemma toPart2_expected {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) :
    Part2.T30B.expected f (toPart2BoolTree t) = expectedTreeCost f t := by
  unfold Part2.T30B.expected expectedTreeCost Part2.T30B.score treeScore
    Part2.T30B.zeroAnswer zeroAnswer Part2.T30B.state activeState
  simp [toPart2BoolTree_depth]

private lemma ofPart2_expected {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : Part2.T30B.Tree I) :
    expectedTreeCost f (ofPart2BoolTree t) = Part2.T30B.expected f t := by
  unfold Part2.T30B.expected expectedTreeCost Part2.T30B.score treeScore
    Part2.T30B.zeroAnswer zeroAnswer Part2.T30B.state activeState
  simp [ofPart2BoolTree_depth]

private lemma worstBudget_iff {I : Type} {m : ℕ} (f : I → Fin m → Bool) (n : ℕ) :
    WorstDepthBudget f n ↔ Part2.T30B.WorstBudget f n := by
  constructor
  · rintro ⟨t, hc, hz, hx⟩
    refine ⟨toPart2BoolTree t, (toPart2_correct f t).mpr hc, ?_, ?_⟩
    · change Part2.T30B.depth (zeroAnswer I) (toPart2BoolTree t) ≤ n
      rw [toPart2BoolTree_depth]
      exact hz
    · intro x
      change Part2.T30B.depth (activeState f x) (toPart2BoolTree t) ≤ n
      rw [toPart2BoolTree_depth]
      exact hx x
  · rintro ⟨t, hc, hz, hx⟩
    refine ⟨ofPart2BoolTree t, (ofPart2_correct f t).mpr hc, ?_, ?_⟩
    · rw [ofPart2BoolTree_depth]
      exact hz
    · intro x
      rw [ofPart2BoolTree_depth]
      exact hx x

/-! ### 2. Proofs of the Four Flagship Monograph Theorems -/

theorem monotone_tree_run_compression_and_minimax_floor :
    (∀ {X : Type} [LinearOrder X] (T : MonotoneTree X) (f : ℕ → X) (n : ℕ),
      (∀ i, i + 1 < n → f i ≤ f (i + 1) ∧ T.answer (f i) ≠ T.answer (f (i + 1))) →
      n ≤ 2 ^ T.height) ∧
    (∀ {X R : Type} [LinearOrder X] [Fintype X] [LinearOrder R]
      (T : MonotoneTree X) (run : X → R),
      Monotone run → Function.Surjective run →
      ∀ (label : R → ℕ), (∀ x, T.answer x = label (run x)) →
      ∃ U : MonotoneTree R,
        (∀ k, U.answer k = label k) ∧
        (∀ x, U.depth (run x) ≤ T.depth x) ∧
        (∀ p : X → ℝ, (∀ x, 0 ≤ p x) →
          (∑ x, p x * (U.depth (run x) : ℝ)) ≤ ∑ x, p x * (T.depth x : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro X _ T f n hs
    have hs' : ∀ i, i + 1 < n →
        f i ≤ f (i + 1) ∧ (toPart1Tree T).answer (f i) ≠ (toPart1Tree T).answer (f (i + 1)) := by
      intro i hi
      rw [toPart1Tree_answer, toPart1Tree_answer]
      exact hs i hi
    have hb := Part1.T26.Tree.run_lower_bound (toPart1Tree T) f n hs'
    simpa [toPart1Tree_height] using hb
  · intro X R _ _ _ T run hr hsurj label hsafe
    have hsafe' : ∀ x, (toPart1Tree T).answer x = label (run x) := by
      intro x
      rw [toPart1Tree_answer]
      exact hsafe x
    obtain ⟨U₀, hU_ans, hU_dep⟩ :=
      Part1.T26.compress (toPart1Tree T) run hr hsurj label hsafe'
    refine ⟨ofPart1Tree U₀, ?_, ?_, ?_⟩
    · intro k
      rw [ofPart1Tree_answer]
      exact hU_ans k
    · intro x
      rw [ofPart1Tree_depth, ← toPart1Tree_depth]
      exact hU_dep x
    · intro p hp
      have hm := Part1.T26.compressed_mean_le (toPart1Tree T) U₀ run p hp hU_dep
      simpa [ofPart1Tree_depth, toPart1Tree_depth] using hm

theorem epistemic_liquidity_hyperbola_and_second_touch_caching :
    (∀ n d : ℕ, 1 ≤ d → d ≤ n →
      tailPrice n d = ((n : ℚ) + 1) / ((d : ℚ) + 1) ∧
      tailPriceExclusive n d = ((n : ℚ) - (d : ℚ)) / ((d : ℚ) + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → detCacheCost 2 m ≤ (5 / 4 : ℚ) * optCacheCost m) ∧
    detCacheCost 2 2 = (5 / 4 : ℚ) * optCacheCost 2 ∧
    detCacheCost 1 1 / optCacheCost 1 = (3 / 2 : ℚ) ∧
    (∀ k : ℕ, 3 ≤ k → (5 / 4 : ℚ) < detCacheCost k k / optCacheCost k) ∧
    (∀ m : ℕ, 1 ≤ m → randCacheCost12 m ≤ (7 / 6 : ℚ) * optCacheCost m ∧ (7 / 6 : ℚ) < 5 / 4) := by
  refine ⟨?_, ?_, Part1.T27.seen_once_k2_tight, Part1.T27.det_k1_worse.1,
    Part1.T27.det_k_ge_3_worse, Part1.T27.rand_cache_beats_det⟩
  · intro n d hd hdn
    exact ⟨Part1.T27.spot_hyperbola n d hd hdn, Part1.T27.spot_hyperbola_exclusive n d hd hdn⟩
  · intro m hm
    exact Part1.T27.seen_once_k2_cr m hm

theorem verifiable_disclosure_trap_optimality_and_progressive_surcharge :
    (∀ {ι : Type} [Fintype ι] {G L c : ℝ} (s : BuyerSupport ι G L c),
      0 < c → c < L →
      trapCost G L c ≤ ∑ i, s.bill i ∧
      ((∃ i, 0 < s.extra i) → trapCost G L c < ∑ i, s.bill i)) ∧
    (∃ s : BuyerSupport (Fin 1) (1 / 20) 100 1,
      trapCost (1 / 20) 100 1 = ∑ i, s.bill i) ∧
    (∀ {K : ℕ} (m : Finset (Fin K)) (c₀ κ : ℝ),
      m ≠ ∅ → m.card + 1 < K → 0 < κ → c₀ < partialFee K c₀ κ m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ G L c s hc hLc
    refine ⟨Part2.T29.trap_lower_bound (toPart2Buyer s) hc hLc, ?_⟩
    intro hex
    exact Part2.T29.trap_strict_lower_bound (toPart2Buyer s) hc hLc hex
  · refine ⟨ofPart2Buyer Part2.T29.canonicalSupport, ?_⟩
    unfold trapCost ofPart2Buyer Part2.T29.canonicalSupport
    norm_num
  · intro K m c₀ κ hne hsize hk
    exact Part2.T29.positive_surcharge m c₀ κ hne hsize hk

theorem sufficiency_tree_synthesis_set_cover_and_black_box_quarantine :
    (∀ {I : Type} {m : ℕ} (f : I → Fin m → Bool) (l : List I),
      IsOptSetCover f l →
      IsLeast {n : ℕ | WorstDepthBudget f n} l.length ∧
      (0 < m → ∀ t : BoolTree I, IsOptExpectedTree f t →
        (1 - priorDelta m) * (l.length : ℝ) ≤ expectedTreeCost f t ∧
        expectedTreeCost f t ≤ (l.length : ℝ))) ∧
    (∀ (T : ℕ) (D : ℝ),
      (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * D) = (T : ℝ) * D + interactionTailTax T D ∧
      interactionTailTax 1 D = 0 ∧
      fullContextTax 1 D = D) ∧
    (∀ {X W Z : Type} [Fintype Z] [Fintype W]
      (Valid : X → W → Prop) [∀ x w, Decidable (Valid x w)]
      (Acceptor : X → W → Bool),
      (∀ x w, Acceptor x w = true ↔ Valid x w) →
      ∀ (x : X) (gen : Z → W) (P : Z × W → ℝ),
        (∀ z : Z, Acceptor x (gen z) = true → Valid x (gen z)) ∧
        ((∀ z w, Acceptor x w = false → P (z, w) = 0) →
          (∑ z : Z, ∑ w : W, if ¬ Valid x w then P (z, w) else 0) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I m f l hopt
    have hopt' : Part2.T30B.OptCover f l := hopt
    refine ⟨?_, ?_⟩
    · have hmin := Part2.T30B.minimax_reduction f l hopt'
      have hset : {n : ℕ | WorstDepthBudget f n} = {n : ℕ | Part2.T30B.WorstBudget f n} := by
        ext n
        exact worstBudget_iff f n
      simpa [hset] using hmin
    · intro hm t ht
      have ht' : Part2.T30B.OptExpected f (toPart2BoolTree t) := by
        refine ⟨(toPart2_correct f t).mpr ht.1, ?_⟩
        intro s hs
        rw [toPart2_expected, ← ofPart2_expected f s]
        exact ht.2 (ofPart2BoolTree s) ((ofPart2_correct f s).mpr hs)
      have hred := Part2.T30B.expected_reduction f l hopt' (toPart2BoolTree t) ht' hm
      simpa [priorDelta, Part2.T30B.delta, toPart2_expected] using hred
  · intro T D
    refine ⟨?_, Part2.Ch7.one_turn_inter D, Part2.Ch7.one_turn_full D⟩
    calc
      (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * D) = Part2.Ch7.fullTax T D :=
        Part2.Ch7.full_sum T D
      _ = (T : ℝ) * D + Part2.Ch7.interTax T D :=
        Part2.Ch7.decomposition T D
      _ = (T : ℝ) * D + interactionTailTax T D := rfl
  · intro X W Z _ _ Valid _ Acceptor hzero x gen P
    refine ⟨fun z hacc => (hzero x (gen z)).mp hacc, ?_⟩
    intro hsupp
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro w _
    by_cases hnv : ¬ Valid x w
    · simp only [hnv, ↓reduceIte]
      cases hacc : Acceptor x w with
      | false => exact hsupp z w hacc
      | true => exact False.elim (hnv ((hzero x w).mp hacc))
    · simp only [hnv, ↓reduceIte]

end ActionSufficiency
