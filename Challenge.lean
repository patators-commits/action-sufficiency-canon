module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Action Sufficiency, Resource Economy, and Distributed Intelligence — Comparator Challenge

Standalone formal verification surface for `doi:10.5281/zenodo.25601139`.
-/

namespace ActionSufficiency

open scoped BigOperators Classical

/-- Monotone threshold decision tree over a linearly ordered state space `X`,
assigning a discrete action index at each leaf (Chapter 2, Theorem 26). -/
inductive MonotoneTree (X : Type) [LinearOrder X] where
  | leaf (a : ℕ)
  | fork (q : X → Bool) (hq : Monotone q) (left right : MonotoneTree X)

namespace MonotoneTree

def answer {X : Type} [LinearOrder X] : MonotoneTree X → X → ℕ
  | .leaf a, _ => a
  | .fork q _ l r, x => if q x then r.answer x else l.answer x

def depth {X : Type} [LinearOrder X] : MonotoneTree X → X → ℕ
  | .leaf _, _ => 0
  | .fork q _ l r, x => 1 + if q x then r.depth x else l.depth x

def height {X : Type} [LinearOrder X] : MonotoneTree X → ℕ
  | .leaf _ => 0
  | .fork _ _ l r => 1 + max l.height r.height

def leaves {X : Type} [LinearOrder X] : MonotoneTree X → ℕ
  | .leaf _ => 1
  | .fork _ _ l r => l.leaves + r.leaves

end MonotoneTree

/-- Inclusive binomial tail expectation of spot completion price across `n` attributes
under `d`-dimensional parity-correlated storage (Chapter 2, Theorem 27). -/
def tailPrice (n d : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), (Nat.choose k d : ℚ)) / (Nat.choose n d : ℚ)

/-- Exclusive binomial tail expectation (`tailPrice n d - 1`). -/
def tailPriceExclusive (n d : ℕ) : ℚ :=
  (∑ k ∈ Finset.range n, (Nat.choose k d : ℚ)) / (Nat.choose n d : ℚ)

/-- Offline optimal caching expenditure at query multiplicity `m`
under spot cost `2`, cache write overhead `1`, and cached read cost `1` (Theorem 12). -/
def optCacheCost (m : ℕ) : ℚ :=
  min (2 * (m : ℚ)) ((m : ℚ) + 2)

/-- Deterministic `k`-th touch caching expenditure at query multiplicity `m`. -/
def detCacheCost (k m : ℕ) : ℚ :=
  if m < k then 2 * (m : ℚ) else (m : ℚ) + (k : ℚ) + 1

/-- Two-threshold `(1/3, 2/3)` randomized caching expenditure mixing `k = 1` and `k = 2`. -/
def randCacheCost12 (m : ℕ) : ℚ :=
  (1 / 3 : ℚ) * detCacheCost 1 m + (2 / 3 : ℚ) * detCacheCost 2 m

/-- Progressive filing fee for disclosing subset `m ⊆ Fin K` with base fee `c₀`
and per-omission surcharge `κ` (Chapter 4, Theorem 29). -/
noncomputable def partialFee (K : ℕ) (c₀ κ : ℝ) (m : Finset (Fin K)) : ℝ :=
  if m = ∅ then 0 else c₀ + κ * ((K : ℝ) - 1 - (m.card : ℝ))

/-- Closed-form Trap equilibrium buyer expenditure under good mass `G`, loss `L`,
and paid inspection cost `c` (`0 < c < L`, Chapter 4, Theorem 29). -/
noncomputable def trapCost (G L c : ℝ) : ℝ :=
  G * L * c / (L - c)

/-- Paid-inspection buyer equilibrium support across finite message pools `ι`
with total good-state mass at least `G`, inspection cost `c`, and loss cap `L` (Theorem 29). -/
structure BuyerSupport (ι : Type) [Fintype ι] (G L c : ℝ) where
  good : ι → ℝ
  bad : ι → ℝ
  bill : ι → ℝ
  extra : ι → ℝ
  good_nonneg : ∀ i, 0 ≤ good i
  bad_nonneg : ∀ i, 0 ≤ bad i
  extra_nonneg : ∀ i, 0 ≤ extra i
  massA : G ≤ ∑ i, good i
  searchCost : ∀ i, c * (good i + bad i) + extra i ≤ bill i
  acceptOption : ∀ i, bill i ≤ L * bad i

/-- Binary query tree over test index set `I` for sufficiency-tree synthesis (Chapter 5, Theorem 30B). -/
inductive BoolTree (I : Type) where
  | leaf (answer : Bool)
  | ask (test : I) (no yes : BoolTree I)

def treeOut {I : Type} (a : I → Bool) : BoolTree I → Bool
  | .leaf b => b
  | .ask i l r => if a i then treeOut a r else treeOut a l

def treeDepth {I : Type} (a : I → Bool) : BoolTree I → ℕ
  | .leaf _ => 0
  | .ask i l r => (if a i then treeDepth a r else treeDepth a l) + 1

def zeroAnswer (I : Type) : I → Bool := fun _ => false

def activeState {I : Type} {m : ℕ} (f : I → Fin m → Bool) (x : Fin m) : I → Bool :=
  fun i => f i x

def CorrectTree {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) : Prop :=
  treeOut (zeroAnswer I) t = false ∧ ∀ x : Fin m, treeOut (activeState f x) t = true

def IsSetCover {I : Type} {m : ℕ} (f : I → Fin m → Bool) (l : List I) : Prop :=
  ∀ x : Fin m, ∃ i ∈ l, f i x = true

def IsOptSetCover {I : Type} {m : ℕ} (f : I → Fin m → Bool) (l : List I) : Prop :=
  IsSetCover f l ∧ ∀ l', IsSetCover f l' → l.length ≤ l'.length

def WorstDepthBudget {I : Type} {m : ℕ} (f : I → Fin m → Bool) (n : ℕ) : Prop :=
  ∃ t : BoolTree I, CorrectTree f t ∧
    treeDepth (zeroAnswer I) t ≤ n ∧ ∀ x : Fin m, treeDepth (activeState f x) t ≤ n

noncomputable def priorDelta (m : ℕ) : ℝ :=
  1 / (2 * ((m : ℝ) + 1))

def treeScore {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) : ℕ :=
  (2 * m + 1) * m * treeDepth (zeroAnswer I) t + ∑ x : Fin m, treeDepth (activeState f x) t

noncomputable def expectedTreeCost {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) : ℝ :=
  if m = 0 then (treeDepth (zeroAnswer I) t : ℝ)
  else (treeScore f t : ℝ) / (2 * ((m : ℝ) + 1) * (m : ℝ))

def IsOptExpectedTree {I : Type} {m : ℕ} (f : I → Fin m → Bool) (t : BoolTree I) : Prop :=
  CorrectTree f t ∧ ∀ s : BoolTree I, CorrectTree f s → expectedTreeCost f t ≤ expectedTreeCost f s

/-- Cumulative multi-turn transcript re-ingestion context expenditure across `T` turns
with per-turn transcript growth `D` (Chapter 7, §7.3). -/
noncomputable def fullContextTax (T : ℕ) (D : ℝ) : ℝ :=
  (T : ℝ) * ((T : ℝ) + 1) / 2 * D

/-- Quadratic multi-turn interaction tail eliminated at single-turn quarantine `T = 1`. -/
noncomputable def interactionTailTax (T : ℕ) (D : ℝ) : ℝ :=
  (T : ℝ) * ((T : ℝ) - 1) / 2 * D

/-- **Action-Run Compression and Minimax Height Floor for Monotone Sufficiency Trees**
(Monograph `doi:10.5281/zenodo.25601139`, Chapter 2, Theorem 26):
(1) Any `n`-element monotone sequence `f : ℕ → X` with pairwise distinct adjacent safe actions
forces `n ≤ 2 ^ T.height` for every monotone threshold tree `T : MonotoneTree X`; and
(2) On any finite linearly ordered state space `X`, any monotone surjective run projection
`run : X → R` onto a linearly ordered run space `R` admits a compressed run-level tree
`U : MonotoneTree R` preserving all action labels, pointwise dominating query depth, and
dominating expected query cost under every nonnegative prior `p : X → ℝ`. -/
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
  sorry

/-- **Epistemic Liquidity Hyperbola and Minimax Second-Touch Caching**
(Monograph `doi:10.5281/zenodo.25601139`, Chapter 2, Theorems 12 and 27):
(1) For all dimensions `1 ≤ d ≤ n`, the exact binomial spot completion expectation equals
`tailPrice n d = (n + 1) / (d + 1)` (with exclusive form `(n - d) / (d + 1)`), establishing
the `(n + 1) / 2` liquidity ratio between narrow (`d = 1`) and parity-linked (`d = n`) forms; and
(2) Deterministic second-touch caching (`k* = 2`) achieves the tight competitive ratio `5 / 4`
across all `m ≥ 1`, strictly outperforming `k = 1` (`3 / 2`) and every `k ≥ 3`, while the
`(1/3, 2/3)` randomized two-threshold policy achieves `7 / 6 < 5 / 4` for all `m ≥ 1`. -/
theorem epistemic_liquidity_hyperbola_and_second_touch_caching :
    (∀ n d : ℕ, 1 ≤ d → d ≤ n →
      tailPrice n d = ((n : ℚ) + 1) / ((d : ℚ) + 1) ∧
      tailPriceExclusive n d = ((n : ℚ) - (d : ℚ)) / ((d : ℚ) + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → detCacheCost 2 m ≤ (5 / 4 : ℚ) * optCacheCost m) ∧
    detCacheCost 2 2 = (5 / 4 : ℚ) * optCacheCost 2 ∧
    detCacheCost 1 1 / optCacheCost 1 = (3 / 2 : ℚ) ∧
    (∀ k : ℕ, 3 ≤ k → (5 / 4 : ℚ) < detCacheCost k k / optCacheCost k) ∧
    (∀ m : ℕ, 1 ≤ m → randCacheCost12 m ≤ (7 / 6 : ℚ) * optCacheCost m ∧ (7 / 6 : ℚ) < 5 / 4) := by
  sorry

/-- **Global Buyer-Cost Optimality of the Trap Equilibrium and Progressive Missing-Certificate Surcharge**
(Monograph `doi:10.5281/zenodo.25601139`, Chapter 4, Theorem 29):
(1) Across every finite message-pool support `BuyerSupport ι G L c` (`0 < c < L`), aggregate
buyer expenditure `∑ i, s.bill i` is universally bounded below by `trapCost G L c = G L c / (L - c)`,
with strict inequality whenever any pool carries positive slack `0 < s.extra i` (and exact
attainment on a non-vacuous equilibrium witness); and
(2) Any positive progressive surcharge `κ > 0` strictly raises the filing fee of every non-empty
incomplete certificate bundle `m ⊂ Fin K` (`m.card + 1 < K`) above the flat baseline `c₀`. -/
theorem verifiable_disclosure_trap_optimality_and_progressive_surcharge :
    (∀ {ι : Type} [Fintype ι] {G L c : ℝ} (s : BuyerSupport ι G L c),
      0 < c → c < L →
      trapCost G L c ≤ ∑ i, s.bill i ∧
      ((∃ i, 0 < s.extra i) → trapCost G L c < ∑ i, s.bill i)) ∧
    (∃ s : BuyerSupport (Fin 1) (1 / 20) 100 1,
      trapCost (1 / 20) 100 1 = ∑ i, s.bill i) ∧
    (∀ {K : ℕ} (m : Finset (Fin K)) (c₀ κ : ℝ),
      m ≠ ∅ → m.card + 1 < K → 0 < κ → c₀ < partialFee K c₀ κ m) := by
  sorry

/-- **Exact Set-Cover Reduction for Sufficiency-Tree Synthesis, Quarantine Context-Tax Annihilation,
and Zero-Blind-Kernel Black-Box Sufficiency**
(Monograph `doi:10.5281/zenodo.25601139`, Chapter 5 Theorem 30B and Chapter 7 §7.3–§7.4):
(1) For every test matrix `f : I → Fin m → Bool`, any optimal set cover `IsOptSetCover f l`
characterizes the exact minimum of worst-case sufficiency-tree depth (`IsLeast {n | WorstDepthBudget f n} l.length`)
and sandwiches every expected-cost-optimal tree within `(1 - priorDelta m) * l.length ≤ expectedTreeCost f t ≤ l.length` (`0 < m`);
(2) Multi-turn reviewer context expenditure decomposes into linear base cost plus quadratic
interaction tail `(T : ℝ) * D + interactionTailTax T D`, and single-turn quarantine (`T = 1`)
annihilates `interactionTailTax 1 D = 0`; and
(3) Under any zero-blind-kernel deterministic acceptor (`∀ x w, Acceptor x w = true ↔ Valid x w`),
output acceptance guarantees validity across all latent black-box trajectories `z : Z` and
forces zero invalid probability mass across every joint latent-output distribution supported on
accepted witnesses. -/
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
  sorry

end ActionSufficiency
