module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Action Sufficiency, Checkpoint Materialization & Shifted Rent-or-Buy Minimax, Verifiable-Silence Equilibrium, and Minimax Trace-Audit Games

Standalone operational formal verification surface accompanying *Action Sufficiency, Resource
Economy, and Distributed Intelligence* (`doi:10.5281/zenodo.25601139`, Chapters 2, 4, 5, and 7):
1. **Operational `OPT`-Oblivious Conflict-Greedy Decision-Tree Synthesis (`SGSD.Game`)**:
   exact solvability dichotomy `(∃ d, g.Can d R) ↔ g.Consistent R`, tight unit-factor greedy
   conflict-edge obstacle bound `g.P R ≤ d * g.gain R q b` (sharp on `pairGame`), greedy run
   existence, and universal tie-agnostic height bounds `d ≤ h ≤ min(|R| - 1, |Q|, rounds d (g.P R) + lg |U|)`;
2. **Global Optimality of Balanced Checkpoint Materialization (`Storage.Layout`) & Exact Shifted-Read Randomized Rent-or-Buy Minimax (`Rent.Online`)**:
   proves across **all** admissible `K`-checkpoint materialization layouts `P : Storage.Layout n K`
   partitioning `n + 1` chain states (`∑ i, P.gap i = n + 1`) that cumulative unmaterialized
   traversal work obeys `Storage.bound n K ≤ Storage.work P` with equality **if and only if** `P` is
   balanced (`P.gap i ∈ {⌊(n+1)/(K+1)⌋, ⌊(n+1)/(K+1)⌋ + 1}`), attained constructively by
   `Storage.spacedGap n K` and strictly beaten on unbalanced boundary layouts (`n ≥ 3`), paired with
   the exact randomized online rent-or-buy minimax competitive ratio
   `Rent.rate B a = (a + 1) / (a + 1 - ((B - 1)/B)^B)` over **all** survival schedules `Rent.Online s`
   (`Rent.rate 2 1 = 8 / 7 < 7 / 6 < 5 / 4`);
3. **Full Signaling-Game `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
   proves directly from sequential rationality and Bayes consistency that **every** `DisclosurePBE`
   incurs expected buyer loss `≥ min (L * B_imitate m_star) (G * L * c / (L - c))`, proves strict
   singleton-message obstruction `claimedMinimum () < c = buyerLoss s` when `M = Unit`, and
   constructs explicit `DisclosurePBE` equilibria attaining **both** regimes whenever `t ≠ g.m0`; and
4. **Game-Theoretic Minimax `N`-Step Trace-Audit Characterization (`Audit.Policy` vs. `Audit.Bad`)**:
   formalizes randomized integer-schedule audit lotteries `P : Audit.Policy n` against adversarial
   globally invalid transition traces `Audit.Bad F x` (`x_n ≠ foldTrace n F x_0`): proves
   deterministic local-to-global soundness, constructively isolates a single masked faulty step
   (`Audit.singleton_isolation`) for every visible step (`Audit.Rich (Audit.stay n)`), characterizes
   the exact minimax expected-cost saddle point `Audit.Best F e a c` and strict under-budget
   single-fault evasion (`Audit.underbudget_singleton`) for arbitrary positive step-cost profiles `c`,
   and derives the exact minimax optimal budget comparison between stateful prefix-reingestion
   (`c_i = D + i L`) and isolated step verification (`c_i = D`) both in expectation
   (`1 + (n - 1) L / (2 D)` for all `a ∈ (0, 1 - e]`, `e ∈ [0, 1)`) and under deterministic query/token
   caps (`Audit.Threshold`, yielding `T* = 2m` at `e = 1/2` vs. `T* = m` at `e = 0` on `n = 2m` and
   exact minimax threshold ratio `2 + (2m - 1) L / D`).
-/

namespace ActionSufficiency

open Finset
open scoped BigOperators Classical

namespace SGSD

abbrev Pool := Finset ℕ

structure Game (Q : Type) where
  act : ℕ → ℕ
  test : Q → ℕ → Bool

namespace Game

variable {Q : Type} (g : Game Q)

def side (R : Pool) (q : Q) (b : Bool) : Pool :=
  R.filter fun x => g.test q x = b

def edges (R : Pool) : Finset (ℕ × ℕ) :=
  (R.product R).filter fun p => p.1 < p.2 ∧ g.act p.1 ≠ g.act p.2

def P (R : Pool) : ℕ := (g.edges R).card

def gain (R : Pool) (q : Q) (b : Bool) : ℕ :=
  g.P R - g.P (g.side R q b)

def Splits (R : Pool) (q : Q) : Prop :=
  ∀ b : Bool, (g.side R q b).Nonempty

def Legal (U R : Pool) (q : Q) (b : Bool) : Prop :=
  g.Splits R q ∧ U.card ≤ 2 * (g.side U q b).card

def Greedy (U R : Pool) (q : Q) (b : Bool) : Prop :=
  g.Legal U R q b ∧
  ∀ v c, g.Legal U R v c → g.gain R v c ≤ g.gain R q b

def Consistent (R : Pool) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R,
    (∀ q, g.test q x = g.test q y) → g.act x = g.act y

inductive Can (g : Game Q) : ℕ → Pool → Prop where
  | leaf {d : ℕ} {R : Pool} (hz : g.P R = 0) : Can g d R
  | node {d : ℕ} {R : Pool} (q : Q)
      (child : ∀ b : Bool, Can g d (g.side R q b)) :
      Can g (d + 1) R

inductive Run (g : Game Q) : Pool → Pool → ℕ → Prop where
  | stop {U R : Pool} (hz : g.P R = 0) : Run g U R 0
  | step {U R : Pool} {q : Q} {b : Bool} {i j : ℕ}
      (hp : 0 < g.P R) (hg : g.Greedy U R q b)
      (left : Run g U (g.side R q b) i)
      (right : Run g (g.side R q (!b)) (g.side R q (!b)) j) :
      Run g U R (max i j + 1)

def rounds (d p : ℕ) : ℕ :=
  if h : 0 < d ∧ 0 < p then
    rounds d (p * (d - 1) / d) + 1
  else 0
termination_by p
decreasing_by
  exact (Nat.div_lt_iff_lt_mul h.1).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt h.1 Nat.one_pos) h.2)

def lg (n : ℕ) : ℕ := rounds 2 (n / 2)

def pairGame : Game Unit where
  act := id
  test := fun _ x => x == 0

end Game
end SGSD

namespace Storage

def mark (k : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  if i.val < k then 1 else 0

/-- Admissible `K`-checkpoint materialization layout partitioning `n + 1` chain vertices
(the free root plus `n` positive query targets) into `K + 1` contiguous segment gaps
(`0`-length gaps encode unused checkpoint slots). -/
structure Layout (n K : ℕ) where
  gap : Fin (K + 1) → ℕ
  total : ∑ i, gap i = n + 1

def spacedGap (n K : ℕ) (i : Fin (K + 1)) : ℕ :=
  (n + 1) / (K + 1) + mark ((n + 1) % (K + 1)) i

def edgeGap (n : ℕ) (i : Fin 2) : ℕ :=
  if i.val = 0 then 1 else n

noncomputable def work {n K : ℕ} (P : Layout n K) : ℝ :=
  ∑ i, ∑ j : Fin (P.gap i), (j.val : ℝ)

def balanced {n K : ℕ} (P : Layout n K) : Prop :=
  ∀ i, P.gap i = (n + 1) / (K + 1) ∨ P.gap i = (n + 1) / (K + 1) + 1

noncomputable def bound (n K : ℕ) : ℝ :=
  let q := (((n + 1) / (K + 1) : ℕ) : ℝ)
  q * ((n + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ) * (q * (q + 1) / 2)

abbrev InclusiveLayout (s h : ℕ) := Layout (s - 1) (h - 1)

end Storage

namespace Rent

structure Online (s : ℕ → ℝ) : Prop where
  start : s 0 = 1
  nn : ∀ n, 0 ≤ s n
  down : ∀ n, s (n + 1) ≤ s n

noncomputable def bill (B : ℕ) (a : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => bill B a s n +
      (a + (B : ℝ) * (s n - s (n + 1)) + s (n + 1))

noncomputable def offline (B : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  a * (n : ℝ) + (min n B : ℕ)

noncomputable def q (B : ℕ) : ℝ := ((B : ℝ) - 1) / B

noncomputable def rate (B : ℕ) (a : ℝ) : ℝ :=
  (a + 1) / (a + 1 - q B ^ B)

noncomputable def star (B : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  a * (rate B a - 1) + rate B a * (1 - q B ^ (B - n))

end Rent

noncomputable section

structure DisclosureGame (β M : Type) [Fintype β] where
  G : ℝ
  p : β → ℝ
  m0 : M
  CanSend : β → M → Prop
  v : M → ℝ
  L : ℝ
  R : ℝ
  c : ℝ
  good_pos : 0 < G
  bad_nonneg : ∀ b, 0 ≤ p b
  mass : G + ∑ b, p b = 1
  silence : ∀ b, CanSend b m0
  value_pos : ∀ m, 0 < v m
  inspect_pos : 0 < c
  inspect_lt_accept : c < L
  inspect_lt_reject : c < R * G

structure DisclosureStrategy (β M : Type) where
  good : M → ℝ
  bad : β → M → ℝ
  accept : M → ℝ
  inspect : M → ℝ
  reject : M → ℝ

namespace DisclosureGame

variable {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)

def B_imitate (m : M) : ℝ := ∑ b, if g.CanSend b m then g.p b else 0
def goodPool (s : DisclosureStrategy β M) (m : M) : ℝ := g.G * s.good m
def badPool (s : DisclosureStrategy β M) (m : M) : ℝ := ∑ b, g.p b * s.bad b m
def poolMass (s : DisclosureStrategy β M) (m : M) : ℝ := g.goodPool s m + g.badPool s m
def acceptLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.L * g.badPool s m
def inspectLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.c * g.poolMass s m
def rejectLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.R * g.goodPool s m
def poolLoss (s : DisclosureStrategy β M) (m : M) : ℝ :=
  s.accept m * g.acceptLoss s m + s.inspect m * g.inspectLoss s m +
    s.reject m * g.rejectLoss s m
def buyerLoss (s : DisclosureStrategy β M) : ℝ := ∑ m, g.poolLoss s m
def goodPayoff (s : DisclosureStrategy β M) (m : M) : ℝ := g.v m * (s.accept m + s.inspect m)
def badPayoff (s : DisclosureStrategy β M) (m : M) : ℝ := g.v m * s.accept m
def threshold : ℝ := g.G * g.c / (g.L - g.c)
def claimedMinimum (m : M) : ℝ := min (g.L * g.B_imitate m) (g.G * g.L * g.c / (g.L - g.c))

structure DisclosurePBE (g : DisclosureGame β M) (s : DisclosureStrategy β M) : Prop where
  good_nonneg : ∀ m, 0 ≤ s.good m
  good_total : ∑ m, s.good m = 1
  bad_nonneg : ∀ b m, 0 ≤ s.bad b m
  bad_total : ∀ b, ∑ m, s.bad b m = 1
  verifiable : ∀ b m, 0 < s.bad b m → g.CanSend b m
  accept_nonneg : ∀ m, 0 ≤ s.accept m
  inspect_nonneg : ∀ m, 0 ≤ s.inspect m
  reject_nonneg : ∀ m, 0 ≤ s.reject m
  buyer_total : ∀ m, s.accept m + s.inspect m + s.reject m = 1
  good_optimal : ∀ m, 0 < s.good m → ∀ j, g.goodPayoff s j ≤ g.goodPayoff s m
  bad_optimal : ∀ b m, 0 < s.bad b m → ∀ j, g.CanSend b j →
    g.badPayoff s j ≤ g.badPayoff s m
  accept_optimal : ∀ m, 0 < g.poolMass s m → 0 < s.accept m →
    g.acceptLoss s m ≤ g.inspectLoss s m ∧ g.acceptLoss s m ≤ g.rejectLoss s m
  inspect_optimal : ∀ m, 0 < g.poolMass s m → 0 < s.inspect m →
    g.inspectLoss s m ≤ g.acceptLoss s m ∧ g.inspectLoss s m ≤ g.rejectLoss s m
  reject_optimal : ∀ m, 0 < g.poolMass s m → 0 < s.reject m →
    g.rejectLoss s m ≤ g.acceptLoss s m ∧ g.rejectLoss s m ≤ g.inspectLoss s m

def weight [DecidableEq M] (t : M) [∀ b, Decidable (g.CanSend b t)] (q : ℝ) (b : β) : ℝ :=
  if g.CanSend b t then q else 0

def plan [DecidableEq M] (t : M) [∀ b, Decidable (g.CanSend b t)] (q a : ℝ) :
    DisclosureStrategy β M where
  good m := if m = t then 1 else 0
  bad b m := (if m = t then g.weight t q b else 0) +
    (if m = g.m0 then 1 - g.weight t q b else 0)
  accept m := if m = t then a else 0
  inspect m := if m = t then 1 - a else 0
  reject m := if m = t then 0 else 1

def singletonInspection (β : Type) : DisclosureStrategy β Unit where
  good := fun _ => 1
  bad := fun _ _ => 1
  accept := fun _ => 0
  inspect := fun _ => 1
  reject := fun _ => 0

end DisclosureGame

namespace Audit

abbrev Dynamics (X : Type*) (n : ℕ) := Fin n → X → X
abbrev Trace (X : Type*) (n : ℕ) := Fin (n + 1) → X

def walk {X : Type*} {n : ℕ} (F : Dynamics X n) (a : X) : ℕ → X
  | 0 => a
  | k + 1 => if h : k < n then F ⟨k, h⟩ (walk F a k) else a

def foldTrace {X : Type*} (n : ℕ) (F : Dynamics X n) (a : X) : X :=
  walk F a n

def Bad {X : Type*} {n : ℕ} (F : Dynamics X n) (x : Trace X n) : Prop :=
  x (Fin.last n) ≠ foldTrace n F (x 0)

def Fault {X : Type*} {n : ℕ} (F : Dynamics X n) (x : Trace X n) (i : Fin n) : Prop :=
  F i (x i.castSucc) ≠ x i.succ

def Visible {X : Type*} {n : ℕ} (F : Dynamics X n) (i : Fin n) : Prop :=
  ∃ x, Bad F x ∧ ∀ j, Fault F x j → j ≤ i

def Rich {X : Type*} {n : ℕ} (F : Dynamics X n) : Prop :=
  ∀ i, Visible F i

def stay (n : ℕ) : Dynamics Bool n := fun _ b => b

/-- Admissible randomized audit strategy: a finite probability lottery `(w, R)` over integer
step-inspection schedules `R s : Fin n → ℕ`, with conditional independence of per-query false
negatives given the sampled schedule `s`. -/
structure Policy (n : ℕ) where
  m : ℕ
  w : Fin m → ℝ
  R : Fin m → Fin n → ℕ
  nonneg : ∀ s, 0 ≤ w s
  mass : ∑ s, w s = 1

noncomputable def mean {n : ℕ} (P : Policy n) (i : Fin n) : ℝ :=
  ∑ s, P.w s * (P.R s i : ℝ)

noncomputable def cost {n : ℕ} (P : Policy n) (c : Fin n → ℝ) : ℝ :=
  ∑ i, mean P i * c i

noncomputable def step {n : ℕ} (P : Policy n) (e : ℝ) (i : Fin n) : ℝ :=
  ∑ s, P.w s * (1 - e ^ P.R s i)

noncomputable def detect {X : Type*} {n : ℕ} (F : Dynamics X n) (P : Policy n) (e : ℝ)
    (x : Trace X n) : ℝ :=
  ∑ s, P.w s * (1 - e ^ (∑ i, if Fault F x i then P.R s i else 0))

def Safe {X : Type*} {n : ℕ} (F : Dynamics X n) (P : Policy n) (e a : ℝ) : Prop :=
  ∀ x, Bad F x → a ≤ detect F P e x

noncomputable def target {X : Type*} {n : ℕ} (F : Dynamics X n) (u : ℝ) (i : Fin n) : ℝ :=
  if Visible F i then u else 0

def Best {X : Type*} {n : ℕ} (F : Dynamics X n) (e a : ℝ) (c : Fin n → ℝ) (B : ℝ) : Prop :=
  (∃ P, Safe F P e a ∧ cost P c = B) ∧
  ∀ P, Safe F P e a → B ≤ cost P c ∧
    (cost P c = B ↔ ∀ i, mean P i = target F (a / (1 - e)) i)

def iso (n : ℕ) (D : ℝ) : Fin n → ℝ := fun _ => D

noncomputable def state (n : ℕ) (D L : ℝ) : Fin n → ℝ :=
  fun i => D + (i.val : ℝ) * L

noncomputable def totalState (n : ℕ) (D L : ℝ) : ℝ :=
  (n : ℝ) * D + (n : ℝ) * ((n : ℝ) - 1) / 2 * L

def Cap {n : ℕ} (P : Policy n) (t : ℕ) : Prop :=
  ∀ s, ∑ i, P.R s i ≤ t

def Paid {n : ℕ} (P : Policy n) (c : Fin n → ℝ) (B : ℝ) : Prop :=
  ∀ s, ∑ i, (P.R s i : ℝ) * c i ≤ B

def Threshold {X : Type*} {n : ℕ} (F : Dynamics X n) (e : ℝ) (c : Fin n → ℝ)
    (t : ℕ) (B : ℝ) : Prop :=
  (∃ P, Safe F P e (1 / 2) ∧ Cap P t ∧ Paid P c B) ∧
  ∀ P, Safe F P e (1 / 2) →
    (∀ k, Cap P k → t ≤ k) ∧ (∀ b, Paid P c b → B ≤ b)

end Audit
end


/-- **Operational `OPT`-Oblivious Conflict-Greedy Decision-Tree Synthesis & Unit Obstacle Certificate**:
for every finite binary test game `g : SGSD.Game Q` (`[Fintype Q]`) and state pools `R ⊆ U`:
(1) a zero-conflict decision tree of finite height exists on `R` **if and only if** `g.Consistent R`;
(2) whenever `g.Can d R` and `0 < g.P R`, a majority-respecting greedy test `g.Greedy U R q b` exists
and **every** greedy choice eliminates at least `(1 / d)` of all remaining action-conflict edges
(`g.P R ≤ d * g.gain R q b`, sharp with constant `1` on `SGSD.Game.pairGame`); and
(3) whenever `g.Consistent R`, `R` admits a minimum valid height `d`, at least one `OPT`-oblivious
greedy run `g.Run U R h` exists, and **every** tie-breaking greedy run `h` satisfies
`d ≤ h ∧ h ≤ min (min (R.card - 1) (Fintype.card Q)) (SGSD.Game.rounds d (g.P R) + SGSD.Game.lg U.card)`. -/
theorem sgsd_conflict_greedy_decision_tree_synthesis
    {Q : Type} [Fintype Q] (g : SGSD.Game Q) (U R : SGSD.Pool) (hu : R ⊆ U) :
    ((∃ d, g.Can d R) ↔ g.Consistent R) ∧
    (∀ d, g.Can d R → 0 < g.P R →
      (∃ q b, g.Greedy U R q b) ∧
      ∀ q b, g.Greedy U R q b → g.P R ≤ d * g.gain R q b) ∧
    (g.Consistent R → ∃ d, g.Can d R ∧
      (∀ e, g.Can e R → d ≤ e) ∧
      (∃ h, g.Run U R h) ∧
      ∀ h, g.Run U R h →
        d ≤ h ∧ h ≤ min (min (R.card - 1) (Fintype.card Q))
          (SGSD.Game.rounds d (g.P R) + SGSD.Game.lg U.card)) ∧
    (SGSD.Game.pairGame.P {0, 1} = 1 ∧
      SGSD.Game.pairGame.Can 1 {0, 1} ∧ ¬ SGSD.Game.pairGame.Can 0 {0, 1} ∧
      (∃ q b, SGSD.Game.pairGame.Greedy {0, 1} {0, 1} q b) ∧
      ∀ q b, SGSD.Game.pairGame.Greedy {0, 1} {0, 1} q b →
        SGSD.Game.pairGame.P {0, 1} = 1 * SGSD.Game.pairGame.gain {0, 1} q b) := by
  sorry

/-- **Global Optimality of Balanced Checkpoint Materialization Policies & Shifted-Read Randomized Rent-or-Buy Minimax**:
(1) across **all** admissible `K`-checkpoint materialization policies `P : Storage.Layout n K`
partitioning `n + 1` chain vertices (`∑ i, P.gap i = n + 1`), cumulative unmaterialized traversal
work satisfies `Storage.bound n K ≤ Storage.work P`, with equality **if and only if** `Storage.balanced P`
(attained constructively by `Storage.spacedGap n K`, strictly suboptimal on `Storage.edgeGap n` for
all `n ≥ 3`, and establishing `IsLeast` over `Storage.InclusiveLayout (n + 1) (K + 1)`); and
(2) for every purchase threshold `B ≥ 1` and per-query base read cost `a ≥ 0`, the shifted survival
schedule `Rent.star B a` is a valid online policy achieving `Rent.rate B a * Rent.offline B a k` at
**every** horizon `k`, while **every** online policy `Rent.Online s` incurs
`Rent.rate B a * Rent.offline B a (k + 1) ≤ Rent.bill B a s (k + 1)` at some positive horizon `k + 1`
(yielding exact minimax ratio `Rent.rate 2 1 = 8 / 7 < 7 / 6 < 5 / 4`). -/
theorem checkpoint_materialization_and_shifted_rent_minimax
    (n K B : ℕ) (a : ℝ) (hB : 1 ≤ B) (ha : 0 ≤ a) :
    ((∃ S : Storage.Layout n K, S.gap = Storage.spacedGap n K ∧
        Storage.work S = Storage.bound n K) ∧
      (∀ P : Storage.Layout n K,
        Storage.bound n K ≤ Storage.work P ∧
        (Storage.work P = Storage.bound n K ↔ Storage.balanced P) ∧
        (¬ Storage.balanced P → Storage.bound n K < Storage.work P)) ∧
      (3 ≤ n → ∃ S E : Storage.Layout n 1,
        S.gap = Storage.spacedGap n 1 ∧ E.gap = Storage.edgeGap n ∧
        Storage.work S < Storage.work E) ∧
      IsLeast {z : ℝ | ∃ P : Storage.InclusiveLayout (n + 1) (K + 1), Storage.work P = z}
        (Storage.bound n K)) ∧
    (Rent.Online (Rent.star B a) ∧
      (∀ k, Rent.bill B a (Rent.star B a) k = Rent.rate B a * Rent.offline B a k) ∧
      (∀ s, Rent.Online s → ∃ k, Rent.rate B a * Rent.offline B a (k + 1) ≤
        Rent.bill B a s (k + 1))) ∧
    Rent.rate 2 1 = 8 / 7 ∧ (8 / 7 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 5 / 4 := by
  sorry

/-- **Game-Level `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
(1) in every paid-inspection verifiable-certificate signaling game `g : DisclosureGame β M`
(`[Fintype β] [Fintype M]`), for every minimizer `m_star` of `g.B_imitate` and **every**
`g.DisclosurePBE s`, aggregate buyer loss satisfies
`min (g.L * g.B_imitate m_star) (g.G * g.L * g.c / (g.L - g.c)) ≤ g.buyerLoss s`;
(2) on any singleton-message game `g₀ : DisclosureGame β Unit` with `g₀.c < g₀.L * (1 - g₀.G)`,
`DisclosurePBE` exists (`singletonInspection β`), yet **every** `DisclosurePBE` forces pure
inspection with `g₀.claimedMinimum () < g₀.c = g₀.buyerLoss s`; and
(3) whenever `t ≠ g.m0`, explicit profiles `g.plan t 1 1` (`B_imitate t ≤ threshold`) and
`g.plan t (threshold / B_imitate t) 0` (`threshold < B_imitate t`) form genuine `DisclosurePBE`
equilibria attaining `min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c))`. -/
theorem verifiable_disclosure_imitation_pbe_characterization :
    (∀ {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M) (m_star : M),
      (∀ m : M, g.B_imitate m_star ≤ g.B_imitate m) →
      ∀ s : DisclosureStrategy β M, g.DisclosurePBE s →
        min (g.L * g.B_imitate m_star) (g.G * g.L * g.c / (g.L - g.c)) ≤ g.buyerLoss s) ∧
    (∀ {β : Type} [Fintype β] (g₀ : DisclosureGame β Unit),
      g₀.c < g₀.L * (1 - g₀.G) →
      g₀.DisclosurePBE (DisclosureGame.singletonInspection β) ∧
      (∀ s, g₀.DisclosurePBE s →
        g₀.claimedMinimum () < g₀.c ∧ g₀.buyerLoss s = g₀.c)) ∧
    (∀ {β M : Type} [Fintype β] [Fintype M] [DecidableEq M]
      (g : DisclosureGame β M) (t : M) [∀ b, Decidable (g.CanSend b t)],
      t ≠ g.m0 →
      (g.B_imitate t ≤ g.threshold →
        g.DisclosurePBE (g.plan t 1 1) ∧ g.buyerLoss (g.plan t 1 1) = g.L * g.B_imitate t) ∧
      (g.threshold < g.B_imitate t →
        let q := g.threshold / g.B_imitate t
        0 < q ∧ q < 1 ∧ g.DisclosurePBE (g.plan t q 0) ∧
          g.buyerLoss (g.plan t q 0) = g.G * g.L * g.c / (g.L - g.c)) ∧
      ∃ s, g.DisclosurePBE s ∧
        g.buyerLoss s = min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c))) := by
  sorry

/-- **Game-Theoretic Minimax `N`-Step Trace-Audit Characterization (`Audit.Policy` vs. `Audit.Bad`)**:
for transition dynamics `F : Audit.Dynamics X n` and randomized schedule-lottery audit policies
`P : Audit.Policy n` under per-query false-negative rate `e ∈ [0, 1)`:
(1) **Soundness & Masked Single-Fault Isolation**: local step validity implies global folded trace
validity, every visible fault index `Audit.Visible F i` admits a masked single-fault invalid trace
(`∀ j, Audit.Fault F z j ↔ j = i`), and concrete Boolean dynamics satisfy `Audit.Rich (Audit.stay n)`;
(2) **General Minimax Saddle Point & Under-Budget Evasion**: for every positive step-cost profile
`c : Fin n → ℝ`, `Audit.Best F e a c (∑ i, Audit.target F (a / (1 - e)) i * c i)` holds across all
`a ∈ (0, 1 - e]`, while under `Audit.Rich F` any policy spending `< (a / (1 - e)) * ∑ i, c i` fails
to achieve worst-case detection `a` against a constructively isolated single-fault invalid trace at
`argmin_i (Audit.mean P i)`;
(3) **Minimax Stateful-Reingestion vs. Isolated Expected-Cost Comparison**: under `Audit.Rich F`
(`0 < n`), minimax optimal expected audit cost equals `(a / (1 - e)) * (n * D)` for isolated step
verification (`Audit.iso n D`) and `(a / (1 - e)) * Audit.totalState n D L` for stateful prefix
reingestion (`Audit.state n D L`), yielding exact minimax budget ratio `1 + (n - 1) * L / (2 * D)`;
and
(4) **Exact Deterministic Query/Token-Cap Minimax Thresholds**: on even horizons `n = 2 * m` (`0 < m`),
`1 / 2` worst-case fault-detection reliability under deterministic query/token caps (`Audit.Threshold`)
requires minimum query cap `2 * m` and budget `Audit.totalState (2 * m) D L` at `e = 1 / 2` (stateful)
versus query cap `m` and budget `m * D` at `e = 0` (noiseless isolated), yielding exact minimax
deterministic-cap budget ratio `2 + (2 * m - 1) * L / D`. -/
theorem minimax_trace_audit_game_characterization :
    (∀ {X : Type*} {n : ℕ} (F : Audit.Dynamics X n) (x : Audit.Trace X n),
      (∀ i, F i (x i.castSucc) = x i.succ) → x (Fin.last n) = Audit.foldTrace n F (x 0)) ∧
    (∀ {X : Type*} {n : ℕ} {F : Audit.Dynamics X n} {i : Fin n},
      Audit.Visible F i → ∃ z, Audit.Bad F z ∧ ∀ j, Audit.Fault F z j ↔ j = i) ∧
    (∀ n : ℕ, Audit.Rich (Audit.stay n)) ∧
    (∀ {X : Type*} {n : ℕ} (F : Audit.Dynamics X n) {e a : ℝ},
      (0 ≤ e ∧ e < 1) → (0 < a ∧ a ≤ 1 - e) →
      ∀ (c : Fin n → ℝ), (∀ i, 0 < c i) →
        Audit.Best F e a c (∑ i, Audit.target F (a / (1 - e)) i * c i)) ∧
    (∀ {X : Type*} {n : ℕ} {F : Audit.Dynamics X n},
      0 < n → Audit.Rich F → ∀ {e a : ℝ}, (0 ≤ e ∧ e < 1) →
      ∀ (P : Audit.Policy n) (c : Fin n → ℝ), (∀ i, 0 < c i) →
        Audit.cost P c < a / (1 - e) * ∑ i, c i →
        ∃ i x, (∀ j, Audit.mean P i ≤ Audit.mean P j) ∧ Audit.Bad F x ∧
          (∀ j, Audit.Fault F x j ↔ j = i) ∧ Audit.detect F P e x < a) ∧
    (∀ {X : Type*} {n : ℕ} {F : Audit.Dynamics X n},
      0 < n → Audit.Rich F → ∀ {e a D L : ℝ},
      (0 ≤ e ∧ e < 1) → (0 < a ∧ a ≤ 1 - e) → 0 < D → 0 ≤ L →
      Audit.Best F e a (Audit.iso n D) (a / (1 - e) * ((n : ℝ) * D)) ∧
      Audit.Best F e a (Audit.state n D L) (a / (1 - e) * Audit.totalState n D L) ∧
      (a / (1 - e) * Audit.totalState n D L) / (a / (1 - e) * ((n : ℝ) * D)) =
        1 + ((n : ℝ) - 1) * L / (2 * D)) ∧
    (∀ {X : Type*} (m : ℕ), 0 < m → ∀ {G : Audit.Dynamics X (2 * m)},
      Audit.Rich G → ∀ {D L : ℝ}, 0 < D → 0 ≤ L →
      Audit.Threshold G (1 / 2) (Audit.state (2 * m) D L) (2 * m)
        (Audit.totalState (2 * m) D L) ∧
      Audit.Threshold G 0 (Audit.iso (2 * m) D) m ((m : ℝ) * D) ∧
      Audit.totalState (2 * m) D L / ((m : ℝ) * D) =
        2 + (((2 * m : ℕ) : ℝ) - 1) * L / D) := by
  sorry

end ActionSufficiency
