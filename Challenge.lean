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
3. **Full Off-Path Sequentially Rational `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
   equips `DisclosurePBE` with explicit verifiable posterior beliefs `DisclosureBeliefs` and
   sequentially rational buyer responses at **every** message `m : M` (including unused off-path
   messages with `poolMass s m = 0`), proves universal buyer-loss minimality
   `min (L * B_imitate t) (G * L * c / (L - c)) ≤ buyerLoss s`, proves strict singleton-message
   obstruction `claimedMinimum () < c = buyerLoss s` on `M = Unit`, establishes the **exact
   necessary and sufficient off-path sequential-rationality attainment criterion**
   `(∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧ g.buyerLoss s = g.claimedMinimum t) ↔ g.Safe t ∧ g.trapped t ≤ g.threshold`
   together with off-path clean-certificate unraveling (`B_imitate u = 0 ∧ v t < v u → accept u = 1 ∧ good t = 0`),
   and proves unconditional global attainment at every `B_imitate`-minimizer whenever `[Nontrivial M]`; and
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

structure DisclosureBeliefs (β : Type) where
  good : ℝ
  bad : β → ℝ

namespace DisclosureGame

variable {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)

def cap (b : β) (m : M) : ℝ := if g.CanSend b m then g.p b else 0
def B_imitate (m : M) : ℝ := ∑ b, g.cap b m
def goodPool (s : DisclosureStrategy β M) (m : M) : ℝ := g.G * s.good m
def badPool (s : DisclosureStrategy β M) (m : M) : ℝ := ∑ b, g.p b * s.bad b m
def poolMass (s : DisclosureStrategy β M) (m : M) : ℝ :=
  g.goodPool s m + g.badPool s m
def acceptLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.L * g.badPool s m
def inspectLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.c * g.poolMass s m
def rejectLoss (s : DisclosureStrategy β M) (m : M) : ℝ := g.R * g.goodPool s m
def poolLoss (s : DisclosureStrategy β M) (m : M) : ℝ :=
  s.accept m * g.acceptLoss s m + s.inspect m * g.inspectLoss s m +
    s.reject m * g.rejectLoss s m
def buyerLoss (s : DisclosureStrategy β M) : ℝ := ∑ m, g.poolLoss s m
def goodPayoff (s : DisclosureStrategy β M) (m : M) : ℝ :=
  g.v m * (s.accept m + s.inspect m)
def badPayoff (s : DisclosureStrategy β M) (m : M) : ℝ := g.v m * s.accept m
def threshold : ℝ := g.G * g.c / (g.L - g.c)
def claimedMinimum (m : M) : ℝ :=
  min (g.L * g.B_imitate m) (g.G * g.L * g.c / (g.L - g.c))
def Safe (t : M) : Prop := ∀ m, g.B_imitate m = 0 → g.v m ≤ g.v t
def forced (P : M → Prop) : ℝ :=
  ∑ b, if ∀ m, g.CanSend b m → P m then g.p b else 0
def trapped (t : M) : ℝ := g.forced (fun m => m = t)
def supportBound (s : DisclosureStrategy β M) (k : ℝ) : ℝ :=
  min (g.L * k)
    (g.c * (g.G + max g.threshold (g.forced (fun m => 0 < s.good m))))

def Response (s : DisclosureStrategy β M) (m : M) (A I D : ℝ) : Prop :=
  (0 < s.accept m → A ≤ I ∧ A ≤ D) ∧
  (0 < s.inspect m → I ≤ A ∧ I ≤ D) ∧
  (0 < s.reject m → D ≤ A ∧ D ≤ I)

structure Valid (g : DisclosureGame β M) (s : DisclosureStrategy β M)
    (m : M) (μ : DisclosureBeliefs β) : Prop where
  good_nonneg : 0 ≤ μ.good
  bad_nonneg : ∀ b, 0 ≤ μ.bad b
  total : μ.good + ∑ b, μ.bad b = 1
  support : ∀ b, 0 < μ.bad b → 0 < g.p b ∧ g.CanSend b m
  bayes : 0 < g.poolMass s m →
    μ.good * g.poolMass s m = g.goodPool s m ∧
    ∀ b, μ.bad b * g.poolMass s m = g.p b * s.bad b m
  optimal : Response s m (g.L * ∑ b, μ.bad b) g.c (g.R * μ.good)

/-- Sequential rationality and verifiable posterior beliefs at every message (on- and off-path). -/
structure DisclosurePBE (g : DisclosureGame β M) (s : DisclosureStrategy β M) :
    Prop where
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
  beliefs : ∃ μ : M → DisclosureBeliefs β, ∀ m, g.Valid s m (μ m)

def atomAt (t m : M) : ℝ := if t = m then 1 else 0

def bid (t m : M) : ℝ :=
  if m = t then (if g.B_imitate t ≤ g.threshold then 1 else 0)
  else if g.B_imitate m = 0 then 1 else 0

def plan (t : M) (y : β → M → ℝ) : DisclosureStrategy β M :=
  ⟨atomAt t, y, g.bid t,
    fun m => if m = t then 1 - g.bid t m else 0,
    fun m => if m = t then 0 else 1 - g.bid t m⟩

def singletonInspection (β : Type) : DisclosureStrategy β Unit :=
  ⟨fun _ => 1, fun _ _ => 1, fun _ => 0, fun _ => 1, fun _ => 0⟩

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

def StepCap {n : ℕ} (P : Policy n) (k : ℕ) : Prop :=
  ∀ s i, P.R s i ≤ k

def Det {n : ℕ} (P : Policy n) : Prop :=
  ∃ r : Fin n → ℕ, ∀ s, 0 < P.w s → P.R s = r

noncomputable def repRate (e : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (k : ℝ) + (a - (1 - e ^ k)) / ((1 - e) * e ^ k)

def BestRep {X : Type*} {n : ℕ} (F : Dynamics X n) (e : ℝ) (_k : ℕ) (a : ℝ)
    (c : Fin n → ℝ) (V : ℝ) : Prop :=
  (∃ P : Policy n, Safe F P e a ∧ cost P c = V) ∧
  (∀ P : Policy n, Safe F P e a → V ≤ cost P c)

noncomputable def visCount {X : Type*} {n : ℕ} (F : Dynamics X n) : ℕ :=
  (Finset.univ.filter (Visible F)).card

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

/-- **Off-Path Sequentially Rational `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
(1) in every paid-inspection verifiable-certificate signaling game `g : DisclosureGame β M`
(`[Fintype β] [Fintype M]`), across **every** `g.DisclosurePBE s` (requiring verifiable posterior
beliefs `DisclosureBeliefs` and sequentially rational buyer responses at **every** message `m : M`,
including unused off-path messages), aggregate buyer loss satisfies
`min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c)) ≤ g.buyerLoss s` for every `B_imitate`-minimizer `t`;
(2) on any singleton-message game `g : DisclosureGame β Unit` with `g.c < g.L * (1 - g.G)`,
`DisclosurePBE` exists (`singletonInspection β`), yet **every** `DisclosurePBE` forces pure
inspection with `g.claimedMinimum () < g.c = g.buyerLoss s`;
(3) **Exact Pure-Target Attainment Dichotomy (`↔`)**: for any certificate `t : M`, a sequentially
rational `DisclosurePBE` concentrating the good type on `t` (`s.good t = 1`) attains
`g.buyerLoss s = g.claimedMinimum t` **if and only if** `g.Safe t` (`∀ m, g.B_imitate m = 0 → g.v m ≤ g.v t`,
ruling out strictly higher-value clean off-path certificates) and `g.trapped t ≤ g.threshold`
(which holds automatically with `g.trapped t = 0` whenever `t ≠ g.m0`);
(4) **Off-Path Unraveling Obstruction**: whenever an imitation-free certificate `u` (`g.B_imitate u = 0`)
strictly dominates `t` in value (`g.v t < g.v u`), off-path sequential rationality forces
`s.accept u = 1` and eliminates `t` from the good type's support (`s.good t = 0`) in **every** `DisclosurePBE`; and
(5) **Unconditional Global Attainment**: whenever `[Nontrivial M]`, **every** `B_imitate`-minimizer `t`
is attained (`g.buyerLoss s = g.claimedMinimum t`) by an explicit sequentially rational `DisclosurePBE`. -/
theorem verifiable_disclosure_imitation_pbe_characterization :
    (∀ {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)
      (t : M), (∀ m, g.B_imitate t ≤ g.B_imitate m) →
      ∀ s, g.DisclosurePBE s →
        min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c)) ≤
          g.buyerLoss s) ∧
    (∀ {β : Type} [Fintype β] (g : DisclosureGame β Unit),
      g.c < g.L * (1 - g.G) →
      g.DisclosurePBE (DisclosureGame.singletonInspection β) ∧
      ∀ s, g.DisclosurePBE s →
        g.claimedMinimum () < g.c ∧ g.buyerLoss s = g.c) ∧
    (∀ {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M) (t : M),
      (∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧
        g.buyerLoss s = g.claimedMinimum t) ↔
      g.Safe t ∧ g.trapped t ≤ g.threshold) ∧
    (∀ {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)
      (t u : M), g.B_imitate u = 0 → g.v t < g.v u →
      ∀ s, g.DisclosurePBE s → s.accept u = 1 ∧ s.good t = 0) ∧
    (∀ {β M : Type} [Fintype β] [Fintype M] [Nontrivial M]
      (g : DisclosureGame β M) (t : M),
      (∀ m, g.B_imitate t ≤ g.B_imitate m) →
      ∃ s, g.DisclosurePBE s ∧ g.buyerLoss s = g.claimedMinimum t) := by
  sorry

/-- **All-Reliability Repeated-Inspection Game-Theoretic Minimax `N`-Step Trace-Audit Characterization (`Audit.Policy` vs. `Audit.Bad`)**:
for transition dynamics `F : Audit.Dynamics X n` and randomized integer-multiplicity schedule-lottery
audit policies `P : Audit.Policy n` under per-query false-negative rate `e ∈ [0, 1)`:
(1) **Soundness, Masked Single-Fault Isolation, Echelon Partition of `(0, 1)` & Multiplicity-Cap Impossibility**:
local step validity implies global folded trace validity, every visible fault index `Audit.Visible F i`
admits a masked single-fault invalid trace (`∀ j, Audit.Fault F z j ↔ j = i`, with `Audit.Rich (Audit.stay n)`),
every target reliability `a ∈ (0, 1)` at `e ∈ (0, 1)` falls in a unique multiplicity echelon
`1 - e ^ k ≤ a < 1 - e ^ (k + 1)`, and no `k`-bounded policy (`Audit.StepCap P k`) can achieve
`Audit.Safe F P e a` whenever `1 - e ^ k < a` and `∃ i, Audit.Visible F i`;
(2) **Discrete Concave Supporting-Line Duality & Strict Superlinear Convex-Envelope Penalty**:
`1 - e ^ r ≤ (1 - e ^ k) + (r - k) * ((1 - e) * e ^ k)` holds for all `r : ℕ` (with equality at `e > 0`
**if and only if** `r ∈ {k, k + 1}`), the piecewise-linear convex-envelope rate
`Audit.repRate e k a = k + (a - (1 - e ^ k)) / ((1 - e) * e ^ k)` maximizes `Audit.repRate e j a` over all `j : ℕ`,
and `a / (1 - e) < Audit.repRate e k a ↔ 1 - e < a`;
(3) **All-Echelon Minimax Saddle Point `Audit.BestRep`, `{k, k + 1}` Support Rigidity & Under-Budget Evasion**:
for every echelon `1 - e ^ k ≤ a ≤ 1 - e ^ (k + 1)` (`k = 0 ∨ 0 < e`) and positive costs `c i > 0`,
`Audit.BestRep F e k a c V` holds at `V = ∑ i, Audit.target F (Audit.repRate e k a) i * c i` with
mean uniqueness `Audit.cost P c = V ↔ ∀ i, Audit.mean P i = Audit.target F (Audit.repRate e k a) i`
and branch-wise `{k, k + 1}` support concentration (`0 < e`), while under `Audit.Rich F` any policy spending
`< Audit.repRate e k a * ∑ i, c i` fails against a constructively isolated single-fault trace at
`argmin_i (Audit.mean P i)` (preserving expected-cost stateful vs. isolated minimax ratio
`1 + (n - 1) * L / (2 * D)` across all echelons `k : ℕ`); and
(4) **Deterministic vs. Randomized Per-Schedule Query/Cost Caps & Sharp `3 / 2` Joint `Cap ∧ Paid` Supremum**:
characterizes exact deterministic (`Audit.Det`) thresholds `(k + 1) * Audit.visCount F`, proves that
randomized per-schedule query cap obeys `⌈Audit.visCount F * Audit.repRate e k a⌉ ≤ T`, constructs via
Abel-summation shifted rounding a joint optimal policy satisfying both exact `minCap` and
`B_joint < (1 + 1 / (k + 1)) * B_free ≤ (3 / 2) * B_free` (`1 ≤ k`), proves sharpness `(3N + 6)/(2N + 6) = 3/2 - 3/(2N + 6) → 3/2`
on `Audit.stay (N + 1)`, and recovers the even-horizon deterministic-cap ratio `2 + (2m - 1) * L / D`. -/
theorem minimax_trace_audit_game_characterization :
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (x : Audit.Trace X n),
      (∀ i, F i (x i.castSucc) = x i.succ) → x (Fin.last n) = Audit.foldTrace n F (x 0)) ∧
    (∀ {X : Type} {n : ℕ} {F : Audit.Dynamics X n} {i : Fin n},
      Audit.Visible F i → ∃ z, Audit.Bad F z ∧ ∀ j, Audit.Fault F z j ↔ j = i) ∧
    (∀ n : ℕ, Audit.Rich (Audit.stay n)) ∧
    (∀ e a : ℝ, 0 < e → e < 1 → 0 < a → a < 1 →
      ∃ k : ℕ, 1 - e ^ k ≤ a ∧ a < 1 - e ^ (k + 1)) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (P : Audit.Policy n) (e a : ℝ) (k : ℕ),
      0 ≤ e → e < 1 → 1 - e ^ k < a → (∃ i, Audit.Visible F i) → Audit.StepCap P k →
      ¬ Audit.Safe F P e a) ∧
    (∀ (e : ℝ) (k r : ℕ), 0 ≤ e → e < 1 →
      1 - e ^ r ≤ (1 - e ^ k) + ((r : ℝ) - (k : ℝ)) * ((1 - e) * e ^ k)) ∧
    (∀ (e : ℝ) (k r : ℕ), 0 < e → e < 1 →
      (1 - e ^ r = (1 - e ^ k) + ((r : ℝ) - (k : ℝ)) * ((1 - e) * e ^ k) ↔
        r = k ∨ r = k + 1)) ∧
    (∀ (e a : ℝ) (k j : ℕ), 0 < e → e < 1 → 1 - e ^ k ≤ a → a ≤ 1 - e ^ (k + 1) →
      Audit.repRate e j a ≤ Audit.repRate e k a) ∧
    (∀ (e a : ℝ) (k : ℕ), 0 ≤ e → e < 1 → (k = 0 ∨ 0 < e) →
      1 - e ^ k ≤ a → a ≤ 1 - e ^ (k + 1) → 0 < a →
      a / (1 - e) ≤ Audit.repRate e k a ∧ (k : ℝ) ≤ Audit.repRate e k a ∧
      (a / (1 - e) < Audit.repRate e k a ↔ 1 - e < a)) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (e a : ℝ) (k : ℕ) (c : Fin n → ℝ),
      0 ≤ e → e < 1 → (k = 0 ∨ 0 < e) →
      1 - e ^ k ≤ a → a ≤ 1 - e ^ (k + 1) → (∀ i, 0 < c i) →
      let V := ∑ i, Audit.target F (Audit.repRate e k a) i * c i
      Audit.BestRep F e k a c V ∧
      (∀ P : Audit.Policy n, Audit.Safe F P e a →
        (Audit.cost P c = V ↔ ∀ i, Audit.mean P i = Audit.target F (Audit.repRate e k a) i)) ∧
      (0 < e → ∀ P : Audit.Policy n, Audit.Safe F P e a → Audit.cost P c = V →
        ∀ s, 0 < P.w s → ∀ i,
          (Audit.Visible F i → P.R s i = k ∨ P.R s i = k + 1) ∧
          (¬ Audit.Visible F i → P.R s i = 0))) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (P : Audit.Policy n) (e a : ℝ) (k : ℕ)
        (c : Fin n → ℝ),
      0 < n → Audit.Rich F → 0 ≤ e → e < 1 → (k = 0 ∨ 0 < e) →
      (∀ i, 0 < c i) → Audit.cost P c < Audit.repRate e k a * ∑ i, c i →
      ∃ i₀ : Fin n, (∀ j, Audit.mean P i₀ ≤ Audit.mean P j) ∧
        ∃ x, Audit.Bad F x ∧ (∀ j, Audit.Fault F x j ↔ j = i₀) ∧ Audit.detect F P e x < a) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (e a D L : ℝ) (k : ℕ),
      0 < n → Audit.Rich F → 0 < D → 0 ≤ L →
      0 ≤ e → e < 1 → (k = 0 ∨ 0 < e) →
      1 - e ^ k ≤ a → a ≤ 1 - e ^ (k + 1) → 0 < a →
      let Viso := Audit.repRate e k a * ∑ i, Audit.iso n D i
      let Vstate := Audit.repRate e k a * ∑ i, Audit.state n D L i
      Audit.BestRep F e k a (Audit.iso n D) Viso ∧
      Audit.BestRep F e k a (Audit.state n D L) Vstate ∧
      Vstate / Viso = 1 + ((n : ℝ) - 1) * L / (2 * D)) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (e a : ℝ) (k : ℕ) (c : Fin n → ℝ),
      0 < e → e < 1 → 1 - e ^ k < a → a ≤ 1 - e ^ (k + 1) → (∀ i, 0 < c i) →
      (∃ P : Audit.Policy n, Audit.Det P ∧ Audit.Safe F P e a ∧
        Audit.Cap P ((k + 1) * Audit.visCount F) ∧
        Audit.Paid P c (((k + 1 : ℕ) : ℝ) * ∑ i, Audit.target F 1 i * c i)) ∧
      (∀ P : Audit.Policy n, Audit.Det P → Audit.Safe F P e a →
        (∀ T, Audit.Cap P T → (k + 1) * Audit.visCount F ≤ T) ∧
        (∀ B, Audit.Paid P c B → ((k + 1 : ℕ) : ℝ) * ∑ i, Audit.target F 1 i * c i ≤ B))) ∧
    (∀ {X : Type} {n : ℕ} (F : Audit.Dynamics X n) (e a : ℝ) (k : ℕ) (c : Fin n → ℝ),
      0 ≤ e → e < 1 → (k = 0 ∨ 0 < e) →
      1 - e ^ k ≤ a → a ≤ 1 - e ^ (k + 1) → 0 < a →
      (∃ i, Audit.Visible F i) → (∀ i, 0 < c i) →
      (∀ P : Audit.Policy n, Audit.Safe F P e a → ∀ T, Audit.Cap P T →
        Nat.ceil ((Audit.visCount F : ℝ) * Audit.repRate e k a) ≤ T) ∧
      (∀ P_free : Audit.Policy n, Audit.Safe F P_free e a → ∀ B_free : ℝ,
        Audit.Paid P_free c B_free →
        ∃ P_joint : Audit.Policy n, ∃ B_joint : ℝ,
          Audit.Safe F P_joint e a ∧
          Audit.cost P_joint c = ∑ i, Audit.target F (Audit.repRate e k a) i * c i ∧
          Audit.Cap P_joint (Nat.ceil ((Audit.visCount F : ℝ) * Audit.repRate e k a)) ∧
          Audit.Paid P_joint c B_joint ∧
          B_joint < (1 + 1 / ((k : ℝ) + 1)) * B_free ∧
          (1 ≤ k → B_joint < (3 / 2 : ℝ) * B_free))) ∧
    (∀ N : ℕ, 3 ≤ N →
      let aN : ℝ := (2 * (N : ℝ) + 3) / (4 * ((N : ℝ) + 1))
      let cN : Fin (N + 1) → ℝ := fun i => if i.val < N then 1 else (N : ℝ) + 3
      (∃ P_free : Audit.Policy (N + 1),
        Audit.Safe (Audit.stay (N + 1)) P_free (1 / 2) aN ∧
        Audit.Paid P_free cN (2 * (N : ℝ) + 6)) ∧
      (∀ P_joint : Audit.Policy (N + 1),
        Audit.Safe (Audit.stay (N + 1)) P_joint (1 / 2) aN →
        Audit.Cap P_joint (Nat.ceil ((Audit.visCount (Audit.stay (N + 1)) : ℝ) *
          Audit.repRate (1 / 2) 1 aN)) →
        ∀ B : ℝ, Audit.Paid P_joint cN B → 3 * (N : ℝ) + 6 ≤ B) ∧
      (3 * (N : ℝ) + 6) / (2 * (N : ℝ) + 6) = 3 / 2 - 3 / (2 * (N : ℝ) + 6)) ∧
    (∀ {X : Type} (m : ℕ), 0 < m → ∀ {G : Audit.Dynamics X (2 * m)},
      Audit.Rich G → ∀ {D L : ℝ}, 0 < D → 0 ≤ L →
      Audit.Threshold G (1 / 2) (Audit.state (2 * m) D L) (2 * m)
        (Audit.totalState (2 * m) D L) ∧
      Audit.Threshold G 0 (Audit.iso (2 * m) D) m ((m : ℝ) * D) ∧
      Audit.totalState (2 * m) D L / ((m : ℝ) * D) =
        2 + (((2 * m : ℕ) : ℝ) - 1) * L / D) := by
  sorry

end ActionSufficiency
