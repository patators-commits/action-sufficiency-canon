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

@[expose] public section

/-!
# Action Sufficiency, Epistemic Liquidity, Verifiable-Silence Equilibrium, and Isolated Trace Verification

Standalone operational formal verification surface for the monograph *Action Sufficiency, Resource
Economy, and Distributed Intelligence* (`doi:10.5281/zenodo.25601139`, Chapters 2, 4, 5, and 7):
1. **Operational `OPT`-Oblivious Conflict-Greedy Decision-Tree Synthesis (`SGSD.Game`)**:
   exact solvability dichotomy `(∃ d, g.Can d R) ↔ g.Consistent R`, tight unit-factor greedy
   conflict-edge obstacle bound `g.P R ≤ d * g.gain R q b` (attained with equality on `pairGame`),
   greedy execution existence, and universal tie-agnostic height upper and lower bounds
   `d ≤ h ∧ h ≤ min (min (|R| - 1) |Q|) (rounds d (g.P R) + lg |U|)` across **every** greedy run;
2. **Operational Prefix-Tree Materialized Storage & Shifted-Read Randomized Rent-or-Buy Minimax**:
   derives the exact unmaterialized completion-edge distribution `|{S ∈ C([n], d) | PrefixTail n r S}| = C(n - r, d)`,
   total completion sum `C(n, d + 1)`, and uniform expectations `(n - d)/(d + 1)` and `(n + 1)/(d + 1)`
   directly from prefix-tree materialization, paired with the exact randomized online rent-or-buy
   minimax competitive ratio `rate B a = (a + 1) / (a + 1 - ((B - 1)/B)^B)` over **all** online
   survival policies `Online s` (achieving `rate 2 1 = 8/7 < 7/6 < 5/4` via `1/7` never-buy mass);
3. **Full Signaling-Game `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
   proves directly from sequential rationality and Bayes consistency (without stipulated pool bill
   bounds) that **every** `DisclosurePBE` incurs expected buyer loss at least
   `min (L * B_imitate m_star) (G * L * c / (L - c))`, proves strict singleton-message obstruction
   `claimedMinimum () < c = buyerLoss s` when no non-silent certificate exists (`M = Unit`), and
   constructs explicit `DisclosurePBE` equilibria attaining **both** branches whenever a non-silent
   certificate `t ≠ g.m0` exists; and
4. **Local-to-Global `N`-Step Trace-Verifier Soundness & Minimax Audit-Allocation Budget Ratio**:
   proves deterministic local-to-global transition-trace soundness (`x (Fin.last N) = foldTrace N F (x 0)`),
   discrete convexity `ε^(a-1) + ε^(b+1) ≤ ε^a + ε^b`, exact minimum query budgets for `1/2` minimax
   fault-miss reliability under noisy (`ε = 1/2`, `T* = N`) versus noiseless isolated (`ε = 0`, `T* = N/2`)
   step verification, and the resulting matched-reliability stateful-reingestion vs. isolated budget
   ratio `2 + (N - 1) * L / D`.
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

namespace Prefix

def PrefixTail (n r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, x < n - r

noncomputable def completionEdges (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ r ∈ range n, if PrefixTail n (r + 1) S then 1 else 0

end Prefix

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

def foldTrace {X : Type*} : (N : ℕ) → (Fin N → X → X) → X → X
  | 0 => fun _ => id
  | n + 1 => fun F z => F (Fin.last n) (foldTrace n (fun i => F i.castSucc) z)

def missZero {N : ℕ} (r : Fin N → ℕ) : ℕ :=
  ((univ : Finset (Fin N)).filter fun i => r i = 0).card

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

/-- **Operational Prefix-Tree Materialized Storage & Exact Shifted-Read Randomized Rent-or-Buy Minimax**:
(1) in prefix-tree materialized storage over weight-`d` active attribute sets `S ∈ powersetCard d (range n)`
(`1 ≤ d ≤ n`), the `r`-step unmaterialized tail event `Prefix.PrefixTail n r` has exact cardinality
`C(n - r, d)`, total completion work across all `C(n, d)` queries equals `C(n, d + 1)`, and uniform
expected completion cost equals `(n - d) / (d + 1)` (exclusive) and `(n + 1) / (d + 1)` (inclusive); and
(2) for every purchase threshold `B ≥ 1` and per-query base read cost `a ≥ 0`, the shifted survival
schedule `Rent.star B a` (with positive never-buy mass when `a > 0`) is a valid online policy achieving
exact expenditure `Rent.rate B a * Rent.offline B a k` at **every** horizon `k`, while **every** online
policy `Rent.Online s` incurs `Rent.rate B a * Rent.offline B a (k + 1) ≤ Rent.bill B a s (k + 1)` at
some positive horizon `k + 1` (yielding exact minimax ratio `Rent.rate 2 1 = 8 / 7 < 7 / 6 < 5 / 4`). -/
theorem prefix_storage_and_shifted_rent_minimax
    (n d B : ℕ) (a : ℝ) (hd : 1 ≤ d) (hn : d ≤ n)
    (hB : 1 ≤ B) (ha : 0 ≤ a) :
    (∀ r, ((powersetCard d (range n)).filter (Prefix.PrefixTail n r)).card =
      (n - r).choose d) ∧
    (∑ S ∈ powersetCard d (range n), Prefix.completionEdges n S) =
      n.choose (d + 1) ∧
    (let E := ((∑ S ∈ powersetCard d (range n),
      Prefix.completionEdges n S : ℕ) : ℚ) /
      ((powersetCard d (range n)).card : ℚ)
     E = ((n : ℚ) - d) / (d + 1) ∧ E + 1 = ((n : ℚ) + 1) / (d + 1)) ∧
    (Rent.Online (Rent.star B a) ∧
      (∀ k, Rent.bill B a (Rent.star B a) k = Rent.rate B a * Rent.offline B a k) ∧
      (∀ s, Rent.Online s → ∃ k, Rent.rate B a * Rent.offline B a (k + 1) ≤
        Rent.bill B a s (k + 1))) ∧
    Rent.rate 2 1 = 8 / 7 ∧ (8 / 7 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 5 / 4 := by
  sorry

/-- **Game-Level `DisclosurePBE` Characterization of Paid-Inspection Verifiable Disclosure**:
(1) **Universal `PBE` Lower Bound**: in every paid-inspection verifiable-certificate signaling game
`g : DisclosureGame β M` (`[Fintype β] [Fintype M]`), for every minimizer `m_star` of imitable bad mass
`g.B_imitate` and **every** Perfect Bayesian Equilibrium `g.DisclosurePBE s`, aggregate buyer loss
satisfies `min (g.L * g.B_imitate m_star) (g.G * g.L * g.c / (g.L - g.c)) ≤ g.buyerLoss s`;
(2) **Necessity of a Non-Silent Certificate**: on any singleton-message game `g₀ : DisclosureGame β Unit`
with `g₀.c < g₀.L * (1 - g₀.G)`, `DisclosurePBE` exists (`singletonInspection β`), yet **every**
`DisclosurePBE` forces pure inspection with `g₀.claimedMinimum () < g₀.c = g₀.buyerLoss s`; and
(3) **Constructive Two-Regime `PBE` Attainment**: whenever `t ≠ g.m0` (`[DecidableEq M]`,
`[∀ b, Decidable (g.CanSend b t)]`), explicit equilibrium profiles `g.plan t 1 1` (pure-acceptance
pooling when `g.B_imitate t ≤ g.threshold`) and `g.plan t (g.threshold / g.B_imitate t) 0`
(mixed-imitation paid-inspection Trap equilibrium when `g.threshold < g.B_imitate t`) form genuine
`DisclosurePBE` equilibria attaining `min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c))`. -/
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

/-- **Operational `N`-Step Trace-Verifier Soundness, Audit-Allocation Minimax & Equal-Reliability Budget Ratio**:
(1) for every `N`-step transition family `F : Fin N → X → X`, local step-by-step verification
(`∀ i : Fin N, F i (x i.castSucc) = x i.succ`) deterministically implies global execution validity
`x (Fin.last N) = foldTrace N F (x 0)` (with constructive valid trace existence from every initial `z : X`);
(2) for per-query miss cap `ε ∈ [0, 1]`, discrete convexity `ε^(a-1) + ε^(b+1) ≤ ε^a + ε^b` (`b + 2 ≤ a`)
holds, and at noisy per-query miss `ε = 1/2` every query-count profile `r : Fin N → ℕ` obeys
`(3 N - ∑ i, r i) / 4 ≤ ∑ i, (1/2)^(r i)` — proving `T* = N` (`r ≡ 1`) is the **exact** minimum total
query budget achieving uniform-fault miss average `≤ 1/2` (`∑ i, r i < N` forces `> 1/2`); and
(3) for even trace length `N = 2 m` (`m > 0`) under noiseless isolated local verification (`missZero`),
`T* = m` queries is the **exact** minimum query budget achieving miss average `≤ 1/2`, so at matched
`1/2` minimax fault-detection reliability the exact cumulative stateful-reingestion vs. isolated
verification token-budget ratio equals `2 + (N - 1) * L / D` (`D > 0`, `L ≥ 0`). -/
theorem trace_step_soundness_and_audit_allocation_minimax
    {X : Type*} (N : ℕ) (F : Fin N → X → X) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∀ x : Fin (N + 1) → X, (∀ i : Fin N, F i (x i.castSucc) = x i.succ) →
      x (Fin.last N) = foldTrace N F (x 0)) ∧
    (∀ z : X, ∃ x : Fin (N + 1) → X, x 0 = z ∧
      (∀ i : Fin N, F i (x i.castSucc) = x i.succ) ∧ x (Fin.last N) = foldTrace N F z) ∧
    (∀ a b : ℕ, b + 2 ≤ a → ε ^ (a - 1) + ε ^ (b + 1) ≤ ε ^ a + ε ^ b) ∧
    (∀ r : Fin N → ℕ, (3 * (N : ℝ) - (↑(∑ i, r i) : ℝ)) / 4 ≤
      ∑ i, (1 / 2 : ℝ) ^ r i) ∧
    (∀ r : Fin N → ℕ, (∑ i, r i) = N → (N : ℝ) / 2 ≤ ∑ i, (1 / 2 : ℝ) ^ r i) ∧
    (∀ r : Fin N → ℕ, (∑ i, r i) < N → (N : ℝ) / 2 < ∑ i, (1 / 2 : ℝ) ^ r i) ∧
    ((∑ _ : Fin N, (1 : ℕ)) = N ∧
      (∑ _ : Fin N, (1 / 2 : ℝ) ^ (1 : ℕ)) = (N : ℝ) / 2) ∧
    (∀ m : ℕ, 0 < m → N = 2 * m →
      (∀ r : Fin N → ℕ, (∑ i, r i) < m → m < missZero r) ∧
      (let r : Fin N → ℕ := fun i => if i.val < m then 1 else 0
       (∑ i, r i) = m ∧ (missZero r : ℝ) / N = 1 / 2) ∧
      ∀ D L : ℝ, 0 < D → 0 ≤ L →
        ((N : ℝ) * D + ((N : ℝ) * ((N : ℝ) - 1) / 2) * L) / ((m : ℝ) * D) =
          2 + ((N : ℝ) - 1) * L / D) := by
  sorry

end ActionSufficiency
