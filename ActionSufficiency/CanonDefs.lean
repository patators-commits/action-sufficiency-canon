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

end ActionSufficiency
