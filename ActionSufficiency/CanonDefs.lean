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

end ActionSufficiency
