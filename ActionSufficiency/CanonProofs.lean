module

public import ActionSufficiency.CanonDefs
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ActionSufficiency

open Finset
open scoped BigOperators Classical

namespace SGSD
namespace Game

variable {Q : Type} (g : Game Q)

private theorem otherBit {x b : Bool} (h : x ≠ b) :
    x = (!b) := by
  cases x <;> cases b <;> simp_all

private theorem sideSub (R : Pool) (q : Q) (b : Bool) :
    g.side R q b ⊆ R := filter_subset _ _

private theorem sideMono (q : Q) (b : Bool) {S R : Pool}
    (h : S ⊆ R) : g.side S q b ⊆ g.side R q b := by
  intro x hx
  obtain ⟨hs, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h hs, he⟩

private theorem edgeMono {S R : Pool} (h : S ⊆ R) :
    g.edges S ⊆ g.edges R := by
  intro p hp
  obtain ⟨hs, he⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hs
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h hx, h hy⟩, he⟩

private theorem parts (R : Pool) (q : Q) (b : Bool) :
    (g.side R q b).card + (g.side R q (!b)).card = R.card := by
  have hd : Disjoint (g.side R q b) (g.side R q (!b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have e : b = (!b) :=
      (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    cases b <;> simp at e
  rw [← card_union_of_disjoint hd]
  apply congrArg Finset.card
  ext x
  cases b <;> cases e : g.test q x <;> simp [side, e]

private theorem gainMono {S R : Pool} (h : S ⊆ R)
    (q : Q) (b : Bool) : g.gain S q b ≤ g.gain R q b := by
  unfold gain P
  rw [← card_sdiff_of_subset (edgeMono g (sideSub g S q b)),
      ← card_sdiff_of_subset (edgeMono g (sideSub g R q b))]
  apply card_le_card
  intro p hp
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨edgeMono g h hs, ?_⟩
  intro hr
  apply hn
  obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hs).1
  obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hr).1
  exact mem_filter.mpr
    ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hx, (mem_filter.mp hu).2⟩,
       mem_filter.mpr ⟨hy, (mem_filter.mp hv).2⟩⟩,
     (mem_filter.mp hs).2⟩

theorem feasible [Fintype Q] (R : Pool) :
    (∃ d, g.Can d R) ↔ g.Consistent R := by
  classical
  constructor
  · rintro ⟨d, t⟩
    induction t with
    | @leaf d R hz =>
      intro x hx y hy _
      by_contra hne
      have hxy : x ≠ y := fun e => hne (congrArg g.act e)
      have hp : (g.edges R).Nonempty := by
        rcases lt_or_gt_of_ne hxy with h | h
        · exact ⟨(x,y), mem_filter.mpr
            ⟨mem_product.mpr ⟨hx,hy⟩, h, hne⟩⟩
        · exact ⟨(y,x), mem_filter.mpr
            ⟨mem_product.mpr ⟨hy,hx⟩, h, Ne.symm hne⟩⟩
      exact (ne_of_gt (card_pos.mpr hp)) hz
    | node q _ ih =>
      intro x hx y hy he
      exact ih (g.test q x) x (mem_filter.mpr ⟨hx,rfl⟩)
        y (mem_filter.mpr ⟨hy,(he q).symm⟩) he
  · intro h
    have aux (s : Finset Q) :
        ∀ S : Pool, (∀ x ∈ S, ∀ y ∈ S,
          (∀ q ∈ s, g.test q x = g.test q y) → g.act x = g.act y) →
          g.Can s.card S := by
      induction s using Finset.induction_on with
      | empty =>
        intro S hs
        apply Can.leaf
        by_contra hn
        obtain ⟨p, he⟩ := card_pos.mp
          (show 0 < (g.edges S).card from Nat.pos_of_ne_zero hn)
        obtain ⟨hm, _, hne⟩ := mem_filter.mp he
        obtain ⟨hx, hy⟩ := mem_product.mp hm
        exact hne (hs p.1 hx p.2 hy (by simp))
      | @insert q s hq ih =>
        intro S hs
        rw [card_insert_of_notMem hq]
        apply Can.node q
        intro b
        apply ih
        intro x hx y hy he
        obtain ⟨hx', ex⟩ := mem_filter.mp hx
        obtain ⟨hy', ey⟩ := mem_filter.mp hy
        apply hs x hx' y hy'
        intro v hv
        rcases mem_insert.mp hv with e | hv'
        · subst v
          exact ex.trans ey.symm
        · exact he v hv'
    exact ⟨_, aux univ R (fun x hx y hy he =>
      h x hx y hy (fun q => he q (mem_univ q)))⟩

theorem cover {d : ℕ} {T : Pool} (t : g.Can d T)
    (U R : Pool) (M : ℕ)
    (ub : ∀ q b, g.Legal U R q b → g.gain R q b ≤ M) :
    ∀ S : Pool, S ⊆ R → S ⊆ T → g.P S ≤ d * M := by
  induction t with
  | @leaf d T hz =>
    intro S _ ht
    have hs : g.P S ≤ g.P T := card_le_card (edgeMono g ht)
    omega
  | @node d T q _ ih =>
    intro S hr ht
    have step (b : Bool) : g.P (g.side S q b) ≤ d * M :=
      ih b _ ((sideSub g S q b).trans hr) (sideMono g q b ht)
    rw [Nat.succ_mul]
    by_cases cut : g.Splits S q
    · have maj : ∃ b : Bool, U.card ≤ 2 * (g.side U q b).card := by
        have he := parts g U q false
        change (g.side U q false).card +
          (g.side U q true).card = U.card at he
        by_cases hm : U.card ≤ 2 * (g.side U q false).card
        · exact ⟨false,hm⟩
        · exact ⟨true,by omega⟩
      obtain ⟨b,hb⟩ := maj
      have spl : g.Splits R q := by
        intro c
        obtain ⟨x,hx⟩ := cut c
        exact ⟨x,sideMono g q c hr hx⟩
      have loss := (gainMono g hr q b).trans (ub q b ⟨spl,hb⟩)
      unfold gain at loss
      have tail := step b
      omega
    · unfold Splits at cut
      obtain ⟨b,miss⟩ := not_forall.mp cut
      have incl : S ⊆ g.side S q (!b) := by
        intro x hx
        have ne : g.test q x ≠ b :=
          fun e => miss ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
        exact mem_filter.mpr ⟨hx,otherBit ne⟩
      have hs : g.P S ≤ g.P (g.side S q (!b)) :=
        card_le_card (edgeMono g incl)
      have tail := step (!b)
      omega

theorem greedy [Fintype Q] {d : ℕ} {T R : Pool}
    (t : g.Can d T) (U : Pool) (hr : R ⊆ T) (hp : 0 < g.P R) :
    (∃ q b, g.Greedy U R q b) ∧
    ∀ q b, g.Greedy U R q b → g.P R ≤ d * g.gain R q b := by
  classical
  let A := (univ : Finset (Q × Bool)).filter
    fun z => g.Legal U R z.1 z.2
  have ha (q : Q) (b : Bool) :
      (q,b) ∈ A ↔ g.Legal U R q b := by simp [A]
  have hn : A.Nonempty := by
    by_contra he
    have ub : ∀ q b, g.Legal U R q b → g.gain R q b ≤ 0 :=
      fun q b hl => (he ⟨(q,b),(ha q b).mpr hl⟩).elim
    have hz := g.cover t U R 0 ub R (fun _ h => h) hr
    rw [Nat.mul_zero] at hz
    omega
  obtain ⟨⟨q,b⟩,hq,mx⟩ :=
    Finset.exists_max_image A (fun z => g.gain R z.1 z.2) hn
  constructor
  · exact ⟨q,b,(ha q b).mp hq,
      fun v c hv => mx (v,c) ((ha v c).mpr hv)⟩
  · intro v c hv
    exact g.cover t U R _ hv.2 R (fun _ h => h) hr

open scoped Classical in
noncomputable def active [Fintype Q] (R : Pool) : Finset Q :=
  univ.filter (g.Splits R)

private theorem shrink [Fintype Q] {R : Pool} {q : Q}
    (cut : g.Splits R q) (b : Bool) :
    (g.side R q b).card < R.card ∧
    (g.active (g.side R q b)).card < (g.active R).card := by
  classical
  have he := parts g R q b
  have hp := card_pos.mpr (cut (!b))
  refine ⟨by omega,card_lt_card ?_⟩
  constructor
  · intro v hv
    have h : g.Splits (g.side R q b) v := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro c
    obtain ⟨x,hx⟩ := h c
    exact ⟨x,sideMono g v c (sideSub g R q b) hx⟩
  · intro h
    have hm : q ∈ g.active R := mem_filter.mpr ⟨mem_univ _,cut⟩
    have hs : g.Splits (g.side R q b) q := (mem_filter.mp (h hm)).2
    obtain ⟨x,hx⟩ := hs (!b)
    obtain ⟨hx',hy⟩ := mem_filter.mp hx
    have e : b = (!b) := (mem_filter.mp hx').2.symm.trans hy
    cases b <;> simp at e

private theorem smaller (d p : ℕ) (h : 0 < d ∧ 0 < p) :
    p * (d - 1) / d < p :=
  (Nat.div_lt_iff_lt_mul h.1).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt h.1 Nat.one_pos) h.2)



theorem rounds_step {d p : ℕ} (hd : 0 < d) (hp : 0 < p) :
    rounds d p = rounds d (p * (d - 1) / d) + 1 := by
  rw [rounds]
  split
  · rfl
  · omega

private theorem roundsMono (d : ℕ) {r p : ℕ} (h : r ≤ p) :
    rounds d r ≤ rounds d p := by
  induction p using Nat.strongRecOn generalizing r with
  | ind p ih =>
    rw [rounds]
    split
    · rename_i hr
      have hp := lt_of_lt_of_le hr.2 h
      rw [rounds_step hr.1 hp]
      apply Nat.succ_le_succ
      apply ih _ (smaller d p ⟨hr.1,hp⟩)
      apply (Nat.le_div_iff_mul_le hr.1).mpr
      exact (Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul_right (d - 1) h)
    · exact Nat.zero_le _

private theorem roundsDrop {d p r : ℕ} (hp : 0 < p)
    (hb : p ≤ d * (p - r)) :
    rounds d r + 1 ≤ rounds d p := by
  have hd : 0 < d := by
    by_contra hn
    have hz : d = 0 := by omega
    rw [hz,Nat.zero_mul] at hb
    omega
  rw [rounds_step hd hp]
  apply Nat.succ_le_succ
  apply roundsMono
  rw [Nat.le_div_iff_mul_le hd,Nat.mul_sub,Nat.mul_one]
  rw [Nat.mul_comm d,Nat.sub_mul] at hb
  omega



private theorem lgDrop {y u : ℕ} (hy : 0 < y) (h : 2 * y ≤ u) :
    lg y + 1 ≤ lg u := by
  have e := rounds_step (d := 2) (by decide) hy
  rw [show y * (2 - 1) = y from Nat.mul_one y] at e
  unfold lg
  rw [← e]
  exact roundsMono 2 (by omega)

theorem runExists [Fintype Q] {d : ℕ} {T : Pool} (t : g.Can d T)
    (U R : Pool) (hr : R ⊆ T) : ∃ h, g.Run U R h := by
  have aux (n : ℕ) :
      ∀ U R : Pool, R.card ≤ n → R ⊆ T → ∃ h, g.Run U R h := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V S hn hs
      by_cases hz : g.P S = 0
      · exact ⟨0,.stop hz⟩
      have hp := Nat.pos_of_ne_zero hz
      obtain ⟨q,b,hg⟩ := (g.greedy t V hs hp).1
      have sub (c : Bool) := (sideSub g S q c).trans hs
      have lt (c : Bool) := (shrink g hg.1.1 c).1.trans_le hn
      obtain ⟨i,hi⟩ := ih _ (lt b) V _ le_rfl (sub b)
      obtain ⟨j,hj⟩ := ih _ (lt (!b)) (g.side S q (!b)) _
        le_rfl (sub (!b))
      exact ⟨_,.step hp hg hi hj⟩
  exact aux R.card U R le_rfl hr

private theorem raiseCan {d e : ℕ} {R : Pool}
    (t : g.Can d R) (h : d ≤ e) : g.Can e R := by
  induction t generalizing e with
  | leaf hz => exact .leaf hz
  | node q _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .node q (fun b => ih b (Nat.le_of_succ_le_succ h))

theorem runCan {U R : Pool} {h : ℕ} (t : g.Run U R h) :
    g.Can h R := by
  induction t with
  | stop hz => exact .leaf hz
  | @step U R q b i j hp hg l r il ir =>
    apply Can.node q
    intro c
    by_cases e : c = b
    · subst c
      exact raiseCan g il (le_max_left _ _)
    · rw [otherBit e]
      exact raiseCan g ir (le_max_right _ _)

theorem bounds [Fintype Q] {d h : ℕ} {T U R : Pool}
    (t : g.Can d T) (run : g.Run U R h) :
    R ⊆ T → R ⊆ U →
    h ≤ R.card - 1 ∧ h ≤ (g.active R).card ∧
    h ≤ rounds d (g.P R) + lg U.card := by
  induction run with
  | stop _ => intro _ _; exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | @step U R q b i j hp hg l r il ir =>
    intro hr hu
    have sub (c : Bool) := (sideSub g R q c).trans hr
    obtain ⟨li,ai,pi⟩ := il (sub b) ((sideSub g R q b).trans hu)
    obtain ⟨lj,aj,pj⟩ := ir (sub (!b)) (fun _ h => h)
    obtain ⟨si,ti⟩ := shrink g hg.1.1 b
    obtain ⟨sj,tj⟩ := shrink g hg.1.1 (!b)
    have ni := card_pos.mpr (hg.1.1 b)
    have nj := card_pos.mpr (hg.1.1 (!b))
    have obstacle := (g.greedy t U hr hp).2 q b hg
    unfold gain at obstacle
    have drop := roundsDrop hp obstacle
    have mono := roundsMono d
      (show g.P (g.side R q (!b)) ≤ g.P R from
        card_le_card (edgeMono g (sideSub g R q (!b))))
    have maj := hg.1.2
    have part := parts g U q b
    have subcard := card_le_card (sideMono g q (!b) hu)
    have half := lgDrop nj
      (show 2 * (g.side R q (!b)).card ≤ U.card by omega)
    exact ⟨by omega,by omega,by omega⟩

theorem record [Fintype Q] {d : ℕ} {U R : Pool}
    (t : g.Can d R) (opt : ∀ e, g.Can e R → d ≤ e) (hu : R ⊆ U) :
    (∃ h, g.Run U R h) ∧
    ∀ h, g.Run U R h →
      d ≤ h ∧ h ≤ min (min (R.card - 1) (Fintype.card Q))
        (rounds d (g.P R) + lg U.card) := by
  refine ⟨g.runExists t U R (fun _ h => h),?_⟩
  intro h run
  obtain ⟨a,b,c⟩ := g.bounds t run (fun _ h => h) hu
  exact ⟨opt h (g.runCan run),le_min
    (le_min a (b.trans (card_le_univ _))) c⟩

theorem sharp :
    pairGame.P {0,1} = 1 ∧
    pairGame.Can 1 {0,1} ∧ ¬ pairGame.Can 0 {0,1} ∧
    (∃ q b, pairGame.Greedy {0,1} {0,1} q b) ∧
    ∀ q b, pairGame.Greedy {0,1} {0,1} q b →
      pairGame.P {0,1} = 1 * pairGame.gain {0,1} q b := by
  have p : pairGame.P {0,1} = 1 := by decide
  have t : pairGame.Can 1 {0,1} := by
    apply Can.node ()
    intro b
    apply Can.leaf
    cases b <;> decide
  have ne : ¬ pairGame.Can 0 {0,1} := by
    intro h
    cases h with
    | leaf hz => omega
  have gr := pairGame.greedy t {0,1} (R := {0,1})
    (fun _ h => h) (by omega)
  refine ⟨p,t,ne,gr.1,?_⟩
  intro q b h
  have lo := gr.2 q b h
  have hi : pairGame.gain {0,1} q b ≤ pairGame.P {0,1} :=
    Nat.sub_le _ _
  omega



end Game
end SGSD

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
  classical
  refine ⟨g.feasible R, fun _ t hp => g.greedy t U (fun _ h => h) hp, ?_, SGSD.Game.sharp⟩
  intro hc
  have ex := (g.feasible R).mpr hc
  have t := Nat.find_spec ex
  have opt : ∀ e, g.Can e R → Nat.find ex ≤ e :=
    fun _ h => Nat.find_min' ex h
  exact ⟨_, t, opt, g.record t opt hu⟩

namespace Storage

private lemma ramp (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (i.val : ℝ)) + (n : ℝ) = _
    rw [ih, Nat.cast_succ]
    ring

private lemma mark_sum (k n : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, mark k i) = k := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, mark k i) + (if n < k then 1 else 0) = k
      rw [ih h, if_neg (not_lt.mpr h), Nat.add_zero]
    · have ho : ∀ i : Fin (n + 1), mark k i = 1 := by
        intro i
        exact if_pos (by omega)
      have hs : (∑ i : Fin (n + 1), mark k i) = n + 1 := by simp [ho]
      rw [hs]
      omega

def spaced (n K : ℕ) : Layout n K where
  gap := spacedGap n K
  total := by
    unfold spacedGap
    rw [sum_add_distrib, mark_sum _ _ (Nat.mod_lt (n + 1) (by omega)).le]
    simpa [nsmul_eq_mul] using Nat.div_add_mod (n + 1) (K + 1)

noncomputable def excess (q k : ℕ) : ℝ :=
  ((k : ℝ) - q) * ((k : ℝ) - ((q : ℝ) + 1)) / 2

private lemma excess_spec (q k : ℕ) :
    0 ≤ excess q k ∧ (excess q k = 0 ↔ k = q ∨ k = q + 1) := by
  constructor
  · unfold excess
    apply div_nonneg _ (by norm_num)
    rcases le_or_gt k q with h | h
    · have hh : (k : ℝ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hh : (q : ℝ) + 1 ≤ k := by
        exact_mod_cast (show q + 1 ≤ k from h)
      exact mul_nonneg (by linarith) (by linarith)
  · have h : ((k : ℝ) - q) * ((k : ℝ) - ((q + 1 : ℕ) : ℝ)) =
          excess q k * 2 := by
      unfold excess
      push_cast
      ring
    constructor
    · intro hz
      rw [hz, zero_mul] at h
      simpa only [mul_eq_zero, sub_eq_zero, Nat.cast_inj] using h
    · rintro (h | h) <;> rw [h] <;> simp [excess]

theorem work_decomposition {n K : ℕ} (P : Layout n K) :
    work P = bound n K + ∑ i, excess ((n + 1) / (K + 1)) (P.gap i) := by
  let q := (n + 1) / (K + 1)
  have hs : (∑ i, (P.gap i : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast P.total
  calc
    work P = ∑ i, ((q : ℝ) * (P.gap i : ℝ) -
        (q : ℝ) * ((q : ℝ) + 1) / 2 + excess q (P.gap i)) := by
      unfold work
      apply sum_congr rfl
      intro i _
      rw [ramp]
      unfold excess
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
      simp only [bound, q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem prefix_materialization_policy_optimality (n K : ℕ) :
    work (spaced n K) = bound n K ∧
    ∀ P : Layout n K, bound n K ≤ work P ∧
      (work P = bound n K ↔ balanced P) ∧
      (¬ balanced P → bound n K < work P) := by
  have aux (P : Layout n K) :
      bound n K ≤ work P ∧ (work P = bound n K ↔ balanced P) := by
    have hn : ∀ i ∈ (univ : Finset (Fin (K + 1))),
        0 ≤ excess ((n + 1) / (K + 1)) (P.gap i) :=
      fun i _ => (excess_spec _ _).1
    constructor
    · rw [work_decomposition]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    · constructor
      · intro he i
        have hz : (∑ j, excess ((n + 1) / (K + 1)) (P.gap j)) = 0 := by
          linarith only [he, work_decomposition P]
        exact (excess_spec _ _).2.mp
          ((sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ i))
      · intro hb
        rw [work_decomposition,
          sum_eq_zero (fun i _ => (excess_spec _ _).2.mpr (hb i)),
          add_zero]
  have hc : balanced (spaced n K) := by
    intro i
    by_cases hi : i.val < (n + 1) % (K + 1) <;> simp [spaced, spacedGap, mark, hi]
  refine ⟨(aux _).2.mpr hc, ?_⟩
  intro P
  obtain ⟨hl, he⟩ := aux P
  exact ⟨hl, he, fun h => lt_of_le_of_ne hl (fun e => h (he.mp e.symm))⟩

def edge (n : ℕ) : Layout n 1 where
  gap := edgeGap n
  total := by
    unfold edgeGap
    rw [Fin.sum_univ_two]
    exact Nat.add_comm 1 n

theorem strict_edge_witness (n : ℕ) (hn : 3 ≤ n) :
    work (spaced n 1) < work (edge n) := by
  obtain ⟨hs, hp⟩ := prefix_materialization_policy_optimality n 1
  rw [hs]
  apply (hp (edge n)).2.2
  intro hb
  have h := hb 0
  change 1 = (n + 1) / 2 ∨ 1 = (n + 1) / 2 + 1 at h
  omega

theorem inclusive_optimality (n K : ℕ) :
    IsLeast {z : ℝ | ∃ P : InclusiveLayout (n + 1) (K + 1), work P = z}
      (bound n K) := by
  obtain ⟨h, hp⟩ := prefix_materialization_policy_optimality n K
  refine ⟨⟨spaced n K, h⟩, ?_⟩
  rintro z ⟨P, rfl⟩
  exact (hp P).1

end Storage

namespace Rent

theorem Online.upper {s : ℕ → ℝ} (hs : Online s) (n : ℕ) :
    s n ≤ 1 := by
  induction n with
  | zero => exact hs.start.le
  | succ n ih => exact (hs.down n).trans ih

theorem crossing {B : ℕ} {a : ℝ} {s t : ℕ → ℝ}
    (hB : 1 ≤ B) (hs : Online s) (ht : Online t) :
    ∃ n : ℕ, bill B a t (n + 1) ≤ bill B a s (n + 1) := by
  by_contra! h
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hm : 0 ≤ (B : ℝ) - 1 := sub_nonneg.mpr hb
  let w : ℕ → ℝ := fun n =>
    bill B a s n - bill B a t n + (B : ℝ) * (s n - t n)
  have w0 : w 0 = 0 := by simp [w,bill,hs.start,ht.start]
  have step (n : ℕ) :
      w (n + 1) = w n + (s (n + 1) - t (n + 1)) := by
    simp only [w,bill]
    ring
  have strict (n : ℕ) :
      w n < ((B : ℝ) - 1) * (s (n + 1) - t (n + 1)) := by
    have hn : w (n + 1) < (B : ℝ) * (s (n + 1) - t (n + 1)) := by
      dsimp only [w]
      linarith [h n]
    linarith [step n]
  have pos (n : ℕ) (hn : 0 ≤ w n) :
      0 < s (n + 1) - t (n + 1) := by
    by_contra! hd
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hm hd).trans hn))
      (strict n)
  have w1 : 0 < w 1 := by
    change 0 < w (0 + 1)
    rw [step,w0,zero_add]
    exact pos 0 w0.ge
  have growth (n : ℕ) :
      w 1 ≤ w (n + 1) ∧
      (n : ℝ) * w 1 ≤ ((B : ℝ) - 1) * w (n + 1) := by
    induction n with
    | zero =>
      exact ⟨le_rfl,by simpa using mul_nonneg hm w1.le⟩
    | succ n ih =>
      have hd := pos (n+1) (w1.le.trans ih.1)
      constructor
      · rw [step (n+1)]
        exact ih.1.trans (le_add_of_nonneg_right hd.le)
      · rw [Nat.cast_succ,step (n+1)]
        linarith [ih.1,ih.2,strict (n+1)]
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((((B : ℝ) - 1) * ((B : ℝ) - 1)) / w 1)
  have big : ((B : ℝ) - 1) * ((B : ℝ) - 1) < (n : ℝ) * w 1 :=
    (div_lt_iff₀ w1).mp hn
  have diff : s (n+1+1) - t (n+1+1) ≤ 1 := by
    linarith [hs.upper (n+1+1),ht.nn (n+1+1)]
  have cap : w (n+1) ≤ (B : ℝ) - 1 := by
    simpa only [mul_one] using
      (strict (n+1)).le.trans (mul_le_mul_of_nonneg_left diff hm)
  exact (not_le_of_gt big)
    ((growth n).2.trans (mul_le_mul_of_nonneg_left cap hm))

theorem shifted_rent_minimax (B : ℕ) (a : ℝ)
    (hB : 1 ≤ B) (ha : 0 ≤ a) :
    Online (star B a) ∧
    (∀ n, bill B a (star B a) n = rate B a * offline B a n) ∧
    (∀ s, Online s → ∃ n, rate B a * offline B a (n + 1) ≤
      bill B a s (n + 1)) := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < (B : ℝ) := by linarith
  have hq : 0 ≤ q B := div_nonneg (sub_nonneg.mpr hb) hb0.le
  have hq1 : q B < 1 := by
    unfold q
    exact (div_lt_one hb0).mpr (by linarith)
  have power (i : ℕ) : q B ^ i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hq i) hq1.le).trans ih
  have hp : q B ^ B < 1 := by
    have e : q B ^ B = q B ^ (B - 1) * q B := by
      rw [← pow_succ,Nat.sub_add_cancel hB]
    rw [e]
    exact (mul_le_of_le_one_left hq (power (B - 1))).trans_lt hq1
  have den : 0 < a + 1 - q B ^ B := by linarith
  have hr : 1 ≤ rate B a := by
    unfold rate
    apply (le_div_iff₀ den).mpr
    linarith [pow_nonneg hq B]
  have hr0 : 0 ≤ rate B a := by linarith
  have balance : rate B a * (a + 1 - q B ^ B) = a + 1 := by
    unfold rate
    exact div_mul_cancel₀ _ den.ne'
  have qb : (B : ℝ) * q B = (B : ℝ) - 1 := by
    unfold q
    rw [mul_comm]
    exact div_mul_cancel₀ _ hb0.ne'
  have hs : Online (star B a) := by
    constructor
    · simp only [star,Nat.sub_zero]
      linarith only [balance]
    · intro n
      exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr hr))
        (mul_nonneg hr0 (sub_nonneg.mpr (power (B-n))))
    · intro n
      have he : q B ^ (B-n) ≤ q B ^ (B-(n+1)) := by
        by_cases hn : n < B
        · rw [show B-n = B-(n+1)+1 by omega,pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hq _) hq1.le
        · rw [Nat.sub_eq_zero_of_le (by omega : B ≤ n),
              Nat.sub_eq_zero_of_le (by omega : B ≤ n+1)]
      unfold star
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hr0)
  have eqCost (n : ℕ) :
      bill B a (star B a) n = rate B a * offline B a n := by
    induction n with
    | zero => simp [bill,offline]
    | succ n ih =>
      rw [bill,ih]
      unfold offline
      by_cases hn : n < B
      · rw [min_eq_left (show n+1 ≤ B by omega),
            min_eq_left hn.le,Nat.cast_succ]
        simp only [star]
        rw [show B-n = B-(n+1)+1 by omega,pow_succ]
        linear_combination -(rate B a * q B ^ (B-(n+1))) * qb
      · have hn' : B ≤ n := by omega
        have hn'' : B ≤ n+1 := by omega
        rw [min_eq_right hn'',min_eq_right hn',Nat.cast_succ]
        simp only [star,Nat.sub_eq_zero_of_le hn',
          Nat.sub_eq_zero_of_le hn'',pow_zero]
        ring
  refine ⟨hs,eqCost,?_⟩
  intro s h
  obtain ⟨n,hn⟩ := crossing (a := a) hB h hs
  exact ⟨n,(eqCost (n+1)).symm.le.trans hn⟩

theorem specialization :
    rate 2 1 = 8 / 7 ∧ (8 / 7 : ℝ) < 7 / 6 ∧
      (7 / 6 : ℝ) < 5 / 4 := by
  norm_num [rate,q]



end Rent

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
  obtain ⟨hs, hp⟩ := Storage.prefix_materialization_policy_optimality n K
  refine ⟨⟨⟨Storage.spaced n K, rfl, hs⟩, hp, ?_, Storage.inclusive_optimality n K⟩,
    Rent.shifted_rent_minimax B a hB ha, Rent.specialization⟩
  intro hn3
  exact ⟨Storage.spaced n 1, Storage.edge n, rfl, rfl, Storage.strict_edge_witness n hn3⟩

noncomputable section

namespace DisclosureGame

variable {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)

lemma Lpos : 0 < g.L := g.inspect_pos.trans g.inspect_lt_accept

lemma Rpos : 0 < g.R := by
  by_contra! h
  exact (g.inspect_pos.trans g.inspect_lt_reject).not_ge
    (mul_nonpos_of_nonpos_of_nonneg h g.good_pos.le)

lemma Hpos : 0 < g.threshold :=
  div_pos (mul_pos g.good_pos g.inspect_pos) (sub_pos.mpr g.inspect_lt_accept)

lemma crossing : g.c * (g.G + g.threshold) = g.L * g.threshold := by
  have h : g.threshold * (g.L - g.c) = g.G * g.c :=
    div_mul_cancel₀ _ (sub_pos.mpr g.inspect_lt_accept).ne'
  linarith

lemma formula (t : M) :
    g.claimedMinimum t = min (g.L * g.B_imitate t) (g.L * g.threshold) := by
  unfold claimedMinimum threshold
  congr 1
  ring

lemma cap_nonneg (b : β) (m : M) : 0 ≤ g.cap b m := by
  unfold cap
  split
  · exact g.bad_nonneg b
  · exact le_rfl

lemma Bnonneg (m : M) : 0 ≤ g.B_imitate m :=
  sum_nonneg fun b _ => g.cap_nonneg b m

lemma possible {b : β} {m : M} (hp : 0 < g.p b) (hc : g.CanSend b m) :
    0 < g.B_imitate m := by
  have h : g.cap b m ≤ g.B_imitate m :=
    single_le_sum (fun i _ => g.cap_nonneg i m) (mem_univ b)
  exact lt_of_lt_of_le (by simpa only [cap, if_pos hc] using hp) h

lemma Bbound (m : M) : g.B_imitate m ≤ 1 - g.G := by
  have h : g.B_imitate m ≤ ∑ b, g.p b := by
    apply sum_le_sum
    intro b _
    unfold cap
    split
    · exact le_rfl
    · exact g.bad_nonneg b
  exact h.trans (le_of_eq (by linarith only [g.mass]))

lemma trap_bounds (t : M) : 0 ≤ g.trapped t ∧ g.trapped t ≤ g.B_imitate t := by
  unfold trapped forced B_imitate
  constructor
  · apply sum_nonneg
    intro b _
    split
    · exact g.bad_nonneg b
    · exact le_rfl
  · apply sum_le_sum
    intro b _
    by_cases h : ∀ m, g.CanSend b m → m = t
    · have e := h _ (g.silence b)
      have hc : g.CanSend b t := e ▸ g.silence b
      unfold cap
      exact le_of_eq (Eq.trans (if_pos h) (Eq.symm (if_pos hc)))
    · simp only [if_neg h]
      exact g.cap_nonneg b t

lemma trap_zero {t : M} (ht : t ≠ g.m0) : g.trapped t = 0 := by
  unfold trapped forced
  apply sum_eq_zero
  intro b _
  have n : ¬∀ m, g.CanSend b m → m = t :=
    fun h => ht (h _ (g.silence b)).symm
  exact if_neg n

lemma scale {s : DisclosureStrategy β M} {m : M} {A I D d : ℝ} (hd : 0 < d) :
    Response s m (A * d) (I * d) (D * d) ↔ Response s m A I D := by
  have e (x y : ℝ) : x * d ≤ y * d ↔ x ≤ y :=
    ⟨fun h => le_of_not_gt fun k => (mul_lt_mul_of_pos_right k hd).not_ge h,
      fun h => mul_le_mul_of_nonneg_right h hd.le⟩
  simp only [Response, e]

variable {g} {s : DisclosureStrategy β M}

lemma priced (h : g.DisclosurePBE s) (m : M) :
    0 ≤ g.poolLoss s m ∧ g.poolLoss s m ≤ g.inspectLoss s m ∧
    (0 < s.accept m → g.poolLoss s m = g.acceptLoss s m) ∧
    (0 < s.inspect m → g.poolLoss s m = g.inspectLoss s m ∧
      g.inspectLoss s m ≤ g.acceptLoss s m) ∧
    (0 < s.reject m → g.poolLoss s m = g.rejectLoss s m) := by
  have x := mul_nonneg g.good_pos.le (h.good_nonneg m)
  have y : 0 ≤ g.badPool s m :=
    sum_nonneg fun b _ => mul_nonneg (g.bad_nonneg b) (h.bad_nonneg b m)
  have nn : 0 ≤ g.poolMass s m := add_nonneg x y
  have o : Response s m (g.acceptLoss s m) (g.inspectLoss s m)
      (g.rejectLoss s m) := by
    by_cases hd : 0 < g.poolMass s m
    · obtain ⟨μ, hv⟩ := h.beliefs
      obtain ⟨hg, hb⟩ := (hv m).bayes hd
      have eb : (∑ b, (μ m).bad b) * g.poolMass s m = g.badPool s m := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ => hb b
      have r := (scale (s := s) (m := m)
        (A := g.L * ∑ b, (μ m).bad b) (I := g.c)
        (D := g.R * (μ m).good) hd).mpr (hv m).optimal
      rw [mul_assoc, eb, mul_assoc g.R, hg] at r
      exact r
    · have e := le_antisymm (not_lt.mp hd) nn
      change 0 ≤ g.goodPool s m at x
      have ez : g.goodPool s m + g.badPool s m = 0 := e
      have ex : g.goodPool s m = 0 :=
        le_antisymm ((le_add_of_nonneg_right y).trans ez.le) x
      have ey : g.badPool s m = 0 :=
        le_antisymm ((le_add_of_nonneg_left x).trans ez.le) y
      simp [Response, acceptLoss, inspectLoss, rejectLoss, ex, ey, e]
  let k := min (g.acceptLoss s m) (min (g.inspectLoss s m) (g.rejectLoss s m))
  have ea (u : 0 < s.accept m) : g.acceptLoss s m = k :=
    (min_eq_left (le_min (o.1 u).1 (o.1 u).2)).symm
  have ei (u : 0 < s.inspect m) : g.inspectLoss s m = k := by
    unfold k
    rw [min_eq_left (o.2.1 u).2, min_eq_right (o.2.1 u).1]
  have er (u : 0 < s.reject m) : g.rejectLoss s m = k := by
    unfold k
    rw [min_eq_right (o.2.2 u).2, min_eq_right (o.2.2 u).1]
  have w (a b : ℝ) (ha : 0 ≤ a) (f : 0 < a → b = k) : a * b = a * k := by
    rcases ha.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · rw [f e]
  have ek : g.poolLoss s m = k := by
    unfold poolLoss
    rw [w _ _ (h.accept_nonneg m) ea, w _ _ (h.inspect_nonneg m) ei,
      w _ _ (h.reject_nonneg m) er, ← add_mul, ← add_mul, h.buyer_total, one_mul]
  rw [ek]
  exact ⟨le_min (mul_nonneg g.Lpos.le y)
    (le_min (mul_nonneg g.inspect_pos.le nn) (mul_nonneg g.Rpos.le x)),
    (min_le_right _ _).trans (min_le_left _ _),
    fun u => (ea u).symm, fun u => ⟨(ei u).symm, (o.2.1 u).1⟩,
    fun u => (er u).symm⟩

lemma clean_accept (h : g.DisclosurePBE s) {m : M} (hm : g.B_imitate m = 0) :
    s.accept m = 1 ∧ s.inspect m = 0 ∧ s.reject m = 0 := by
  obtain ⟨μ, hv⟩ := h.beliefs
  have z (b : β) : (μ m).bad b = 0 := by
    apply le_antisymm _ ((hv m).bad_nonneg b)
    apply le_of_not_gt
    intro hb
    obtain ⟨hp, hc⟩ := (hv m).support b hb
    exact (g.possible hp hc).ne' hm
  have eg := (hv m).total
  simp [z] at eg
  have o := (hv m).optimal
  simp only [z, sum_const_zero, mul_zero, eg, mul_one, Response] at o
  have i : s.inspect m = 0 :=
    le_antisymm (le_of_not_gt fun u => g.inspect_pos.not_ge (o.2.1 u).1)
      (h.inspect_nonneg m)
  have r : s.reject m = 0 :=
    le_antisymm (le_of_not_gt fun u => g.Rpos.not_ge (o.2.2 u).1)
      (h.reject_nonneg m)
  have a := h.buyer_total m
  rw [i, r, add_zero, add_zero] at a
  exact ⟨a, i, r⟩

lemma safe_of_support (h : g.DisclosurePBE s) {t : M} (ht : 0 < s.good t) :
    g.Safe t := by
  intro m hm
  obtain ⟨a, i, _⟩ := clean_accept h hm
  have e := h.good_optimal t ht m
  unfold goodPayoff at e
  rw [a, i, add_zero, mul_one] at e
  have u : s.accept t + s.inspect t ≤ 1 :=
    (le_add_of_nonneg_right (h.reject_nonneg t)).trans (h.buyer_total t).le
  exact e.trans (mul_le_of_le_one_right (g.value_pos t).le u)

lemma capture (h : g.DisclosurePBE s) (P : M → Prop) (Q : β → Prop)
    (hc : ∀ b, Q b → ∀ m, 0 < s.bad b m → P m) :
    (∑ b, if Q b then g.p b else 0) ≤
      ∑ m ∈ univ.filter P, g.badPool s m := by
  unfold badPool
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← mul_sum]
  by_cases q : Q b
  · have e : ∑ m ∈ univ.filter P, s.bad b m = 1 := by
      rw [sum_filter, ← h.bad_total b]
      apply sum_congr rfl
      intro m _
      by_cases p : P m
      · simp [p]
      · have z : s.bad b m = 0 :=
          le_antisymm (le_of_not_gt fun u => p (hc b q m u))
            (h.bad_nonneg b m)
        simp only [if_neg p, z]
    simp [q, e]
  · rw [if_neg q]
    exact mul_nonneg (g.bad_nonneg b) (sum_nonneg fun m _ => h.bad_nonneg b m)

/-- The support-sensitive lower bound, including trapped bad types. -/
theorem support_lower (h : g.DisclosurePBE s) (k : ℝ)
    (hk : ∀ m, 0 < s.good m → k ≤ g.B_imitate m) :
    g.supportBound s k ≤ g.buyerLoss s := by
  have sub (T : Finset M) : ∑ m ∈ T, g.poolLoss s m ≤ g.buyerLoss s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) fun m _ _ => (priced h m).1
  by_cases ha : ∃ t, 0 < s.good t ∧ 0 < s.accept t
  · obtain ⟨t, ht, at'⟩ := ha
    let P := fun m => 0 < s.accept m
    have e := capture h P (fun b => g.CanSend b t) (by
      intro b hb m hm
      have u := h.bad_optimal b m hm t hb
      have v := (mul_pos (g.value_pos t) at').trans_le u
      exact pos_of_mul_pos_right v (g.value_pos m).le)
    unfold supportBound
    refine (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left ((hk t ht).trans e) g.Lpos.le).trans ?_)
    rw [mul_sum]
    refine le_trans ?_ (sub (univ.filter P))
    apply sum_le_sum
    intro m hm
    exact ((priced h m).2.2.1 (mem_filter.mp hm).2).symm.le
  have pos : ∃ j, 0 < s.accept j + s.inspect j := by
    by_contra! hn
    have e : ∀ m, g.rejectLoss s m ≤ g.inspectLoss s m := by
      intro m
      have r : 0 < s.reject m := by
        linarith only [h.buyer_total m, hn m]
      rw [← (priced h m).2.2.2.2 r]
      exact (priced h m).2.1
    have f := sum_le_sum (s := univ) (fun m _ => e m)
    have u : ∑ m, g.goodPool s m = g.G := by
      unfold goodPool
      rw [← mul_sum, h.good_total, mul_one]
    have v : ∑ m, g.badPool s m = ∑ b, g.p b := by
      unfold badPool
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← mul_sum, h.bad_total, mul_one]
    unfold rejectLoss inspectLoss poolMass at f
    rw [← mul_sum, ← mul_sum, sum_add_distrib, u, v, g.mass, mul_one] at f
    exact g.inspect_lt_reject.not_ge f
  obtain ⟨j, hj⟩ := pos
  let P := fun m => 0 < s.good m
  let T := univ.filter P
  have hi (m : M) (hm : m ∈ T) : 0 < s.inspect m := by
    have u : 0 < s.good m := (mem_filter.mp hm).2
    have v := (mul_pos (g.value_pos j) hj).trans_le (h.good_optimal m u j)
    have w := pos_of_mul_pos_right v (g.value_pos m).le
    have a : s.accept m ≤ 0 := le_of_not_gt fun z => ha ⟨m, u, z⟩
    change 0 < s.accept m + s.inspect m at w
    exact lt_of_not_ge fun n => w.not_ge (add_nonpos a n)
  have good : ∑ m ∈ T, g.goodPool s m = g.G := by
    have hT : ∑ m ∈ T, s.good m = 1 := by
      unfold T
      rw [sum_filter, ← h.good_total]
      apply sum_congr rfl
      intro m _
      by_cases p : P m
      · exact if_pos p
      · exact Eq.trans (if_neg p)
          (Eq.symm (le_antisymm (not_lt.mp p) (h.good_nonneg m)))
    unfold goodPool
    rw [← mul_sum, hT, mul_one]
  let z := ∑ m ∈ T, g.badPool s m
  have cost : ∑ m ∈ T, g.inspectLoss s m = g.c * (g.G + z) := by
    unfold inspectLoss poolMass
    rw [← mul_sum, sum_add_distrib, good]
  have ge : g.threshold ≤ z := by
    have e := sum_le_sum (s := T)
      (fun m hm => ((priced h m).2.2.2.1 (hi m hm)).2)
    rw [cost] at e
    unfold acceptLoss at e
    rw [← mul_sum] at e
    change g.c * (g.G + z) ≤ g.L * z at e
    unfold threshold
    apply (div_le_iff₀ (sub_pos.mpr g.inspect_lt_accept)).mpr
    linarith only [e]
  have ff : g.forced P ≤ z := by
    have c := capture h P (fun b => ∀ m, g.CanSend b m → P m)
      (fun b hb m hm => hb m (h.verifiable b m hm))
    refine le_trans ?_ (le_trans c ?_)
    · unfold forced
      apply sum_le_sum
      intro b _
      by_cases hb : ∀ m, g.CanSend b m → P m
      · exact le_of_eq (Eq.trans (if_pos hb) (Eq.symm (if_pos hb)))
      · exact le_of_eq (Eq.trans (if_neg hb) (Eq.symm (if_neg hb)))
    · refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
      unfold T
      ext m
      exact Iff.trans mem_filter (Iff.symm mem_filter)
  have ec : ∑ m ∈ T, g.poolLoss s m = g.c * (g.G + z) := by
    rw [← cost]
    exact sum_congr rfl fun m hm => ((priced h m).2.2.2.1 (hi m hm)).1
  unfold supportBound
  refine (min_le_right _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl g.G) (max_le ge ff)) g.inspect_pos.le).trans ?_
  rw [← ec]
  exact sub T

theorem lower (h : g.DisclosurePBE s) (t : M)
    (ht : ∀ m, g.B_imitate t ≤ g.B_imitate m) :
    g.claimedMinimum t ≤ g.buyerLoss s := by
  rw [g.formula]
  refine le_trans ?_ (support_lower h (g.B_imitate t) (fun m _ => ht m))
  unfold supportBound
  apply min_le_min le_rfl
  rw [← g.crossing]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_refl g.G) (le_max_left _ _)) g.inspect_pos.le

variable (g)

lemma normalize (s : DisclosureStrategy β M) (m : M)
    (x : ℝ) (y : β → ℝ) (hx : 0 ≤ x) (hy : ∀ b, 0 ≤ y b)
    (hd : 0 < x + ∑ b, y b)
    (hs : ∀ b, 0 < y b → 0 < g.p b ∧ g.CanSend b m)
    (hb : 0 < g.poolMass s m →
      x = g.goodPool s m ∧ ∀ b, y b = g.p b * s.bad b m)
    (ho : Response s m (g.L * ∑ b, y b) (g.c * (x + ∑ b, y b)) (g.R * x)) :
    ∃ μ : DisclosureBeliefs β, g.Valid s m μ := by
  let d := x + ∑ b, y b
  change 0 < d at hd
  have sdiv : (∑ b, y b) / d = ∑ b, y b / d := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun b _ => by rw [div_eq_mul_inv]
  refine ⟨⟨x / d, fun b => y b / d⟩, div_nonneg hx hd.le,
    fun b => div_nonneg (hy b) hd.le, ?_, ?_, ?_, ?_⟩
  · change x / d + ∑ b, y b / d = 1
    rw [← sdiv, ← add_div]
    exact div_self hd.ne'
  · intro b h
    change 0 < y b / d at h
    apply hs b
    have u := (lt_div_iff₀ hd).mp h
    rwa [zero_mul] at u
  · intro h
    obtain ⟨ex, ey⟩ := hb h
    have ed : g.poolMass s m = d := by
      unfold poolMass badPool d
      rw [ex]
      exact congrArg (g.goodPool s m + ·) (sum_congr rfl fun b _ => (ey b).symm)
    change x / d * g.poolMass s m = _ ∧ ∀ b, y b / d * g.poolMass s m = _
    rw [ed, div_mul_cancel₀ _ hd.ne']
    exact ⟨ex, fun b => (div_mul_cancel₀ _ hd.ne').trans (ey b)⟩
  · change Response s m (g.L * ∑ b, y b / d) g.c (g.R * (x / d))
    apply (scale (s := s) (m := m)
      (A := g.L * ∑ b, y b / d) (I := g.c)
      (D := g.R * (x / d)) hd).mp
    rw [← sdiv, mul_assoc, div_mul_cancel₀ _ hd.ne',
      mul_assoc g.R, div_mul_cancel₀ _ hd.ne']
    exact ho

lemma rows (t : M) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : g.B_imitate t ≤ g.threshold → q = 1) :
    ∃ y : β → M → ℝ,
      (∀ b m, 0 ≤ y b m) ∧ (∀ b, ∑ m, y b m = 1) ∧
      (∀ b m, 0 < y b m → g.CanSend b m) ∧
      (∀ b m, 0 < y b m → ∀ j, g.CanSend b j →
        g.v j * g.bid t j ≤ g.v m * g.bid t m) ∧
      (∑ b, g.p b * y b t) = (1 - q) * g.trapped t + q * g.B_imitate t := by
  have one (b : β) : ∃ f : M → ℝ,
      (∀ m, 0 ≤ f m) ∧ (∑ m, f m = 1) ∧
      (∀ m, 0 < f m → g.CanSend b m) ∧
      (∀ m, 0 < f m → ∀ j, g.CanSend b j →
        g.v j * g.bid t j ≤ g.v m * g.bid t m) ∧
      g.p b * f t =
        (1 - q) * (if ∀ m, g.CanSend b m → m = t then g.p b else 0) +
          q * g.cap b t := by
    have an (j m : M) : 0 ≤ atomAt j m := by
      unfold atomAt
      split <;> norm_num
    by_cases hp : g.p b = 0
    · let T := univ.filter (g.CanSend b)
      have ne : T.Nonempty := ⟨g.m0, mem_filter.mpr ⟨mem_univ _, g.silence b⟩⟩
      obtain ⟨j, hj, hj'⟩ := exists_max_image T (fun m => g.v m * g.bid t m) ne
      refine ⟨atomAt j, an j, by simp [atomAt], ?_, ?_, ?_⟩
      · intro m hm
        have e : j = m := by
          by_contra h
          simp [atomAt, h] at hm
        exact e ▸ (mem_filter.mp hj).2
      · intro m hm u hu
        have e : j = m := by
          by_contra h
          simp [atomAt, h] at hm
        rw [← e]
        exact hj' u (mem_filter.mpr ⟨mem_univ _, hu⟩)
      · simp [hp, cap]
    have pb := lt_of_le_of_ne (g.bad_nonneg b) (Ne.symm hp)
    obtain ⟨j, hj, ej⟩ :
        ∃ j, g.CanSend b j ∧ (j = t ↔ ∀ m, g.CanSend b m → m = t) := by
      by_cases e : ∀ m, g.CanSend b m → m = t
      · exact ⟨g.m0, g.silence b, iff_of_true (e _ (g.silence b)) e⟩
      · have f : ∃ j, g.CanSend b j ∧ j ≠ t := by
          by_contra! hn
          exact e hn
        obtain ⟨j, hj, ne⟩ := f
        exact ⟨j, hj, iff_of_false ne e⟩
    let k := if g.CanSend b t then t else j
    have hk : g.CanSend b k := by
      unfold k
      split
      · assumption
      · exact hj
    have ek : k = t ↔ g.CanSend b t :=
      ⟨fun e => e ▸ hk, fun h => by simp [k, h]⟩
    let f := fun m => (1 - q) * atomAt j m + q * atomAt k m
    refine ⟨f, fun m => add_nonneg (mul_nonneg (sub_nonneg.mpr hq') (an j m))
      (mul_nonneg hq (an k m)), ?_, ?_, ?_, ?_⟩
    · unfold f
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have aj : ∑ m, atomAt j m = 1 := by simp [atomAt]
      have ak : ∑ m, atomAt k m = 1 := by simp [atomAt]
      rw [aj, ak, mul_one, mul_one, sub_add_cancel]
    · intro m hm
      by_contra hc
      have a : j ≠ m := fun e => hc (e ▸ hj)
      have d : k ≠ m := fun e => hc (e ▸ hk)
      simp [f, atomAt, a, d] at hm
    · intro m hm u hu
      by_cases e : u = t ∧ g.B_imitate t ≤ g.threshold
      · obtain ⟨eu, e⟩ := e
        subst u
        have kt : k = t := ek.mpr hu
        have em : m = t := by
          by_contra ne
          simp [f, ha e, atomAt, kt, Ne.symm ne] at hm
        rw [em]
      · have az : g.bid t u = 0 := by
          by_cases et : u = t
          · have n : ¬g.B_imitate t ≤ g.threshold := fun l => e ⟨et, l⟩
            simp [bid, et, n]
          · simp [bid, et, (g.possible pb hu).ne']
        rw [az, mul_zero]
        apply mul_nonneg (g.value_pos m).le
        unfold bid
        split <;> split <;> norm_num
    · have aj : g.p b * atomAt j t =
          (if ∀ m, g.CanSend b m → m = t then g.p b else 0) := by
        by_cases a : j = t
        · rw [if_pos (ej.mp a)]
          simp [atomAt, a]
        · have n := mt ej.mpr a
          rw [if_neg n]
          simp [atomAt, a]
      have ak : g.p b * atomAt k t = g.cap b t := by
        unfold cap
        by_cases a : k = t
        · rw [if_pos (ek.mp a)]
          simp [atomAt, a]
        · have n := mt ek.mpr a
          rw [if_neg n]
          simp [atomAt, a]
      unfold f
      rw [← aj, ← ak]
      ring
  choose y hn ht hv ho he using one
  refine ⟨y, hn, ht, hv, ho, ?_⟩
  unfold trapped forced B_imitate
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun b _ => he b)

/-- Every feasible target mass above the inspection cutoff is implementable. -/
theorem realize (t : M) (safe : g.Safe t) (z : ℝ)
    (hf : g.trapped t ≤ z) (hb : z ≤ g.B_imitate t)
    (hz : z = g.B_imitate t ∨ g.threshold ≤ z) :
    ∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧ g.badPool s t = z ∧
      s.accept t = (if g.B_imitate t ≤ g.threshold then 1 else 0) ∧
      s.inspect t = (if g.B_imitate t ≤ g.threshold then 0 else 1) ∧
      g.buyerLoss s = min (g.L * z) (g.c * (g.G + z)) := by
  have za (h : g.B_imitate t ≤ g.threshold) : z = g.B_imitate t := by
    rcases hz with e | e
    · exact e
    · exact le_antisymm hb (h.trans e)
  obtain ⟨q, q0, q1, qa, qe⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      (g.B_imitate t ≤ g.threshold → q = 1) ∧
      (1 - q) * g.trapped t + q * g.B_imitate t = z := by
    by_cases e : z = g.B_imitate t
    · exact ⟨1, zero_le_one, le_rfl, fun _ => rfl, by simp [e]⟩
    have d : 0 < g.B_imitate t - g.trapped t :=
      sub_pos.mpr (hf.trans_lt (lt_of_le_of_ne hb e))
    refine ⟨(z - g.trapped t) / (g.B_imitate t - g.trapped t),
      div_nonneg (sub_nonneg.mpr hf) d.le,
      (div_le_iff₀ d).mpr (by
        rw [one_mul]
        exact sub_le_sub hb le_rfl),
      fun h => (e (za h)).elim, ?_⟩
    have eq := div_mul_cancel₀ (z - g.trapped t) d.ne'
    linarith only [eq]
  obtain ⟨y, yn, yt, yv, yo, ye⟩ := g.rows t q q0 q1 qa
  let s := g.plan t y
  have ez : g.badPool s t = z := ye.trans qe
  have gn (m : M) : 0 ≤ s.good m := by
    change 0 ≤ atomAt t m
    unfold atomAt
    split <;> norm_num
  have bn (m : M) : 0 ≤ g.badPool s m :=
    sum_nonneg fun b _ => mul_nonneg (g.bad_nonneg b) (yn b m)
  have zero (m : M) (em : g.B_imitate m = 0) : g.badPool s m = 0 := by
    apply sum_eq_zero
    intro b _
    by_cases e : g.p b = 0
    · simp [e]
    have hp := lt_of_le_of_ne (g.bad_nonneg b) (Ne.symm e)
    have ey : y b m = 0 := le_antisymm (le_of_not_gt fun u =>
      (g.possible hp (yv b m u)).ne' em) (yn b m)
    change g.p b * y b m = 0
    rw [ey, mul_zero]
  have eb (m : M) : 0 ≤ g.bid t m ∧ g.bid t m ≤ 1 := by
    unfold bid
    split <;> split <;> norm_num
  have gt : g.goodPool s t = g.G := by simp [s, plan, goodPool, atomAt]
  have mt : g.poolMass s t = g.G + z := by rw [poolMass, gt, ez]
  have cz : g.c * (g.G + z) ≤ g.R * g.G := by
    have u := hb.trans (g.Bbound t)
    exact (mul_le_of_le_one_right g.inspect_pos.le
      (show g.G + z ≤ 1 by linarith only [u])).trans g.inspect_lt_reject.le
  have low (a : g.B_imitate t ≤ g.threshold) : g.L * z ≤ g.c * (g.G + z) := by
    have u := (le_div_iff₀ (sub_pos.mpr g.inspect_lt_accept)).mp (hb.trans a)
    linarith only [u]
  have high (a : ¬g.B_imitate t ≤ g.threshold) :
      g.c * (g.G + z) ≤ g.L * z := by
    have u : g.threshold ≤ z := by
      rcases hz with e | e
      · rw [e]
        exact (lt_of_not_ge a).le
      · exact e
    have w := (div_le_iff₀ (sub_pos.mpr g.inspect_lt_accept)).mp u
    linarith only [w]
  have localOpt (m : M) (hd : 0 < g.poolMass s m) :
      Response s m (g.acceptLoss s m) (g.inspectLoss s m) (g.rejectLoss s m) := by
    by_cases e : m = t
    · subst m
      unfold acceptLoss inspectLoss rejectLoss
      rw [ez, mt, gt]
      by_cases a : g.B_imitate t ≤ g.threshold
      · simp [Response, s, plan, bid, a, low a, (low a).trans cz]
      · simp [Response, s, plan, bid, a, high a, cz]
    · have ex : g.goodPool s m = 0 := by
        simp [s, plan, goodPool, atomAt, Ne.symm e]
      have n : g.B_imitate m ≠ 0 := by
        intro u
        rw [poolMass, ex, zero m u, add_zero] at hd
        exact lt_irrefl _ hd
      have a : s.accept m = 0 := by simp [s, plan, bid, e, n]
      have i : s.inspect m = 0 := by simp [s, plan, e]
      have r : g.rejectLoss s m = 0 := by rw [rejectLoss, ex, mul_zero]
      unfold Response
      rw [a, i, r]
      refine ⟨fun u => (lt_irrefl _ u).elim,
        fun u => (lt_irrefl _ u).elim, fun _ => ?_⟩
      exact ⟨mul_nonneg g.Lpos.le (bn m), mul_nonneg g.inspect_pos.le hd.le⟩
  have bel (m : M) : ∃ μ, g.Valid s m μ := by
    by_cases hd : 0 < g.poolMass s m
    · refine g.normalize s m (g.goodPool s m) (fun b => g.p b * y b m)
        (mul_nonneg g.good_pos.le (gn m))
        (fun b => mul_nonneg (g.bad_nonneg b) (yn b m)) hd ?_
        (fun _ => ⟨rfl, fun _ => rfl⟩) (localOpt m hd)
      intro b u
      exact ⟨pos_of_mul_pos_left u (yn b m),
        yv b m (pos_of_mul_pos_right u (g.bad_nonneg b))⟩
    have e : m ≠ t := by
      intro h
      subst m
      apply hd
      rw [poolMass, gt]
      exact add_pos_of_pos_of_nonneg g.good_pos (bn t)
    by_cases u : g.B_imitate m = 0
    · refine g.normalize s m 1 (fun _ => 0) zero_le_one
        (fun _ => le_rfl) (by simp) (fun _ h => (lt_irrefl _ h).elim)
        (fun h => (hd h).elim) ?_
      simp [Response, s, plan, bid, e, u, g.inspect_pos.le, g.Rpos.le]
    · have bp := lt_of_le_of_ne (g.Bnonneg m) (Ne.symm u)
      refine g.normalize s m 0 (fun b => g.cap b m) le_rfl
        (fun b => g.cap_nonneg b m) (by simpa [B_imitate] using bp)
        ?_ (fun h => (hd h).elim) ?_
      · intro b h
        by_cases c : g.CanSend b m
        · exact ⟨by simpa [cap, c] using h, c⟩
        · simp [cap, c] at h
      · have a := mul_nonneg g.Lpos.le bp.le
        have i := mul_nonneg g.inspect_pos.le bp.le
        change Response s m (g.L * g.B_imitate m)
          (g.c * (0 + g.B_imitate m)) (g.R * 0)
        simp [Response, s, plan, bid, e, u, a, i]
  choose μ hμ using bel
  have pbe : g.DisclosurePBE s := by
    refine ⟨gn, by simp [s, plan, atomAt], yn, yt, yv,
      fun m => (eb m).1, ?_, ?_, ?_, ?_, yo, ⟨μ, hμ⟩⟩
    · intro m
      change 0 ≤ if m = t then 1 - g.bid t m else 0
      split
      · exact sub_nonneg.mpr (eb m).2
      · exact le_rfl
    · intro m
      change 0 ≤ if m = t then 0 else 1 - g.bid t m
      split
      · exact le_rfl
      · exact sub_nonneg.mpr (eb m).2
    · intro m
      by_cases e : m = t <;>
        simp only [s, plan, e, ite_true, ite_false, add_zero] <;> ring
    · intro m hm j
      have r : t = m := by
        by_contra n
        simp [s, plan, atomAt, n] at hm
      subst m
      have payoff : g.goodPayoff s t = g.v t := by
        simp only [goodPayoff, s, plan, ite_true]
        ring
      rw [payoff]
      by_cases e : j = t
      · rw [e, payoff]
      · by_cases a : g.B_imitate j = 0
        · simpa [goodPayoff, s, plan, bid, e, a] using safe j a
        · simpa [goodPayoff, s, plan, bid, e, a] using (g.value_pos t).le
  refine ⟨s, pbe, by simp [s, plan, atomAt], ez,
    by simp [s, plan, bid], ?_, ?_⟩
  · by_cases a : g.B_imitate t ≤ g.threshold <;> simp [s, plan, bid, a]
  · unfold buyerLoss
    rw [sum_eq_single t]
    · by_cases a : g.B_imitate t ≤ g.threshold
      · rw [min_eq_left (low a), (priced pbe t).2.2.1
          (by simp [s, plan, bid, a])]
        rw [acceptLoss, ez]
      · rw [min_eq_right (high a), ((priced pbe t).2.2.2.1
          (by simp [s, plan, bid, a])).1]
        rw [inspectLoss, mt]
    · intro m _ e
      by_cases a : g.B_imitate m = 0
      · rw [(priced pbe m).2.2.1 (by simp [s, plan, bid, e, a]),
          acceptLoss, zero m a, mul_zero]
      · rw [(priced pbe m).2.2.2.2 (by simp [s, plan, bid, e, a])]
        simp [rejectLoss, goodPool, s, plan, atomAt, Ne.symm e]
    · simp

/-- Exact attainment at any prescribed pure good-type target. -/
theorem exact_target (t : M) :
    (∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧
      g.buyerLoss s = g.claimedMinimum t) ↔
    g.Safe t ∧ g.trapped t ≤ g.threshold := by
  constructor
  · rintro ⟨s, h, ht, he⟩
    have pt : 0 < s.good t := by rw [ht]; exact zero_lt_one
    refine ⟨safe_of_support h pt, ?_⟩
    have eq (m : M) : 0 < s.good m ↔ m = t := by
      constructor
      · intro hm
        by_contra n
        have le : s.good m ≤ ∑ j ∈ univ.erase t, s.good j :=
          single_le_sum (fun j _ => h.good_nonneg j)
            (mem_erase.mpr ⟨n, mem_univ _⟩)
        have e := add_sum_erase univ s.good (mem_univ t)
        linarith only [h.good_total, e, ht, le, hm]
      · rintro rfl
        exact pt
    have sub := support_lower h (g.B_imitate t)
      (fun m hm => by rw [(eq m).mp hm])
    have fe : (fun m => 0 < s.good m) = (fun m => m = t) :=
      funext fun m => propext (eq m)
    unfold supportBound at sub
    rw [fe, he, g.formula] at sub
    change min (g.L * g.B_imitate t)
      (g.c * (g.G + max g.threshold (g.trapped t))) ≤ _ at sub
    by_contra! n
    have b := n.trans_le (g.trap_bounds t).2
    have a := mul_lt_mul_of_pos_left b g.Lpos
    have d : g.L * g.threshold < g.c * (g.G + max g.threshold (g.trapped t)) := by
      rw [← g.crossing, max_eq_right n.le]
      exact mul_lt_mul_of_pos_left (by linarith only [n]) g.inspect_pos
    exact (lt_min a d).not_ge (sub.trans (min_le_right _ _))
  · rintro ⟨safe, hf⟩
    by_cases a : g.B_imitate t ≤ g.threshold
    · obtain ⟨s, h, ht, _, _, _, e⟩ :=
        g.realize t safe _ (g.trap_bounds t).2 le_rfl (Or.inl rfl)
      have u := (le_div_iff₀ (sub_pos.mpr g.inspect_lt_accept)).mp a
      have l : g.L * g.B_imitate t ≤ g.c * (g.G + g.B_imitate t) := by
        linarith only [u]
      refine ⟨s, h, ht, ?_⟩
      rw [e, min_eq_left l, g.formula,
        min_eq_left (mul_le_mul_of_nonneg_left a g.Lpos.le)]
    · have b := (lt_of_not_ge a).le
      obtain ⟨s, h, ht, _, _, _, e⟩ :=
        g.realize t safe _ hf b (Or.inr le_rfl)
      refine ⟨s, h, ht, ?_⟩
      rw [e, g.crossing, min_self, g.formula,
        min_eq_right (mul_le_mul_of_nonneg_left b g.Lpos.le)]

theorem nonsilent (t : M) (ht : t ≠ g.m0) :
    (∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧
      g.buyerLoss s = g.claimedMinimum t) ↔ g.Safe t := by
  rw [g.exact_target, g.trap_zero ht]
  exact and_iff_left g.Hpos.le

theorem unraveling {t u : M} (hu : g.B_imitate u = 0) (hv : g.v t < g.v u)
    (s : DisclosureStrategy β M) (h : g.DisclosurePBE s) :
    s.accept u = 1 ∧ s.good t = 0 := by
  refine ⟨(clean_accept h hu).1, le_antisymm ?_ (h.good_nonneg t)⟩
  exact le_of_not_gt fun ht => hv.not_ge (safe_of_support h ht u hu)

theorem global_attainment [Nontrivial M] (m : M)
    (hm : ∀ j, g.B_imitate m ≤ g.B_imitate j) :
    ∃ s, g.DisclosurePBE s ∧ g.buyerLoss s = g.claimedMinimum m := by
  obtain ⟨t, ht, safe, hf⟩ : ∃ t, g.B_imitate t = g.B_imitate m ∧
      g.Safe t ∧ g.trapped t ≤ g.threshold := by
    by_cases a : g.B_imitate m = 0
    · let T := univ.filter (fun j => g.B_imitate j = 0)
      have hn : T.Nonempty := ⟨m, mem_filter.mpr ⟨mem_univ _, a⟩⟩
      obtain ⟨t, ht, he⟩ := exists_max_image T g.v hn
      have z : g.B_imitate t = 0 := (mem_filter.mp ht).2
      exact ⟨t, z.trans a.symm, fun j hj =>
        he j (mem_filter.mpr ⟨mem_univ _, hj⟩),
        (g.trap_bounds t).2.trans (z.le.trans g.Hpos.le)⟩
    · have safe (t : M) : g.Safe t := by
        intro u hu
        exact (a (le_antisymm ((hm u).trans hu.le) (g.Bnonneg m))).elim
      by_cases e : m = g.m0
      · obtain ⟨t, ht⟩ := exists_ne g.m0
        have h0 : g.B_imitate g.m0 = 1 - g.G := by
          have u : g.B_imitate g.m0 = ∑ b, g.p b := by
            simp [B_imitate, cap, g.silence]
          linarith only [u, g.mass]
        have eq : g.B_imitate t = g.B_imitate m :=
          le_antisymm (by rw [e, h0]; exact g.Bbound t) (hm t)
        exact ⟨t, eq, safe t, by rw [g.trap_zero ht]; exact g.Hpos.le⟩
      · exact ⟨m, rfl, safe m, by rw [g.trap_zero e]; exact g.Hpos.le⟩
  obtain ⟨s, h, _, he⟩ := (g.exact_target t).mpr ⟨safe, hf⟩
  exact ⟨s, h, by rw [he]; simp only [claimedMinimum, ht]⟩

theorem singleton (g₀ : DisclosureGame β Unit)
    (hc : g₀.c < g₀.L * (1 - g₀.G)) :
    g₀.DisclosurePBE (singletonInspection β) ∧
    ∀ s, g₀.DisclosurePBE s →
      g₀.claimedMinimum () < g₀.c ∧ g₀.buyerLoss s = g₀.c := by
  have b : g₀.B_imitate () = 1 - g₀.G := by
    have can (i : β) : g₀.CanSend i () := by
      have e : g₀.m0 = () := Subsingleton.elim _ _
      rw [← e]
      exact g₀.silence i
    have e : g₀.B_imitate () = ∑ i, g₀.p i := by
      simp [B_imitate, cap, can]
    linarith only [e, g₀.mass]
  have high : g₀.threshold < g₀.B_imitate () := by
    rw [b]
    unfold threshold
    apply (div_lt_iff₀ (sub_pos.mpr g₀.inspect_lt_accept)).mpr
    linarith only [hc]
  have small : g₀.claimedMinimum () < g₀.c := by
    rw [g₀.formula]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [← g₀.crossing]
    have u : g₀.G + g₀.threshold < 1 := by linarith only [high, b]
    simpa using mul_lt_mul_of_pos_left u g₀.inspect_pos
  have all (s : DisclosureStrategy β Unit) (h : g₀.DisclosurePBE s) :
      s = singletonInspection β ∧ g₀.buyerLoss s = g₀.c := by
    have x : s.good () = 1 := by simpa using h.good_total
    have y (i : β) : s.bad i () = 1 := by simpa using h.bad_total i
    have eg : g₀.goodPool s () = g₀.G := by simp [goodPool, x]
    have eb : g₀.badPool s () = 1 - g₀.G := by
      have e : g₀.badPool s () = ∑ i, g₀.p i := by simp [badPool, y]
      linarith only [e, g₀.mass]
    have ep : g₀.poolMass s () = 1 := by rw [poolMass, eg, eb]; ring
    have pi := priced h ()
    have l : g₀.poolLoss s () ≤ g₀.c := by
      simpa [inspectLoss, ep] using pi.2.1
    have a : s.accept () = 0 := by
      apply le_antisymm _ (h.accept_nonneg ())
      apply le_of_not_gt
      intro u
      rw [pi.2.2.1 u, acceptLoss, eb] at l
      exact hc.not_ge l
    have r : s.reject () = 0 := by
      apply le_antisymm _ (h.reject_nonneg ())
      apply le_of_not_gt
      intro u
      rw [pi.2.2.2.2 u, rejectLoss, eg] at l
      exact g₀.inspect_lt_reject.not_ge l
    have i : s.inspect () = 1 := by
      simpa only [a, r, zero_add, add_zero] using h.buyer_total ()
    constructor
    · cases s
      simp only [singletonInspection, DisclosureStrategy.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · funext m; cases m; exact x
      · funext j m; cases m; exact y j
      · funext m; cases m; exact a
      · funext m; cases m; exact i
      · funext m; cases m; exact r
    · simp [buyerLoss, poolLoss, a, i, r, inspectLoss, ep]
  have safe : g₀.Safe () := by
    intro m _
    cases m
    exact le_rfl
  obtain ⟨s, h, _⟩ :=
    g₀.realize () safe _ (g₀.trap_bounds ()).2 le_rfl (Or.inl rfl)
  refine ⟨?_, fun s h => ⟨small, (all s h).2⟩⟩
  rw [← (all s h).1]
  exact h

/-- Factor two is attained by an equilibrium with two supported messages. -/
def doubleGame : DisclosureGame Unit Bool where
  G := 1 / 4
  p := fun _ => 3 / 4
  m0 := false
  CanSend := fun _ _ => True
  v := fun _ => 1
  L := 1
  R := 3
  c := 1 / 2
  good_pos := by norm_num
  bad_nonneg := by intro; norm_num
  mass := by norm_num
  silence := by intro; trivial
  value_pos := by intro; norm_num
  inspect_pos := by norm_num
  inspect_lt_accept := by norm_num
  inspect_lt_reject := by norm_num

def doubleStrategy : DisclosureStrategy Unit Bool :=
  ⟨fun _ => 1 / 2, fun _ _ => 1 / 2, fun _ => 0, fun _ => 1, fun _ => 0⟩

theorem double_witness :
    doubleGame.DisclosurePBE doubleStrategy ∧
    doubleGame.claimedMinimum false = 1 / 4 ∧
    doubleGame.supportBound doubleStrategy (doubleGame.B_imitate false) = 1 / 2 ∧
    doubleGame.buyerLoss doubleStrategy = 1 / 2 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨fun _ => ⟨1 / 4, fun _ => 3 / 4⟩, ?_⟩⟩
    · intro; norm_num [doubleStrategy]
    · norm_num [doubleStrategy, Fintype.sum_bool]
    · intro i m; norm_num [doubleStrategy]
    · intro; norm_num [doubleStrategy, Fintype.sum_bool]
    · intro i m _; trivial
    · intro; norm_num [doubleStrategy]
    · intro; norm_num [doubleStrategy]
    · intro; norm_num [doubleStrategy]
    · intro; norm_num [doubleStrategy]
    · intro m _ j; exact le_rfl
    · intro i m _ j _; exact le_rfl
    · intro m
      constructor
      · norm_num
      · intro; norm_num
      · norm_num
      · intro i _; exact ⟨by norm_num [doubleGame], trivial⟩
      · intro _
        norm_num [poolMass, goodPool, badPool, doubleGame, doubleStrategy]
      · norm_num [Response, doubleGame, doubleStrategy]
  · have b : doubleGame.B_imitate false = 3 / 4 := by
      norm_num [B_imitate, cap, doubleGame]
    have t : doubleGame.threshold = 1 / 4 := by
      norm_num [threshold, doubleGame]
    have f : doubleGame.forced (fun m => 0 < doubleStrategy.good m) = 3 / 4 := by
      norm_num [forced, doubleGame, doubleStrategy]
    have p (m : Bool) : doubleGame.poolLoss doubleStrategy m = 1 / 4 := by
      norm_num [poolLoss, inspectLoss, poolMass, goodPool, badPool,
        doubleGame, doubleStrategy]
    refine ⟨?_, ?_, ?_⟩
    · rw [doubleGame.formula, b, t]
      norm_num [doubleGame, min_def]
    · unfold supportBound
      rw [b, t, f]
      norm_num [doubleGame, min_def, max_def]
    · unfold buyerLoss
      rw [Fintype.sum_bool, p, p]
      norm_num

theorem factor_two (s : DisclosureStrategy β M) (k : ℝ)
    (hk : 0 ≤ k) (hG : (1 : ℝ) / 4 ≤ g.G) (hc : g.c = g.L / 2) :
    g.supportBound s k ≤ 2 * min (g.L * k) (g.L * g.threshold) := by
  have hH : g.threshold = g.G := by
    unfold threshold
    apply (div_eq_iff (sub_pos.mpr g.inspect_lt_accept).ne').mpr
    rw [hc]
    ring
  have ff : g.forced (fun m => 0 < s.good m) ≤ 1 - g.G := by
    have e : g.forced (fun m => 0 < s.good m) ≤ ∑ b, g.p b := by
      apply sum_le_sum
      intro b _
      split
      · exact le_rfl
      · exact g.bad_nonneg b
    linarith only [e, g.mass]
  have u : max g.threshold (g.forced (fun m => 0 < s.good m)) ≤ 3 * g.G :=
    max_le (by linarith only [hH, g.good_pos]) (by linarith only [ff, hG])
  unfold supportBound
  rcases le_total (g.L * k) (g.L * g.threshold) with a | a
  · rw [min_eq_left a]
    exact (min_le_left _ _).trans (by linarith only [mul_nonneg g.Lpos.le hk])
  · rw [min_eq_right a]
    refine (min_le_right _ _).trans ?_
    have v := mul_le_mul_of_nonneg_left u g.inspect_pos.le
    rw [hH] at v ⊢
    rw [hc] at v ⊢
    linarith only [v]


end DisclosureGame


namespace Audit

variable {X : Type*} {n : ℕ} {F : Dynamics X n} {x : Trace X n}

theorem local_to_global (F : Dynamics X n) (x : Trace X n)
    (h : ∀ i, F i (x i.castSucc) = x i.succ) :
    x (Fin.last n) = foldTrace n F (x 0) := by
  have aux (k : ℕ) (hk : k ≤ n) :
      x ⟨k, by omega⟩ = walk F (x 0) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      rw [walk, dif_pos hk']
      exact (h ⟨k, hk'⟩).symm.trans
        (congrArg (F ⟨k, hk'⟩) (ih hk'.le))
  exact aux n le_rfl

theorem invalid_has_fault (hx : Bad F x) : ∃ i, Fault F x i := by
  by_contra h
  apply hx
  apply local_to_global
  intro i
  by_contra hi
  exact h ⟨i, hi⟩

lemma visible_fault (hx : Bad F x) :
    ∃ i, Fault F x i ∧ Visible F i := by
  let S := univ.filter (Fault F x)
  obtain ⟨j, hj⟩ := invalid_has_fault hx
  have hn : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  exact ⟨S.max' hn, (mem_filter.mp (S.max'_mem hn)).2,
    x, hx, fun k hk => S.le_max' k (mem_filter.mpr ⟨mem_univ _, hk⟩)⟩

theorem singleton_isolation {i : Fin n} (hi : Visible F i) :
    ∃ z, Bad F z ∧ ∀ j, Fault F z j ↔ j = i := by
  obtain ⟨x, hx, hs⟩ := hi
  let y : Trace X n := fun t => walk F (x 0) t.val
  have hy (j : Fin n) : F j (y j.castSucc) = y j.succ := by
    change F j (walk F (x 0) j.val) = walk F (x 0) (j.val + 1)
    rw [walk, dif_pos j.isLt]
  let z : Trace X n := fun t => if t.val ≤ i.val then y t else x t
  have h0 : z 0 = x 0 := if_pos (Nat.zero_le i.val)
  have he : z (Fin.last n) = x (Fin.last n) := if_neg (not_le.mpr i.isLt)
  have hz : Bad F z := by
    unfold Bad
    rw [h0, he]
    exact hx
  have uniq (k : Fin n) (hk : Fault F z k) : k = i := by
    unfold Fault at hk
    rcases lt_trichotomy k.val i.val with h | h | h
    · rw [show z k.castSucc = y k.castSucc from if_pos h.le,
          show z k.succ = y k.succ from if_pos (Nat.succ_le_of_lt h)] at hk
      exact (hk (hy k)).elim
    · exact Fin.ext h
    · rw [show z k.castSucc = x k.castSucc from if_neg (not_le.mpr h),
          show z k.succ = x k.succ from
            if_neg (not_le.mpr (Nat.lt_succ_of_lt h))] at hk
      exact (not_le.mpr h (hs k hk)).elim
  obtain ⟨l, hl⟩ := invalid_has_fault hz
  refine ⟨z, hz, fun k => ⟨uniq k, fun e => ?_⟩⟩
  rw [e, ← uniq l hl]
  exact hl

theorem boolean_single_faults (n : ℕ) : Rich (stay n) := by
  intro i
  let x : Trace Bool n := fun t => decide (i.val < t.val)
  have hw (k : ℕ) : walk (stay n) false k = false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [walk]
      split <;> simp [stay, ih]
  refine ⟨x, ?_, ?_⟩
  · simp [Bad, foldTrace, x, hw, i.isLt]
  · intro j hj
    by_contra h
    have h₁ : i.val < j.val := lt_of_not_ge h
    have h₂ : i.val < j.val + 1 := by omega
    exact hj (by simp [stay, x, h₁, h₂])

lemma detect_single (P : Policy n) (e : ℝ) {i : Fin n}
    (hs : ∀ j, Fault F x j ↔ j = i) :
    detect F P e x = step P e i := by
  simp [detect, step, hs]

theorem safe_iff (P : Policy n) {e a : ℝ} (he : 0 ≤ e ∧ e < 1) :
    Safe F P e a ↔ ∀ i, Visible F i → a ≤ step P e i := by
  constructor
  · intro h i hi
    obtain ⟨z, hz, hs⟩ := singleton_isolation hi
    rw [← detect_single P e hs]
    exact h z hz
  · intro h x hx
    obtain ⟨i, hi, hv⟩ := visible_fault hx
    apply (h i hv).trans
    unfold step detect
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg s)
    apply sub_le_sub_left
    apply pow_le_pow_of_le_one he.1 he.2.le
    have ht := single_le_sum
      (f := fun j => if Fault F x j then P.R s j else 0)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    simpa only [if_pos hi] using ht

lemma mean_floor (P : Policy n) {e a : ℝ}
    (he : 0 ≤ e ∧ e < 1) (i : Fin n) (h : a ≤ step P e i) :
    a / (1 - e) ≤ mean P i := by
  have hb (k : ℕ) : 1 - e ^ k ≤ (k : ℝ) * (1 - e) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih he.1,
        mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sq_nonneg (1 - e))]
  apply (div_le_iff₀ (sub_pos.mpr he.2)).mpr
  apply h.trans
  unfold step mean
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _) (P.nonneg s)

def coin (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (f g : Fin n → ℕ) : Policy n where
  m := 2
  w s := if s = 0 then u else 1 - u
  R s := if s = 0 then f else g
  nonneg s := by
    split
    · exact hu.1
    · exact sub_nonneg.mpr hu.2
  mass := by
    rw [Fin.sum_univ_two]
    simp

lemma coin_all (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (f g : Fin n → ℕ) (H : (Fin n → ℕ) → Prop)
    (hf : H f) (hg : H g) :
    ∀ s, H ((coin u hu f g).R s) := by
  change ∀ s : Fin 2, H (if s = 0 then f else g)
  intro s
  split
  · exact hf
  · exact hg

lemma coin_mean (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (f g : Fin n → ℕ) (i : Fin n) :
    mean (coin u hu f g) i = u * (f i : ℝ) + (1 - u) * (g i : ℝ) := by
  change (∑ s : Fin 2, (if s = 0 then u else 1 - u) *
    (((if s = 0 then f else g) i : ℕ) : ℝ)) = _
  rw [Fin.sum_univ_two]
  simp

lemma coin_step (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (f g : Fin n → ℕ) (e : ℝ) (i : Fin n) :
    step (coin u hu f g) e i =
      u * (1 - e ^ f i) + (1 - u) * (1 - e ^ g i) := by
  change (∑ s : Fin 2, (if s = 0 then u else 1 - u) *
    (1 - e ^ ((if s = 0 then f else g) i))) = _
  rw [Fin.sum_univ_two]
  simp

theorem general_minimax (F : Dynamics X n) {e a : ℝ}
    (he : 0 ≤ e ∧ e < 1) (ha : 0 < a ∧ a ≤ 1 - e)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    Best F e a c (∑ i, target F (a / (1 - e)) i * c i) := by
  let u := a / (1 - e)
  have hd : 0 < 1 - e := sub_pos.mpr he.2
  have hu : 0 ≤ u ∧ u ≤ 1 :=
    ⟨div_nonneg ha.1.le hd.le, (div_le_one hd).mpr ha.2⟩
  let f : Fin n → ℕ := fun i => if Visible F i then 1 else 0
  let Q := coin u hu f (fun _ => 0)
  have hQ (i : Fin n) : mean Q i = target F u i := by
    unfold Q
    rw [coin_mean]
    by_cases h : Visible F i <;> simp [f, target, h]
  constructor
  · refine ⟨Q, (safe_iff Q he).mpr ?_, ?_⟩
    · intro i hi
      have heq : u * (1 - e) = a := div_mul_cancel₀ _ hd.ne'
      unfold Q
      rw [coin_step]
      simp [f, hi, heq]
    · exact sum_congr rfl (fun i _ => congrArg (· * c i) (hQ i))
  · intro P hp
    have hl (i : Fin n) : target F u i ≤ mean P i := by
      by_cases hi : Visible F i
      · rw [target, if_pos hi]
        exact mean_floor P he i ((safe_iff P he).mp hp i hi)
      · rw [target, if_neg hi]
        exact sum_nonneg (fun s _ =>
          mul_nonneg (P.nonneg s) (Nat.cast_nonneg _))
    have hm (i : Fin n) : target F u i * c i ≤ mean P i * c i :=
      mul_le_mul_of_nonneg_right (hl i) (hc i).le
    refine ⟨sum_le_sum (fun i _ => hm i), ?_⟩
    constructor
    · intro h i
      have hz : (∑ j, (mean P j * c j - target F u j * c j)) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]
        exact h
      have hi := (sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hm j))).mp hz i (mem_univ i)
      exact mul_right_cancel₀ (hc i).ne' (sub_eq_zero.mp hi)
    · intro h
      exact sum_congr rfl (fun i _ => congrArg (· * c i) (h i))

lemma rich_minimax (hr : Rich F) {e a : ℝ}
    (he : 0 ≤ e ∧ e < 1) (ha : 0 < a ∧ a ≤ 1 - e)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    Best F e a c (a / (1 - e) * ∑ i, c i) := by
  have h := general_minimax F he ha c hc
  have ht (i : Fin n) : target F (a / (1 - e)) i = a / (1 - e) := if_pos (hr i)
  simpa only [ht, ← mul_sum] using h

theorem underbudget_singleton (hn : 0 < n) (hr : Rich F)
    {e a : ℝ} (he : 0 ≤ e ∧ e < 1)
    (P : Policy n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hb : cost P c < a / (1 - e) * ∑ i, c i) :
    ∃ i x, (∀ j, mean P i ≤ mean P j) ∧ Bad F x ∧
      (∀ j, Fault F x j ↔ j = i) ∧ detect F P e x < a := by
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (mean P) hn'
  obtain ⟨z, hz, hs⟩ := singleton_isolation (hr i)
  refine ⟨i, z, fun j => hi j (mem_univ _), hz, hs, ?_⟩
  rw [detect_single P e hs]
  apply lt_of_not_ge
  intro h
  apply (not_le.mpr hb)
  rw [mul_sum]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
    ((mean_floor P he i h).trans (hi j (mem_univ _))) (hc j).le)

private lemma audit_ramp (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (i.val : ℝ)) + (n : ℝ) = _
    rw [ih, Nat.cast_succ]
    ring

private lemma audit_mark_sum (k n : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, Storage.mark k i) = k := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, Storage.mark k i) + (if n < k then 1 else 0) = k
      rw [ih h, if_neg (not_lt.mpr h), Nat.add_zero]
    · have ho : ∀ i : Fin (n + 1), Storage.mark k i = 1 := by
        intro i
        exact if_pos (by omega)
      have hs : (∑ i : Fin (n + 1), Storage.mark k i) = n + 1 := by simp [ho]
      rw [hs]
      omega

lemma prices (n : ℕ) (D L : ℝ) :
    (∑ i, iso n D i) = (n : ℝ) * D ∧
    (∑ i, state n D L i) = totalState n D L := by
  constructor
  · simp [iso, nsmul_eq_mul]
  · unfold state totalState
    rw [sum_add_distrib, ← sum_mul, audit_ramp]
    simp [nsmul_eq_mul]

theorem minimax_trace_audit_game_comparison
    (hn : 0 < n) (hr : Rich F) {e a D L : ℝ}
    (he : 0 ≤ e ∧ e < 1) (ha : 0 < a ∧ a ≤ 1 - e)
    (hD : 0 < D) (hL : 0 ≤ L) :
    Best F e a (iso n D) (a / (1 - e) * ((n : ℝ) * D)) ∧
    Best F e a (state n D L) (a / (1 - e) * totalState n D L) ∧
    (a / (1 - e) * totalState n D L) / (a / (1 - e) * ((n : ℝ) * D)) =
      1 + ((n : ℝ) - 1) * L / (2 * D) := by
  obtain ⟨hi, hs⟩ := prices n D L
  have h₁ := rich_minimax hr he ha (iso n D) (fun _ => hD)
  have h₂ := rich_minimax hr he ha (state n D L)
    (fun i => add_pos_of_pos_of_nonneg hD (mul_nonneg (Nat.cast_nonneg i.val) hL))
  rw [hi] at h₁
  rw [hs] at h₂
  refine ⟨h₁, h₂, ?_⟩
  have hu : 0 < a / (1 - e) := div_pos ha.1 (sub_pos.mpr he.2)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  generalize hv : a / (1 - e) = v at hu ⊢
  unfold totalState
  field_simp

lemma cost_le_paid (P : Policy n) (c : Fin n → ℝ) {B : ℝ}
    (h : Paid P c B) : cost P c ≤ B := by
  unfold cost mean
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ s, P.w s * B := by
      apply sum_le_sum
      intro s _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h s) (P.nonneg s)
    _ = B := by rw [← sum_mul, P.mass, one_mul]

lemma threshold_of_witness (hr : Rich F) {e B : ℝ}
    (he : 0 ≤ e ∧ e < 1) (ha : (1 : ℝ) / 2 ≤ 1 - e)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (t : ℕ)
    (ht : (1 / 2) / (1 - e) * (n : ℝ) = (t : ℝ))
    (hb : (1 / 2) / (1 - e) * (∑ i, c i) = B)
    (hw : ∃ P, Safe F P e (1 / 2) ∧ Cap P t ∧ Paid P c B) :
    Threshold F e c t B := by
  refine ⟨hw, ?_⟩
  intro P hp
  have ha' : 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ 1 - e := ⟨by norm_num, ha⟩
  have h₁ := (rich_minimax hr he ha' (iso n 1) (fun _ => zero_lt_one)).2 P hp
  have h₂ := (rich_minimax hr he ha' c hc).2 P hp
  have hl := h₁.1
  rw [(prices n 1 0).1, mul_one, ht] at hl
  constructor
  · intro k hk
    have hp' : Paid P (iso n 1) (k : ℝ) := by
      intro s
      simp only [iso, mul_one]
      exact_mod_cast hk s
    have h := hl.trans (cost_le_paid P _ hp')
    exact_mod_cast h
  · intro b h
    rw [← hb]
    exact h₂.1.trans (cost_le_paid P c h)

theorem noisy_threshold (hr : Rich F) {D L : ℝ}
    (hD : 0 < D) (hL : 0 ≤ L) :
    Threshold F (1 / 2) (state n D L) n (totalState n D L) := by
  apply threshold_of_witness hr (by norm_num) (by norm_num) (state n D L)
    (fun i => add_pos_of_pos_of_nonneg hD
      (mul_nonneg (Nat.cast_nonneg i.val) hL)) n
  · ring
  · rw [(prices n D L).2]
    ring
  · let f : Fin n → ℕ := fun _ => 1
    let P : Policy n := coin 1 (by norm_num) f f
    have hR : ∀ s, P.R s = f :=
      coin_all 1 (by norm_num) f f (fun r => r = f) rfl rfl
    refine ⟨P, (safe_iff P (by norm_num :
      0 ≤ (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1)).mpr ?_, ?_, ?_⟩
    · intro i _
      unfold P
      rw [coin_step]
      norm_num [f]
    · intro s
      rw [hR s]
      simp [f]
    · intro s
      rw [hR s]
      simp only [f, Nat.cast_one, one_mul]
      exact (prices n D L).2.le

theorem noiseless_threshold (m : ℕ)
    {G : Dynamics X (2 * m)} (hr : Rich G) {D : ℝ} (hD : 0 < D) :
    Threshold G 0 (iso (2 * m) D) m ((m : ℝ) * D) := by
  apply threshold_of_witness hr
    (by norm_num) (by norm_num) (iso (2 * m) D) (fun _ => hD) m
  · push_cast
    ring
  · rw [(prices (2 * m) D 0).1]
    push_cast
    ring
  · let f : Fin (2 * m) → ℕ := Storage.mark m
    let g : Fin (2 * m) → ℕ := fun i => if i.val < m then 0 else 1
    have hf : ∑ i, f i = m := audit_mark_sum m (2 * m) (by omega)
    have hg : ∑ i, g i = m := by
      have ha : ∀ i, f i + g i = 1 := by
        intro i
        by_cases h : i.val < m <;> simp [f, g, Storage.mark, h]
      have h : ∑ i, (f i + g i) = 2 * m := by simp [ha]
      rw [sum_add_distrib, hf] at h
      omega
    let P := coin (1 / 2) (by norm_num) f g
    have hc : ∀ s, ∑ i, P.R s i = m :=
      coin_all (1 / 2) (by norm_num) f g (fun r => ∑ i, r i = m) hf hg
    refine ⟨P, (safe_iff P (by norm_num :
      0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1)).mpr ?_, fun s => (hc s).le, ?_⟩
    · intro i _
      unfold P
      rw [coin_step]
      by_cases h : i.val < m <;> norm_num [f, g, Storage.mark, h]
    · intro s
      unfold iso
      rw [← sum_mul]
      have h : (∑ i, (P.R s i : ℝ)) = (m : ℝ) := by exact_mod_cast hc s
      rw [h]

theorem discrete_budget_comparison (m : ℕ) (hm : 0 < m)
    {G : Dynamics X (2 * m)} (hr : Rich G)
    {D L : ℝ} (hD : 0 < D) (hL : 0 ≤ L) :
    Threshold G (1 / 2) (state (2 * m) D L) (2 * m) (totalState (2 * m) D L) ∧
    Threshold G 0 (iso (2 * m) D) m ((m : ℝ) * D) ∧
    totalState (2 * m) D L / ((m : ℝ) * D) =
      2 + (((2 * m : ℕ) : ℝ) - 1) * L / D := by
  refine ⟨noisy_threshold hr hD hL, noiseless_threshold m hr hD, ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold totalState
  push_cast
  field_simp <;> ring

end Audit

theorem minimax_trace_audit_game_characterization_v3 :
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
        2 + (((2 * m : ℕ) : ℝ) - 1) * L / D) :=
  ⟨fun F x h => Audit.local_to_global F x h,
   fun hi => Audit.singleton_isolation hi,
   Audit.boolean_single_faults,
   by intro X n F e a he ha c hc; exact Audit.general_minimax F he ha c hc,
   by intro X n F hn hr e a he P c hc hb; exact Audit.underbudget_singleton hn hr he P c hc hb,
   by intro X n F hn hr e a D L he ha hD hL; exact Audit.minimax_trace_audit_game_comparison hn hr he ha hD hL,
   by intro X m hm G hr D L hD hL; exact Audit.discrete_budget_comparison m hm hr hD hL⟩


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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β M _ _ g t ht s h
    exact DisclosureGame.lower h t ht
  · intro β _ g hc
    exact DisclosureGame.singleton g hc
  · intro β M _ _ g t
    exact g.exact_target t
  · intro β M _ _ g t u hu hv s h
    exact g.unraveling hu hv s h
  · intro β M _ _ _ g t ht
    exact g.global_attainment t ht
end

end ActionSufficiency
