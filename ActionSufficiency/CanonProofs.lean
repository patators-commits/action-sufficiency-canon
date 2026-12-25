module

public import ActionSufficiency.CanonDefs
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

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

section Lower
variable {β M : Type} [Fintype β] [Fintype M]
variable (g : DisclosureGame β M)

theorem imitate_bounds (m : M) :
    0 ≤ g.B_imitate m ∧ g.B_imitate m ≤ 1 - g.G := by
  constructor
  · apply sum_nonneg
    intro b _
    split
    · exact g.bad_nonneg b
    · exact le_rfl
  · have h : g.B_imitate m ≤ ∑ b, g.p b := by
      apply sum_le_sum
      intro b _
      split
      · exact le_rfl
      · exact g.bad_nonneg b
    linarith [g.mass]

theorem threshold_cost :
    g.L * g.threshold = g.G * g.L * g.c / (g.L - g.c) := by
  unfold threshold
  ring

theorem minimum_le_cost (m : M) : g.claimedMinimum m ≤ g.c := by
  have hd := sub_pos.mpr g.inspect_lt_accept
  have hl := g.inspect_pos.trans g.inspect_lt_accept
  unfold claimedMinimum
  by_cases hc : g.c ≤ g.L * (1 - g.G)
  · apply (min_le_right _ _).trans
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hc g.inspect_pos.le]
  · exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (g.imitate_bounds m).2 hl.le).trans
        (le_of_not_ge hc))

theorem poolLoss_lower (s : DisclosureStrategy β M) (h : g.DisclosurePBE s)
    (m : M) (z : ℝ) (ha : z ≤ g.acceptLoss s m)
    (hi : z ≤ g.inspectLoss s m) (hr : z ≤ g.rejectLoss s m) :
    z ≤ g.poolLoss s m := by
  calc
    z = (s.accept m + s.inspect m + s.reject m) * z := by
      rw [h.buyer_total,one_mul]
    _ = s.accept m*z + s.inspect m*z + s.reject m*z := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ha (h.accept_nonneg m))
      (mul_le_mul_of_nonneg_left hi (h.inspect_nonneg m)))
      (mul_le_mul_of_nonneg_left hr (h.reject_nonneg m))

private theorem poolNN (s : DisclosureStrategy β M) (h : g.DisclosurePBE s)
    (m : M) : 0 ≤ g.goodPool s m ∧ 0 ≤ g.badPool s m ∧
      0 ≤ g.poolLoss s m := by
  have gn : 0 ≤ g.goodPool s m := mul_nonneg g.good_pos.le (h.good_nonneg m)
  have bn : 0 ≤ g.badPool s m :=
    sum_nonneg fun b _ => mul_nonneg (g.bad_nonneg b) (h.bad_nonneg b m)
  have rn : 0 ≤ g.R := by
    by_contra! hr
    have e := mul_nonpos_of_nonpos_of_nonneg hr.le g.good_pos.le
    linarith [g.inspect_lt_reject,g.inspect_pos]
  exact ⟨gn,bn,g.poolLoss_lower s h m 0
    (mul_nonneg (g.inspect_pos.trans g.inspect_lt_accept).le bn)
    (mul_nonneg g.inspect_pos.le (add_nonneg gn bn))
    (mul_nonneg rn gn)⟩

private theorem accepting_bound (s : DisclosureStrategy β M)
    (h : g.DisclosurePBE s) (j : M) (hj : 0 < s.accept j) :
    g.L * g.B_imitate j ≤ g.buyerLoss s := by
  let w : β → ℝ := fun b => if g.CanSend b j then g.p b else 0
  have loc (m : M) :
      g.L * (∑ b, w b * s.bad b m) ≤ g.poolLoss s m := by
    obtain ⟨gn,bn,nn⟩ := g.poolNN s h m
    by_cases ha : 0 < s.accept m
    · have ub : (∑ b, w b * s.bad b m) ≤ g.badPool s m := by
        apply sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right _ (h.bad_nonneg b m)
        dsimp only [w]
        split
        · exact le_rfl
        · exact g.bad_nonneg b
      apply (mul_le_mul_of_nonneg_left ub
        (g.inspect_pos.trans g.inspect_lt_accept).le).trans
      by_cases hm : 0 < g.poolMass s m
      · obtain ⟨i,r⟩ := h.accept_optimal m hm ha
        exact g.poolLoss_lower s h m _ le_rfl i r
      · have z : g.badPool s m = 0 := by
          unfold poolMass at hm
          linarith
        simpa [z] using nn
    · have z (b : β) : w b * s.bad b m = 0 := by
        by_cases hc : g.CanSend b j
        · have hb : s.bad b m = 0 := by
            apply le_antisymm _ (h.bad_nonneg b m)
            by_contra! hp
            have opt := h.bad_optimal b m hp j hc
            have pos : 0 < g.badPayoff s j :=
              mul_pos (g.value_pos j) hj
            have neg : g.badPayoff s m ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos
                (g.value_pos m).le (le_of_not_gt ha)
            exact (not_lt_of_ge neg) (pos.trans_le opt)
          rw [hb,mul_zero]
        · simp [w,hc]
      simpa only [z,sum_const_zero,mul_zero] using nn
  calc
    g.L * g.B_imitate j =
        g.L * (∑ b, w b * (∑ m, s.bad b m)) := by
      simp only [h.bad_total,mul_one]
      rfl
    _ = g.L * (∑ b, ∑ m, w b * s.bad b m) := by
      simp only [mul_sum]
    _ = ∑ m, g.L * (∑ b, w b * s.bad b m) := by
      rw [sum_comm,mul_sum]
    _ ≤ g.buyerLoss s := sum_le_sum fun m _ => loc m

private theorem pool_totals (s : DisclosureStrategy β M)
    (h : g.DisclosurePBE s) :
    (∑ m, g.goodPool s m) = g.G ∧
    (∑ m, g.poolMass s m) = 1 := by
  have good : (∑ m, g.goodPool s m) = g.G := by
    unfold goodPool
    rw [← mul_sum,h.good_total,mul_one]
  have bad : (∑ m, g.badPool s m) = ∑ b, g.p b := by
    unfold badPool
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← mul_sum,h.bad_total,mul_one]
  refine ⟨good,?_⟩
  unfold poolMass
  rw [sum_add_distrib,good,bad]
  exact g.mass

private theorem inspecting_bound (s : DisclosureStrategy β M)
    (h : g.DisclosurePBE s) (ha : ∀ m, s.accept m = 0) :
    g.G * g.L * g.c / (g.L - g.c) ≤ g.buyerLoss s := by
  obtain ⟨good,total⟩ := g.pool_totals s h
  have hd : 0 < g.L - g.c := sub_pos.mpr g.inspect_lt_accept
  have hl : 0 < g.L := g.inspect_pos.trans g.inspect_lt_accept
  have existsInspect : ∃ j, 0 < s.inspect j := by
    by_contra! hn
    have all (m : M) : g.rejectLoss s m ≤ g.inspectLoss s m := by
      have iz := le_antisymm (hn m) (h.inspect_nonneg m)
      have rz : s.reject m = 1 := by
        have e := h.buyer_total m
        rw [ha m,iz] at e
        linarith
      by_cases hm : 0 < g.poolMass s m
      · exact (h.reject_optimal m hm (by rw [rz]; norm_num)).2
      · obtain ⟨gn,bn,_⟩ := g.poolNN s h m
        unfold poolMass at hm
        have gz : g.goodPool s m = 0 := by linarith
        have bz : g.badPool s m = 0 := by linarith
        simp [rejectLoss,inspectLoss,poolMass,gz,bz]
    have agg : (∑ m, g.rejectLoss s m) ≤
        ∑ m, g.inspectLoss s m :=
      sum_le_sum fun m _ => all m
    unfold rejectLoss inspectLoss at agg
    rw [← mul_sum,← mul_sum,good,total,mul_one] at agg
    exact (not_le_of_gt g.inspect_lt_reject) agg
  obtain ⟨j,hj⟩ := existsInspect
  have pay : 0 < g.goodPayoff s j := by
    unfold goodPayoff
    rw [ha j,zero_add]
    exact mul_pos (g.value_pos j) hj
  have loc (m : M) :
      (g.goodPool s m * g.L * g.c) / (g.L - g.c) ≤
        g.poolLoss s m := by
    obtain ⟨gn,bn,nn⟩ := g.poolNN s h m
    by_cases hg : 0 < s.good m
    · have hm : 0 < g.poolMass s m :=
        add_pos_of_pos_of_nonneg (mul_pos g.good_pos hg) bn
      have hi : 0 < s.inspect m := by
        by_contra! hi
        have np : g.goodPayoff s m ≤ 0 := by
          unfold goodPayoff
          rw [ha m,zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos (g.value_pos m).le hi
        exact (not_lt_of_ge np)
          (pay.trans_le (h.good_optimal m hg j))
      obtain ⟨ia,ir⟩ := h.inspect_optimal m hm hi
      have low :
          (g.goodPool s m * g.L * g.c) / (g.L - g.c) ≤
            g.inspectLoss s m := by
        rw [div_le_iff₀ hd]
        unfold inspectLoss poolMass
        unfold inspectLoss poolMass acceptLoss at ia
        nlinarith only [mul_le_mul_of_nonneg_left ia g.inspect_pos.le]
      exact low.trans (g.poolLoss_lower s h m _ ia le_rfl ir)
    · have z : s.good m = 0 :=
        le_antisymm (le_of_not_gt hg) (h.good_nonneg m)
      simpa [goodPool,z] using nn
  calc
    g.G * g.L * g.c / (g.L - g.c) =
        (∑ m, g.goodPool s m) * g.L * g.c / (g.L - g.c) := by
      rw [good]
    _ = ∑ m, (g.goodPool s m * g.L * g.c) / (g.L - g.c) := by
      rw [sum_mul,sum_mul,sum_div]
    _ ≤ g.buyerLoss s := sum_le_sum fun m _ => loc m

theorem disclosure_lower_bound (s : DisclosureStrategy β M)
    (h : g.DisclosurePBE s) :
    ∀ m_star : M,
      (∀ m : M, g.B_imitate m_star ≤ g.B_imitate m) →
      g.claimedMinimum m_star ≤ g.buyerLoss s := by
  intro m_star hmin
  unfold claimedMinimum
  by_cases ha : ∃ m, 0 < s.accept m
  · obtain ⟨m,hm⟩ := ha
    have hL : 0 ≤ g.L :=
      (g.inspect_pos.trans g.inspect_lt_accept).le
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (hmin m) hL).trans
        (g.accepting_bound s h m hm))
  · have hz (m : M) : s.accept m = 0 :=
      le_antisymm (le_of_not_gt fun hp => ha ⟨m,hp⟩)
        (h.accept_nonneg m)
    exact (min_le_right _ _).trans
      (g.inspecting_bound s h hz)

theorem imitate_minimizer_exists :
    ∃ m_star : M, ∀ m : M,
      g.B_imitate m_star ≤ g.B_imitate m := by
  have hn : (univ : Finset M).Nonempty :=
    ⟨g.m0,mem_univ _⟩
  obtain ⟨m_star,_,hmin⟩ :=
    Finset.exists_min_image univ g.B_imitate hn
  exact ⟨m_star,fun m => hmin m (mem_univ m)⟩

theorem disclosure_lower_bound_of_claimed_minimizer
    (s : DisclosureStrategy β M) (h : g.DisclosurePBE s) :
    ∀ m_star : M,
      (∀ m : M, g.claimedMinimum m_star ≤ g.claimedMinimum m) →
      g.claimedMinimum m_star ≤ g.buyerLoss s := by
  intro m_star hmin
  obtain ⟨m,hm⟩ := g.imitate_minimizer_exists
  exact (hmin m).trans (g.disclosure_lower_bound s h m hm)

theorem disclosure_universal_lower_bound :
    ∀ m_star : M,
      (∀ m : M, g.B_imitate m_star ≤ g.B_imitate m) →
      ∀ s : DisclosureStrategy β M, g.DisclosurePBE s →
        min (g.L * g.B_imitate m_star)
          (g.G * g.L * g.c / (g.L - g.c)) ≤ g.buyerLoss s := by
  intro m_star hmin s h
  exact g.disclosure_lower_bound s h m_star hmin


end Lower

section Singleton
variable {β M : Type} [Fintype β] [Fintype M]
theorem positive_pool_unique_inspection
    (g : DisclosureGame β M) (s : DisclosureStrategy β M)
    (h : g.DisclosurePBE s) (m : M)
    (hm : 0 < g.poolMass s m)
    (ha : g.inspectLoss s m < g.acceptLoss s m)
    (hr : g.inspectLoss s m < g.rejectLoss s m) :
    s.accept m = 0 ∧ s.inspect m = 1 ∧ s.reject m = 0 ∧
    g.poolLoss s m = g.inspectLoss s m := by
  have a : s.accept m = 0 := by
    apply le_antisymm _ (h.accept_nonneg m)
    exact le_of_not_gt fun hp =>
      (not_le_of_gt ha) (h.accept_optimal m hm hp).1
  have r : s.reject m = 0 := by
    apply le_antisymm _ (h.reject_nonneg m)
    exact le_of_not_gt fun hp =>
      (not_le_of_gt hr) (h.reject_optimal m hm hp).2
  have i : s.inspect m = 1 := by
    simpa [a, r] using h.buyer_total m
  exact ⟨a, i, r, by simp [poolLoss, a, i, r]⟩

theorem singleton_pool
    (g : DisclosureGame β Unit) (s : DisclosureStrategy β Unit)
    (h : g.DisclosurePBE s) :
    g.goodPool s () = g.G ∧
    g.badPool s () = 1 - g.G ∧
    g.poolMass s () = 1 := by
  have hg : s.good () = 1 := by
    simpa using h.good_total
  have hb (b : β) : s.bad b () = 1 := by
    simpa using h.bad_total b
  have x : g.goodPool s () = g.G := by
    simp [goodPool, hg]
  have y : g.badPool s () = 1 - g.G := by
    simp only [badPool, hb, mul_one]
    linarith [g.mass]
  exact ⟨x, y, by unfold poolMass; rw [x, y]; ring⟩

theorem singleton_forced_inspection
    (g : DisclosureGame β Unit) (s : DisclosureStrategy β Unit)
    (h : g.DisclosurePBE s)
    (hc : g.c < g.L * (1 - g.G)) :
    s.accept () = 0 ∧ s.inspect () = 1 ∧ s.reject () = 0 ∧
    g.buyerLoss s = g.c := by
  obtain ⟨x, y, z⟩ := singleton_pool g s h
  have a : g.inspectLoss s () < g.acceptLoss s () := by
    simpa [inspectLoss, acceptLoss, z, y] using hc
  have r : g.inspectLoss s () < g.rejectLoss s () := by
    simpa [inspectLoss, rejectLoss, z, x] using g.inspect_lt_reject
  obtain ⟨ha, hi, hr, he⟩ :=
    positive_pool_unique_inspection g s h ()
      (by rw [z]; norm_num) a r
  refine ⟨ha, hi, hr, ?_⟩
  simpa [buyerLoss, inspectLoss, z] using he



theorem singleton_inspection_pbe
    (g : DisclosureGame β Unit)
    (hc : g.c ≤ g.L * (1 - g.G)) :
    g.DisclosurePBE (singletonInspection β) := by
  let s := singletonInspection β
  have gx : g.goodPool s () = g.G := by
    simp [goodPool, s, singletonInspection]
  have bx : g.badPool s () = 1 - g.G := by
    simp only [badPool, s, singletonInspection, mul_one]
    linarith [g.mass]
  have mx : g.poolMass s () = 1 := by
    unfold poolMass
    rw [gx, bx]
    ring
  change g.DisclosurePBE s
  constructor
  · intro m
    simp [s, singletonInspection]
  · simp [s, singletonInspection]
  · intro b m
    simp [s, singletonInspection]
  · intro b
    simp [s, singletonInspection]
  · intro b m _
    rw [Subsingleton.elim m g.m0]
    exact g.silence b
  · intro m
    simp [s, singletonInspection]
  · intro m
    simp [s, singletonInspection]
  · intro m
    simp [s, singletonInspection]
  · intro m
    simp [s, singletonInspection]
  · intro m _ j
    rw [Subsingleton.elim j m]
  · intro b m _ j _
    rw [Subsingleton.elim j m]
  · intro m _ hp
    simp [s, singletonInspection] at hp
  · intro m _ _
    cases m
    constructor
    · simpa [inspectLoss, acceptLoss, mx, bx] using hc
    · simpa [inspectLoss, rejectLoss, mx, gx] using
        g.inspect_lt_reject.le
  · intro m _ hp
    simp [s, singletonInspection] at hp

theorem singleton_imitators (g : DisclosureGame β Unit) :
    g.B_imitate () = 1 - g.G := by
  classical
  have can (b : β) : g.CanSend b () := by
    rw [Subsingleton.elim () g.m0]
    exact g.silence b
  simp only [B_imitate, if_pos (can _)]
  linarith [g.mass]

theorem singleton_strict_gap
    (g : DisclosureGame β Unit)
    (hc : g.c < g.L * (1 - g.G)) :
    g.threshold < g.B_imitate () ∧
    g.claimedMinimum () = g.G * g.L * g.c / (g.L - g.c) ∧
    g.claimedMinimum () < g.c := by
  have hd : 0 < g.L - g.c := sub_pos.mpr g.inspect_lt_accept
  have hp : 0 < g.L := g.inspect_pos.trans g.inspect_lt_accept
  have ht : g.threshold < g.B_imitate () := by
    rw [singleton_imitators, threshold, div_lt_iff₀ hd]
    nlinarith
  have he : g.G * g.L * g.c / (g.L - g.c) < g.c := by
    rw [div_lt_iff₀ hd]
    have h := mul_lt_mul_of_pos_right hc g.inspect_pos
    nlinarith
  have hb : g.c < g.L * g.B_imitate () := by
    rwa [singleton_imitators]
  have hmin : g.claimedMinimum () =
      g.G * g.L * g.c / (g.L - g.c) :=
    min_eq_right (he.trans hb).le
  exact ⟨ht, hmin, hmin.trans_lt he⟩


end Singleton

section Realize
variable {β M : Type} [Fintype β] [Fintype M] (g : DisclosureGame β M)
variable [DecidableEq M] (t : M) [∀ b, Decidable (g.CanSend b t)]
private theorem realize (ht : t ≠ g.m0) (q a : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (mode : (a = 1 ∧ q = 1 ∧ g.B_imitate t ≤ g.threshold) ∨
      (a = 0 ∧ g.B_imitate t * q = g.threshold)) :
    g.DisclosurePBE (g.plan t q a) ∧
      g.buyerLoss (g.plan t q a) = g.L * (g.B_imitate t * q) := by
  let s := g.plan t q a
  have hw (b : β) : 0 ≤ g.weight t q b ∧ g.weight t q b ≤ 1 := by
    unfold weight
    split <;> simp [hq, hq']
  have hn (b : β) (m : M) : 0 ≤ s.bad b m := by
    dsimp only [s, plan]
    split_ifs <;> linarith [(hw b).1, (hw b).2]
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    rcases mode with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]
  have an (m : M) : 0 ≤ s.accept m := by
    by_cases e : m = t <;> simp [s, plan, e, ha.1]
  have hg : g.goodPool s t = g.G := by simp [goodPool, s, plan]
  have hb : g.badPool s t = g.B_imitate t * q := by
    unfold badPool B_imitate
    rw [sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases e : g.CanSend b t <;> simp [s, plan, weight, e, ht]
  have hir : g.inspectLoss s t ≤ g.rejectLoss s t := by
    have hu : g.badPool s t ≤ ∑ b, g.p b := by
      unfold badPool
      apply sum_le_sum
      intro b _
      simpa [s, plan, ht] using
        mul_le_mul_of_nonneg_left (hw b).2 (g.bad_nonneg b)
    have hm : g.G + g.badPool s t ≤ 1 := by linarith [g.mass]
    rw [inspectLoss, poolMass, rejectLoss, hg]
    exact (mul_le_mul_of_nonneg_left hm g.inspect_pos.le).trans
      (by simpa using g.inspect_lt_reject.le)
  have hd := sub_pos.mpr g.inspect_lt_accept
  have eq : (g.L - g.c) * g.threshold = g.G * g.c := by
    rw [mul_comm, threshold, div_mul_cancel₀ _ hd.ne']
  have cmp : (a = 1 ∧ q = 1 ∧ g.acceptLoss s t ≤ g.inspectLoss s t) ∨
      (a = 0 ∧ g.acceptLoss s t = g.inspectLoss s t) := by
    rcases mode with ⟨ea, eq', h⟩ | ⟨ea, h⟩
    · refine Or.inl ⟨ea, eq', ?_⟩
      simp only [acceptLoss, inspectLoss, poolMass, hg, hb, eq', mul_one]
      linarith only [eq, mul_le_mul_of_nonneg_left h hd.le]
    · refine Or.inr ⟨ea, ?_⟩
      simp only [acceptLoss, inspectLoss, poolMass, hg, hb, h]
      linarith only [eq]
  have va : a + (1 - a) = 1 := by ring
  change g.DisclosurePBE s ∧ g.buyerLoss s = _
  constructor
  · refine ⟨?_, ?_, hn, ?_, ?_, an, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; by_cases e : m = t <;> simp [s, plan, e]
    · simp [s, plan]
    · intro b; simp [s, plan, sum_add_distrib] <;> ring
    · intro b m hm
      by_cases e : m = g.m0
      · subst m; exact g.silence b
      by_cases f : m = t
      · subst m; by_contra h; simp [s, plan, weight, h, ht] at hm
      simp [s, plan, e, f] at hm
    · intro m; by_cases e : m = t <;> simp [s, plan, e, sub_nonneg.mpr ha.2]
    · intro m; by_cases e : m = t <;> simp [s, plan, e]
    · intro m; by_cases e : m = t <;> simp [s, plan, e, va]
    · intro m hm j
      by_cases e : m = t
      · subst m
        by_cases f : j = t
        · subst j; exact le_rfl
        simpa [goodPayoff, s, plan, f, va] using (g.value_pos t).le
      simp [s, plan, e] at hm
    · intro b m hm j hj
      by_cases f : j = t
      · subst j
        by_cases e : m = t
        · subst m; exact le_rfl
        rcases cmp with ⟨_, u, _⟩ | ⟨u, _⟩
        · simp [s, plan, weight, e, hj, u] at hm
        · simp [badPayoff, s, plan, u]
      unfold badPayoff
      rw [show s.accept j = 0 by simp [s, plan, f], mul_zero]
      exact mul_nonneg (g.value_pos m).le (an m)
    · intro m _ hm
      by_cases e : m = t
      · subst m
        rcases cmp with ⟨_, _, h⟩ | ⟨_, h⟩
        · exact ⟨h, h.trans hir⟩
        · exact ⟨h.le, h.le.trans hir⟩
      simp [s, plan, e] at hm
    · intro m _ hm
      by_cases e : m = t
      · subst m
        rcases cmp with ⟨u, _, _⟩ | ⟨_, h⟩
        · simp [s, plan, u] at hm
        · exact ⟨h.ge, hir⟩
      simp [s, plan, e] at hm
    · intro m _ hm
      by_cases e : m = t
      · simp [s, plan, e] at hm
      have z : g.goodPool s m = 0 := by simp [goodPool, s, plan, e]
      have p : 0 ≤ g.badPool s m :=
        sum_nonneg fun b _ => mul_nonneg (g.bad_nonneg b) (hn b m)
      simp only [rejectLoss, acceptLoss, inspectLoss, poolMass, z, mul_zero, zero_add]
      exact ⟨mul_nonneg (g.inspect_pos.trans g.inspect_lt_accept).le p,
        mul_nonneg g.inspect_pos.le p⟩
  · unfold buyerLoss
    rw [sum_eq_single t]
    · rw [← hb]
      change g.poolLoss s t = g.acceptLoss s t
      rcases cmp with ⟨u, _, _⟩ | ⟨u, h⟩
      · simp [poolLoss, s, plan, u]
      · rw [h]; simp [poolLoss, s, plan, u]
    · intro m _ e; simp [poolLoss, rejectLoss, goodPool, s, plan, e]
    · simp


end Realize

end DisclosureGame

theorem verifiable_disclosure_two_regime_pbe_attainment
    {β M : Type} [Fintype β] [Fintype M] [DecidableEq M]
    (g : DisclosureGame β M) (t : M) [∀ b, Decidable (g.CanSend b t)]
    (ht : t ≠ g.m0) :
    (g.B_imitate t ≤ g.threshold →
      g.DisclosurePBE (g.plan t 1 1) ∧ g.buyerLoss (g.plan t 1 1) = g.L * g.B_imitate t) ∧
    (g.threshold < g.B_imitate t →
      let q := g.threshold / g.B_imitate t
      0 < q ∧ q < 1 ∧ g.DisclosurePBE (g.plan t q 0) ∧
        g.buyerLoss (g.plan t q 0) = g.G * g.L * g.c / (g.L - g.c)) ∧
    ∃ s, g.DisclosurePBE s ∧
      g.buyerLoss s = min (g.L * g.B_imitate t) (g.G * g.L * g.c / (g.L - g.c)) := by
  have hc : g.L * g.threshold = g.G * g.L * g.c / (g.L - g.c) := by
    unfold DisclosureGame.threshold; ring
  have hl := (g.inspect_pos.trans g.inspect_lt_accept).le
  by_cases h : g.B_imitate t ≤ g.threshold
  · have hs := g.realize t ht 1 1 zero_le_one le_rfl (Or.inl ⟨rfl, rfl, h⟩)
    rw [mul_one] at hs
    refine ⟨fun _ => hs, fun k => (not_lt_of_ge h k).elim, _, hs.1, ?_⟩
    rw [← hc, min_eq_left (mul_le_mul_of_nonneg_left h hl)]
    exact hs.2
  · have k := lt_of_not_ge h
    have hp : 0 < g.threshold :=
      div_pos (mul_pos g.good_pos g.inspect_pos) (sub_pos.mpr g.inspect_lt_accept)
    have hb := hp.trans k
    let q := g.threshold / g.B_imitate t
    have hq : 0 < q := div_pos hp hb
    have hu : q < 1 := (div_lt_iff₀ hb).mpr (by simpa using k)
    have he : g.B_imitate t * q = g.threshold := by
      unfold q; rw [mul_comm, div_mul_cancel₀ _ hb.ne']
    have hs := g.realize t ht q 0 hq.le hu.le (Or.inr ⟨rfl, he⟩)
    rw [he, hc] at hs
    refine ⟨fun u => (h u).elim, fun _ => ⟨hq, hu, hs⟩, _, hs.1, ?_⟩
    rw [min_eq_right (show g.G * g.L * g.c / (g.L - g.c) ≤ g.L * g.B_imitate t by
      rw [← hc]; exact mul_le_mul_of_nonneg_left k.le hl)]
    exact hs.2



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
  refine ⟨fun g m_star hmin s hs => g.disclosure_universal_lower_bound m_star hmin s hs, ?_,
    fun g t _ ht => verifiable_disclosure_two_regime_pbe_attainment g t ht⟩
  intro β _ g₀ hc
  refine ⟨DisclosureGame.singleton_inspection_pbe g₀ hc.le, ?_⟩
  intro s hs
  exact ⟨(DisclosureGame.singleton_strict_gap g₀ hc).2.2,
    (DisclosureGame.singleton_forced_inspection g₀ s hs hc).2.2.2⟩

end

end ActionSufficiency
