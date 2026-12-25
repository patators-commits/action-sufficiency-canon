module

public import ActionSufficiency.CanonDefs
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

namespace Prefix

theorem tail_count (n d r : ℕ) :
    ((powersetCard d (range n)).filter (PrefixTail n r)).card =
      (n - r).choose d := by
  have e : (powersetCard d (range n)).filter (PrefixTail n r) =
      powersetCard d (range (n - r)) := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hd⟩,ht⟩
      exact ⟨fun x hx => mem_range.mpr (ht x hx),hd⟩
    · rintro ⟨hs,hd⟩
      refine ⟨⟨?_,hd⟩,?_⟩
      · intro x hx
        exact mem_range.mpr ((mem_range.mp (hs hx)).trans_le (Nat.sub_le _ _))
      · exact fun x hx => mem_range.mp (hs hx)
  rw [e,card_powersetCard,card_range]

private theorem hockey (n d : ℕ) :
    (∑ r ∈ range n, (n - (r + 1)).choose d) = n.choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih,Nat.choose_succ_succ,add_comm]

theorem completion_sum (n d : ℕ) :
    (∑ S ∈ powersetCard d (range n), completionEdges n S) =
      n.choose (d + 1) := by
  unfold completionEdges
  rw [sum_comm]
  calc
    _ = ∑ r ∈ range n, (n - (r + 1)).choose d := by
      apply sum_congr rfl
      intro r _
      rw [← tail_count n d (r + 1),← sum_filter]
      simp
    _ = _ := hockey n d

private theorem adjacent (n d : ℕ) :
    ((n.choose (d+1) : ℕ) : ℚ) * ((d : ℚ) + 1) =
      ((n : ℚ) - d) * (n.choose d : ℚ) := by
  induction n generalizing d with
  | zero =>
    cases d <;> simp
  | succ n ih =>
    cases d with
    | zero => simp
    | succ d =>
      have x := ih d
      have y := ih (d+1)
      rw [Nat.choose_succ_succ,Nat.choose_succ_succ]
      push_cast at x y ⊢
      linarith only [x,y]

theorem expectation (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    let E := ((∑ S ∈ powersetCard d (range n),
      completionEdges n S : ℕ) : ℚ) /
      ((powersetCard d (range n)).card : ℚ)
    E = ((n : ℚ) - d) / (d + 1) ∧
    E + 1 = ((n : ℚ) + 1) / (d + 1) := by
  dsimp only
  rw [completion_sum,card_powersetCard,card_range]
  have hp : (0 : ℚ) < (n.choose d : ℚ) := by
    exact_mod_cast Nat.choose_pos hn
  have hq : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have e : (n.choose (d+1) : ℚ) / (n.choose d : ℚ) =
      ((n : ℚ) - d) / (d + 1) := by
    rw [div_eq_div_iff hp.ne' hq.ne']
    exact adjacent n d
  refine ⟨e,?_⟩
  rw [e]
  field_simp
  <;> ring



end Prefix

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
    Rent.rate 2 1 = 8 / 7 ∧ (8 / 7 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 5 / 4 :=
  ⟨Prefix.tail_count n d, Prefix.completion_sum n d, Prefix.expectation n d hd hn,
   Rent.shifted_rent_minimax B a hB ha, Rent.specialization⟩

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



private theorem traceSound {X : Type*} (N : ℕ) (F : Fin N → X → X)
    (x : Fin (N + 1) → X) (h : ∀ i : Fin N, F i (x i.castSucc) = x i.succ) :
    x (Fin.last N) = foldTrace N F (x 0) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => F i.castSucc) (fun i => x i.castSucc)
      (fun i => h i.castSucc)
    exact (h (Fin.last n)).symm.trans (congrArg (F (Fin.last n)) e)

private theorem traceRun {X : Type*} (N : ℕ) (F : Fin N → X → X) (z : X) :
    ∃ x : Fin (N + 1) → X, x 0 = z ∧ ∀ i : Fin N, F i (x i.castSucc) = x i.succ := by
  induction N generalizing z with
  | zero => exact ⟨fun _ => z, rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y, hy, hs⟩ := ih (fun i => F i.succ) (F 0 z)
    refine ⟨fun i => Fin.cases (motive := fun _ => X) z y i, rfl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hy.symm
    · exact hs j

private theorem noisyBound {N : ℕ} (r : Fin N → ℕ) :
    (3 * (N : ℝ) - (↑(∑ i, r i) : ℝ)) / 4 ≤ ∑ i, (1 / 2 : ℝ) ^ r i := by
  have tangent (k : ℕ) : (3 - (k : ℝ)) / 4 ≤ (1 / 2 : ℝ) ^ k := by
    by_cases h : 3 ≤ k
    · have e : (3 : ℝ) ≤ k := by exact_mod_cast h
      exact le_trans (show (3 - (k : ℝ)) / 4 ≤ 0 by linarith) (by positivity)
    · have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases e with rfl | rfl | rfl <;> norm_num
  have h := sum_le_sum (s := univ) (fun i _ => tangent (r i))
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib] at h
  simpa [div_eq_mul_inv, nsmul_eq_mul, Nat.cast_sum, mul_comm] using h

private theorem zeroCount {N : ℕ} (r : Fin N → ℕ) :
    missZero r + (∑ i, if r i = 0 then 0 else 1) = N := by
  have e : missZero r = ∑ i, if r i = 0 then 1 else 0 := by
    simp [missZero, ← sum_filter]
  have f (a : ℕ) :
      (if a = 0 then 1 else 0) + (if a = 0 then 0 else 1) = (1 : ℕ) := by
    split <;> simp
  rw [e, ← sum_add_distrib]
  simp [f]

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
  refine ⟨traceSound N F, ?_, ?_, fun r => noisyBound r, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, e, h⟩ := traceRun N F z
    exact ⟨x, e, h, (traceSound N F x h).trans (congrArg (foldTrace N F) e)⟩
  · intro a b h
    have p := pow_le_pow_of_le_one h0 h1 (show b ≤ a - 1 by omega)
    have e : ε ^ a = ε ^ (a - 1) * ε := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ a by omega)]
    rw [e, pow_succ ε b]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr p)]
  · intro r h
    have e := noisyBound r
    rw [h] at e
    linarith
  · intro r h
    have e : (↑(∑ i, r i) : ℝ) < N := by exact_mod_cast h
    linarith [noisyBound r]
  · constructor
    · simp
    · simp [nsmul_eq_mul]; ring
  · intro m hm hN
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_⟩
    · intro r h
      have e : (∑ i, if r i = 0 then 0 else 1) ≤ ∑ i, r i := by
        apply sum_le_sum
        intro i _
        split <;> omega
      have u := zeroCount r
      omega
    · let r : Fin N → ℕ := fun i => if i.val < m then 1 else 0
      let k : Fin N := ⟨m, by omega⟩
      have ef : (univ.filter fun i : Fin N => i.val < m) = Iio k := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      have er : (∑ i, r i) = m := by
        change (∑ i : Fin N, if i.val < m then 1 else 0) = m
        rw [← sum_filter, ef]
        simp [Fin.card_Iio, k]
      have eb : (∑ i, if r i = 0 then 0 else 1) = ∑ i, r i := by
        apply sum_congr rfl
        intro i _
        dsimp [r]
        split <;> simp
      have ec := zeroCount r
      have ez : missZero r = m := by omega
      change (∑ i, r i) = m ∧ (missZero r : ℝ) / N = 1 / 2
      refine ⟨er, ?_⟩
      rw [ez, hN]
      push_cast
      field_simp <;> ring
    · intro D L hD _
      rw [hN]
      push_cast
      field_simp <;> ring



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
