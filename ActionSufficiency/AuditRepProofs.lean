module

public import ActionSufficiency.CanonDefs
public import ActionSufficiency.CanonProofs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace ActionSufficiency

open Finset
open scoped BigOperators Classical

namespace Audit

/-! ### Basic arithmetic & trace forensics -/

private lemma pow_le_pow_of_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∀ {a b : ℕ}, a ≤ b → e ^ b ≤ e ^ a := by
  intro a b h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : e ^ (a + (d + 1)) = e ^ (a + d) * e := by rw [← Nat.add_assoc, pow_succ]
    have h2 : 0 ≤ e ^ (a + d) := pow_nonneg he0 _
    nlinarith

private lemma pow_lt_pow_of_lt {e : ℝ} (he0 : 0 < e) (he1 : e < 1) {a b : ℕ} (h : a < b) :
    e ^ b < e ^ a := by
  have h1 : e ^ (a + 1) < e ^ a := by
    have : 0 < e ^ a := pow_pos he0 a
    rw [pow_succ]; nlinarith
  exact lt_of_le_of_lt (pow_le_pow_of_le he0.le he1.le h) h1

private lemma sum_fin_sub : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    ∑ s : Fin m, (f s.succ - f s.castSucc) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc)) =
        ∑ x : Fin m, (f x.succ.castSucc - f x.castSucc.castSucc) :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [h1, sum_fin_sub (fun t => f t.castSucc)]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have h3 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := by ext; simp
    rw [h2, h3]
    ring

private lemma sum_fin_val : ∀ n : ℕ, ∑ i : Fin n, (i.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_fin_val n]
    push_cast
    ring

private lemma prod_mem_Icc {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 0 ≤ g a ∧ g a ≤ 1) : 0 ≤ ∏ a ∈ s, g a ∧ ∏ a ∈ s, g a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

private lemma walk_eq_of_no_fault {X : Type*} {n : ℕ} {F : Dynamics X n} {x : Trace X n}
    (hf : ∀ i, ¬ Fault F x i) : ∀ (k : ℕ) (hk : k ≤ n), x ⟨k, Nat.lt_succ_of_le hk⟩ = walk F (x 0) k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < n := hk
    let j : Fin n := ⟨k, hlt⟩
    have hstep : F j (x j.castSucc) = x j.succ := by
      by_contra hne; exact hf j hne
    have ih := walk_eq_of_no_fault hf k (Nat.le_of_succ_le hk)
    simpa [walk, hlt, j, Fin.castSucc, Fin.succ, ih] using hstep.symm

private lemma bad_exists_max_fault {X : Type*} {n : ℕ} {F : Dynamics X n} {x : Trace X n}
    (hbad : Bad F x) : ∃ i : Fin n, Fault F x i ∧ Visible F i := by
  classical
  have hne : (Finset.univ.filter (Fault F x)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnf : ∀ i, ¬ Fault F x i := fun i hi => by
      have : i ∈ Finset.univ.filter (Fault F x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hemp] at this; simp at this
    exact hbad (walk_eq_of_no_fault hnf n le_rfl)
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image _ id hne
  have hfi : Fault F x i := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, hfi, x, hbad, fun j hfj => hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩)⟩

private lemma visible_single_fault {X : Type*} {n : ℕ} {F : Dynamics X n} {i : Fin n}
    (hv : Visible F i) : ∃ y : Trace X n, Bad F y ∧ ∀ j, Fault F y j ↔ j = i := by
  obtain ⟨x, hbad, hle⟩ := hv
  let y : Trace X n := fun t => if t.val ≤ i.val then walk F (x 0) t.val else x t
  have hy0 : y 0 = x 0 := by simp [y, walk]
  have hylast : y (Fin.last n) = x (Fin.last n) := by
    have : ¬ n ≤ i.val := not_le.mpr i.isLt
    simp [y, this]
  have hby : Bad F y := by rw [Bad, hylast, hy0]; exact hbad
  have huniq : ∀ j : Fin n, Fault F y j → j = i := by
    intro j hfj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : j.val ≤ i.val := le_of_lt hlt
      have h2 : j.val + 1 ≤ i.val := hlt
      have hval : y j.succ = F j (y j.castSucc) := by
        simp [y, h1, h2, walk, j.isLt]
      exact hfj hval.symm
    · have h1 : ¬ j.val ≤ i.val := not_le.mpr hgt
      have h2 : ¬ j.val + 1 ≤ i.val := by omega
      have hfx : Fault F x j := by simpa [Fault, y, h1, h2] using hfj
      exact not_le.mpr hgt (hle j hfx)
  obtain ⟨j0, hfj0, _⟩ := bad_exists_max_fault hby
  have hfi : Fault F y i := by rwa [huniq j0 hfj0] at hfj0
  exact ⟨y, hby, fun j => ⟨huniq j, fun h => h ▸ hfi⟩⟩

private lemma detect_single_fault {X : Type*} {n : ℕ} {F : Dynamics X n} (P : Policy n)
    (e : ℝ) {x : Trace X n} {i : Fin n} (huniq : ∀ j, Fault F x j ↔ j = i) :
    detect F P e x = step P e i :=
  detect_single P e huniq

private lemma detect_ge_step {X : Type*} {n : ℕ} {F : Dynamics X n} (P : Policy n)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {x : Trace X n} {i : Fin n} (hfi : Fault F x i) :
    step P e i ≤ detect F P e x := by
  unfold step detect
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg s)
  apply sub_le_sub_left
  apply pow_le_pow_of_le he0 he1
  have ht := Finset.single_le_sum
    (f := fun j => if Fault F x j then P.R s j else 0)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [if_pos hfi] using ht

private lemma safe_iff_step_ge {X : Type*} {n : ℕ} {F : Dynamics X n} {P : Policy n}
    {e a : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Safe F P e a ↔ ∀ i, Visible F i → a ≤ step P e i := by
  constructor
  · intro hsafe i hv
    obtain ⟨y, hby, huniq⟩ := visible_single_fault hv
    rw [← detect_single_fault P e huniq]
    exact hsafe y hby
  · intro hstep x hbad
    obtain ⟨i, hfi, hv⟩ := bad_exists_max_fault hbad
    exact le_trans (hstep i hv) (detect_ge_step P he0 he1 hfi)

private lemma rich_stay (n : ℕ) : Rich (stay n) := by
  intro i
  let x : Trace Bool n := fun t => decide (i.val < t.val)
  have hwalk : ∀ (b : Bool) (k : ℕ), walk (stay n) b k = b := by
    intro b k; induction k with
    | zero => rfl
    | succ k ih => simp [walk, stay, ih]
  refine ⟨x, ?_, ?_⟩
  · simp [Bad, foldTrace, hwalk, x, i.isLt]
  · intro j hfj
    by_contra hnot
    have hgt : i.val < j.val := not_le.mp hnot
    have h1 : i.val < j.val + 1 := by omega
    exact hfj (by simp [stay, x, hgt, h1])

private lemma visCount_of_rich {X : Type*} {n : ℕ} {F : Dynamics X n} (hr : Rich F) :
    visCount F = n := by
  classical
  simp [visCount, Finset.filter_true_of_mem (fun i _ => hr i)]

/-! ### Echelon partition, StepCap barrier, supporting-line duality & superlinearity -/

private lemma exists_echelon_aux {e a : ℝ} (ha0 : 0 < a) :
    ∀ m : ℕ, a < 1 - e ^ m → ∃ k : ℕ, 1 - e ^ k ≤ a ∧ a < 1 - e ^ (k + 1)
  | 0, h => by simp at h; linarith
  | m + 1, h => by
    rcases le_or_gt (1 - e ^ m) a with hle | hlt
    · exact ⟨m, hle, h⟩
    · exact exists_echelon_aux ha0 m hlt

private lemma exists_echelon {e a : ℝ} (he0 : 0 < e) (he1 : e < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ k : ℕ, 1 - e ^ k ≤ a ∧ a < 1 - e ^ (k + 1) := by
  let d : ℝ := (1 - e) / e
  have hd : 0 < d := div_pos (by linarith) he0
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * d ≤ (1 + d) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have : 0 ≤ (m : ℝ) * d * d := by positivity
      rw [pow_succ]; push_cast; nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ((1 - a) * d))
  have h1d : 1 + d = 1 / e := by simp only [d]; field_simp; ring
  have hlt : e ^ m < 1 - a := by
    have h1 : 1 / (1 - a) < (m : ℝ) * d := by
      have hpos : 0 < (1 - a) * d := mul_pos (by linarith) hd
      have := (div_lt_iff₀ hpos).mp hm
      rw [div_lt_iff₀ (by linarith : 0 < 1 - a)]; nlinarith
    have h2 : 1 / (1 - a) < (1 / e) ^ m := by rw [← h1d]; linarith [hbern m]
    rw [one_div_pow, div_lt_div_iff₀ (by linarith) (pow_pos he0 m)] at h2
    linarith
  exact exists_echelon_aux ha0 m (by linarith)

private lemma not_safe_of_stepCap {X : Type*} {n : ℕ} {F : Dynamics X n} {P : Policy n}
    {e a : ℝ} {k : ℕ} (he0 : 0 ≤ e) (he1 : e < 1) (ha : 1 - e ^ k < a)
    (hv : ∃ i, Visible F i) (hcap : StepCap P k) : ¬ Safe F P e a := by
  intro hsafe
  obtain ⟨i, hvi⟩ := hv
  have hge : a ≤ step P e i := (safe_iff_step_ge he0 he1.le).mp hsafe i hvi
  have hle : step P e i ≤ 1 - e ^ k := by
    calc step P e i = ∑ s, P.w s * (1 - e ^ P.R s i) := rfl
      _ ≤ ∑ s, P.w s * (1 - e ^ k) := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_of_le he0 he1.le (hcap s i)]) (P.nonneg s)
      _ = (∑ s, P.w s) * (1 - e ^ k) := (Finset.sum_mul _ _ _).symm
      _ = 1 - e ^ k := by rw [P.mass, one_mul]
  linarith

private noncomputable def gap (e : ℝ) (k r : ℕ) : ℝ :=
  (1 - e ^ k) + ((r : ℝ) - (k : ℝ)) * ((1 - e) * e ^ k) - (1 - e ^ r)

private lemma gap_step (e : ℝ) (k r : ℕ) :
    gap e k (r + 1) - gap e k r = (1 - e) * (e ^ k - e ^ r) := by
  simp only [gap]; push_cast; rw [pow_succ]; ring

private lemma gap_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (k r : ℕ) :
    0 ≤ gap e k r := by
  by_cases hkr : k ≤ r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
    clear hkr
    induction d with
    | zero => simp [gap]
    | succ d ih =>
      have hst := gap_step e k (k + d)
      have hpow : e ^ (k + d) ≤ e ^ k := pow_le_pow_of_le he0 he1.le (Nat.le_add_right k d)
      have : 0 ≤ (1 - e) * (e ^ k - e ^ (k + d)) := mul_nonneg (by linarith) (by linarith)
      have hadd : k + (d + 1) = k + d + 1 := by omega
      rw [hadd]
      linarith
  · have hlt : r ≤ k := le_of_not_ge hkr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    clear hkr hlt
    induction d generalizing r with
    | zero => subst hd; simp [gap]
    | succ d ih =>
      have hst := gap_step e k r
      have hpow : e ^ k ≤ e ^ r := pow_le_pow_of_le he0 he1.le (by omega)
      have h1 : (1 - e) * (e ^ k - e ^ r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have ih' := ih (r + 1) (by omega)
      linarith

private lemma supporting_line_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (k r : ℕ) :
    1 - e ^ r ≤ (1 - e ^ k) + ((r : ℝ) - (k : ℝ)) * ((1 - e) * e ^ k) := by
  have := gap_nonneg he0 he1 k r; simp only [gap] at this; linarith

private lemma supporting_line_eq_iff {e : ℝ} (he0 : 0 < e) (he1 : e < 1) (k r : ℕ) :
    1 - e ^ r = (1 - e ^ k) + ((r : ℝ) - (k : ℝ)) * ((1 - e) * e ^ k) ↔ r = k ∨ r = k + 1 := by
  constructor
  · intro heq
    have hg0 : gap e k r = 0 := by simp only [gap]; linarith
    by_contra hne
    push_neg at hne
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · have hst := gap_step e k r
      have hpow : e ^ k < e ^ r := pow_lt_pow_of_lt he0 he1 hlt
      have hneg : (1 - e) * (e ^ k - e ^ r) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hge := gap_nonneg he0.le he1 k (r + 1)
      linarith
    · have hgt1 : k + 1 < r := by omega
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hst := gap_step e k r'
      have hpow : e ^ r' < e ^ k := pow_lt_pow_of_lt he0 he1 (by omega)
      have hpos : 0 < (1 - e) * (e ^ k - e ^ r') := mul_pos (by linarith) (by linarith)
      have hge := gap_nonneg he0.le he1 k r'
      linarith
  · rintro (rfl | rfl)
    · ring
    · push_cast; rw [pow_succ]; ring

private lemma denom_pos {e : ℝ} {k : ℕ} (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e) :
    0 < (1 - e) * e ^ k := by
  rcases hk with rfl | hpos
  · simp; linarith
  · exact mul_pos (by linarith) (pow_pos hpos k)

private lemma repRate_envelope {e a : ℝ} {k j : ℕ} (he0 : 0 < e) (he1 : e < 1)
    (ha0 : 1 - e ^ k ≤ a) (ha1 : a ≤ 1 - e ^ (k + 1)) :
    repRate e j a ≤ repRate e k a := by
  have hd_k : 0 < (1 - e) * e ^ k := denom_pos he0.le he1 (Or.inr he0)
  have hd_j : 0 < (1 - e) * e ^ j := denom_pos he0.le he1 (Or.inr he0)
  let θ : ℝ := (a - (1 - e ^ k)) / ((1 - e) * e ^ k)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd_k.le
  have hθ1 : θ ≤ 1 := (div_le_one hd_k).mpr (by rw [pow_succ] at ha1; linarith)
  have ha_eq : a = (1 - θ) * (1 - e ^ k) + θ * (1 - e ^ (k + 1)) := by
    simp only [θ]; rw [pow_succ]; field_simp; ring
  have hr_eq : repRate e k a = (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) := by
    simp only [repRate, θ]; push_cast; ring
  have hk0 := supporting_line_le he0.le he1 j k
  have hk1 := supporting_line_le he0.le he1 j (k + 1)
  have hcomb : a ≤ (1 - e ^ j) + (repRate e k a - (j : ℝ)) * ((1 - e) * e ^ j) := by
    have h0 := mul_le_mul_of_nonneg_left hk0 (sub_nonneg.mpr hθ1)
    have h1 := mul_le_mul_of_nonneg_left hk1 hθ0
    rw [hr_eq, ha_eq]
    linarith only [h0, h1]
  have hdiv : (a - (1 - e ^ j)) / ((1 - e) * e ^ j) ≤
      repRate e k a - (j : ℝ) :=
    (div_le_iff₀ hd_j).mpr (by linarith only [hcomb])
  change (j : ℝ) + (a - (1 - e ^ j)) / ((1 - e) * e ^ j) ≤ repRate e k a
  linarith only [hdiv]

private lemma repRate_superlinear {e a : ℝ} {k : ℕ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hk : k = 0 ∨ 0 < e) (ha0 : 1 - e ^ k ≤ a) (ha1 : a ≤ 1 - e ^ (k + 1)) (hapos : 0 < a) :
    a / (1 - e) ≤ repRate e k a ∧ (k : ℝ) ≤ repRate e k a ∧
    (a / (1 - e) < repRate e k a ↔ 1 - e < a) := by
  have hd : 0 < (1 - e) * e ^ k := denom_pos he0 he1 hk
  have hge_k : (k : ℝ) ≤ repRate e k a := by
    simp only [repRate]; linarith [div_nonneg (by linarith : 0 ≤ a - (1 - e ^ k)) hd.le]
  rcases k with _ | _ | k'
  · have hrr : repRate e 0 a = a / (1 - e) := by simp [repRate]
    have hb : a ≤ 1 - e := by simpa using ha1
    rw [hrr] at hge_k ⊢
    exact ⟨le_rfl, hge_k, ⟨fun h => (lt_irrefl _ h).elim,
      fun h => (not_lt.mpr hb h).elim⟩⟩
  · have hepos : 0 < e := hk.resolve_left (by omega)
    have hdiff : repRate e 1 a - a / (1 - e) = (a - (1 - e)) / e := by
      have hD : 0 < 1 - e := sub_pos.mpr he1
      simp only [repRate, Nat.cast_one, pow_one]
      field_simp <;> ring
    have hle : a / (1 - e) ≤ repRate e 1 a := by
      have hb : 1 - e ≤ a := by simpa using ha0
      have : 0 ≤ (a - (1 - e)) / e := div_nonneg (sub_nonneg.mpr hb) hepos.le
      linarith
    refine ⟨hle, hge_k, ?_⟩
    rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hepos, sub_pos]
  · have hepos : 0 < e := hk.resolve_left (by omega)
    have h1ek : 1 - e < 1 - e ^ (k' + 2) := by
      have := pow_lt_pow_of_lt hepos he1 (by omega : 1 < k' + 2)
      simp only [pow_one] at this; linarith
    have hlt_a : 1 - e < a := lt_of_lt_of_le h1ek ha0
    have hsupp := supporting_line_le he0 he1 0 (k' + 2)
    have hneq : 1 - e ^ (k' + 2) ≠ (1 - e ^ 0) + (((k' + 2 : ℕ) : ℝ) - (0 : ℕ)) * ((1 - e) * e ^ 0) := by
      intro heq
      have := (supporting_line_eq_iff hepos he1 0 (k' + 2)).mp heq
      omega
    have hstrict0 : 1 - e ^ (k' + 2) < ((k' + 2 : ℕ) : ℝ) * (1 - e) := by
      have := lt_of_le_of_ne hsupp hneq; simpa using this
    have h1 : (1 - e ^ (k' + 2)) / (1 - e) < ((k' + 2 : ℕ) : ℝ) := (div_lt_iff₀ (by linarith)).mpr hstrict0
    have hek_lt : e ^ (k' + 2) < 1 := by
      have := pow_lt_pow_of_lt hepos he1 (by omega : 0 < k' + 2); simpa using this
    have h2 : (a - (1 - e ^ (k' + 2))) / (1 - e) ≤ (a - (1 - e ^ (k' + 2))) / ((1 - e) * e ^ (k' + 2)) := by
      have hnum : 0 ≤ a - (1 - e ^ (k' + 2)) := by linarith
      have hD : 0 < 1 - e := sub_pos.mpr he1
      have hden : (1 - e) * e ^ (k' + 2) ≤ 1 - e :=
        mul_le_of_le_one_right hD.le hek_lt.le
      exact div_le_div_of_nonneg_left hnum hd hden
    have hstrict : a / (1 - e) < repRate e (k' + 2) a := by
      have hx : a / (1 - e) =
          (1 - e ^ (k' + 2)) / (1 - e) +
          (a - (1 - e ^ (k' + 2))) / (1 - e) := by ring
      rw [hx]
      exact add_lt_add_of_lt_of_le h1 h2
    exact ⟨hstrict.le, hge_k, ⟨fun _ => hlt_a, fun _ => hstrict⟩⟩

/-! ### Minimax saddle BestRep, rigidity, evasion, iso-vs-state & deterministic thresholds -/

private lemma affine_sum {n : ℕ} (P : Policy n) (i : Fin n) (b t d : ℝ) :
    ∑ s, P.w s * (b + ((P.R s i : ℝ) - t) * d) =
      b + (mean P i - t) * d := by
  calc
    _ = ∑ s, (P.w s * b + (P.w s * (P.R s i : ℝ) - P.w s * t) * d) :=
      Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ← Finset.sum_mul, P.mass, one_mul, one_mul]
      rfl

private lemma rate_identity {e a : ℝ} {k : ℕ}
    (hd : 0 < (1 - e) * e ^ k) :
    (1 - e ^ k) + (repRate e k a - k) * ((1 - e) * e ^ k) = a := by
  unfold repRate
  rw [add_sub_cancel_left, div_mul_cancel₀ _ hd.ne']
  ring

private lemma mean_ge_repRate {n : ℕ} (P : Policy n) {e a : ℝ} {k : ℕ}
    (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e) {i : Fin n} (hstep : a ≤ step P e i) :
    repRate e k a ≤ mean P i := by
  have hd : 0 < (1 - e) * e ^ k := denom_pos he0 he1 hk
  have hle : step P e i ≤ (1 - e ^ k) + (mean P i - (k : ℝ)) * ((1 - e) * e ^ k) := by
    have hsum : step P e i ≤ ∑ s, P.w s * ((1 - e ^ k) + ((P.R s i : ℝ) - k) * ((1 - e) * e ^ k)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (supporting_line_le he0 he1 k (P.R s i)) (P.nonneg s)
    have hrhs : ∑ s, P.w s * ((1 - e ^ k) + ((P.R s i : ℝ) - k) * ((1 - e) * e ^ k)) =
        (1 - e ^ k) + (mean P i - k) * ((1 - e) * e ^ k) := by
      exact affine_sum P i (1 - e ^ k) k ((1 - e) * e ^ k)
    exact hsum.trans_eq hrhs
  simp only [repRate]
  have := (div_le_iff₀ hd).mpr (by linarith : a - (1 - e ^ k) ≤ (mean P i - k) * ((1 - e) * e ^ k))
  linarith

private lemma mean_eq_repRate_support {n : ℕ} (P : Policy n) {e a : ℝ} {k : ℕ}
    (he0 : 0 < e) (he1 : e < 1) {i : Fin n} (hstep : a ≤ step P e i)
    (heq : mean P i = repRate e k a) :
    ∀ s, 0 < P.w s → P.R s i = k ∨ P.R s i = k + 1 := by
  have hd : 0 < (1 - e) * e ^ k := denom_pos he0.le he1 (Or.inr he0)
  have hsum_eq : ∑ s, P.w s * gap e k (P.R s i) = 0 := by
    have hcalc : ∑ s, P.w s * gap e k (P.R s i) =
        (1 - e ^ k) + (mean P i - k) * ((1 - e) * e ^ k) - step P e i := by
      calc
        _ = ∑ s, (P.w s * ((1 - e ^ k) +
              ((P.R s i : ℝ) - k) * ((1 - e) * e ^ k)) -
              P.w s * (1 - e ^ P.R s i)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                unfold gap
                rw [mul_sub]
        _ = _ := by
          rw [Finset.sum_sub_distrib, affine_sum] <;> rfl
    have hrr : (1 - e ^ k) + (repRate e k a - k) * ((1 - e) * e ^ k) = a :=
      rate_identity hd
    have hge : 0 ≤ ∑ s, P.w s * gap e k (P.R s i) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (P.nonneg s) (gap_nonneg he0.le he1 k (P.R s i))
    rw [heq, hrr] at hcalc
    linarith
  intro s hws
  have hterm : P.w s * gap e k (P.R s i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (P.nonneg t) (gap_nonneg he0.le he1 k (P.R t i))).mp hsum_eq s (Finset.mem_univ s)
  have hg0 : gap e k (P.R s i) = 0 := (mul_eq_zero.mp hterm).resolve_left hws.ne'
  exact (supporting_line_eq_iff he0 he1 k (P.R s i)).mp (by simp only [gap] at hg0; linarith)

private lemma bestRep_saddle {X : Type*} {n : ℕ} (F : Dynamics X n) {e a : ℝ} {k : ℕ}
    {c : Fin n → ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e)
    (ha0 : 1 - e ^ k ≤ a) (ha1 : a ≤ 1 - e ^ (k + 1)) (hc : ∀ i, 0 < c i) :
    let V := ∑ i, target F (repRate e k a) i * c i
    BestRep F e k a c V ∧
    (∀ P : Policy n, Safe F P e a →
      (cost P c = V ↔ ∀ i, mean P i = target F (repRate e k a) i)) ∧
    (0 < e → ∀ P : Policy n, Safe F P e a → cost P c = V →
      ∀ s, 0 < P.w s → ∀ i,
        (Visible F i → P.R s i = k ∨ P.R s i = k + 1) ∧
        (¬ Visible F i → P.R s i = 0)) := by
  classical
  have hd : 0 < (1 - e) * e ^ k := denom_pos he0 he1 hk
  let θ : ℝ := (a - (1 - e ^ k)) / ((1 - e) * e ^ k)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := (div_le_one hd).mpr (by rw [pow_succ] at ha1; linarith)
  let P0 : Policy n := {
    m := 2
    w := fun s => if s.val = 0 then 1 - θ else θ
    R := fun s i => if Visible F i then (if s.val = 0 then k else k + 1) else 0
    nonneg := fun s => by split_ifs <;> linarith
    mass := by rw [Fin.sum_univ_two]; simp
  }
  have hP0_safe : Safe F P0 e a := by
    rw [safe_iff_step_ge he0 he1.le]
    intro i hv
    have hs : step P0 e i = a := by
      have hθd : θ * ((1 - e) * e ^ k) = a - (1 - e ^ k) :=
        div_mul_cancel₀ _ hd.ne'
      simp [step, P0, Fin.sum_univ_two, hv, pow_succ] <;>
        linarith only [hθd]
    linarith
  have hP0_cost : cost P0 c = ∑ i, target F (repRate e k a) i * c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    by_cases hv : Visible F i
    · simp [mean, P0, target, hv, Fin.sum_univ_two, repRate, θ] <;> ring
    · simp [mean, P0, target, hv, Fin.sum_univ_two]
  have hmean_ge : ∀ P : Policy n, Safe F P e a → ∀ i, target F (repRate e k a) i ≤ mean P i := by
    intro P hsafe i
    by_cases hv : Visible F i
    · simp only [target, hv, ↓reduceIte]
      exact mean_ge_repRate P he0 he1 hk ((safe_iff_step_ge he0 he1.le).mp hsafe i hv)
    · simp only [target, hv, ↓reduceIte]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (P.nonneg s) (Nat.cast_nonneg _)
  have hlb : ∀ P : Policy n, Safe F P e a → ∑ i, target F (repRate e k a) i * c i ≤ cost P c :=
    fun P hsafe => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmean_ge P hsafe i) (hc i).le
  have hrig : ∀ P : Policy n, Safe F P e a →
      (cost P c = ∑ i, target F (repRate e k a) i * c i ↔
        ∀ i, mean P i = target F (repRate e k a) i) := by
    intro P hsafe
    constructor
    · intro hEq i
      have hdiff0 : ∑ j, (mean P j - target F (repRate e k a) j) * c j = 0 := by
        have h1 : ∑ j, (mean P j - target F (repRate e k a) j) * c j =
            cost P c - ∑ j, target F (repRate e k a) j * c j := by
          simp only [sub_mul, Finset.sum_sub_distrib, cost]
        linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (sub_nonneg.mpr (hmean_ge P hsafe j)) (hc j).le).mp hdiff0 i (Finset.mem_univ i)
      have := (mul_eq_zero.mp hterm).resolve_right (hc i).ne'
      linarith
    · intro hmean; exact Finset.sum_congr rfl fun i _ => by rw [hmean i]
  refine ⟨⟨⟨P0, hP0_safe, hP0_cost⟩, hlb⟩, hrig, ?_⟩
  intro hepos P hsafe hcost s hws i
  have hm := (hrig P hsafe).mp hcost i
  constructor
  · intro hv
    simp only [target, hv, ↓reduceIte] at hm
    exact mean_eq_repRate_support P hepos he1 ((safe_iff_step_ge he0 he1.le).mp hsafe i hv) hm s hws
  · intro hnv
    simp only [target, hnv, ↓reduceIte, mean] at hm
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (P.nonneg t) (Nat.cast_nonneg (P.R t i))).mp hm s (Finset.mem_univ s)
    have h0 : (P.R s i : ℝ) = 0 := (mul_eq_zero.mp ht).resolve_left hws.ne'
    exact_mod_cast h0

private lemma underfunded_evasion {X : Type*} {n : ℕ} (F : Dynamics X n) (P : Policy n)
    {e a : ℝ} {k : ℕ} {c : Fin n → ℝ} (hn : 0 < n) (hr : Rich F)
    (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e) (hc : ∀ i, 0 < c i)
    (hcost : cost P c < repRate e k a * ∑ i, c i) :
    ∃ i₀ : Fin n, (∀ j, mean P i₀ ≤ mean P j) ∧
      ∃ x, Bad F x ∧ (∀ j, Fault F x j ↔ j = i₀) ∧ detect F P e x < a := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (mean P) Finset.univ_nonempty
  have hlt : mean P i₀ < repRate e k a := by
    by_contra hge
    have h1 : repRate e k a * ∑ i, c i ≤ cost P c := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_trans (not_lt.mp hge) (hmin j (Finset.mem_univ j))) (hc j).le
    linarith
  obtain ⟨x, hbx, huniq⟩ := visible_single_fault (hr i₀)
  refine ⟨i₀, fun j => hmin j (Finset.mem_univ j), x, hbx, huniq, ?_⟩
  rw [detect_single_fault P e huniq]
  by_contra hge
  exact not_lt.mpr (mean_ge_repRate P he0 he1 hk (not_lt.mp hge)) hlt

private lemma iso_vs_state_invariance {X : Type*} {n : ℕ} (F : Dynamics X n)
    {e a D L : ℝ} {k : ℕ} (hn : 0 < n) (hr : Rich F) (hD : 0 < D) (hL : 0 ≤ L)
    (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e)
    (ha0 : 1 - e ^ k ≤ a) (ha1 : a ≤ 1 - e ^ (k + 1)) (hapos : 0 < a) :
    let Viso := repRate e k a * ∑ i, iso n D i
    let Vstate := repRate e k a * ∑ i, state n D L i
    BestRep F e k a (iso n D) Viso ∧
    BestRep F e k a (state n D L) Vstate ∧
    Vstate / Viso = 1 + ((n : ℝ) - 1) * L / (2 * D) := by
  have htar : ∀ c : Fin n → ℝ, ∑ i, target F (repRate e k a) i * c i = repRate e k a * ∑ i, c i := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [target, hr i]
  have hB1 := (bestRep_saddle F (c := iso n D) he0 he1 hk ha0 ha1
    (fun _ => hD)).1
  have hB2 := (bestRep_saddle F (c := state n D L) he0 he1 hk ha0 ha1
    (fun i => by
      exact add_pos_of_pos_of_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hL))).1
  rw [htar] at hB1 hB2
  refine ⟨hB1, hB2, ?_⟩
  have hrr_pos : 0 < repRate e k a :=
    lt_of_lt_of_le (div_pos hapos (by linarith)) (repRate_superlinear he0 he1 hk ha0 ha1 hapos).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiso : ∑ i : Fin n, iso n D i = (n : ℝ) * D := by simp [iso]
  have hst : ∑ i : Fin n, state n D L i = (n : ℝ) * D + (n : ℝ) * ((n : ℝ) - 1) / 2 * L := by
    simp only [state, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, sum_fin_val]
  rw [hiso, hst]
  field_simp

private lemma det_cap_paid_characterization {X : Type*} {n : ℕ} (F : Dynamics X n)
    {e a : ℝ} {k : ℕ} {c : Fin n → ℝ} (he0 : 0 < e) (he1 : e < 1)
    (ha0 : 1 - e ^ k < a) (ha1 : a ≤ 1 - e ^ (k + 1)) (hc : ∀ i, 0 < c i) :
    (∃ P : Policy n, Det P ∧ Safe F P e a ∧
      Cap P ((k + 1) * visCount F) ∧
      Paid P c (((k + 1 : ℕ) : ℝ) * ∑ i, target F 1 i * c i)) ∧
    (∀ P : Policy n, Det P → Safe F P e a →
      (∀ T, Cap P T → (k + 1) * visCount F ≤ T) ∧
      (∀ B, Paid P c B → ((k + 1 : ℕ) : ℝ) * ∑ i, target F 1 i * c i ≤ B)) := by
  classical
  let r0 : Fin n → ℕ := fun i => if Visible F i then k + 1 else 0
  let P0 : Policy n := {
    m := 1, w := fun _ => 1, R := fun _ => r0
    nonneg := fun _ => zero_le_one, mass := by simp
  }
  refine ⟨⟨P0, ⟨r0, fun _ _ => rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [safe_iff_step_ge he0.le he1.le]
    intro i hv
    simpa [step, P0, r0, hv] using ha1
  · intro s
    have hsum : ∑ i : Fin n, r0 i = (k + 1) * visCount F := by
      unfold r0 visCount
      rw [← Finset.sum_filter]
      simp [mul_comm]
    exact le_of_eq hsum
  · intro s
    have hsum : ∑ i : Fin n, (r0 i : ℝ) * c i = ((k + 1 : ℕ) : ℝ) * ∑ i, target F 1 i * c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hv : Visible F i <;> simp [r0, target, hv]
    exact le_of_eq hsum
  · intro P ⟨r, hr⟩ hsafe
    have hs0 : ∃ s₀, 0 < P.w s₀ := by
      by_contra hnone; push_neg at hnone
      have h0 : ∑ s, P.w s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hnone s) (P.nonneg s)
      linarith [P.mass]
    obtain ⟨s₀, hws₀⟩ := hs0
    have hge : ∀ i, Visible F i → k + 1 ≤ r i := by
      intro i hv
      have hst : step P e i = 1 - e ^ r i := by
        calc step P e i = ∑ s, P.w s * (1 - e ^ r i) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rcases lt_or_eq_of_le (P.nonneg s) with hpos | h0
              · rw [hr s hpos]
              · simp [← h0]
          _ = (∑ s, P.w s) * (1 - e ^ r i) := (Finset.sum_mul _ _ _).symm
          _ = 1 - e ^ r i := by rw [P.mass, one_mul]
      have ha_le : a ≤ 1 - e ^ r i := by rw [← hst]; exact (safe_iff_step_ge he0.le he1.le).mp hsafe i hv
      by_contra hlt
      have : e ^ k ≤ e ^ r i := pow_le_pow_of_le he0.le he1.le (by omega)
      linarith
    constructor
    · intro T hcap
      have h1 : (k + 1) * visCount F ≤ ∑ i, r i := by
        calc (k + 1) * visCount F
            = ∑ _i ∈ Finset.univ.filter (Visible F), (k + 1) := by
              simp [visCount, mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.filter (Visible F), r i :=
              Finset.sum_le_sum fun i hi => hge i (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin n, r i :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 := hcap s₀
      rw [hr s₀ hws₀] at h2
      omega
    · intro B hpaid
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ i, target F 1 i * c i ≤ ∑ i, (r i : ℝ) * c i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hv : Visible F i
        · simp only [target, hv, ↓reduceIte, one_mul]
          have : ((k + 1 : ℕ) : ℝ) ≤ (r i : ℝ) := Nat.cast_le.mpr (hge i hv)
          exact mul_le_mul_of_nonneg_right this (hc i).le
        · simp only [target, hv, ↓reduceIte, zero_mul, mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (hc i).le
      have h2 := hpaid s₀
      rw [hr s₀ hws₀] at h2
      linarith

/-! ### Self-contained insertion sort, Abel summation & shifted-rounding joint policy -/

private def ins {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: ins le x ys

private def isort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => ins le x (isort le xs)

private lemma mem_ins {α : Type*} (le : α → α → Bool) (x a : α) :
    ∀ l, a ∈ ins le x l ↔ a = x ∨ a ∈ l
  | [] => by simp [ins]
  | y :: ys => by
    simp only [ins]
    split_ifs
    · simp
    · simp only [List.mem_cons, mem_ins le x a ys]; tauto

private lemma mem_isort {α : Type*} (le : α → α → Bool) (a : α) :
    ∀ l, a ∈ isort le l ↔ a ∈ l
  | [] => by simp [isort]
  | x :: xs => by simp [isort, mem_ins, mem_isort le a xs]

private lemma length_ins {α : Type*} (le : α → α → Bool) (x : α) :
    ∀ l, (ins le x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by simp only [ins]; split_ifs <;> simp [length_ins le x ys]

private lemma length_isort {α : Type*} (le : α → α → Bool) :
    ∀ l, (isort le l).length = l.length
  | [] => rfl
  | x :: xs => by simp [isort, length_ins, length_isort le xs]

private lemma nodup_ins {α : Type*} (le : α → α → Bool) {x : α} :
    ∀ {l : List α}, x ∉ l → l.Nodup → (ins le x l).Nodup
  | [], _, _ => by simp [ins]
  | y :: ys, hx, hnd => by
    simp only [List.mem_cons, not_or] at hx
    rw [List.nodup_cons] at hnd
    simp only [ins]
    split_ifs
    · rw [List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [hx.1, hx.2], hnd.1, hnd.2⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, nodup_ins le hx.2 hnd.2⟩
      rcases (mem_ins le x y ys).mp h with rfl | hy
      · exact hx.1 rfl
      · exact hnd.1 hy

private lemma nodup_isort {α : Type*} (le : α → α → Bool) :
    ∀ {l : List α}, l.Nodup → (isort le l).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    apply nodup_ins le
    · rw [mem_isort]
      exact hnd.1
    · exact nodup_isort le hnd.2

private lemma pairwise_ins {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (x : α) :
    ∀ {l : List α}, l.Pairwise (fun a b => le a b = true) →
      (ins le x l).Pairwise (fun a b => le a b = true)
  | [], _ => by simp [ins]
  | y :: ys, hp => by
    rw [List.pairwise_cons] at hp
    simp only [ins]
    cases hxy : le x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun a ha => ?_, pairwise_ins le htot htrans x hp.2⟩
      rcases (mem_ins le x a ys).mp ha with hax | hay
      · rw [hax]; exact htot x y hxy
      · exact hp.1 a hay
    · simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨fun a ha => ?_, hp⟩
      rcases List.mem_cons.mp ha with rfl | hay
      · exact hxy
      · exact htrans x y a hxy (hp.1 a hay)

private lemma pairwise_isort {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ l : List α, (isort le l).Pairwise (fun a b => le a b = true)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_ins le htot htrans x (pairwise_isort le htot htrans xs)

private lemma abel_sum : ∀ (m : ℕ) (S : Fin (m + 2) → ℝ) (c : Fin (m + 1) → ℝ),
    S 0 = 0 →
    ∑ j : Fin (m + 1), (S j.succ - S j.castSucc) * c j =
      S (Fin.last (m + 1)) * c (Fin.last m) +
        ∑ j : Fin m, S j.succ.castSucc * (c j.castSucc - c j.succ)
  | 0, S, c, h0 => by simp [h0] <;> rfl
  | m + 1, S, c, h0 => by
    have ih :
        ∑ j : Fin (m + 1),
          (S j.castSucc.succ - S j.castSucc.castSucc) * c j.castSucc =
        S (Fin.last (m + 1)).castSucc * c (Fin.last m).castSucc +
          ∑ j : Fin m, S j.castSucc.succ.castSucc *
            (c j.castSucc.castSucc - c j.castSucc.succ) :=
      abel_sum m (fun t => S t.castSucc) (fun j => c j.castSucc) h0
    rw [Fin.sum_univ_castSucc, ih, Fin.sum_univ_castSucc]
    ring!

private lemma abel_strict_bound {m : ℕ} (S : Fin (m + 2) → ℝ) (c : Fin (m + 1) → ℝ) (θ : ℝ)
    (hS0 : S 0 = 0) (hc_pos : ∀ j, 0 < c j) (hc_anti : ∀ i j : Fin (m + 1), i ≤ j → c j ≤ c i)
    (hS_lt : ∀ t : Fin (m + 2), 0 < t.val → S t < (t.val : ℝ) * θ + 1) :
    ∑ j : Fin (m + 1), (S j.succ - S j.castSucc) * c j < θ * (∑ j : Fin (m + 1), c j) + c 0 := by
  let T : Fin (m + 2) → ℝ := fun t => if t.val = 0 then 0 else (t.val : ℝ) * θ + 1
  have hT0 : T 0 = 0 := by simp [T]
  have hT_lhs : ∑ j : Fin (m + 1), (T j.succ - T j.castSucc) * c j =
      θ * (∑ j : Fin (m + 1), c j) + c 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin m, (T j.succ.succ - T j.succ.castSucc) * c j.succ =
        ∑ j : Fin m, θ * c j.succ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : T j.succ.succ = ((j.val + 2 : ℕ) : ℝ) * θ + 1 := by dsimp [T]
      have h2 : T j.succ.castSucc = ((j.val + 1 : ℕ) : ℝ) * θ + 1 := by dsimp [T]
      rw [h1, h2]; push_cast; ring
    rw [hrest, ← Finset.mul_sum]
    have h1mod : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have h0s : T (0 : Fin (m + 1)).succ = θ + 1 := by
      dsimp [T]; rw [h1mod]; simp
    have h0c : T (0 : Fin (m + 1)).castSucc = 0 := by simp [T]
    rw [h0s, h0c]; ring
  rw [abel_sum m S c hS0, ← hT_lhs, abel_sum m T c hT0]
  have hlead : S (Fin.last (m + 1)) * c (Fin.last m) < T (Fin.last (m + 1)) * c (Fin.last m) := by
    have hlt := hS_lt (Fin.last (m + 1)) (by simp)
    have hTeq : T (Fin.last (m + 1)) = ((m + 1 : ℕ) : ℝ) * θ + 1 := by simp [T]
    rw [hTeq]
    exact mul_lt_mul_of_pos_right (by simpa using hlt) (hc_pos _)
  have hsum : ∑ j : Fin m, S j.succ.castSucc * (c j.castSucc - c j.succ) ≤
      ∑ j : Fin m, T j.succ.castSucc * (c j.castSucc - c j.succ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hdiff : 0 ≤ c j.castSucc - c j.succ := by
      have : j.castSucc ≤ j.succ := Fin.le_def.mpr (by simp)
      linarith [hc_anti j.castSucc j.succ this]
    have hST : S j.succ.castSucc ≤ T j.succ.castSucc := by
      have hlt := hS_lt j.succ.castSucc (by simp)
      simpa [T] using hlt.le
    exact mul_le_mul_of_nonneg_right hST hdiff
  linarith

private lemma sum_interval_indicator {m : ℕ} (z : Fin (m + 1) → ℝ) (hz_mono : Monotone z)
    (hz0 : z 0 = 0) (hz1 : z (Fin.last m) = 1) {a b : ℝ} (hab : a ≤ b)
    (ha : ∃ p : Fin (m + 1), z p = a) (hb : ∃ q : Fin (m + 1), z q = b) :
    ∑ s : Fin m, (if a ≤ z s.castSucc ∧ z s.castSucc < b then z s.succ - z s.castSucc else 0) =
      b - a := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have ha0 : 0 ≤ z p := by rw [← hz0]; exact hz_mono (Fin.zero_le p)
  have hb1 : z q ≤ 1 := by rw [← hz1]; exact hz_mono (Fin.le_last q)
  let φ : Fin (m + 1) → ℝ := fun t => min (z q) (max (z p) (z t))
  have hterm : ∀ s : Fin m,
      (if z p ≤ z s.castSucc ∧ z s.castSucc < z q then z s.succ - z s.castSucc else 0) =
        φ s.succ - φ s.castSucc := by
    intro s
    have hstep : z s.castSucc ≤ z s.succ := hz_mono (Fin.le_def.mpr (by simp))
    have hp : p ≤ s.castSucc ∨ s.succ ≤ p := by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
    have hq : q ≤ s.castSucc ∨ s.succ ≤ q := by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
    simp only [φ]
    rcases hp with hp1 | hp2
    · have hzp : z p ≤ z s.castSucc := hz_mono hp1
      rcases hq with hq1 | hq2
      · have hzq : z q ≤ z s.castSucc := hz_mono hq1
        have hnot : ¬ (z p ≤ z s.castSucc ∧ z s.castSucc < z q) := by intro h; linarith
        simp only [hnot, ↓reduceIte, max_eq_right hzp, max_eq_right (le_trans hzp hstep),
          min_eq_left hzq, min_eq_left (le_trans hzq hstep), sub_self]
      · have hzq : z s.succ ≤ z q := hz_mono hq2
        rw [max_eq_right hzp, max_eq_right (le_trans hzp hstep),
          min_eq_right hzq, min_eq_right (le_trans hstep hzq)]
        split_ifs with h
        · rfl
        · have : z s.castSucc = z s.succ := by
            have : z q ≤ z s.castSucc := by
              by_contra hlt; exact h ⟨hzp, not_le.mp hlt⟩
            linarith
          linarith
    · have hzp : z s.succ ≤ z p := hz_mono hp2
      rw [max_eq_left hzp, max_eq_left (le_trans hstep hzp), min_eq_right hab, sub_self]
      split_ifs with h
      · linarith [h.1]
      · rfl
  calc ∑ s : Fin m, (if z p ≤ z s.castSucc ∧ z s.castSucc < z q then z s.succ - z s.castSucc else 0)
      = ∑ s : Fin m, (φ s.succ - φ s.castSucc) := Finset.sum_congr rfl fun s _ => hterm s
    _ = φ (Fin.last m) - φ 0 := sum_fin_sub φ
    _ = z q - z p := by
        have hzp1 : z p ≤ 1 := le_trans hab hb1
        simp only [φ, hz0, hz1, max_eq_right hzp1, max_eq_left ha0,
          min_eq_left hb1, min_eq_right hab]

private noncomputable def bp (θ : ℝ) (j : ℕ) : ℝ :=
  if Int.fract ((j : ℝ) * θ) = 0 then 0 else 1 - Int.fract ((j : ℝ) * θ)

private noncomputable def rStep (θ : ℝ) (j : ℕ) (u : ℝ) : ℕ :=
  (⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ - ⌊(j : ℝ) * θ + u⌋).toNat

private lemma floor_add_int (z : ℤ) (x : ℝ) : ⌊(z : ℝ) + x⌋ = z + ⌊x⌋ := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  push_cast; constructor <;> linarith

private lemma rStep_cast {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℕ) :
    (rStep θ j u = 0 ∨ rStep θ j u = 1) ∧
    ((rStep θ j u : ℕ) : ℝ) = (⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ : ℝ) - (⌊(j : ℝ) * θ + u⌋ : ℝ) := by
  have hle : ⌊(j : ℝ) * θ + u⌋ ≤ ⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ :=
    Int.floor_mono (by push_cast; linarith)
  have hlt : ⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ ≤ ⌊(j : ℝ) * θ + u⌋ + 1 := by
    have h1 : ((j + 1 : ℕ) : ℝ) * θ + u < (⌊(j : ℝ) * θ + u⌋ : ℝ) + 1 + 1 := by
      have := Int.lt_floor_add_one ((j : ℝ) * θ + u); push_cast; linarith
    have h2 : (⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ : ℝ) < ((⌊(j : ℝ) * θ + u⌋ + 2 : ℤ) : ℝ) := by
      have hf := Int.floor_le (((j + 1 : ℕ) : ℝ) * θ + u)
      push_cast at hf h1 ⊢
      linarith
    have h3 : ⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ < ⌊(j : ℝ) * θ + u⌋ + 2 := by exact_mod_cast h2
    omega
  have hi : (rStep θ j u : ℤ) =
      ⌊((j + 1 : ℕ) : ℝ) * θ + u⌋ - ⌊(j : ℝ) * θ + u⌋ := by
    unfold rStep
    omega
  constructor
  · omega
  · simpa only [Int.cast_natCast, Int.cast_sub] using
      congrArg (fun z : ℤ => (z : ℝ)) hi

private lemma rStep_mean_eq {m : ℕ} (z : Fin (m + 1) → ℝ) (hz_mono : Monotone z)
    (hz0 : z 0 = 0) (hz1 : z (Fin.last m) = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hz_lt : ∀ s : Fin m, z s.castSucc < 1) (j : ℕ)
    (hpj : ∃ p : Fin (m + 1), z p = bp θ j) (hpj1 : ∃ p : Fin (m + 1), z p = bp θ (j + 1)) :
    ∑ s : Fin m, (z s.succ - z s.castSucc) * ((rStep θ j (z s.castSucc) : ℕ) : ℝ) = θ := by
  let W : Fin m → ℝ := fun s => z s.succ - z s.castSucc
  have mass : ∑ s, W s = 1 := by
    unfold W
    rw [sum_fin_sub z, hz1, hz0, sub_zero]
  have E (x : ℝ)
      (hit : ∃ p, z p = if Int.fract x = 0 then 0 else 1 - Int.fract x) :
      ∑ s : Fin m, W s * (⌊x + z s.castSucc⌋ : ℝ) = x := by
    have hf0 := Int.fract_nonneg x
    have hf1 := Int.fract_lt_one x
    have hf : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
    have hb : ∃ p, z p = 1 - Int.fract x := by
      by_cases h : Int.fract x = 0
      · exact ⟨Fin.last m, by rw [h, sub_zero, hz1]⟩
      · simpa only [if_neg h] using hit
    have hi := sum_interval_indicator z hz_mono hz0 hz1
      (show 1 - Int.fract x ≤ 1 by linarith only [hf0])
      hb ⟨Fin.last m, hz1⟩
    calc
      _ = ∑ s : Fin m, (W s * (⌊x⌋ : ℝ) +
            if 1 - Int.fract x ≤ z s.castSucc ∧ z s.castSucc < 1
            then z s.succ - z s.castSucc else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hu : 0 ≤ z s.castSucc := by
            rw [← hz0]
            exact hz_mono (Fin.zero_le _)
          have hv := hz_lt s
          split_ifs with h
          · have hfl : ⌊x + z s.castSucc⌋ = ⌊x⌋ + 1 := by
              rw [Int.floor_eq_iff]
              push_cast
              constructor <;> linarith only [h.1, hf, hf1, hv]
            rw [hfl]
            push_cast
            unfold W
            ring
          · have hl : z s.castSucc < 1 - Int.fract x :=
              lt_of_not_ge fun hg => h ⟨hg, hv⟩
            have hfl : ⌊x + z s.castSucc⌋ = ⌊x⌋ := by
              rw [Int.floor_eq_iff]
              constructor <;> linarith only [hf, hf0, hu, hl]
            rw [hfl, add_zero]
      _ = x := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul, hi]
          linarith only [hf]
  have E0 := E ((j : ℝ) * θ) hpj
  have E1 := E (((j + 1 : ℕ) : ℝ) * θ) hpj1
  calc
    _ = ∑ s : Fin m,
        (W s * (⌊((j + 1 : ℕ) : ℝ) * θ + z s.castSucc⌋ : ℝ) -
         W s * (⌊(j : ℝ) * θ + z s.castSucc⌋ : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(rStep_cast (u := z s.castSucc) hθ0 hθ1 j).2, mul_sub] <;> rfl
    _ = θ := by
        rw [Finset.sum_sub_distrib, E1, E0]
        push_cast
        ring

private lemma exists_joint_optimal_policy {X : Type*} {n : ℕ} (F : Dynamics X n)
    {e a : ℝ} {k : ℕ} {c : Fin n → ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e)
    (ha0 : 1 - e ^ k ≤ a) (ha1 : a ≤ 1 - e ^ (k + 1)) (hapos : 0 < a)
    (hvis : ∃ i, Visible F i) (hc : ∀ i, 0 < c i) :
    ∀ P_free : Policy n, Safe F P_free e a → ∀ B_free : ℝ, Paid P_free c B_free →
      ∃ P_joint : Policy n, ∃ B_joint : ℝ,
        Safe F P_joint e a ∧
        cost P_joint c = ∑ i, target F (repRate e k a) i * c i ∧
        Cap P_joint (Nat.ceil ((visCount F : ℝ) * repRate e k a)) ∧
        Paid P_joint c B_joint ∧
        B_joint < (1 + 1 / ((k : ℝ) + 1)) * B_free := by
  classical
  intro P_free hsafe_free B_free hpaid_free
  set V : ℝ := ∑ i, target F (repRate e k a) i * c i
  have hrr_pos : 0 < repRate e k a :=
    lt_of_lt_of_le (div_pos hapos (by linarith)) (repRate_superlinear he0 he1 hk ha0 ha1 hapos).1
  have hV_pos : 0 < V := by
    obtain ⟨i0, hvi0⟩ := hvis
    have hterm : 0 < target F (repRate e k a) i0 * c i0 := by
      simp only [target, hvi0, ↓reduceIte]; exact mul_pos hrr_pos (hc i0)
    have hge : target F (repRate e k a) i0 * c i0 ≤ V :=
      Finset.single_le_sum (f := fun i => target F (repRate e k a) i * c i)
        (fun i _ => by
          by_cases hv : Visible F i
          · simpa [target, hv] using mul_nonneg hrr_pos.le (hc i).le
          · simp [target, hv]) (Finset.mem_univ i0)
    linarith
  have hV_le_B : V ≤ B_free := by
    have h1 : V ≤ cost P_free c := (bestRep_saddle F he0 he1 hk ha0 ha1 hc).1.2 P_free hsafe_free
    have h2 : cost P_free c ≤ B_free := by
      calc cost P_free c = ∑ s, P_free.w s * (∑ i, (P_free.R s i : ℝ) * c i) := by
            simp only [cost, mean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ ≤ ∑ s, P_free.w s * B_free :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpaid_free s) (P_free.nonneg s)
        _ = B_free := by rw [← Finset.sum_mul, P_free.mass, one_mul]
    linarith
  have hB_pos : 0 < B_free := lt_of_lt_of_le hV_pos hV_le_B
  have hd : 0 < (1 - e) * e ^ k := denom_pos he0 he1 hk
  let θ : ℝ := (a - (1 - e ^ k)) / ((1 - e) * e ^ k)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := (div_le_one hd).mpr (by rw [pow_succ] at ha1; linarith)
  have hrr_eq : repRate e k a = (k : ℝ) + θ := rfl
  -- Boundary cases θ = 0 or θ = 1: deterministic k or k+1 on visible steps
  by_cases hbd : θ = 0 ∨ θ = 1
  · let r0 : ℕ := if θ = 0 then k else k + 1
    have hr0_eq : (r0 : ℝ) = repRate e k a := by
      rcases hbd with h0 | h1
      · simp [r0, h0, hrr_eq]
      · simp [r0, h1, hrr_eq]
    let Pj : Policy n := {
      m := 1, w := fun _ => 1, R := fun _ i => if Visible F i then r0 else 0
      nonneg := fun _ => zero_le_one, mass := by simp
    }
    refine ⟨Pj, V, ?_, ?_, ?_, ?_, ?_⟩
    · rw [safe_iff_step_ge he0 he1.le]
      intro i hv
      have ha_eq : a = 1 - e ^ r0 := by
        rcases hbd with h0 | h1
        · have : a - (1 - e ^ k) = 0 := (div_eq_zero_iff.mp h0).resolve_right hd.ne'
          simp [r0, h0]; linarith
        · have : a - (1 - e ^ k) = (1 - e) * e ^ k := (div_eq_one_iff_eq hd.ne').mp h1
          simp only [r0, h1, one_ne_zero, ↓reduceIte, pow_succ]; linarith
      simp [step, Pj, hv, ha_eq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hv : Visible F i <;> simp [mean, Pj, target, hv, hr0_eq]
    · intro s
      have hsum : ∑ i : Fin n, (if Visible F i then r0 else 0) = visCount F * r0 := by
        rw [← Finset.sum_filter]
        simp [visCount]
      have hceil : Nat.ceil ((visCount F : ℝ) * repRate e k a) = visCount F * r0 := by
        rw [← hr0_eq, ← Nat.cast_mul, Nat.ceil_natCast]
      rw [hceil]
      exact hsum.le
    · intro s
      have : ∑ i : Fin n, ((if Visible F i then r0 else 0 : ℕ) : ℝ) * c i = V := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hv : Visible F i <;> simp [target, hv, hr0_eq]
      exact this.le
    · have : 0 < (1 / ((k : ℝ) + 1)) * B_free := by positivity
      linarith
  · push_neg at hbd
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hbd.1)
    have hθ_lt : θ < 1 := lt_of_le_of_ne hθ1 hbd.2
    -- Sort visible steps in nonincreasing price order
    set Vfin : Finset (Fin n) := Finset.univ.filter (Visible F)
    have hVne : Vfin.Nonempty := by
      obtain ⟨i0, hvi0⟩ := hvis; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi0⟩⟩
    let leC : Fin n → Fin n → Bool := fun i j => decide (c j ≤ c i)
    let LV : List (Fin n) := isort leC Vfin.toList
    have hLV_len : LV.length = visCount F := by
      simp [LV, length_isort, Vfin, visCount]
    have hv_pos : 0 < visCount F := Finset.card_pos.mpr hVne
    obtain ⟨v', hv_eq⟩ := Nat.exists_eq_succ_of_ne_zero hv_pos.ne'
    let idx : Fin (visCount F) → Fin n := fun j => LV[j.val]'(by rw [hLV_len]; exact j.isLt)
    have hLV_nodup : LV.Nodup := nodup_isort leC (Finset.nodup_toList Vfin)
    have hidx_img : Finset.univ.image idx = Vfin := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have hmem : LV[j.val]'(by rw [hLV_len]; exact j.isLt) ∈ LV := by
          apply List.getElem_mem
        exact Finset.mem_toList.mp ((mem_isort leC _ _).mp hmem)
      · intro hi
        have hmem : i ∈ LV := (mem_isort leC _ _).mpr (Finset.mem_toList.mpr hi)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨j, by rwa [← hLV_len]⟩, rfl⟩
    have hidx_inj : Function.Injective idx := by
      have hcard : (Finset.univ.image idx).card =
          (Finset.univ : Finset (Fin (visCount F))).card := by
        rw [hidx_img, Finset.card_fin]
        rfl
      have hin := Finset.card_image_iff.mp hcard
      intro a b hab
      exact hin (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hLV_pair : LV.Pairwise (fun a b => c b ≤ c a) := by
      have hp := pairwise_isort leC
        (fun a b h => by simp only [leC, decide_eq_false_iff_not, not_le] at h; simp [leC, h.le])
        (fun a b d h1 h2 => by simp only [leC, decide_eq_true_eq] at *; exact le_trans h2 h1)
        Vfin.toList
      exact hp.imp fun h => by simpa [leC] using h
    have hc_anti : ∀ i j : Fin (visCount F), i ≤ j → c (idx j) ≤ c (idx i) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hp := List.pairwise_iff_getElem.mp hLV_pair
        exact @hp i.val j.val (by rw [hLV_len]; exact i.isLt)
          (by rw [hLV_len]; exact j.isLt) hlt
    -- Bound c_max := c (idx 0) ≤ B_free / (k + 1)
    let iMax : Fin n := idx ⟨0, hv_pos⟩
    have hiMax_vis : Visible F iMax := by
      have : iMax ∈ Vfin := by rw [← hidx_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact (Finset.mem_filter.mp this).2
    have hcmax_le : c iMax ≤ B_free / ((k : ℝ) + 1) := by
      have ha_gt : 1 - e ^ k < a := by
        have : 0 < a - (1 - e ^ k) := (div_pos_iff_of_pos_right hd).mp hθ_pos
        linarith
      have hst : a ≤ step P_free e iMax := (safe_iff_step_ge he0 he1.le).mp hsafe_free iMax hiMax_vis
      have hex : ∃ s₀, 0 < P_free.w s₀ ∧ k + 1 ≤ P_free.R s₀ iMax := by
        by_contra hnone; push_neg at hnone
        have hle : step P_free e iMax ≤ 1 - e ^ k := by
          calc step P_free e iMax = ∑ s, P_free.w s * (1 - e ^ P_free.R s iMax) := rfl
            _ ≤ ∑ s, P_free.w s * (1 - e ^ k) := Finset.sum_le_sum fun s _ => by
                rcases lt_or_eq_of_le (P_free.nonneg s) with hpos | h0
                · have hle_k : P_free.R s iMax ≤ k := by have := hnone s hpos; omega
                  exact mul_le_mul_of_nonneg_left
                    (by linarith [pow_le_pow_of_le he0 he1.le hle_k]) hpos.le
                · simp [← h0]
            _ = 1 - e ^ k := by rw [← Finset.sum_mul, P_free.mass, one_mul]
        linarith
      obtain ⟨s₀, _, hR⟩ := hex
      have h1 : ((k + 1 : ℕ) : ℝ) * c iMax ≤ ∑ i, (P_free.R s₀ i : ℝ) * c i := by
        calc ((k + 1 : ℕ) : ℝ) * c iMax
            ≤ (P_free.R s₀ iMax : ℝ) * c iMax :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (hc iMax).le
          _ ≤ ∑ i, (P_free.R s₀ i : ℝ) * c i :=
              Finset.single_le_sum (f := fun i => (P_free.R s₀ i : ℝ) * c i)
                (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hc i).le) (Finset.mem_univ iMax)
      have h2 := le_trans h1 (hpaid_free s₀)
      rw [le_div_iff₀ (by positivity)]
      push_cast at h2; linarith
    -- Build sorted breakpoints L0 ⊂ [0, 1) and L = L0 ++ [1]
    let leR : ℝ → ℝ → Bool := fun x y => decide (x ≤ y)
    let raw : List ℝ := 0 :: List.ofFn (fun j : Fin (visCount F + 1) => bp θ j.val)
    let L0 : List ℝ := isort leR raw
    let L : List ℝ := L0 ++ [1]
    have hL0_mem : ∀ x ∈ L0, 0 ≤ x ∧ x < 1 := by
      intro x hx
      rcases List.mem_cons.mp ((mem_isort leR x raw).mp hx) with rfl | hof
      · exact ⟨le_rfl, zero_lt_one⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hof
        simp only [bp]
        split_ifs with h0
        · exact ⟨le_rfl, zero_lt_one⟩
        · have hf0 : 0 < Int.fract ((j.val : ℝ) * θ) :=
            lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
          exact ⟨by linarith [Int.fract_lt_one ((j.val : ℝ) * θ)], by linarith⟩
    have hL0_pos : 0 < L0.length := by simp [L0, length_isort, raw]
    have hL0_pair : L0.Pairwise (· ≤ ·) := by
      have hp := pairwise_isort leR
        (fun a b h => by simp only [leR, decide_eq_false_iff_not, not_le] at h; simp [leR, h.le])
        (fun a b d h1 h2 => by simp only [leR, decide_eq_true_eq] at *; exact le_trans h1 h2)
        raw
      exact hp.imp fun h => by simpa [leR] using h
    have hL_pair : L.Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hL0_pair, by simp, ?_⟩
      intro a ha b hb
      have he : b = 1 := by simpa using hb
      rw [he]
      exact (hL0_mem a ha).2.le
    let m : ℕ := L0.length
    have hL_len : L.length = m + 1 := by simp [L, m]
    let z : Fin (m + 1) → ℝ := fun t => L[t.val]'(by rw [hL_len]; exact t.isLt)
    have hz_mono : Monotone z := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hp := List.pairwise_iff_getElem.mp hL_pair
        exact @hp a.val b.val (by rw [hL_len]; exact a.isLt)
          (by rw [hL_len]; exact b.isLt) hlt
    have hz0 : z 0 = 0 := by
      have h0in : (0 : ℝ) ∈ L0 := (mem_isort leR 0 raw).mpr (List.mem_cons_self ..)
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h0in
      have hge0 : 0 ≤ z 0 := by
        have hmem : z 0 ∈ L0 := by
          simp only [z, L, Fin.val_zero, List.getElem_append_left hL0_pos]
          apply List.getElem_mem
        exact (hL0_mem _ hmem).1
      have hle0 : z 0 ≤ 0 := by
        have : z 0 ≤ z ⟨j, by omega⟩ := hz_mono (Fin.zero_le _)
        have hzj : z ⟨j, by omega⟩ = 0 := by
          simp only [z, L, List.getElem_append_left hj, hjeq]
        linarith
      linarith
    have hz1 : z (Fin.last m) = 1 := by
      simp [z, L, m, List.getElem_append_right]
    have hz_lt : ∀ s : Fin m, z s.castSucc < 1 := by
      intro s
      have hmem : z s.castSucc ∈ L0 := by
        have hb : s.val < L0.length := s.isLt
        simp only [z, L, Fin.val_castSucc, List.getElem_append_left hb]
        apply List.getElem_mem
      exact (hL0_mem _ hmem).2
    have hbp_mem : ∀ j : Fin (visCount F + 1), ∃ p : Fin (m + 1), z p = bp θ j.val := by
      intro j
      have hm0 : bp θ j.val ∈ L0 :=
        (mem_isort leR _ raw).mpr (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hm0
      exact ⟨⟨p, by omega⟩, by simp only [z, L, List.getElem_append_left hp, hpeq]⟩
    -- Define the shifted-rounding Policy Pj
    let Pj : Policy n := {
      m := m
      w := fun s => z s.succ - z s.castSucc
      R := fun s i =>
        if h : ∃ j : Fin (visCount F), idx j = i then
          k + rStep θ (Classical.choose h).val (z s.castSucc)
        else 0
      nonneg := fun s => sub_nonneg.mpr (hz_mono (Fin.le_def.mpr (by simp)))
      mass := by rw [sum_fin_sub z, hz1, hz0, sub_zero]
    }
    have hR_idx : ∀ (s : Fin m) (j : Fin (visCount F)),
        Pj.R s (idx j) = k + rStep θ j.val (z s.castSucc) := by
      intro s j
      have hex : ∃ j' : Fin (visCount F), idx j' = idx j := ⟨j, rfl⟩
      simp only [Pj, hex, ↓reduceDIte]
      have hch : Classical.choose hex = j := hidx_inj (Classical.choose_spec hex)
      rw [hch]
    have hR_invis : ∀ (s : Fin m) (i : Fin n), ¬ Visible F i → Pj.R s i = 0 := by
      intro s i hnv
      have hno : ¬ ∃ j : Fin (visCount F), idx j = i := by
        rintro ⟨j, rfl⟩
        have : idx j ∈ Vfin := by rw [← hidx_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hnv (Finset.mem_filter.mp this).2
      simp [Pj, hno]
    have hmean_idx : ∀ j : Fin (visCount F), mean Pj (idx j) = repRate e k a := by
      intro j
      simp only [mean, hR_idx, Nat.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Pj.mass, one_mul, hrr_eq]
      congr 1
      exact rStep_mean_eq z hz_mono hz0 hz1 hθ_pos hθ_lt hz_lt j.val
        (hbp_mem j.castSucc) (hbp_mem j.succ)
    have hstep_idx : ∀ j : Fin (visCount F), step Pj e (idx j) = a := by
      intro j
      have hlin : ∀ s : Fin m, 1 - e ^ Pj.R s (idx j) =
          (1 - e ^ k) + ((Pj.R s (idx j) : ℝ) - k) * ((1 - e) * e ^ k) := by
        intro s
        rw [hR_idx s j]
        rcases (rStep_cast (u := z s.castSucc) hθ_pos hθ_lt j.val).1 with h0 | h1
        · rw [h0]; simp
        · rw [h1]; push_cast; rw [pow_succ]; ring
      calc step Pj e (idx j)
          = ∑ s : Fin m, Pj.w s * ((1 - e ^ k) + ((Pj.R s (idx j) : ℝ) - k) * ((1 - e) * e ^ k)) :=
            Finset.sum_congr rfl fun s _ => by rw [hlin s]
        _ = (1 - e ^ k) + (mean Pj (idx j) - k) * ((1 - e) * e ^ k) := by
            exact affine_sum Pj (idx j) (1 - e ^ k) k ((1 - e) * e ^ k)
        _ = a := by
          rw [hmean_idx j]
          exact rate_identity hd
    have hPj_safe : Safe F Pj e a := by
      rw [safe_iff_step_ge he0 he1.le]
      intro i hv
      have hi : i ∈ Vfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [← hidx_img] at hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact le_of_eq (hstep_idx j).symm
    have hPj_cost : cost Pj c = V := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      by_cases hv : Visible F i
      · have hi : i ∈ Vfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [← hidx_img] at hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        simp [target, hv, hmean_idx j]
      · simp only [target, hv, ↓reduceIte, mean]
        exact Finset.sum_eq_zero fun s _ => by simp [hR_invis s i hv]
    -- Per-branch Cap and Paid bounds
    have hPj_cap : Cap Pj (Nat.ceil ((visCount F : ℝ) * repRate e k a)) := by
      intro s
      have hsum_eq : ∑ i : Fin n, Pj.R s i = ∑ j : Fin (visCount F), Pj.R s (idx j) := by
        calc ∑ i : Fin n, Pj.R s i
            = ∑ i ∈ Vfin, Pj.R s i := by
              symm
              apply Finset.sum_subset (Finset.subset_univ Vfin)
              intro i _ hi
              exact hR_invis s i (fun hv => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
          _ = ∑ j : Fin (visCount F), Pj.R s (idx j) := by
              rw [← hidx_img, Finset.sum_image hidx_inj.injOn]
      rw [hsum_eq]
      have hcast : ((∑ j : Fin (visCount F), Pj.R s (idx j) : ℕ) : ℝ) <
          (visCount F : ℝ) * repRate e k a + 1 := by
        push_cast
        have htel : ∑ j : Fin (visCount F), ((rStep θ j.val (z s.castSucc) : ℕ) : ℝ) =
            (⌊(visCount F : ℝ) * θ + z s.castSucc⌋ : ℝ) := by
          have h1 : ∀ j : Fin (visCount F), ((rStep θ j.val (z s.castSucc) : ℕ) : ℝ) =
              (⌊((j.succ.val : ℕ) : ℝ) * θ + z s.castSucc⌋ : ℝ) -
                (⌊((j.castSucc.val : ℕ) : ℝ) * θ + z s.castSucc⌋ : ℝ) :=
            fun j => (rStep_cast (u := z s.castSucc) hθ_pos hθ_lt j.val).2
          simp_rw [h1]
          rw [sum_fin_sub (fun t : Fin (visCount F + 1) => (⌊(t.val : ℝ) * θ + z s.castSucc⌋ : ℝ))]
          have hz0s : 0 ≤ z s.castSucc := by rw [← hz0]; exact hz_mono (Fin.zero_le _)
          have hf0 : ⌊z s.castSucc⌋ = 0 := by
            rw [Int.floor_eq_iff]
            simpa using And.intro hz0s (hz_lt s)
          simp [hf0]
        calc ∑ j : Fin (visCount F), (Pj.R s (idx j) : ℝ)
            = ∑ j : Fin (visCount F), ((k : ℝ) + (rStep θ j.val (z s.castSucc) : ℝ)) :=
              Finset.sum_congr rfl fun j _ => by rw [hR_idx s j, Nat.cast_add]
          _ = (visCount F : ℝ) * (k : ℝ) + (⌊(visCount F : ℝ) * θ + z s.castSucc⌋ : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htel]
          _ ≤ (visCount F : ℝ) * (k : ℝ) + ((visCount F : ℝ) * θ + z s.castSucc) := by
              linarith [Int.floor_le ((visCount F : ℝ) * θ + z s.castSucc)]
          _ < (visCount F : ℝ) * repRate e k a + 1 := by
              rw [hrr_eq]; linarith [hz_lt s]
      have hceil_lt : ((∑ j : Fin (visCount F), Pj.R s (idx j) : ℕ) : ℝ) <
          ((Nat.ceil ((visCount F : ℝ) * repRate e k a) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hcast, Nat.le_ceil ((visCount F : ℝ) * repRate e k a)]
      have : ∑ j : Fin (visCount F), Pj.R s (idx j) < Nat.ceil ((visCount F : ℝ) * repRate e k a) + 1 := by
        exact_mod_cast hceil_lt
      omega
    have hbranch_lt : ∀ s : Fin m, ∑ i : Fin n, (Pj.R s i : ℝ) * c i < V + c iMax := by
      intro s
      have hsum_eq : ∑ i : Fin n, (Pj.R s i : ℝ) * c i =
          ∑ j : Fin (visCount F), (Pj.R s (idx j) : ℝ) * c (idx j) := by
        calc ∑ i : Fin n, (Pj.R s i : ℝ) * c i
            = ∑ i ∈ Vfin, (Pj.R s i : ℝ) * c i := by
              symm
              apply Finset.sum_subset (Finset.subset_univ Vfin)
              intro i _ hi
              simp [hR_invis s i (fun hv => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))]
          _ = ∑ j : Fin (visCount F), (Pj.R s (idx j) : ℝ) * c (idx j) := by
              rw [← hidx_img, Finset.sum_image hidx_inj.injOn]
      have hV_eq : V = repRate e k a * ∑ j : Fin (visCount F), c (idx j) := by
        calc V = ∑ i ∈ Vfin, target F (repRate e k a) i * c i := by
              symm
              apply Finset.sum_subset (Finset.subset_univ Vfin)
              intro i _ hi
              have hnv : ¬ Visible F i :=
                fun hv => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
              simp [target, hnv]
          _ = ∑ i ∈ Vfin, repRate e k a * c i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hv : Visible F i := (Finset.mem_filter.mp hi).2
              simp [target, hv]
          _ = repRate e k a * ∑ i ∈ Vfin, c i := (Finset.mul_sum ..).symm
          _ = repRate e k a * ∑ j : Fin (visCount F), c (idx j) := by
              rw [← hidx_img, Finset.sum_image hidx_inj.injOn]
      rw [hsum_eq, hV_eq]
      let S : Fin (v' + 2) → ℝ := fun t => (⌊(t.val : ℝ) * θ + z s.castSucc⌋ : ℝ)
      let cs : Fin (v' + 1) → ℝ := fun j => c (idx (Fin.cast hv_eq.symm j))
      have hz0s : 0 ≤ z s.castSucc := by rw [← hz0]; exact hz_mono (Fin.zero_le _)
      have hS0 : S 0 = 0 := by
        have hf : ⌊z s.castSucc⌋ = 0 := by
          rw [Int.floor_eq_iff]
          simpa using And.intro hz0s (hz_lt s)
        simp [S, hf]
      have hS_lt : ∀ t : Fin (v' + 2), 0 < t.val → S t < (t.val : ℝ) * θ + 1 := by
        intro t _
        have h1 := Int.floor_le ((t.val : ℝ) * θ + z s.castSucc)
        exact lt_of_le_of_lt h1 (by linarith only [hz_lt s])
      have habel := abel_strict_bound S cs θ hS0 (fun j => hc _)
        (fun a b hab => hc_anti (Fin.cast hv_eq.symm a)
          (Fin.cast hv_eq.symm b) hab) hS_lt
      have hreidx : ∑ j : Fin (visCount F), ((rStep θ j.val (z s.castSucc) : ℕ) : ℝ) * c (idx j) =
          ∑ j : Fin (v' + 1), (S j.succ - S j.castSucc) * cs j := by
        let eFin : Fin (v' + 1) ≃ Fin (visCount F) := finCongr hv_eq.symm
        rw [← Equiv.sum_comp eFin]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (eFin j).val = j.val := rfl
        rw [hj, (rStep_cast (u := z s.castSucc) hθ_pos hθ_lt j.val).2] <;> rfl
      have hcs_sum : ∑ j : Fin (visCount F), c (idx j) = ∑ j : Fin (v' + 1), cs j := by
        let eFin : Fin (v' + 1) ≃ Fin (visCount F) := finCongr hv_eq.symm
        rw [← Equiv.sum_comp eFin] <;> rfl
      have hsplit : ∑ j : Fin (visCount F), (Pj.R s (idx j) : ℝ) * c (idx j) =
          (k : ℝ) * (∑ j : Fin (visCount F), c (idx j)) +
            ∑ j : Fin (visCount F), ((rStep θ j.val (z s.castSucc) : ℕ) : ℝ) * c (idx j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hR_idx s j]; push_cast; ring
      rw [hsplit, hreidx, hcs_sum, hrr_eq]
      have hcs0 : cs 0 = c iMax := rfl
      rw [hcs0] at habel
      linarith only [habel]
    haveI : Nonempty (Fin m) := ⟨⟨0, hL0_pos⟩⟩
    obtain ⟨sMax, _, hsMax⟩ := Finset.exists_max_image Finset.univ
      (fun s : Fin m => ∑ i : Fin n, (Pj.R s i : ℝ) * c i) Finset.univ_nonempty
    refine ⟨Pj, ∑ i : Fin n, (Pj.R sMax i : ℝ) * c i, hPj_safe, hPj_cost, hPj_cap,
      fun s => hsMax s (Finset.mem_univ s), ?_⟩
    have hlt := hbranch_lt sMax
    have hsum_B : V + c iMax ≤ (1 + 1 / ((k : ℝ) + 1)) * B_free := by
      have : B_free / ((k : ℝ) + 1) = (1 / ((k : ℝ) + 1)) * B_free := by ring
      linarith
    linarith

private lemma rand_minCap_lower {X : Type*} {n : ℕ} (F : Dynamics X n) (P : Policy n)
    {e a : ℝ} {k : ℕ} (he0 : 0 ≤ e) (he1 : e < 1) (hk : k = 0 ∨ 0 < e)
    (hsafe : Safe F P e a) {T : ℕ} (hcap : Cap P T) :
    Nat.ceil ((visCount F : ℝ) * repRate e k a) ≤ T := by
  classical
  rw [Nat.ceil_le]
  calc (visCount F : ℝ) * repRate e k a
      = ∑ _i ∈ Finset.univ.filter (Visible F), repRate e k a := by
        simp [visCount]
    _ ≤ ∑ i ∈ Finset.univ.filter (Visible F), mean P i :=
        Finset.sum_le_sum fun i hi =>
          mean_ge_repRate P he0 he1 hk ((safe_iff_step_ge he0 he1.le).mp hsafe i (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i : Fin n, mean P i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          Finset.sum_nonneg fun s _ => mul_nonneg (P.nonneg s) (Nat.cast_nonneg _)
    _ = ∑ s, P.w s * ((∑ i, P.R s i : ℕ) : ℝ) := by
        simp only [mean, Nat.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ s, P.w s * (T : ℝ) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcap s)) (P.nonneg s)
    _ = (T : ℝ) := by rw [← Finset.sum_mul, P.mass, one_mul]

/-! ### Sharp stay(N+1) family attaining sup = 3/2 -/

private lemma card_fin_lt3 {N : ℕ} (hN : 3 ≤ N) :
    (Finset.univ.filter (fun t : Fin N => t.val < 3)).card = 3 := by
  let f : Fin 3 → Fin N := fun u => ⟨u.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b h
    exact Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hf_img : Finset.univ.image f = Finset.univ.filter (fun t : Fin N => t.val < 3) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨u, rfl⟩; exact u.isLt
    · intro ht; exact ⟨⟨t.val, ht⟩, rfl⟩
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma sharp_stay_family (N : ℕ) (hN : 3 ≤ N) :
    let aN : ℝ := (2 * (N : ℝ) + 3) / (4 * ((N : ℝ) + 1))
    let cN : Fin (N + 1) → ℝ := fun i => if i.val < N then 1 else (N : ℝ) + 3
    (∃ P_free : Policy (N + 1),
      Safe (stay (N + 1)) P_free (1 / 2) aN ∧
      Paid P_free cN (2 * (N : ℝ) + 6)) ∧
    (∀ P_joint : Policy (N + 1),
      Safe (stay (N + 1)) P_joint (1 / 2) aN →
      Cap P_joint (Nat.ceil ((visCount (stay (N + 1)) : ℝ) * repRate (1 / 2) 1 aN)) →
      ∀ B : ℝ, Paid P_joint cN B → 3 * (N : ℝ) + 6 ≤ B) ∧
    (3 * (N : ℝ) + 6) / (2 * (N : ℝ) + 6) = 3 / 2 - 3 / (2 * (N : ℝ) + 6) := by
  intro aN cN
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrr : repRate (1 / 2) 1 aN = 1 + 1 / ((N : ℝ) + 1) := by
    simp only [repRate, aN]; field_simp; ring
  have hceil : Nat.ceil ((visCount (stay (N + 1)) : ℝ) * repRate (1 / 2) 1 aN) = N + 2 := by
    rw [visCount_of_rich (rich_stay (N + 1)), hrr]
    have hval : ((N + 1 : ℕ) : ℝ) * (1 + 1 / ((N : ℝ) + 1)) = ((N + 2 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [hval, Nat.ceil_natCast]
  -- Construct P_free with N+1 uniform branches
  let P_free : Policy (N + 1) := {
    m := N + 1
    w := fun _ => 1 / ((N : ℝ) + 1)
    R := fun s i =>
      if s.val = 0 then (if i.val < N then 0 else 2)
      else if i.val < N then (if (i.val + N - (s.val - 1)) % N < 3 then 2 else 1)
      else 1
    nonneg := fun _ => by positivity
    mass := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; field_simp
  }
  have hshift_sum : ∀ (j : Fin N) (g : Fin N → ℝ),
      ∑ i : Fin N, g ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩ = ∑ t : Fin N, g t := by
    intro j g
    let f : Fin N → Fin N := fun i => ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩
    let finv : Fin N → Fin N := fun t => ⟨(t.val + j.val) % N, Nat.mod_lt _ (by omega)⟩
    have hleft : ∀ i : Fin N, finv (f i) = i := by
      intro i; ext; simp only [f, finv]
      have h1 : (i.val + N - j.val) % N + j.val ≡ i.val + N - j.val + j.val [MOD N] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      have h2 : i.val + N - j.val + j.val = i.val + N := by omega
      rw [Nat.ModEq] at h1
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hright : ∀ t : Fin N, f (finv t) = t := by
      intro t; ext; simp only [f, finv]
      by_cases hlt : t.val + j.val < N
      · rw [Nat.mod_eq_of_lt hlt]
        have : t.val + j.val + N - j.val = t.val + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      · have hmod : (t.val + j.val) % N = t.val + j.val - N := by
          have : t.val + j.val = N + (t.val + j.val - N) := by omega
          calc
            _ = (N + (t.val + j.val - N)) % N :=
              congrArg (fun x : ℕ => x % N) this
            _ = _ := by
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : t.val + j.val - N + N - j.val = t.val := by omega
        rw [this, Nat.mod_eq_of_lt t.isLt]
    let σ : Fin N ≃ Fin N := ⟨f, finv, hleft, hright⟩
    exact Equiv.sum_comp σ g
  have hinv_sum : ∀ (i : Fin N) (g : Fin N → ℝ),
      ∑ j : Fin N, g ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩ = ∑ t : Fin N, g t := by
    intro i g
    let f : Fin N → Fin N := fun j => ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩
    have hinv : ∀ j : Fin N, f (f j) = j := by
      intro j; ext; simp only [f]
      by_cases hji : j.val ≤ i.val
      · have h1 : (i.val + N - j.val) % N = i.val - j.val := by
          have : i.val + N - j.val = (i.val - j.val) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : i.val + N - (i.val - j.val) = j.val + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · have h1 : (i.val + N - j.val) % N = i.val + N - j.val := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : i.val + N - (i.val + N - j.val) = j.val := by omega
        rw [this, Nat.mod_eq_of_lt j.isLt]
    let σ : Fin N ≃ Fin N := ⟨f, f, hinv, hinv⟩
    exact Equiv.sum_comp σ g
  refine ⟨⟨P_free, ?_, ?_⟩, ?_, ?_⟩
  · rw [safe_iff_step_ge (by norm_num) (by norm_num)]
    intro i _
    apply le_of_eq; symm
    rw [step, Fin.sum_univ_succ]
    by_cases hi : i.val < N
    · let i' : Fin N := ⟨i.val, hi⟩
      have h0 : P_free.w 0 * (1 - (1 / 2 : ℝ) ^ P_free.R 0 i) = 0 := by simp [P_free, hi]
      rw [h0, zero_add]
      have hw : ∀ j : Fin N, P_free.w j.succ = 1 / ((N : ℝ) + 1) :=
        fun _ => rfl
      simp only [hw]
      rw [← Finset.mul_sum]
      have hterm : ∀ j : Fin N,
          1 - (1 / 2 : ℝ) ^ P_free.R j.succ i =
            (if ((i'.val + N - j.val) % N) < 3 then (3 / 4 : ℝ) else 1 / 2) := by
        intro j; simp only [P_free, hi, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, i']
        split_ifs <;> norm_num
      simp_rw [hterm]
      rw [hinv_sum i' (fun t : Fin N => if t.val < 3 then (3 / 4 : ℝ) else 1 / 2)]
      have hsplit : ∑ t : Fin N, (if t.val < 3 then (3 / 4 : ℝ) else 1 / 2) =
          (N : ℝ) * (1 / 2) + (3 : ℝ) * (1 / 4) := by
        have hrew : ∀ t : Fin N, (if t.val < 3 then (3 / 4 : ℝ) else 1 / 2) =
            (1 / 2 : ℝ) + if t.val < 3 then (1 / 4 : ℝ) else 0 := by
          intro t; split_ifs <;> norm_num
        simp only [hrew, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, card_fin_lt3 hN] <;>
          norm_num
      rw [hsplit]
      unfold aN
      field_simp <;> ring
    · have h0 : P_free.w 0 * (1 - (1 / 2 : ℝ) ^ P_free.R 0 i) =
          (1 / ((N : ℝ) + 1)) * (3 / 4) := by norm_num [P_free, hi]
      have hrest : ∑ j : Fin N, P_free.w j.succ * (1 - (1 / 2 : ℝ) ^ P_free.R j.succ i) =
          (N : ℝ) * ((1 / ((N : ℝ) + 1)) * (1 / 2)) := by
        simp only [P_free, hi, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        norm_num
      rw [h0, hrest]; simp only [aN]; field_simp; ring
  · intro s
    apply le_of_eq
    rw [Fin.sum_univ_castSucc]
    by_cases hs : s.val = 0
    · have hcheap : ∑ i : Fin N, (P_free.R s i.castSucc : ℝ) * cN i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [P_free, cN, hs, i.isLt]
      have hheavy : (P_free.R s (Fin.last N) : ℝ) * cN (Fin.last N) = 2 * (N : ℝ) + 6 := by
        simp [P_free, cN, hs]; ring
      rw [hcheap, zero_add, hheavy]
    · have hs_lt : s.val < N + 1 := s.isLt
      let j : Fin N := ⟨s.val - 1, by omega⟩
      have hcheap : ∑ i : Fin N, (P_free.R s i.castSucc : ℝ) * cN i.castSucc = (N : ℝ) + 3 := by
        have hrew : ∀ i : Fin N, (P_free.R s i.castSucc : ℝ) * cN i.castSucc =
            (if (i.val + N - j.val) % N < 3 then (2 : ℝ) else 1) := by
          intro i; simp only [P_free, cN, hs, i.isLt, Fin.val_castSucc, ↓reduceIte, mul_one, j]
          split_ifs <;> norm_num
        simp_rw [hrew]
        rw [hshift_sum j (fun t : Fin N => if t.val < 3 then (2 : ℝ) else 1)]
        have hsplit : ∀ t : Fin N, (if t.val < 3 then (2 : ℝ) else 1) =
            (1 : ℝ) + if t.val < 3 then (1 : ℝ) else 0 := by intro t; split_ifs <;> norm_num
        simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, card_fin_lt3 hN] <;>
          norm_num
      have hheavy : (P_free.R s (Fin.last N) : ℝ) * cN (Fin.last N) = (N : ℝ) + 3 := by
        simp [P_free, cN, hs]
      rw [hcheap, hheavy]; ring
  · -- Lower bound 3*N + 6 ≤ B via Saddle Rigidity
    intro Pj hsafe hcap B hpaid
    rw [hceil] at hcap
    have ha0 : 1 - (1 / 2 : ℝ) ^ 1 ≤ aN := by
      unfold aN
      rw [le_div_iff₀ (by positivity)]
      norm_num
      <;> linarith
    have ha1 : aN ≤ 1 - (1 / 2 : ℝ) ^ (1 + 1) := by
      unfold aN
      rw [div_le_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      norm_num
      <;> linarith
    have hV1 : ∑ i : Fin (N + 1), target (stay (N + 1)) (repRate (1 / 2) 1 aN) i * (1 : ℝ) =
        (N : ℝ) + 2 := by
      have h1 : ∀ i : Fin (N + 1), target (stay (N + 1)) (repRate (1 / 2) 1 aN) i * (1 : ℝ) =
          1 + 1 / ((N : ℝ) + 1) := fun i => by
        rw [target, if_pos (rich_stay (N + 1) i), hrr, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; field_simp; ring
    have hcost_ge : (N : ℝ) + 2 ≤ cost Pj (fun _ => 1) := by
      rw [← hV1]
      exact (bestRep_saddle (stay (N + 1)) (e := 1 / 2) (k := 1)
        (a := aN) (c := fun _ => (1 : ℝ)) (by norm_num) (by norm_num)
        (Or.inr (by norm_num)) ha0 ha1 (fun _ => zero_lt_one)).1.2 Pj hsafe
    have hcost_le : cost Pj (fun _ => 1) ≤ (N : ℝ) + 2 := by
      calc cost Pj (fun _ => 1) = ∑ s, Pj.w s * ((∑ i, Pj.R s i : ℕ) : ℝ) := by
            simp only [cost, mean, mul_one, Nat.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ s, Pj.w s * ((N + 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcap s)) (Pj.nonneg s)
        _ = (N : ℝ) + 2 := by rw [← Finset.sum_mul, Pj.mass, one_mul]; push_cast; ring
    have hcost_eq : cost Pj (fun _ => 1) =
        ∑ i : Fin (N + 1), target (stay (N + 1)) (repRate (1 / 2) 1 aN) i * (1 : ℝ) := by
      linarith
    have hsaddle := bestRep_saddle (stay (N + 1)) (e := 1 / 2) (k := 1)
      (a := aN) (c := fun _ => (1 : ℝ)) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ha0 ha1 (fun _ => zero_lt_one)
    have hmean_last : mean Pj (Fin.last N) = 1 + 1 / ((N : ℝ) + 1) := by
      have := (hsaddle.2.1 Pj hsafe).mp hcost_eq (Fin.last N)
      rw [target, if_pos (rich_stay (N + 1) (Fin.last N)), hrr] at this
      exact this
    have hsupp := hsaddle.2.2 (by norm_num) Pj hsafe hcost_eq
    have hex2 : ∃ s₀, 0 < Pj.w s₀ ∧ Pj.R s₀ (Fin.last N) = 2 := by
      by_contra hnone; push_neg at hnone
      have hle1 : mean Pj (Fin.last N) ≤ 1 := by
        calc mean Pj (Fin.last N) = ∑ s, Pj.w s * (Pj.R s (Fin.last N) : ℝ) := rfl
          _ ≤ ∑ s, Pj.w s * 1 := Finset.sum_le_sum fun s _ => by
              rcases lt_or_eq_of_le (Pj.nonneg s) with hpos | h0
              · have h12 := (hsupp s hpos (Fin.last N)).1 (rich_stay (N + 1) _)
                have h1 : Pj.R s (Fin.last N) = 1 := h12.resolve_right (hnone s hpos)
                rw [h1]; simp
              · simp [← h0]
          _ = 1 := by rw [← Finset.sum_mul, Pj.mass, one_mul]
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    obtain ⟨s₀, hws₀, hRlast⟩ := hex2
    have hbranch : 3 * (N : ℝ) + 6 ≤ ∑ i : Fin (N + 1), (Pj.R s₀ i : ℝ) * cN i := by
      rw [Fin.sum_univ_castSucc]
      have hcheap : (N : ℝ) ≤ ∑ i : Fin N, (Pj.R s₀ i.castSucc : ℝ) * cN i.castSucc := by
        calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin N, (Pj.R s₀ i.castSucc : ℝ) * cN i.castSucc :=
              Finset.sum_le_sum fun i _ => by
                simp only [cN, Fin.val_castSucc, i.isLt, ↓reduceIte, mul_one]
                rcases (hsupp s₀ hws₀ i.castSucc).1 (rich_stay (N + 1) _) with h1 | h2
                · rw [h1]; norm_num
                · rw [h2]; norm_num
      have hheavy : (Pj.R s₀ (Fin.last N) : ℝ) * cN (Fin.last N) = 2 * (N : ℝ) + 6 := by
        simp [hRlast, cN]; ring
      linarith
    exact le_trans hbranch (hpaid s₀)
  · field_simp; ring



end Audit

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun F x h => Audit.local_to_global F x h
  · exact fun hi => Audit.singleton_isolation hi
  · exact Audit.boolean_single_faults
  · exact fun e a he0 he1 ha0 ha1 => Audit.exists_echelon he0 he1 ha0 ha1
  · exact fun F P e a k he0 he1 ha hv hcap => Audit.not_safe_of_stepCap he0 he1 ha hv hcap
  · exact fun e k r he0 he1 => Audit.supporting_line_le he0 he1 k r
  · exact fun e k r he0 he1 => Audit.supporting_line_eq_iff he0 he1 k r
  · exact fun e a k j he0 he1 ha0 ha1 => Audit.repRate_envelope he0 he1 ha0 ha1
  · exact fun e a k he0 he1 hk ha0 ha1 hapos => Audit.repRate_superlinear he0 he1 hk ha0 ha1 hapos
  · exact fun F e a k c he0 he1 hk ha0 ha1 hc => Audit.bestRep_saddle F he0 he1 hk ha0 ha1 hc
  · exact fun F P e a k c hn hr he0 he1 hk hc hcost =>
      Audit.underfunded_evasion F P hn hr he0 he1 hk hc hcost
  · exact fun F e a D L k hn hr hD hL he0 he1 hk ha0 ha1 hapos =>
      Audit.iso_vs_state_invariance F hn hr hD hL he0 he1 hk ha0 ha1 hapos
  · exact fun F e a k c he0 he1 ha0 ha1 hc => Audit.det_cap_paid_characterization F he0 he1 ha0 ha1 hc
  · intro X n F e a k c he0 he1 hk ha0 ha1 hapos hvis hc
    refine ⟨fun P hsafe T hcap => Audit.rand_minCap_lower F P he0 he1 hk hsafe hcap, ?_⟩
    intro P_free hsafe_free B_free hpaid_free
    obtain ⟨Pj, Bj, hs, hcost, hcap, hpaid, hlt⟩ :=
      Audit.exists_joint_optimal_policy F he0 he1 hk ha0 ha1 hapos hvis hc P_free hsafe_free B_free hpaid_free
    refine ⟨Pj, Bj, hs, hcost, hcap, hpaid, hlt, fun hk1 => ?_⟩
    have hB_pos : 0 < B_free := by
      obtain ⟨i0, hvi0⟩ := hvis
      have hrr : 0 < Audit.repRate e k a :=
        lt_of_lt_of_le (div_pos hapos (by linarith))
          (Audit.repRate_superlinear he0 he1 hk ha0 ha1 hapos).1
      have hV_pos : 0 < ∑ i, Audit.target F (Audit.repRate e k a) i * c i := by
        have hterm : 0 < Audit.target F (Audit.repRate e k a) i0 * c i0 := by
          simp only [Audit.target, hvi0, ↓reduceIte]; exact mul_pos hrr (hc i0)
        have hge : Audit.target F (Audit.repRate e k a) i0 * c i0 ≤
            ∑ i, Audit.target F (Audit.repRate e k a) i * c i :=
          Finset.single_le_sum (f := fun i => Audit.target F (Audit.repRate e k a) i * c i)
            (fun i _ => by
              by_cases hv : Audit.Visible F i
              · simpa [Audit.target, hv] using mul_nonneg hrr.le (hc i).le
              · simp [Audit.target, hv]) (Finset.mem_univ i0)
        linarith
      have hV_le : ∑ i, Audit.target F (Audit.repRate e k a) i * c i ≤ B_free := by
        have h1 := (Audit.bestRep_saddle F he0 he1 hk ha0 ha1 hc).1.2 P_free hsafe_free
        have h2 : Audit.cost P_free c ≤ B_free := by
          calc Audit.cost P_free c
              = ∑ s, P_free.w s * (∑ i, (P_free.R s i : ℝ) * c i) := by
                simp only [Audit.cost, Audit.mean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                rw [Finset.sum_comm]
            _ ≤ ∑ s, P_free.w s * B_free :=
                Finset.sum_le_sum fun s _ =>
                  mul_le_mul_of_nonneg_left (hpaid_free s) (P_free.nonneg s)
            _ = B_free := by rw [← Finset.sum_mul, P_free.mass, one_mul]
        linarith
      linarith
    have hfrac : 1 + 1 / ((k : ℝ) + 1) ≤ (3 / 2 : ℝ) := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have : 1 / ((k : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    exact hlt.trans_le (mul_le_mul_of_nonneg_right hfrac hB_pos.le)
  · exact Audit.sharp_stay_family
  · intro X m hm G hr D L hD hL
    exact Audit.discrete_budget_comparison m hm hr hD hL

end ActionSufficiency
