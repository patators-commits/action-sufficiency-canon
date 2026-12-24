module

public import Mathlib

@[expose] public section

/- Section verified in Lean 4.37.1. -/

noncomputable section

open Finset
open scoped BigOperators

namespace ActionSufficiency.Part1

/- Section verified in Lean 4.37.1. -/

def log2R (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

theorem ln2_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem log2_two : log2R 2 = 1 := by
  unfold log2R
  exact div_self ln2_pos.ne'

theorem log2_four : log2R 4 = 2 := by
  unfold log2R
  apply (div_eq_iff ln2_pos.ne').2
  rw [show (4 : ℝ) = 2 * 2 by norm_num]
  rw [Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem log2_three_gt_one : 1 < log2R 3 := by
  unfold log2R
  apply (lt_div_iff₀ ln2_pos).2
  rw [one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem log2_three_halves :
    log2R (3 / 2) = log2R 3 - 1 := by
  unfold log2R
  rw [Real.log_div (by norm_num) (by norm_num)]
  rw [sub_div, div_self ln2_pos.ne']

/- Section verified in Lean 4.37.1. -/

namespace T25

/- Section verified in Lean 4.37.1. -/

section Hypergraph

variable {X A : Type*}

def Covers (U : A → Set X) (a : A) (S : Set X) : Prop :=
  S ⊆ U a

def ActionMinimum
    (U : A → Set X) (cost : A → ℝ)
    (S : Set X) (v : ℝ) : Prop :=
  (∃ a, Covers U a S ∧ cost a = v) ∧
  ∀ a, Covers U a S → v ≤ cost a

theorem action_monotone
    (U : A → Set X) (cost : A → ℝ)
    (S T : Set X) (v w : ℝ)
    (hst : S ⊆ T)
    (hs : ActionMinimum U cost S v)
    (ht : ActionMinimum U cost T w) :
    v ≤ w := by
  obtain ⟨a, ha, he⟩ := ht.1
  rw [← he]
  exact hs.2 a (Set.Subset.trans hst ha)

theorem monotone_realization
    (φ : Set X → ℝ) (hφ : Monotone φ) (S : Set X) :
    ActionMinimum (fun T : Set X => T) φ S (φ S) := by
  constructor
  · exact ⟨S, Set.Subset.rfl, rfl⟩
  · intro T hT
    exact hφ hT

end Hypergraph

/- Section verified in Lean 4.37.1. -/

def klAtom (x y : ℝ) : ℝ :=
  x * Real.log (x / y) - x + y

theorem klAtom_nonneg
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ klAtom x y := by
  rcases hx.eq_or_lt with hz | hp
  · subst x
    simpa [klAtom] using hy.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hp)
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have he : x * (y / x - 1) = y - x := by
      rw [mul_sub, mul_one, mul_comm x (y / x)]
      rw [div_mul_cancel₀ _ hp.ne']
    have hinv : y / x = (x / y)⁻¹ := by
      rw [inv_div]
    rw [he, hinv, Real.log_inv] at h'
    unfold klAtom
    linarith only [h']

section KL

variable {X : Type*} [Fintype X]

def KL (u v : X → ℝ) : ℝ :=
  ∑ x, u x * Real.log (u x / v x)

theorem KL_nonneg
    (u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 < v x)
    (su : ∑ x, u x = 1)
    (sv : ∑ x, v x = 1) :
    0 ≤ KL u v := by
  have h : 0 ≤ ∑ x, klAtom (u x) (v x) := by
    exact Finset.sum_nonneg
      (fun x _ => klAtom_nonneg (hu x) (hv x))
  unfold klAtom at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      su, sv, sub_add_cancel] at h
  exact h

/- Section verified in Lean 4.37.1. -/

theorem KL_split
    (u v : X → ℝ) (p : ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 < v x)
    (hp : 0 < p)
    (su : ∑ x, u x = 1) :
    KL u v =
      Real.log (1 / p) +
      KL u (fun x => v x / p) := by
  have hterm : ∀ x,
      u x * Real.log (u x / v x) =
      u x * Real.log (1 / p) +
      u x * Real.log (u x / (v x / p)) := by
    intro x
    rcases (hu x).eq_or_lt with hz | hx
    · rw [← hz]
      simp
    · have hvx := hv x
      have he :
          u x / v x =
          (1 / p) * (u x / (v x / p)) := by
        field_simp [hp.ne', hvx.ne']
      conv_lhs => rw [he]
      rw [Real.log_mul
        (div_pos (by norm_num : (0 : ℝ) < 1) hp).ne'
        (div_pos hx (div_pos hvx hp)).ne']
      rw [mul_add]
  unfold KL
  calc
    _ = ∑ x, (u x * Real.log (1 / p) +
                u x * Real.log (u x / (v x / p))) := by
          exact Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by
          rw [Finset.sum_add_distrib,
              ← Finset.sum_mul, su, one_mul]

theorem KL_support_lower
    (u v : X → ℝ) (p : ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 < v x)
    (hp : 0 < p)
    (su : ∑ x, u x = 1)
    (sv : ∑ x, v x = p) :
    Real.log (1 / p) ≤ KL u v := by
  have hn : ∑ x, v x / p = 1 := by
    rw [← Finset.sum_div, sv, div_self hp.ne']
  have hk := KL_nonneg u (fun x => v x / p)
    hu (fun x => div_pos (hv x) hp) su hn
  rw [KL_split u v p hu hv hp su]
  exact le_add_of_nonneg_right hk

end KL

/- Section verified in Lean 4.37.1. -/

def alpha (p g lam : ℝ) : ℝ :=
  min (1 / 2) (g * Real.log 2 / (4 * lam * (1 - p)))

theorem alpha_bounds
    {p g lam : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hg : 0 < g) (hl : 0 < lam) :
    0 < alpha p g lam ∧
    alpha p g lam ≤ 1 / 2 ∧
    4 * lam * alpha p g lam * (1 - p)
      ≤ g * Real.log 2 := by
  have hd : 0 < 4 * lam * (1 - p) :=
    mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hp1)
  have hn : 0 < g * Real.log 2 :=
    mul_pos hg ln2_pos
  have hone : (0 : ℝ) < 1 := lt_trans hp hp1
  constructor
  · exact lt_min
      (div_pos hone (by norm_num))
      (div_pos hn hd)
  constructor
  · exact min_le_left _ _
  · have h :
        alpha p g lam ≤
          g * Real.log 2 / (4 * lam * (1 - p)) :=
      min_le_right _ _
    have h' := (le_div_iff₀ hd).1 h
    calc
      4 * lam * alpha p g lam * (1 - p) =
          alpha p g lam * (4 * lam * (1 - p)) := by ring
      _ ≤ g * Real.log 2 := h'

def zRemainder (p a : ℝ) : ℝ :=
  (p * (1 - a) * Real.log ((1 - a) / (1 - a * p)) +
    (1 - p) * Real.log (1 / (1 - a * p))) /
    Real.log 2

theorem zRemainder_upper
    {p a : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (ha1 : a ≤ 1 / 2) :
    zRemainder p a ≤
      a ^ 2 * p * (1 - p) /
        ((1 - a * p) * Real.log 2) := by
  have hpa : 0 < 1 - a * p := by
    nlinarith [mul_pos ha (sub_pos.mpr hp1)]
  have hna : 0 < 1 - a := by linarith
  have hnp : 0 < 1 - p := sub_pos.mpr hp1
  have h₁ := Real.log_le_sub_one_of_pos
    (div_pos hna hpa)
  have h₂ := Real.log_le_sub_one_of_pos
    (div_pos (by norm_num : (0 : ℝ) < 1) hpa)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hp.le hna.le)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hnp.le
  unfold zRemainder
  calc
    _ ≤
      (p * (1 - a) * ((1 - a) / (1 - a * p) - 1) +
        (1 - p) * (1 / (1 - a * p) - 1)) /
        Real.log 2 := by
          exact div_le_div_of_nonneg_right
            (add_le_add h₃ h₄) ln2_pos.le
    _ = _ := by
          have hpa' : 1 - a * p ≠ 0 := hpa.ne'
          have hln' : Real.log 2 ≠ 0 := ln2_pos.ne'
          apply (div_eq_div_iff hln' (mul_ne_zero hpa' hln')).2
          have hdiv1 : ((1 - a) / (1 - a * p) - 1) * (1 - a * p) = -a * (1 - p) := by
            rw [sub_mul, div_mul_cancel₀ _ hpa', one_mul]
            ring
          have hdiv2 : (1 / (1 - a * p) - 1) * (1 - a * p) = a * p := by
            rw [sub_mul, div_mul_cancel₀ _ hpa', one_mul]
            ring
          calc
            (p * (1 - a) * ((1 - a) / (1 - a * p) - 1) +
                (1 - p) * (1 / (1 - a * p) - 1)) * ((1 - a * p) * Real.log 2)
                = (p * (1 - a) * (((1 - a) / (1 - a * p) - 1) * (1 - a * p)) +
                    (1 - p) * ((1 / (1 - a * p) - 1) * (1 - a * p))) * Real.log 2 := by ring
            _ = (p * (1 - a) * (-a * (1 - p)) + (1 - p) * (a * p)) * Real.log 2 := by
                rw [hdiv1, hdiv2]
            _ = a ^ 2 * p * (1 - p) * Real.log 2 := by ring

theorem z_strict_gain
    {p g lam : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hg : 0 < g) (hl : 0 < lam) :
    ∃ a : ℝ,
      0 < a ∧ a ≤ 1 / 2 ∧
      -a * p * g + lam * zRemainder p a
        ≤ -(a * p * g) / 2 ∧
      -(a * p * g) / 2 < 0 := by
  let a := alpha p g lam
  obtain ⟨ha, ha1, hstep⟩ :=
    alpha_bounds hp hp1 hg hl
  change 0 < a at ha
  change a ≤ 1 / 2 at ha1
  change 4 * lam * a * (1 - p)
    ≤ g * Real.log 2 at hstep
  have hden : 1 / 2 ≤ 1 - a * p := by
    nlinarith [mul_pos ha (sub_pos.mpr hp1)]
  have hd : 0 < 1 - a * p := by linarith
  have hb :
      lam * a * (1 - p) ≤
        g * ((1 - a * p) * Real.log 2) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hden
      (mul_pos hg ln2_pos).le
    linarith only [hstep, hm]
  have hm := mul_le_mul_of_nonneg_left hb
    (mul_pos ha hp).le
  have hq :
      lam * (a ^ 2 * p * (1 - p) /
        ((1 - a * p) * Real.log 2)) ≤
      a * p * g / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hd ln2_pos)).2
    linarith only [hm]
  have hr := mul_le_mul_of_nonneg_left
    (zRemainder_upper hp hp1 ha ha1) hl.le
  refine ⟨a, ha, ha1, ?_, ?_⟩
  · linarith only [hr, hq]
  · have hpos : 0 < a * p * g := mul_pos (mul_pos ha hp) hg
    linarith only [hpos]

/- Section verified in Lean 4.37.1. -/

structure Experiment where
  n : ℕ
  q : Fin n → ℝ
  c : Fin n → ℝ
  i : Fin n → ℝ
  q_nonneg : ∀ j, 0 ≤ q j
  q_sum : ∑ j, q j = 1
  c_nonneg : ∀ j, 0 ≤ c j
  i_nonneg : ∀ j, 0 ≤ i j

def value (E : Experiment) (lam : ℝ) : ℝ :=
  ∑ j, E.q j * (E.c j + lam * E.i j)

def optimum (K : Set Experiment) (lam : ℝ) : ℝ :=
  sInf ((fun E => value E lam) '' K)

theorem value_nonneg (E : Experiment)
    {lam : ℝ} (hl : 0 ≤ lam) :
    0 ≤ value E lam := by
  unfold value
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (E.q_nonneg j)
    (add_nonneg (E.c_nonneg j)
      (mul_nonneg hl (E.i_nonneg j)))

theorem value_lower
    (E : Experiment) (base lam : ℝ)
    (h : ∀ j, base ≤ E.c j + lam * E.i j) :
    base ≤ value E lam := by
  calc
    base = ∑ j, E.q j * base := by
      rw [← Finset.sum_mul, E.q_sum, one_mul]
    _ ≤ value E lam := by
      unfold value
      exact Finset.sum_le_sum
        (fun j _ => mul_le_mul_of_nonneg_left
          (h j) (E.q_nonneg j))

theorem optimum_exact
    (K : Set Experiment) (base lam : ℝ)
    (lower : ∀ E ∈ K, base ≤ value E lam)
    (attained : ∃ E ∈ K, value E lam = base) :
    optimum K lam = base := by
  obtain ⟨E, hE, he⟩ := attained
  have hm : base ∈ (fun F => value F lam) '' K :=
    ⟨E, hE, he⟩
  have lb :
      ∀ y ∈ (fun F => value F lam) '' K, base ≤ y := by
    rintro y ⟨F, hF, rfl⟩
    exact lower F hF
  unfold optimum
  apply le_antisymm
  · exact csInf_le ⟨base, lb⟩ hm
  · exact le_csInf ⟨base, hm⟩ lb

theorem optimum_below
    (K : Set Experiment) (base lam : ℝ)
    (hl : 0 ≤ lam)
    (h : ∃ E ∈ K, value E lam < base) :
    optimum K lam < base := by
  obtain ⟨E, hE, he⟩ := h
  have hb : BddBelow ((fun F => value F lam) '' K) := by
    refine ⟨0, ?_⟩
    rintro y ⟨F, _, rfl⟩
    exact value_nonneg F hl
  have hm : value E lam ∈ (fun F => value F lam) '' K :=
    ⟨E, hE, rfl⟩
  unfold optimum
  exact lt_of_le_of_lt (csInf_le hb hm) he

/- Section verified in Lean 4.37.1. -/

structure ChannelModel where
  K : Set Experiment
  base : ℝ
  threshold : ℝ
  threshold_nonneg : 0 ≤ threshold
  null_available :
    ∃ E ∈ K, ∀ lam : ℝ, value E lam = base
  rate_bound :
    ∀ E ∈ K, ∀ j,
      base - E.c j ≤ threshold * E.i j
  critical_block :
    ∀ lam : ℝ, 0 < lam → lam < threshold →
      ∃ p g : ℝ,
        0 < p ∧ p < 1 ∧ 0 < g ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 / 2 →
          ∃ E ∈ K,
            value E lam =
              base - a * p * g + lam * zRemainder p a

theorem shutdown (M : ChannelModel)
    {lam : ℝ} (hl : M.threshold ≤ lam) :
    optimum M.K lam = M.base := by
  apply optimum_exact
  · intro E hE
    apply value_lower
    intro j
    have h₁ := M.rate_bound E hE j
    have h₂ := mul_le_mul_of_nonneg_right hl
      (E.i_nonneg j)
    linarith only [h₁, h₂]
  · obtain ⟨E, hE, he⟩ := M.null_available
    exact ⟨E, hE, he lam⟩

theorem below_shutdown (M : ChannelModel)
    {lam : ℝ} (hpos : 0 < lam)
    (hl : lam < M.threshold) :
    optimum M.K lam < M.base := by
  obtain ⟨p, g, hp, hp1, hg, hz⟩ :=
    M.critical_block lam hpos hl
  obtain ⟨a, ha, ha1, hgain, hstrict⟩ :=
    z_strict_gain hp hp1 hg hpos
  obtain ⟨E, hE, he⟩ := hz a ha ha1
  apply optimum_below M.K M.base lam hpos.le
  refine ⟨E, hE, ?_⟩
  linarith only [he, hgain, hstrict]

/- Section verified in Lean 4.37.1. -/

section Fractional

variable {X B : Type*} [Fintype B]

def FP (inc : X → B → Bool) (w : B → ℝ) : Prop :=
  (∀ b, 0 ≤ w b) ∧
  ∀ x, ∑ b, (if inc x b then w b else 0) = 1

def IntegralFP (inc : X → B → Bool) (w : B → ℝ) : Prop :=
  FP inc w ∧ ∀ b, w b = 0 ∨ w b = 1

def Active (gain rate : B → ℝ) (L : ℝ) (b : B) : Prop :=
  gain b = L * rate b

def information (mass rate w : B → ℝ) : ℝ :=
  ∑ b, w b * mass b * rate b

def jumpSet (inc : X → B → Bool)
    (mass rate : B → ℝ) : Set ℝ :=
  {0} ∪
    {v | ∃ w, FP inc w ∧ v = information mass rate w}

def jump (inc : X → B → Bool)
    (mass rate : B → ℝ) : ℝ :=
  sSup (jumpSet inc mass rate)

theorem jump_empty
    (inc : X → B → Bool)
    (mass rate : B → ℝ)
    (h : ¬ ∃ w, FP inc w) :
    jump inc mass rate = 0 := by
  have he : jumpSet inc mass rate = {0} := by
    ext x
    constructor
    · intro hx
      rcases hx with h0 | ⟨w, hw, _⟩
      · exact h0
      · exact False.elim (h ⟨w, hw⟩)
    · intro hx
      exact Or.inl hx
  unfold jump
  rw [he, csSup_singleton]

theorem normalize_full_branch
    (inc : X → B → Bool)
    (w : B → ℝ) (t : ℝ)
    (ht : t < 1)
    (hw : ∀ b, 0 ≤ w b)
    (hc : ∀ x,
      t + ∑ b, (if inc x b then w b else 0) = 1) :
    FP inc (fun b => w b / (1 - t)) := by
  have hd : 0 < 1 - t := sub_pos.mpr ht
  constructor
  · intro b
    exact div_nonneg (hw b) hd.le
  · intro x
    have hs :
        (∑ b, (if inc x b then w b else 0)) = 1 - t := by
      linarith only [hc x]
    calc
      _ = (∑ b, (if inc x b then w b else 0)) /
          (1 - t) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro b _
            cases h : inc x b <;> simp [h]
      _ = 1 := by rw [hs, div_self hd.ne']

theorem weighted_mediant
    (mass gain rate : B → ℝ) (L : ℝ)
    (hm : ∀ b, 0 < mass b)
    (hb : ∀ b, gain b ≤ L * rate b) :
    (∑ b, mass b * gain b) ≤
      L * ∑ b, mass b * rate b := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  calc
    _ ≤ mass b * (L * rate b) :=
      mul_le_mul_of_nonneg_left (hb b) (hm b).le
    _ = _ := by ring

theorem weighted_mediant_eq_iff
    (mass gain rate : B → ℝ) (L : ℝ)
    (hm : ∀ b, 0 < mass b)
    (hb : ∀ b, gain b ≤ L * rate b) :
    (∑ b, mass b * gain b) =
      L * ∑ b, mass b * rate b ↔
    ∀ b, Active gain rate L b := by
  constructor
  · intro he
    let f : B → ℝ :=
      fun b => mass b * (L * rate b - gain b)
    have hn : ∀ b ∈ Finset.univ, 0 ≤ f b := by
      intro b _
      exact mul_nonneg (hm b).le (sub_nonneg.mpr (hb b))
    have hz : ∑ b, f b = 0 := by
      calc
        _ = ∑ b, (L * (mass b * rate b) -
              mass b * gain b) := by
                apply Finset.sum_congr rfl
                intro b _
                dsimp [f]
                ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          exact sub_eq_zero.mpr he.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hz
    intro b
    have h := hall b (Finset.mem_univ b)
    change mass b * (L * rate b - gain b) = 0 at h
    have h' := (mul_eq_zero.mp h).resolve_left (hm b).ne'
    unfold Active
    exact (sub_eq_zero.mp h').symm
  · intro h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have he : gain b = L * rate b := h b
    rw [he]
    ring

theorem threshold_ratio_eq_iff
    (mass gain rate : B → ℝ) (L : ℝ)
    (hm : ∀ b, 0 < mass b)
    (hb : ∀ b, gain b ≤ L * rate b)
    (hd : 0 < ∑ b, mass b * rate b) :
    (∑ b, mass b * gain b) /
      (∑ b, mass b * rate b) = L ↔
    ∀ b, Active gain rate L b := by
  rw [div_eq_iff hd.ne']
  exact weighted_mediant_eq_iff mass gain rate L hm hb

end Fractional

/- Section verified in Lean 4.37.1. -/

section Criterion

variable {X B : Type*} [Fintype B]

def DetScore (mass gain rate w : B → ℝ) : ℝ :=
  (∑ b, w b * mass b * gain b) /
  (∑ b, w b * mass b * rate b)

theorem det_score_eq_iff
    (mass gain rate w : B → ℝ) (L : ℝ)
    (hw : ∀ b, 0 ≤ w b)
    (hm : ∀ b, 0 < mass b)
    (hb : ∀ b, gain b ≤ L * rate b)
    (hd : 0 < ∑ b, w b * mass b * rate b) :
    DetScore mass gain rate w = L ↔
      ∀ b, w b ≠ 0 → gain b = L * rate b := by
  unfold DetScore
  rw [div_eq_iff hd.ne']
  constructor
  · intro he
    let f : B → ℝ :=
      fun b => w b * mass b * (L * rate b - gain b)
    have hn : ∀ b ∈ Finset.univ, 0 ≤ f b := by
      intro b _
      exact mul_nonneg
        (mul_nonneg (hw b) (hm b).le)
        (sub_nonneg.mpr (hb b))
    have hz : ∑ b, f b = 0 := by
      calc
        _ = ∑ b, (L * (w b * mass b * rate b) -
              w b * mass b * gain b) := by
                apply Finset.sum_congr rfl
                intro b _
                dsimp [f]
                ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          exact sub_eq_zero.mpr he.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hz
    intro b hnz
    have h := hall b (Finset.mem_univ b)
    change w b * mass b * (L * rate b - gain b) = 0 at h
    have hne : w b * mass b ≠ 0 :=
      mul_ne_zero hnz (hm b).ne'
    have h' := (mul_eq_zero.mp h).resolve_left hne
    exact (sub_eq_zero.mp h').symm
  · intro h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hz : w b = 0
    · simp [hz]
    · rw [h b hz]
      ring

theorem deterministic_criterion
    (inc : X → B → Bool)
    (mass gain rate : B → ℝ) (L : ℝ)
    (hm : ∀ b, 0 < mass b)
    (hb : ∀ b, gain b ≤ L * rate b)
    (hd : ∀ w, IntegralFP inc w →
      0 < ∑ b, w b * mass b * rate b) :
    (∃ w, IntegralFP inc w ∧
      DetScore mass gain rate w = L) ↔
    (∃ w, IntegralFP inc w ∧
      ∀ b, w b ≠ 0 → Active gain rate L b) := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw,
      (det_score_eq_iff mass gain rate w L
        hw.1.1 hm hb (hd w hw)).1 he⟩
  · rintro ⟨w, hw, ha⟩
    exact ⟨w, hw,
      (det_score_eq_iff mass gain rate w L
        hw.1.1 hm hb (hd w hw)).2 ha⟩

end Criterion

/- Section verified in Lean 4.37.1. -/

def triangleInc (x b : Fin 3) : Bool :=
  decide (x ≠ b)

def halfWeight (_ : Fin 3) : ℝ := 1 / 2

private theorem fin3_cases (i : Fin 3) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem triangle_row_zero (w : Fin 3 → ℝ) :
    (∑ b, if triangleInc 0 b then w b else 0) =
      w 1 + w 2 := by
  rw [Fin.sum_univ_three]
  simp [show triangleInc 0 0 = false by decide,
        show triangleInc 0 1 = true by decide,
        show triangleInc 0 2 = true by decide]

private theorem triangle_row_one (w : Fin 3 → ℝ) :
    (∑ b, if triangleInc 1 b then w b else 0) =
      w 0 + w 2 := by
  rw [Fin.sum_univ_three]
  simp [show triangleInc 1 0 = true by decide,
        show triangleInc 1 1 = false by decide,
        show triangleInc 1 2 = true by decide]

private theorem triangle_row_two (w : Fin 3 → ℝ) :
    (∑ b, if triangleInc 2 b then w b else 0) =
      w 0 + w 1 := by
  rw [Fin.sum_univ_three]
  simp [show triangleInc 2 0 = true by decide,
        show triangleInc 2 1 = true by decide,
        show triangleInc 2 2 = false by decide]

theorem triangle_fp : FP triangleInc halfWeight := by
  constructor
  · intro b
    norm_num [halfWeight]
  · intro x
    rcases fin3_cases x with rfl | rfl | rfl
    · rw [triangle_row_zero]
      norm_num [halfWeight]
    · rw [triangle_row_one]
      norm_num [halfWeight]
    · rw [triangle_row_two]
      norm_num [halfWeight]

theorem triangle_unique
    (w : Fin 3 → ℝ)
    (h : FP triangleInc w) :
    w = halfWeight := by
  have h0 := h.2 0
  have h1 := h.2 1
  have h2 := h.2 2
  rw [triangle_row_zero] at h0
  rw [triangle_row_one] at h1
  rw [triangle_row_two] at h2
  funext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    unfold halfWeight <;>
    linarith only [h0, h1, h2]

theorem triangle_no_integral :
    ¬ ∃ w, IntegralFP triangleInc w := by
  rintro ⟨w, hw, hi⟩
  have he := triangle_unique w hw
  subst w
  have h := hi 0
  norm_num [halfWeight] at h

theorem triangle_jump :
    jump triangleInc
      (fun _ => (2 : ℝ) / 3)
      (fun _ => log2R (3 / 2)) =
      log2R (3 / 2) := by
  let r := log2R (3 / 2)
  have hr : 0 < r := by
    unfold r
    rw [log2_three_halves]
    linarith only [log2_three_gt_one]
  have hi :
      information
        (fun _ : Fin 3 => (2 : ℝ) / 3)
        (fun _ => r) halfWeight = r := by
    unfold information
    rw [Fin.sum_univ_three]
    unfold halfWeight
    ring
  let S := jumpSet triangleInc
    (fun _ => (2 : ℝ) / 3) (fun _ => r)
  have hm : r ∈ S :=
    Or.inr ⟨halfWeight, triangle_fp, hi.symm⟩
  have hu : ∀ x ∈ S, x ≤ r := by
    intro x hx
    rcases hx with h0 | ⟨w, hw, he⟩
    · have hx0 : x = 0 := h0
      rw [hx0]
      exact hr.le
    · rw [triangle_unique w hw] at he
      exact (he.trans hi).le
  change sSup S = r
  exact le_antisymm
    (csSup_le ⟨r, hm⟩ hu)
    (le_csSup ⟨r, hu⟩ hm)

def triangleLambdaMax : ℝ :=
  1 / (log2R 3 - 1)

def triangleLambdaDet : ℝ :=
  1 / (log2R 3 - 2 / 3)

theorem triangle_threshold_gap :
    triangleLambdaDet < triangleLambdaMax := by
  have h := log2_three_gt_one
  unfold triangleLambdaDet triangleLambdaMax
  exact one_div_lt_one_div_of_lt
    (by linarith) (by linarith)

theorem triangle_pair_entropy :
    (2 / 3 : ℝ) * log2R (3 / 2) +
      (1 / 3 : ℝ) * log2R 3 =
    log2R 3 - 2 / 3 := by
  rw [log2_three_halves]
  ring

def singleInc (x : Fin 2) (_ : Fin 1) : Bool :=
  decide (x = 0)

theorem single_fp_empty :
    ¬ ∃ w, FP singleInc w := by
  rintro ⟨w, hw⟩
  have h := hw.2 1
  simp [Fin.sum_univ_succ,
    show singleInc 1 0 = false by decide] at h

theorem single_jump_zero :
    jump singleInc (fun _ => 1 / 2) (fun _ => 1) = 0 :=
  jump_empty _ _ _ single_fp_empty

def pathInc (x : Fin 3) (b : Fin 2) : Bool :=
  decide ((b = 0 ∧ x ≠ 2) ∨ (b = 1 ∧ x ≠ 0))

private theorem path_row_zero (w : Fin 2 → ℝ) :
    (∑ b, if pathInc 0 b then w b else 0) = w 0 := by
  rw [Fin.sum_univ_two]
  simp [show pathInc 0 0 = true by decide,
        show pathInc 0 1 = false by decide]

private theorem path_row_one (w : Fin 2 → ℝ) :
    (∑ b, if pathInc 1 b then w b else 0) =
      w 0 + w 1 := by
  rw [Fin.sum_univ_two]
  simp [show pathInc 1 0 = true by decide,
        show pathInc 1 1 = true by decide]

private theorem path_row_two (w : Fin 2 → ℝ) :
    (∑ b, if pathInc 2 b then w b else 0) = w 1 := by
  rw [Fin.sum_univ_two]
  simp [show pathInc 2 0 = false by decide,
        show pathInc 2 1 = true by decide]

theorem path_is_cover :
    ∀ x : Fin 3,
      (1 : ℝ) ≤
        ∑ b : Fin 2, (if pathInc x b then (1 : ℝ) else 0) := by
  intro x
  rw [Fin.sum_univ_two]
  rcases fin3_cases x with rfl | rfl | rfl
  · have h0 : pathInc 0 0 = true := by decide
    have h1 : pathInc 0 1 = false := by decide
    rw [h0, h1]; norm_num
  · have h0 : pathInc 1 0 = true := by decide
    have h1 : pathInc 1 1 = true := by decide
    rw [h0, h1]; norm_num
  · have h0 : pathInc 2 0 = false := by decide
    have h1 : pathInc 2 1 = true := by decide
    rw [h0, h1]; norm_num

theorem path_fp_empty :
    ¬ ∃ w, FP pathInc w := by
  rintro ⟨w, hw⟩
  have h0 := hw.2 0
  have h1 := hw.2 1
  have h2 := hw.2 2
  rw [path_row_zero] at h0
  rw [path_row_one] at h1
  rw [path_row_two] at h2
  linarith only [h0, h1, h2]

theorem fp_restriction_counterexample
    (t : ℝ) (_ht : 0 ≤ t) (ht1 : t ≤ 1) :
    2 ≤ t * 2 + (1 - t) * (1 / 2 + 7 / 4) := by
  linarith only [ht1]

theorem deterministic_jump
    {h : ℝ} (hh : 0 < h) (_hh1 : h ≤ 1) :
    (min (1 : ℝ) 1 - min (1 - h) 1) / h = 1 ∧
    (min (1 + h) 1 - min (1 : ℝ) 1) / h = 0 := by
  have hm : 1 - h ≤ 1 := by linarith only [hh]
  have hp : 1 ≤ 1 + h := by linarith only [hh]
  rw [min_self, min_eq_left hm, min_eq_right hp]
  constructor
  · rw [show 1 - (1 - h) = h by ring]
    exact div_self hh.ne'
  · simp

/- Section verified in Lean 4.37.1. -/

structure EnvelopeBridge
    {X B : Type*} [Fintype B]
    (inc : X → B → Bool)
    (mass rate : B → ℝ) where
  M : ChannelModel
  critical_positive : 0 < M.threshold
  activeRates : Set ℝ
  active_characterization :
    activeRates = jumpSet inc mass rate
  envelope :
    Filter.Tendsto
      (fun h : ℝ =>
        (optimum M.K M.threshold -
          optimum M.K (M.threshold - h)) / h)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sSup activeRates))

theorem jump_from_envelope
    {X B : Type*} [Fintype B]
    (inc : X → B → Bool)
    (mass rate : B → ℝ)
    (H : EnvelopeBridge inc mass rate) :
    Filter.Tendsto
      (fun h : ℝ =>
        (optimum H.M.K H.M.threshold -
          optimum H.M.K (H.M.threshold - h)) / h)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (jump inc mass rate)) := by
  have h := H.envelope
  rw [H.active_characterization] at h
  exact h

end T25

/- Section verified in Lean 4.37.1. -/

namespace T25A

/- Section verified in Lean 4.37.1. -/

def signal (x : ℝ) (s : Bool) : ℝ :=
  x + if s then 13 else -13

def bit (z t : ℝ) : Bool :=
  decide (t ≤ z)

def parallel (z a b : ℝ) : Bool × Bool :=
  (bit z a, bit z b)

def causalEstimate (x : ℝ) (s : Bool) (e₁ e₂ : ℝ) : ℝ :=
  let z := signal x s
  let ŝ := bit (z + e₁) 0
  let t : ℝ := if ŝ then 13 else -13
  if bit (z + e₂) t then 2 else -2

theorem first_bit_correct
    (x e : ℝ) (s : Bool)
    (hx : |x| ≤ 8) (he : |e| ≤ 4) :
    bit (signal x s + e) 0 = s := by
  rw [abs_le] at hx he
  cases s
  · have h : ¬ (0 : ℝ) ≤ x + (-13) + e := by
      linarith
    change decide ((0 : ℝ) ≤ x + (-13) + e) = false
    simp [h]
  · have h : (0 : ℝ) ≤ x + 13 + e := by
      linarith
    change decide ((0 : ℝ) ≤ x + 13 + e) = true
    simp [h]

theorem causal_radius_six
    (x e₁ e₂ : ℝ) (s : Bool)
    (hx : |x| ≤ 8)
    (h₁ : |e₁| ≤ 4) (h₂ : |e₂| ≤ 4) :
    |causalEstimate x s e₁ e₂ - x| ≤ 6 := by
  change
    |(if bit (signal x s + e₂)
        (if bit (signal x s + e₁) 0 then (13 : ℝ) else -13)
      then (2 : ℝ) else -2) - x| ≤ 6
  rw [first_bit_correct x e₁ s hx h₁]
  let t : ℝ := if s then 13 else -13
  change |(if bit (x + t + e₂) t then (2 : ℝ) else -2) - x| ≤ 6
  rw [abs_le] at hx h₂
  rw [abs_le]
  simp only [bit, decide_eq_true_eq]
  split <;> constructor <;> linarith

theorem causal_six_attained :
    |causalEstimate 8 true 0 0 - 8| = 6 := by
  norm_num [causalEstimate, signal, bit]

theorem parallel_collision
    (a b : ℝ) (hab : a ≤ b) :
    (parallel (-21) a b = parallel (-5) a b) ∨
    (parallel 5 a b = parallel 21 a b) ∨
    (parallel (-5) a b = parallel 5 a b) := by
  by_cases h₁ : -5 < a
  · left
    have h₂ : ¬ a ≤ -21 := by linarith
    have h₃ : ¬ b ≤ -21 := by linarith
    have h₄ : ¬ a ≤ -5 := by linarith
    have h₅ : ¬ b ≤ -5 := by linarith
    simp [parallel, bit, h₂, h₃, h₄, h₅]
  · by_cases h₂ : b ≤ 5
    · right
      left
      have h₃ : a ≤ 5 := by linarith
      have h₄ : a ≤ 21 := by linarith
      have h₅ : b ≤ 21 := by linarith
      simp [parallel, bit, h₂, h₃, h₄, h₅]
    · right
      right
      have h₃ : a ≤ -5 := by linarith
      have h₄ : a ≤ 5 := by linarith
      have h₅ : ¬ b ≤ -5 := by linarith
      simp [parallel, bit, h₂, h₃, h₄, h₅]

theorem incompatible_endpoints
    (v r : ℝ)
    (h₁ : |v - (-8)| ≤ r)
    (h₂ : |v - 8| ≤ r) :
    8 ≤ r := by
  rw [abs_le] at h₁ h₂
  linarith

theorem parallel_radius_lower
    (a b r : ℝ) (hab : a ≤ b)
    (decode : Bool × Bool → ℝ)
    (h : ∀ x : ℝ, ∀ s : Bool, |x| ≤ 8 →
      |decode (parallel (signal x s) a b) - x| ≤ r) :
    8 ≤ r := by
  have h₁ := h (-8) false (by norm_num)
  have h₂ := h 8 false (by norm_num)
  have h₃ := h (-8) true (by norm_num)
  have h₄ := h 8 true (by norm_num)
  have s₁ : signal (-8) false = -21 := by norm_num [signal]
  have s₂ : signal 8 false = -5 := by norm_num [signal]
  have s₃ : signal (-8) true = 5 := by norm_num [signal]
  have s₄ : signal 8 true = 21 := by norm_num [signal]
  rw [s₁] at h₁
  rw [s₂] at h₂
  rw [s₃] at h₃
  rw [s₄] at h₄
  rcases parallel_collision a b hab with he | he | he
  · rw [he] at h₁
    exact incompatible_endpoints _ _ h₁ h₂
  · rw [he] at h₃
    exact incompatible_endpoints _ _ h₃ h₄
  · rw [he] at h₂
    exact incompatible_endpoints _ _ h₃ h₂

theorem parallel_radius_upper
    (x : ℝ) (hx : |x| ≤ 8) :
    |0 - x| ≤ 8 := by
  simpa using hx

theorem shifted_signal_seven (z : ℝ)
    (hz : (-21 ≤ z ∧ z ≤ -5) ∨ (5 ≤ z ∧ z ≤ 21)) :
    |(if z < -7 then -14 else if z < 7 then 0 else 14) - z|
      ≤ 7 := by
  rw [abs_le]
  rcases hz with hz | hz <;>
    split_ifs <;> constructor <;> linarith

theorem numerical_separation :
    (6 : ℝ) < 7 ∧ (7 : ℝ) < 8 ∧
    (35 / 4 : ℝ) < 9 ∧ (9 : ℝ) - 35 / 4 = 1 / 4 := by
  norm_num

/- Section verified in Lean 4.37.1. -/

def u (p : ℝ × ℝ) : ℝ × ℝ := (0, p.2)

def sensor (p : ℝ × ℝ) : ℝ × ℝ := (0, p.1)

def leftPoint : ℝ × ℝ := (-1, -1)

def rightPoint : ℝ × ℝ := (1, 1)

def Separates (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  f leftPoint ≠ f rightPoint

theorem blind_valley :
    Separates (u ∘ sensor) ∧
    ¬ Separates (sensor ∘ u) := by
  norm_num [Separates, Function.comp_def, sensor, u,
    leftPoint, rightPoint]

theorem noncommutative :
    u ∘ sensor ≠ sensor ∘ u := by
  intro h
  have he := congrFun h rightPoint
  norm_num [Function.comp_def, rightPoint, sensor, u] at he

theorem postprocessing_preserves_collision
    {A B C : Type*}
    (f : A → B) (g : B → C)
    {x y : A} (h : f x = f y) :
    (g ∘ f) x = (g ∘ f) y :=
  congrArg g h

theorem u_squared_contraction
    (p q : ℝ × ℝ) :
    ((u p).1 - (u q).1) ^ 2 +
    ((u p).2 - (u q).2) ^ 2 ≤
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  dsimp [u]
  nlinarith [sq_nonneg (p.1 - q.1)]

theorem sensor_squared_contraction
    (p q : ℝ × ℝ) :
    ((sensor p).1 - (sensor q).1) ^ 2 +
    ((sensor p).2 - (sensor q).2) ^ 2 ≤
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  dsimp [sensor]
  nlinarith [sq_nonneg (p.2 - q.2)]

/- Section verified in Lean 4.37.1. -/

def noMemoryCost (safe cal : ℝ) : ℝ :=
  min safe cal

def memoryCost (cal : ℝ) (n : ℕ) : ℝ :=
  cal / (n : ℝ)

theorem no_memory_baseline
    {safe cal : ℝ} (h : safe ≤ cal) :
    noMemoryCost safe cal = safe :=
  min_eq_left h

theorem memory_eventually_cheaper
    {safe cal : ℝ}
    (hs : 0 < safe) (hc : 0 < cal) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      memoryCost cal n < safe := by
  obtain ⟨N, hN⟩ := exists_nat_gt (cal / safe)
  refine ⟨N, ?_⟩
  intro n hn
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h : cal / safe < (n : ℝ) :=
    lt_of_lt_of_le hN hnn
  have hnpos : (0 : ℝ) < n :=
    lt_trans (div_pos hc hs) h
  unfold memoryCost
  apply (div_lt_iff₀ hnpos).2
  have h' := (div_lt_iff₀ hs).1 h
  rw [mul_comm]
  exact h'

theorem memory_tends_zero (cal : ℝ) :
    Filter.Tendsto (memoryCost cal)
      Filter.atTop (nhds 0) := by
  have hcast :
      Filter.Tendsto (fun n : ℕ => (n : ℝ))
        Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hinv :
      Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹)
        Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hmul :
      Filter.Tendsto (fun n : ℕ => cal * (n : ℝ)⁻¹)
        Filter.atTop (nhds (cal * 0)) :=
    hinv.const_mul cal
  rw [mul_zero] at hmul
  refine hmul.congr fun n => ?_
  simp [memoryCost, div_eq_mul_inv]

end T25A

/- Section verified in Lean 4.37.1. -/

namespace T26

/- Section verified in Lean 4.37.1. -/

private theorem bool_up
    {a b : Bool} (h : a ≤ b) (ha : a = true) :
    b = true := by
  subst a
  cases b with
  | false =>
    exact False.elim ((by decide : ¬ (true ≤ false)) h)
  | true =>
    rfl

private theorem bool_down
    {a b : Bool} (h : a ≤ b) (hb : b = false) :
    a = false := by
  subst b
  cases a with
  | false =>
    rfl
  | true =>
    exact False.elim ((by decide : ¬ (true ≤ false)) h)

private theorem bool_false_le (b : Bool) :
    false ≤ b := by
  cases b <;> decide

inductive Tree (X : Type) [LinearOrder X] where
  | leaf (a : ℕ)
  | fork (q : X → Bool) (hq : Monotone q)
      (left right : Tree X)

namespace Tree

variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

def answer : Tree X → X → ℕ
  | .leaf a, _ => a
  | .fork q _ l r, x =>
      if q x then r.answer x else l.answer x

def depth : Tree X → X → ℕ
  | .leaf _, _ => 0
  | .fork q _ l r, x =>
      1 + if q x then r.depth x else l.depth x

def height : Tree X → ℕ
  | .leaf _ => 0
  | .fork _ _ l r => 1 + max l.height r.height

def leaves : Tree X → ℕ
  | .leaf _ => 1
  | .fork _ _ l r => l.leaves + r.leaves

def index : Tree X → X → ℕ
  | .leaf _, _ => 0
  | .fork q _ l r, x =>
      if q x then l.leaves + r.index x else l.index x

def pull (f : Y → X) (hf : Monotone f) :
    Tree X → Tree Y
  | .leaf a => .leaf a
  | .fork q hq l r =>
      .fork (q ∘ f) (hq.comp hf)
        (pull f hf l) (pull f hf r)

theorem pull_answer
    (f : Y → X) (hf : Monotone f)
    (T : Tree X) (y : Y) :
    (pull f hf T).answer y = T.answer (f y) := by
  induction T with
  | leaf => rfl
  | fork q hq l r il ir =>
    simp [pull, answer, Function.comp_def, il, ir]

theorem pull_depth
    (f : Y → X) (hf : Monotone f)
    (T : Tree X) (y : Y) :
    (pull f hf T).depth y = T.depth (f y) := by
  induction T with
  | leaf => rfl
  | fork q hq l r il ir =>
    simp [pull, depth, Function.comp_def, il, ir]

theorem leaves_positive (T : Tree X) :
    0 < T.leaves := by
  induction T with
  | leaf => simp [leaves]
  | fork q hq l r il ir =>
    simp only [leaves]
    omega

theorem index_lt (T : Tree X) (x : X) :
    T.index x < T.leaves := by
  induction T with
  | leaf => simp [index, leaves]
  | fork q hq l r il ir =>
    simp only [index, leaves]
    split <;> omega

theorem index_monotone (T : Tree X) :
    Monotone T.index := by
  induction T with
  | leaf =>
    intro x y _
    simp [index]
  | fork q hq l r il ir =>
    intro x y hxy
    have hqxy : q x ≤ q y := hq hxy
    have hl : l.index x ≤ l.index y := il hxy
    have hr : r.index x ≤ r.index y := ir hxy
    have hb := index_lt l x
    cases hx : q x with
    | false =>
      cases hy : q y with
      | false =>
        simpa [index, hx, hy] using hl
      | true =>
        simp only [index, hx, hy, Bool.false_eq_true, ↓reduceIte]
        omega
    | true =>
      have hy : q y = true := bool_up hqxy hx
      simp only [index, hx, hy, ↓reduceIte]
      exact Nat.add_le_add_left hr _

theorem index_same_answer
    (T : Tree X) (x y : X)
    (h : T.index x = T.index y) :
    T.answer x = T.answer y := by
  induction T with
  | leaf => rfl
  | fork q hq l r il ir =>
    have hxL := index_lt l x
    have hyL := index_lt l y
    cases hx : q x with
    | false =>
      cases hy : q y with
      | false =>
        simp only [index, answer, hx, hy,
          Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact il h
      | true =>
        simp only [index, hx, hy,
          Bool.false_eq_true, ↓reduceIte] at h
        omega
    | true =>
      cases hy : q y with
      | false =>
        simp only [index, hx, hy,
          Bool.false_eq_true, ↓reduceIte] at h
        omega
      | true =>
        simp only [index, answer, hx, hy, ↓reduceIte] at h ⊢
        exact ir (Nat.add_left_cancel h)

theorem leaves_bound (T : Tree X) :
    T.leaves ≤ 2 ^ T.height := by
  induction T with
  | leaf => simp [height, leaves]
  | fork q hq l r il ir =>
    have hl :
        (2 : ℕ) ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hr :
        (2 : ℕ) ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    simp only [height, leaves]
    calc
      l.leaves + r.leaves ≤
          2 ^ max l.height r.height +
          2 ^ max l.height r.height :=
        Nat.add_le_add (le_trans il hl) (le_trans ir hr)
      _ = 2 ^ (1 + max l.height r.height) := by
        rw [Nat.add_comm 1, pow_succ, Nat.mul_two]

theorem run_lower_bound
    (T : Tree X) (f : ℕ → X) (n : ℕ)
    (hs : ∀ i, i + 1 < n →
      f i ≤ f (i + 1) ∧
      T.answer (f i) ≠ T.answer (f (i + 1))) :
    n ≤ 2 ^ T.height := by
  have step : ∀ i, i < n → i ≤ T.index (f i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨ho, ha⟩ := hs i hi
      have hm : T.index (f i) ≤ T.index (f (i + 1)) :=
        index_monotone T ho
      have hn : T.index (f i) ≠ T.index (f (i + 1)) := by
        intro he
        exact ha (index_same_answer T _ _ he)
      have hp := ih (by omega)
      have hlt : T.index (f i) < T.index (f (i + 1)) :=
        lt_of_le_of_ne hm hn
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hp hlt)
  have hl := leaves_bound T
  cases n with
  | zero =>
    exact Nat.zero_le _
  | succ n =>
    have hi := step n (by omega)
    have hu := index_lt T (f n)
    exact le_trans (Nat.succ_le_of_lt
      (lt_of_le_of_lt hi hu)) hl

end Tree

/- Section verified in Lean 4.37.1. -/

section Compression

variable {X R : Type}
  [LinearOrder X] [LinearOrder R]

theorem minimum_representatives
    [Fintype X]
    (T : Tree X)
    (run : X → R) (hr : Monotone run)
    (hs : Function.Surjective run) :
    ∃ rep : R → X,
      Monotone rep ∧
      (∀ k, run (rep k) = k) ∧
      ∀ x, T.depth (rep (run x)) ≤ T.depth x := by
  classical
  have hex : ∀ k : R, ∃ x : X,
      run x = k ∧
      ∀ y, run y = k → T.depth x ≤ T.depth y := by
    intro k
    let F := Finset.univ.filter (fun x => run x = k)
    have hn : F.Nonempty := by
      obtain ⟨x, hx⟩ := hs k
      exact ⟨x, by simp [F, hx]⟩
    obtain ⟨x, hx, hm⟩ :=
      Finset.exists_min_image F T.depth hn
    refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
    intro y hy
    exact hm y (by simp [F, hy])
  choose rep hrep hmin using hex
  refine ⟨rep, ?_, hrep, ?_⟩
  · intro a b hab
    rcases hab.eq_or_lt with he | ht
    · rw [he]
    · by_contra hn
      have hback : rep b ≤ rep a := (lt_of_not_ge hn).le
      have h : run (rep b) ≤ run (rep a) := hr hback
      rw [hrep, hrep] at h
      exact (not_le_of_gt ht) h
  · intro x
    exact hmin (run x) x rfl

theorem compress
    [Fintype X]
    (T : Tree X)
    (run : X → R) (hr : Monotone run)
    (hs : Function.Surjective run)
    (label : R → ℕ)
    (safe : ∀ x, T.answer x = label (run x)) :
    ∃ U : Tree R,
      (∀ k, U.answer k = label k) ∧
      ∀ x, U.depth (run x) ≤ T.depth x := by
  obtain ⟨rep, hm, he, hd⟩ :=
    minimum_representatives T run hr hs
  refine ⟨Tree.pull rep hm T, ?_, ?_⟩
  · intro k
    rw [Tree.pull_answer, safe, he]
  · intro x
    rw [Tree.pull_depth]
    exact hd x

theorem lift_compressed
    (U : Tree R)
    (run : X → R) (hr : Monotone run)
    (label : R → ℕ)
    (safe : ∀ k, U.answer k = label k) :
    ∃ T : Tree X,
      (∀ x, T.answer x = label (run x)) ∧
      ∀ x, T.depth x = U.depth (run x) := by
  refine ⟨Tree.pull run hr U, ?_, ?_⟩
  · intro x
    rw [Tree.pull_answer, safe]
  · intro x
    exact Tree.pull_depth run hr U x

theorem compressed_mean_le
    [Fintype X]
    (T : Tree X) (U : Tree R)
    (run : X → R) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hd : ∀ x, U.depth (run x) ≤ T.depth x) :
    (∑ x, p x * (U.depth (run x) : ℝ)) ≤
    (∑ x, p x * (T.depth x : ℝ)) := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x)
  exact_mod_cast hd x

end Compression

/- Section verified in Lean 4.37.1. -/

def label16 (i : ℕ) : ℕ :=
  if i < 4 then i % 2
  else if i < 10 then 0
  else if i < 13 then 1
  else 2

def poor : Finset ℕ := Finset.range 4

def rich : Finset ℕ := Finset.Icc 4 15

def threshold (t : ℕ) (x : ℕ) : Bool :=
  decide (t ≤ x)

theorem threshold_monotone (t : ℕ) :
    Monotone (threshold t) := by
  intro x y hxy
  by_cases hx : t ≤ x
  · have hy : t ≤ y := le_trans hx hxy
    have ex : threshold t x = true := by
      simp [threshold, hx]
    have ey : threshold t y = true := by
      simp [threshold, hy]
    rw [ex, ey]
  · have ex : threshold t x = false := by
      simp [threshold, hx]
    rw [ex]
    exact bool_false_le _

def poorTree : Tree ℕ :=
  .fork (threshold 2) (threshold_monotone 2)
    (.fork (threshold 1) (threshold_monotone 1)
      (.leaf 0) (.leaf 1))
    (.fork (threshold 3) (threshold_monotone 3)
      (.leaf 0) (.leaf 1))

def richTree : Tree ℕ :=
  .fork (threshold 10) (threshold_monotone 10)
    (.leaf 0)
    (.fork (threshold 13) (threshold_monotone 13)
      (.leaf 1) (.leaf 2))

theorem poor_tree_correct :
    ∀ i ∈ poor, poorTree.answer i = label16 i := by
  intro i hi
  have h : i < 4 := Finset.mem_range.mp hi
  interval_cases i <;>
    norm_num [poorTree, Tree.answer, threshold, label16]

theorem rich_tree_correct :
    ∀ i ∈ rich, richTree.answer i = label16 i := by
  intro i hi
  have hi' : i ∈ Finset.Icc 4 15 := hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi'
  interval_cases i <;>
    norm_num [richTree, Tree.answer, threshold, label16]

theorem witness_sizes :
    rich.card = 12 ∧ poor.card = 4 ∧
    rich.card > poor.card ∧
    15 - 4 > (3 - 0 : ℕ) := by
  decide

def mean (S : Finset ℕ) (T : Tree ℕ) : ℚ :=
  (∑ x ∈ S, (T.depth x : ℚ)) / S.card

private theorem poor_sum (f : ℕ → ℚ) :
    (∑ x ∈ poor, f x) =
      f 0 + f 1 + f 2 + f 3 := by
  simp [poor, Finset.sum_range_succ]

private theorem rich_sum (f : ℕ → ℚ) :
    (∑ x ∈ rich, f x) =
      f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have hu : rich ∪ poor = Finset.range 16 := by decide
  have hd : Disjoint rich poor := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ Finset.Icc 4 15 := hx
    have hl := (Finset.mem_Icc.mp hx').1
    have hy' : x < 4 := Finset.mem_range.mp hy
    omega
  have h :
      (∑ x ∈ rich ∪ poor, f x) =
      (∑ x ∈ rich, f x) + (∑ x ∈ poor, f x) :=
    Finset.sum_union hd
  rw [hu, poor_sum] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem poor_tree_mean :
    mean poor poorTree = 2 := by
  unfold mean
  rw [poor_sum, witness_sizes.2.1]
  norm_num [poorTree, Tree.depth, threshold]

theorem rich_tree_mean :
    mean rich richTree = 3 / 2 := by
  unfold mean
  rw [rich_sum, witness_sizes.1]
  norm_num [richTree, Tree.depth, threshold]

/- Section verified in Lean 4.37.1. -/

theorem pair_depth
    (T : Tree ℕ) (x y : ℕ)
    (h : T.answer x ≠ T.answer y) :
    1 ≤ T.depth x ∧ 1 ≤ T.depth y := by
  cases T with
  | leaf a =>
    exact False.elim (h rfl)
  | fork q hq l r =>
    simp only [Tree.depth]
    constructor <;> omega

/- Section verified in Lean 4.37.1. -/

theorem triple_depth
    (T : Tree ℕ) (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (h₁ : T.answer x ≠ T.answer y)
    (h₂ : T.answer y ≠ T.answer z) :
    2 * T.depth x + T.depth y + T.depth z ≥ 6 ∧
    T.depth x + T.depth y + T.depth z ≥ 5 := by
  cases T with
  | leaf a =>
    exact False.elim (h₁ rfl)
  | fork q hq l r =>
    cases hy : q y with
    | false =>
      have hx : q x = false :=
        bool_down (hq hxy) hy
      simp only [Tree.answer, hx, hy,
        Bool.false_eq_true, ↓reduceIte] at h₁
      obtain ⟨ha, hb⟩ := pair_depth l x y h₁
      cases hz : q z <;>
        simp only [Tree.depth, hx, hy, hz,
          Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> omega
    | true =>
      have hz : q z = true :=
        bool_up (hq hyz) hy
      simp only [Tree.answer, hy, hz, ↓reduceIte] at h₂
      obtain ⟨ha, hb⟩ := pair_depth r y z h₂
      cases hx : q x <;>
        simp only [Tree.depth, hx, hy, hz,
          Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> omega

theorem four_depth
    (T : Tree ℕ)
    (h₁ : T.answer 0 ≠ T.answer 1)
    (h₂ : T.answer 1 ≠ T.answer 2)
    (h₃ : T.answer 2 ≠ T.answer 3) :
    T.depth 0 + T.depth 1 + T.depth 2 + T.depth 3 ≥ 8 := by
  cases T with
  | leaf a =>
    exact False.elim (h₁ rfl)
  | fork q hq l r =>
    have hm₁ : q 0 ≤ q 1 := hq (by decide)
    have hm₂ : q 1 ≤ q 2 := hq (by decide)
    have hm₃ : q 2 ≤ q 3 := hq (by decide)
    cases e₁ : q 1 with
    | true =>
      have e₂ : q 2 = true := bool_up hm₂ e₁
      have e₃ : q 3 = true := bool_up hm₃ e₂
      simp only [Tree.answer, e₁, e₂, e₃,
        ↓reduceIte] at h₂ h₃
      have ht := (triple_depth r 1 2 3
        (by decide) (by decide) h₂ h₃).2
      cases e₀ : q 0 <;>
        simp only [Tree.depth, e₀, e₁, e₂, e₃,
          Bool.false_eq_true, ↓reduceIte] <;>
        omega
    | false =>
      have e₀ : q 0 = false := bool_down hm₁ e₁
      cases e₂ : q 2 with
      | false =>
        simp only [Tree.answer, e₀, e₁, e₂,
          Bool.false_eq_true, ↓reduceIte] at h₁ h₂
        have ht := (triple_depth l 0 1 2
          (by decide) (by decide) h₁ h₂).2
        cases e₃ : q 3 <;>
          simp only [Tree.depth, e₀, e₁, e₂, e₃,
            Bool.false_eq_true, ↓reduceIte] <;>
          omega
      | true =>
        have e₃ : q 3 = true := bool_up hm₃ e₂
        simp only [Tree.answer, e₀, e₁, e₂, e₃,
          Bool.false_eq_true, ↓reduceIte] at h₁ h₃
        obtain ⟨ha, hb⟩ := pair_depth l 0 1 h₁
        obtain ⟨hc, hd⟩ := pair_depth r 2 3 h₃
        simp only [Tree.depth, e₀, e₁, e₂, e₃,
          Bool.false_eq_true, ↓reduceIte]
        omega

theorem poor_optimal
    (T : Tree ℕ)
    (h : ∀ i ∈ poor, T.answer i = label16 i) :
    2 ≤ mean poor T := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  norm_num [label16] at h₀ h₁ h₂ h₃
  have hd := four_depth T
    (by omega) (by omega) (by omega)
  have hq :
      (8 : ℚ) ≤ (T.depth 0 : ℚ) + T.depth 1 +
        T.depth 2 + T.depth 3 := by
    exact_mod_cast hd
  unfold mean
  rw [poor_sum, witness_sizes.2.1]
  norm_num
  linarith only [hq]

theorem rich_optimal
    (T : Tree ℕ)
    (h : ∀ i ∈ rich, T.answer i = label16 i) :
    (3 / 2 : ℚ) ≤ mean rich T := by
  have hr : ∀ i : ℕ, 4 ≤ i → i ≤ 15 →
      T.answer i = label16 i := by
    intro i hi hj
    apply h
    exact Finset.mem_Icc.mpr ⟨hi, hj⟩
  have tri : ∀ x y z : ℕ,
      4 ≤ x → x < 10 →
      10 ≤ y → y < 13 →
      13 ≤ z → z ≤ 15 →
      6 ≤ 2 * T.depth x + T.depth y + T.depth z := by
    intro x y z hx hx' hy hy' hz hz'
    have ax := hr x hx (by omega)
    have ay := hr y (by omega) (by omega)
    have az := hr z (by omega) hz'
    have ex : T.answer x = 0 := by
      rw [ax]
      unfold label16
      split_ifs <;> omega
    have ey : T.answer y = 1 := by
      rw [ay]
      unfold label16
      split_ifs <;> omega
    have ez : T.answer z = 2 := by
      rw [az]
      unfold label16
      split_ifs <;> omega
    have hxy : T.answer x ≠ T.answer y := by
      rw [ex, ey]
      decide
    have hyz : T.answer y ≠ T.answer z := by
      rw [ey, ez]
      decide
    exact (triple_depth T x y z
      (by omega) (by omega) hxy hyz).1
  have a := tri 4 10 13 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have b := tri 5 10 13 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c := tri 6 11 14 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have d := tri 7 11 14 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have e := tri 8 12 15 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have f := tri 9 12 15 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hs :
      18 ≤ T.depth 4 + T.depth 5 + T.depth 6 +
        T.depth 7 + T.depth 8 + T.depth 9 +
        T.depth 10 + T.depth 11 + T.depth 12 +
        T.depth 13 + T.depth 14 + T.depth 15 := by
    omega
  have hq :
      (18 : ℚ) ≤ (T.depth 4 : ℚ) + T.depth 5 + T.depth 6 +
        T.depth 7 + T.depth 8 + T.depth 9 +
        T.depth 10 + T.depth 11 + T.depth 12 +
        T.depth 13 + T.depth 14 + T.depth 15 := by
    exact_mod_cast hs
  unfold mean
  rw [rich_sum, witness_sizes.1]
  norm_num
  linarith only [hq]

def entropyPoor : ℝ :=
  (1 / 2) * log2R 2 + (1 / 2) * log2R 2

def entropyRich : ℝ :=
  (1 / 2) * log2R 2 +
  (1 / 4) * log2R 4 +
  (1 / 4) * log2R 4

theorem inversion :
    rich.card > poor.card ∧
    (15 - 4 : ℕ) > 3 - 0 ∧
    entropyRich > entropyPoor ∧
    mean rich richTree < mean poor poorTree := by
  refine ⟨witness_sizes.2.2.1,
          witness_sizes.2.2.2, ?_, ?_⟩
  · norm_num [entropyRich, entropyPoor,
      log2_two, log2_four]
  · rw [rich_tree_mean, poor_tree_mean]
    norm_num

theorem greedy_counterexample :
    (105 / 103 : ℚ) < 106 / 103 := by
  norm_num

end T26

/- Section verified in Lean 4.37.1. -/

namespace T27

/- Section verified in Lean 4.37.1. -/

theorem hockey (n d : ℕ) :
    (∑ k ∈ Finset.range n, Nat.choose k d) =
      Nat.choose n (d + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    calc
      Nat.choose n (d + 1) + Nat.choose n d =
          Nat.choose n d + Nat.choose n (d + 1) :=
        Nat.add_comm _ _
      _ = Nat.choose (n + 1) (d + 1) :=
        (Nat.choose_succ_succ n d).symm

/- Section verified in Lean 4.37.1. -/

private theorem pascal_rat (n d : ℕ) :
    (Nat.choose (n + 1) (d + 1) : ℚ) =
      (Nat.choose n d : ℚ) +
      (Nat.choose n (d + 1) : ℚ) := by
  have h :
      Nat.choose (n + 1) (d + 1) =
      Nat.choose n d + Nat.choose n (d + 1) :=
    Nat.choose_succ_succ n d
  exact_mod_cast h

/- Section verified in Lean 4.37.1. -/

theorem choose_scaling (n d : ℕ) :
    ((d : ℚ) + 1) * Nat.choose (n + 1) (d + 1) =
    ((n : ℚ) + 1) * Nat.choose n d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero =>
      norm_num
    | succ d =>
      have h₁ : Nat.choose 1 (d.succ + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have h₂ : Nat.choose 0 d.succ = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [h₁, h₂]
      norm_num
  | succ n ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      have h₁ := ih d
      have h₂ := ih (d + 1)
      rw [pascal_rat n d] at h₁
      change
        (((d + 1 : ℕ) : ℚ) + 1) *
            (Nat.choose ((n + 1) + 1) ((d + 1) + 1) : ℚ) =
        (((n + 1 : ℕ) : ℚ) + 1) *
            (Nat.choose (n + 1) (d + 1) : ℚ)
      rw [pascal_rat (n + 1) (d + 1), pascal_rat n d]
      simp only [Nat.cast_add, Nat.cast_one] at h₂ ⊢
      linarith only [h₁, h₂]

/- Section verified in Lean 4.37.1. -/

theorem hockey_rat (n d : ℕ) :
    (∑ k ∈ Finset.range n, (Nat.choose k d : ℚ)) =
      (Nat.choose n (d + 1) : ℚ) := by
  exact_mod_cast hockey n d

/- Section verified in Lean 4.37.1. -/

def tailPrice (n d : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), (Nat.choose k d : ℚ)) /
    (Nat.choose n d : ℚ)

/- Section verified in Lean 4.37.1. -/

def tailPriceExclusive (n d : ℕ) : ℚ :=
  (∑ k ∈ Finset.range n, (Nat.choose k d : ℚ)) /
    (Nat.choose n d : ℚ)

theorem choose_rat_pos
    (n d : ℕ) (hdn : d ≤ n) :
    0 < (Nat.choose n d : ℚ) := by
  exact_mod_cast Nat.choose_pos hdn

theorem tailPrice_decomposition
    (n d : ℕ) (hdn : d ≤ n) :
    tailPrice n d = tailPriceExclusive n d + 1 := by
  have hc := choose_rat_pos n d hdn
  unfold tailPrice tailPriceExclusive
  rw [Finset.sum_range_succ, add_div, div_self hc.ne']

/- Section verified in Lean 4.37.1. -/

theorem spot_hyperbola
    (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    tailPrice n d = ((n : ℚ) + 1) / ((d : ℚ) + 1) := by
  have hchoose := choose_rat_pos n d hdn
  have hdq : (1 : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast hd
  have hden : (d : ℚ) + 1 ≠ 0 := by
    linarith only [hdq]
  unfold tailPrice
  rw [hockey_rat (n + 1) d]
  apply (div_eq_div_iff hchoose.ne' hden).2
  calc
    (Nat.choose (n + 1) (d + 1) : ℚ) * ((d : ℚ) + 1) =
        ((d : ℚ) + 1) * Nat.choose (n + 1) (d + 1) :=
      mul_comm _ _
    _ = ((n : ℚ) + 1) * Nat.choose n d :=
      choose_scaling n d

/- Section verified in Lean 4.37.1. -/

theorem spot_hyperbola_exclusive
    (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    tailPriceExclusive n d =
      ((n : ℚ) - (d : ℚ)) / ((d : ℚ) + 1) := by
  have hfull := spot_hyperbola n d hd hdn
  have hsplit := tailPrice_decomposition n d hdn
  have hden : (d : ℚ) + 1 ≠ 0 := by positivity
  have he :
      ((n : ℚ) + 1) / ((d : ℚ) + 1) - 1 =
      ((n : ℚ) - (d : ℚ)) / ((d : ℚ) + 1) := by
    field_simp [hden]
    ring
  calc
    tailPriceExclusive n d = tailPrice n d - 1 := by
      linarith only [hsplit]
    _ = ((n : ℚ) + 1) / ((d : ℚ) + 1) - 1 := by
      rw [hfull]
    _ = ((n : ℚ) - (d : ℚ)) / ((d : ℚ) + 1) := he

/- Section verified in Lean 4.37.1. -/

def optCacheCost (m : ℕ) : ℚ :=
  min (2 * (m : ℚ)) ((m : ℚ) + 2)

def detCacheCost (k m : ℕ) : ℚ :=
  if m < k then 2 * (m : ℚ) else (m : ℚ) + (k : ℚ) + 1

theorem seen_once_k2_cr (m : ℕ) (_hm : 1 ≤ m) :
    detCacheCost 2 m ≤ (5 / 4 : ℚ) * optCacheCost m := by
  unfold detCacheCost optCacheCost
  by_cases h1 : m < 2
  · have hm1 : m = 1 := by omega
    subst m
    norm_num
  · have hm2 : (2 : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast (Nat.le_of_not_lt h1)
    rw [if_neg h1, min_eq_right (by linarith)]
    linarith

theorem seen_once_k2_tight :
    detCacheCost 2 2 = (5 / 4 : ℚ) * optCacheCost 2 := by
  norm_num [detCacheCost, optCacheCost]

theorem det_k1_worse :
    detCacheCost 1 1 / optCacheCost 1 = (3 / 2 : ℚ) ∧
    (5 / 4 : ℚ) < 3 / 2 := by
  norm_num [detCacheCost, optCacheCost]

theorem det_k_ge_3_worse (k : ℕ) (hk : 3 ≤ k) :
    (5 / 4 : ℚ) < detCacheCost k k / optCacheCost k := by
  have hk2 : ¬ k < k := Nat.lt_irrefl k
  have hkq : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hpos : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  unfold detCacheCost optCacheCost
  rw [if_neg hk2, min_eq_right (by linarith)]
  rw [lt_div_iff₀ hpos]
  linarith

def randCacheCost12 (m : ℕ) : ℚ :=
  (1 / 3 : ℚ) * detCacheCost 1 m + (2 / 3 : ℚ) * detCacheCost 2 m

theorem rand_cache_beats_det (m : ℕ) (hm : 1 ≤ m) :
    randCacheCost12 m ≤ (7 / 6 : ℚ) * optCacheCost m ∧
    (7 / 6 : ℚ) < 5 / 4 := by
  refine ⟨?_, by norm_num⟩
  unfold randCacheCost12 detCacheCost optCacheCost
  by_cases h1 : m = 1
  · subst m
    norm_num
  · have hm2 : 2 ≤ m := by omega
    have hnot1 : ¬ m < 1 := by omega
    have hnot2 : ¬ m < 2 := by omega
    have hmq : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    rw [if_neg hnot1, if_neg hnot2, min_eq_right (by linarith)]
    linarith

end T27

end ActionSufficiency.Part1

end

/- Section verified in Lean 4.37.1. -/

namespace ActionSufficiency.Part1.T23_T24

def mInt : List ℕ := [24, 8, 24, 8, 24, 8, 24, 8]
def x0Vec : List ℕ := [0, 0, 0, 0, 1, 1, 1, 1]
def x1Vec : List ℕ := [0, 0, 1, 1, 0, 0, 1, 1]
def wVec  : List ℕ := [0, 1, 0, 1, 0, 1, 0, 1]
def zVec  : List ℕ := [0, 0, 0, 1, 1, 0, 1, 1]
def jVec  : List ℕ := [0, 0, 0, 1, 0, 1, 0, 0]

def bNom : List ℕ := [3, 1, 3, 7, 21, 1, 21, 7]
def pPh  : List ℕ := [0, 4, 10, 0, 14, 8, 24, 4]
def uSup : List ℕ := [0, 0, 2, 8, 22, 0, 24, 8]

def frechetVerts : List (List ℕ) :=
  [ [0, 0, 6, 8, 18, 8, 24, 0],
    [0, 0, 6, 8, 24, 2, 18, 6],
    [0, 0, 8, 6, 24, 2, 16, 8],
    [0, 0, 14, 0, 18, 8, 16, 8],
    [0, 2, 4, 8, 24, 0, 20, 6],
    [0, 2, 6, 6, 24, 0, 18, 8],
    [0, 4, 2, 8, 22, 0, 24, 4],
    [0, 4, 10, 0, 14, 8, 24, 4],
    [0, 8, 6, 0, 18, 0, 24, 8],
    [2, 0, 4, 8, 24, 0, 18, 8],
    [4, 2, 0, 8, 20, 0, 24, 6],
    [6, 0, 0, 8, 18, 2, 24, 6],
    [6, 0, 0, 8, 20, 0, 22, 8],
    [6, 2, 0, 6, 18, 0, 24, 8],
    [8, 0, 0, 6, 16, 2, 24, 8],
    [8, 0, 6, 0, 10, 8, 24, 8] ]

def dotNat (a b : List ℕ) : ℕ :=
  (List.zipWith (· * ·) a b).sum

def maskVec (f : ℕ) : List ℕ :=
  (List.range 8).map (fun i => (f >>> i) &&& 1)

def kappa128 (q : List ℕ) : ℤ :=
  8 + (q.getD 5 0 : ℤ) - (q.getD 3 0 : ℤ)

/- Section verified in Lean 4.37.1. -/
def validFrechetVertex (q : List ℕ) : Bool :=
  q.length == 8 &&
  (List.zipWith (fun a b => decide (a ≤ b)) q mInt).all id &&
  q.sum == 64 &&
  dotNat x0Vec q == 50 &&
  dotNat x1Vec q == 38 &&
  dotNat wVec q == 16

theorem frechet_vertices_valid_and_distinct :
    frechetVerts.length = 16 ∧
    frechetVerts.Nodup ∧
    frechetVerts.all validFrechetVertex = true := by
  decide

/- Section verified in Lean 4.37.1. -/
def isExactDiag (f : ℕ) : Bool :=
  let s := maskVec f
  let v0 := [0, 2, 4, 8, 24, 0, 20, 6]
  let v16 := [0, 4, 10, 0, 14, 8, 24, 4]
  let x0 : ℤ := (dotNat s v0 : ℤ)
  let x16 : ℤ := (dotNat s v16 : ℤ)
  (x0 != x16) &&
  frechetVerts.all (fun q =>
    16 * ((dotNat s q : ℤ) - x0) == kappa128 q * (x16 - x0))

/- Section verified in Lean 4.37.1. -/
def knownMass64 (sCand q : List ℕ) (tSrc yBit u : ℕ) : ℕ :=
  let idxs := (List.range 8).filter (fun i =>
    sCand.getD i 0 == u && (tSrc == 1 || x0Vec.getD i 0 == yBit))
  match idxs with
  | [] => 0
  | i0 :: rest =>
    let z0 := zVec.getD i0 0
    if rest.all (fun i => zVec.getD i 0 == z0) then
      (idxs.map (fun i =>
        if tSrc == 1 then
          if yBit == 1 then q.getD i 0 else mInt.getD i 0 - q.getD i 0
        else mInt.getD i 0)).sum
    else 0

def worstCost64 (sCand : List ℕ) (tSrc yBit : ℕ) : ℕ :=
  frechetVerts.foldl (fun acc q =>
    let kn := knownMass64 sCand q tSrc yBit 0 + knownMass64 sCand q tSrc yBit 1
    max acc (336 - 3 * kn)) 0

def optInputCost64 (f tSrc yBit : ℕ) : ℕ :=
  ([x0Vec, x1Vec, wVec, maskVec f].map (fun sc => worstCost64 sc tSrc yBit)).foldl min 256

def isSafeBypass (f : ℕ) : Bool :=
  optInputCost64 f 0 0 + optInputCost64 f 0 1 +
    optInputCost64 f 1 0 + optInputCost64 f 1 1 ≤ 832

def isBlindOnPair (f : ℕ) : Bool :=
  dotNat (maskVec f) bNom == dotNat (maskVec f) pPh

/- Section verified in Lean 4.37.1. -/
theorem sensor_classification_256 :
    (List.range 256).filter isExactDiag = [27, 39, 216, 228] ∧
    (List.range 256).filter isSafeBypass =
      [7, 37, 39, 40, 47, 88, 167, 208, 215, 216, 218, 248] ∧
    ((List.range 256).filter isBlindOnPair).length = 36 ∧
    maskVec 40 = jVec ∧
    isBlindOnPair 40 = true ∧
    isSafeBypass 40 = true := by
  decide

/- Section verified in Lean 4.37.1. -/
def m4096 : List ℕ := mInt.map (· * 32)

def sixWorlds4096 : List (List ℕ) :=
  [ (List.range 8).map (fun i => if x0Vec.getD i 0 == 1 then m4096.getD i 0 else 0),
    (List.range 8).map (fun i => if x0Vec.getD i 0 == 0 then m4096.getD i 0 else 0),
    mInt.map (· * 16),
    bNom.map (· * 32),
    pPh.map (· * 32),
    (List.range 8).map (fun i => mInt.getD i 0 * (if x0Vec.getD i 0 == 1 then 25 else 7)) ]

def jointYJ4096 (q : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let y0j0 := ((List.range 8).filter (fun i => jVec.getD i 0 == 0)).map (fun i => m4096.getD i 0 - q.getD i 0) |>.sum
  let y0j1 := ((List.range 8).filter (fun i => jVec.getD i 0 == 1)).map (fun i => m4096.getD i 0 - q.getD i 0) |>.sum
  let y1j0 := ((List.range 8).filter (fun i => jVec.getD i 0 == 0)).map (fun i => q.getD i 0) |>.sum
  let y1j1 := ((List.range 8).filter (fun i => jVec.getD i 0 == 1)).map (fun i => q.getD i 0) |>.sum
  (y0j0, y0j1, y1j0, y1j1)

def errJ4096 (q : List ℕ) : ℕ :=
  ((List.range 8).map (fun i =>
    if x0Vec.getD i 0 == 0 then q.getD i 0 else m4096.getD i 0 - q.getD i 0)).sum

def costJFromErr (e : ℕ) : ℚ :=
  (9 / 4 : ℚ) + 30 * ((e : ℚ) / 4096)

def costJ (q : List ℕ) : ℚ :=
  costJFromErr (errJ4096 q)

/- Section verified in Lean 4.37.1. -/
theorem bypass_pivot_blindness_and_cost_jump :
    sixWorlds4096.all (fun q => jointYJ4096 q == (1792, 256, 1792, 256)) = true ∧
    sixWorlds4096.map errJ4096 = [0, 4096, 2048, 896, 896, 896] ∧
    sixWorlds4096.map costJ =
      [(9 / 4 : ℚ), 129 / 4, 69 / 4, 141 / 16, 141 / 16, 141 / 16] ∧
    (129 / 4 : ℚ) - 9 / 4 = 30 ∧
    (129 / 4 : ℚ) / (9 / 4) = 43 / 3 := by
  have herr : sixWorlds4096.map errJ4096 = [0, 4096, 2048, 896, 896, 896] := by
    decide
  refine ⟨by decide, herr, ?_, by norm_num, by norm_num⟩
  have hmap : sixWorlds4096.map costJ = (sixWorlds4096.map errJ4096).map costJFromErr := by
    rw [List.map_map]
    rfl
  rw [hmap, herr]
  norm_num [costJFromErr]

/- Section verified in Lean 4.37.1. -/
theorem five_matches_and_lambda_three_quarters (lam : ℚ) :
    ((32 : ℚ) ^ 4 / (32 ^ 4 + 25 ^ 4) < 11 / 15 ∧
      (11 / 15 : ℚ) < 32 ^ 5 / (32 ^ 5 + 25 ^ 5)) ∧
    ((13 / 4 : ℚ) + lam < 4 ↔ lam < 3 / 4) ∧
    ((8 / 15 : ℚ) < (11 - 4 * lam) / 15 ↔ lam < 3 / 4) ∧
    ((9 / 4 : ℚ) + 40 * lam = 129 / 4 ↔ lam = 3 / 4) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

end ActionSufficiency.Part1.T23_T24
