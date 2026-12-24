module

public import Mathlib

@[expose] public section

/- Section verified in Lean 4.37.1. -/

noncomputable section

open scoped BigOperators
open Classical

set_option maxHeartbeats 1000000

namespace ActionSufficiency.Part2

/-! ============================================================
    THEOREM 28
    Reduced game P/S × E/R.
    The penalty is destroyed.
    Ties favour execution and localization.
    ============================================================ -/

namespace T28

inductive Phase where
  | I
  | II
  | III
  | IV
  | V
  deriving DecidableEq, Repr

def threshold (g r : ℚ) : ℚ :=
  r + 80 * g

def pinExec (g : ℚ) : ℚ :=
  4 + 10 * g

def rawExec (g : ℚ) : ℚ :=
  20 * g

def rawRefuse (g r : ℚ) : ℚ :=
  80 + g * r

def phase (g r : ℚ) : Phase :=
  if threshold g r < 10 then
    .I
  else if threshold g r < 20 then
    if rawRefuse g r < pinExec g then .III else .II
  else
    if rawExec g < pinExec g then .IV else .V

def phaseCost (p : Phase) (r : ℚ) : ℚ :=
  match p with
  | .I   => 80 + r
  | .II  => 14
  | .III => 80 + r
  | .IV  => 20
  | .V   => 14

def total (g r : ℚ) : ℚ :=
  phaseCost (phase g r) r

theorem five_phases :
    phase (1 / 16) 0 = .I ∧
    phase (1 / 5) 0 = .II ∧
    phase (-97 / 100) 89 = .III ∧
    phase (3 / 10) 0 = .IV ∧
    phase (1 / 2) 0 = .V := by
  norm_num [phase, threshold, rawRefuse, pinExec, rawExec]

theorem zero_penalty_phase (g : ℚ) :
    phase g 0 =
      if g < 1 / 8 then Phase.I
      else if g < 1 / 4 then Phase.II
      else if g < 2 / 5 then Phase.IV
      else Phase.V := by
  unfold phase threshold rawRefuse pinExec rawExec
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem zero_penalty_cost (g : ℚ) :
    total g 0 =
      if g < 1 / 8 then 80
      else if g < 1 / 4 then 14
      else if g < 2 / 5 then 20
      else 14 := by
  unfold total
  rw [zero_penalty_phase]
  split_ifs <;> norm_num [phaseCost]

theorem moderate_SLA (g : ℚ)
    (h₁ : 1 / 8 ≤ g) (h₂ : g < 1 / 4) :
    total g 0 = 14 ∧ total g 10 = 20 := by
  constructor
  · rw [zero_penalty_cost, ite_eq_right (not_lt.mpr h₁),
        ite_eq_left h₂]
  · have h10 : ¬ threshold g 10 < 10 := by
      unfold threshold
      linarith
    have h20 : ¬ threshold g 10 < 20 := by
      unfold threshold
      linarith
    have hp : rawExec g < pinExec g := by
      unfold rawExec pinExec
      linarith
    simp only [total, phase, ite_eq_right h10,
      ite_eq_right h20, ite_eq_left hp, phaseCost]

theorem reverse_SLA (g : ℚ)
    (h₀ : 0 ≤ g) (h₁ : g < 1 / 8) :
    total g 0 = 80 ∧ total g 10 = 14 := by
  constructor
  · rw [zero_penalty_cost, ite_eq_left h₁]
  · have h10 : ¬ threshold g 10 < 10 := by
      unfold threshold
      linarith
    have h20 : threshold g 10 < 20 := by
      unfold threshold
      linarith
    have hp : ¬ rawRefuse g 10 < pinExec g := by
      unfold rawRefuse pinExec
      linarith
    simp only [total, phase, ite_eq_right h10,
      ite_eq_left h20, ite_eq_right hp, phaseCost]

theorem phaseIII_iff (g r : ℚ) :
    phase g r = .III ↔
      10 ≤ r + 80 * g ∧
      r + 80 * g < 20 ∧
      76 < g * (10 - r) := by
  constructor
  · intro h
    unfold phase threshold rawRefuse pinExec rawExec at h
    split_ifs at h <;> try contradiction
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    have hd : rawRefuse g r < pinExec g := by
      unfold rawRefuse pinExec
      linarith
    unfold phase threshold
    rw [ite_eq_right (not_lt.mpr ha),
        ite_eq_left hb, ite_eq_left hd]

theorem window_89 (g : ℚ) :
    phase g 89 = .III ↔
      -79 / 80 ≤ g ∧ g < -76 / 79 := by
  rw [phaseIII_iff]
  constructor
  · rintro ⟨ha, _, hc⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem explosion :
    phase (-97 / 100) 89 = .III ∧
    total (-97 / 100) 89 = 169 ∧
    pinExec (-97 / 100) = -57 / 10 ∧
    rawRefuse (-97 / 100) 89 = -633 / 100 ∧
    pinExec (-97 / 100) -
      rawRefuse (-97 / 100) 89 = 63 / 100 := by
  norm_num [total, phase, phaseCost, threshold,
    pinExec, rawExec, rawRefuse]

theorem counterexamples :
    total (1 / 16) 0 = 80 ∧
    total (1 / 16) 10 = 14 ∧
    phase (-999 / 1000) 87 = .I ∧
    phase (-97 / 100) 95 = .III ∧
    total (-97 / 100) 95 = 175 := by
  norm_num [total, phase, phaseCost, threshold,
    pinExec, rawExec, rawRefuse]

def StrictWedge (r x : ℚ) : Prop :=
  0 < x ∧ x < 1 ∧
  80 * x < r - 10 ∧
  r - 20 < 80 * x ∧
  76 < x * (r - 10)

theorem wedge_implies_phase (r x : ℚ)
    (h : StrictWedge r x) :
    phase (-x) r = .III := by
  obtain ⟨_, _, ha, hb, hc⟩ := h
  rw [phaseIII_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem strict_projection (r : ℚ) :
    (∃ x : ℚ, StrictWedge r x) ↔
      10 < r ∧ 6080 < (r - 10)^2 ∧ r < 100 := by
  constructor
  · rintro ⟨x, hx, hx1, ha, hb, hc⟩
    have hr : 0 < r - 10 := by linarith
    have hm := mul_lt_mul_of_pos_right ha hr
    refine ⟨by linarith, ?_, by linarith⟩
    nlinarith only [hm, hc]
  · rintro ⟨hr, hs, ht⟩
    have hp : 0 < r - 10 := by linarith
    have h76 : 76 < r - 10 := by
      by_contra! h
      have hm := mul_nonneg hp.le (sub_nonneg.mpr h)
      nlinarith
    have h₁ : 76 / (r - 10) < (r - 10) / 80 := by
      apply (div_lt_iff₀ hp).mpr
      nlinarith only [hs]
    have h₂ : 76 / (r - 10) < 1 := by
      apply (div_lt_iff₀ hp).mpr
      linarith
    have h₃ : (r - 20) / 80 < (r - 10) / 80 := by
      linarith
    have h₄ : (r - 20) / 80 < 1 := by
      linarith
    have hgap :
        max (76 / (r - 10)) ((r - 20) / 80) <
          min ((r - 10) / 80) 1 := by
      rcases le_total (76 / (r - 10)) ((r - 20) / 80) with h | h
      · rw [max_eq_right h]
        rcases le_total ((r - 10) / 80) 1 with h' | h'
        · rw [min_eq_left h']
          exact h₃
        · rw [min_eq_right h']
          exact h₄
      · rw [max_eq_left h]
        rcases le_total ((r - 10) / 80) 1 with h' | h'
        · rw [min_eq_left h']
          exact h₁
        · rw [min_eq_right h']
          exact h₂
    obtain ⟨x, hlo, hhi⟩ := exists_between hgap
    have hxa : 76 / (r - 10) < x :=
      (le_max_left _ _).trans_lt hlo
    have hxb : (r - 20) / 80 < x :=
      (le_max_right _ _).trans_lt hlo
    have hxc : x < (r - 10) / 80 :=
      hhi.trans_le (min_le_left _ _)
    have hxd : x < 1 :=
      hhi.trans_le (min_le_right _ _)
    have hx0 : 0 < x :=
      (div_pos (by norm_num : (0 : ℚ) < 76) hp).trans hxa
    exact ⟨x, hx0, hxd, by linarith, by linarith,
      (div_lt_iff₀ hp).mp hxa⟩

theorem no_provocation_87 :
    ¬ ∃ x : ℚ, StrictWedge 87 x := by
  rw [strict_projection]
  norm_num

theorem provocation_88 :
    ∃ x : ℚ, StrictWedge 88 x := by
  rw [strict_projection]
  norm_num

theorem stabilization (g r : ℚ)
    (hg : -1 ≤ g) (hr : 100 ≤ r) :
    20 ≤ threshold g r ∧
    (phase g r = .IV ∨ phase g r = .V) := by
  have h : 20 ≤ threshold g r := by
    unfold threshold
    linarith
  refine ⟨h, ?_⟩
  have h10 : ¬ threshold g r < 10 := by linarith
  unfold phase
  rw [ite_eq_right h10, ite_eq_right (not_lt.mpr h)]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem strict_stabilization (g r : ℚ)
    (hg : -1 ≤ g) (hr : 100 < r) :
    20 < threshold g r := by
  unfold threshold
  linarith

theorem boundary_tie :
    threshold (-1) 100 = 20 ∧
    (80 : ℚ) + 100 = 180 := by
  norm_num [threshold]

theorem generic_threshold_order
    (a b pin ell : ℝ)
    (ha : 0 < a) (hab : a < b)
    (he : 0 < ell)
    (hp : pin < b - a)
    (hcross : b * (b - a) < pin * ell) :
    0 < a / ell ∧
    a / ell < b / ell ∧
    b / ell < pin / (b - a) ∧
    pin / (b - a) < 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_pos ha he,
    (div_lt_div_iff_of_pos_right he).mpr hab,
    (div_lt_div_iff₀ he hd).mpr hcross,
    (div_lt_one hd).mpr hp⟩

structure ExtendedPayoffs where
  sabotageA : ℝ → ℝ → ℝ
  sabotageB : ℝ → ℝ → ℝ
  quarantineA : ℝ → ℝ → ℝ
  quarantineB : ℝ → ℝ → ℝ
  quarantineAfterPin : Prop
  quarantineAfterRaw : Prop

end T28

/-! ============================================================
    THEOREM 29
    Layer arithmetic, fractional covers, buyer mass bound,
    local IC/D1 separation and commitment gap.
    ============================================================ -/

namespace T29

abbrev Message (K : ℕ) := Finset (Fin K)

def permits {K : ℕ} (m : Message K) (j : Fin K) : Prop :=
  j ∉ m

def omissions {K : ℕ} (m : Message K) : ℕ :=
  K - m.card

def partialFee (K : ℕ) (c₀ κ : ℝ) (m : Message K) : ℝ :=
  if m = ∅ then 0
  else c₀ + κ * ((K : ℝ) - 1 - (m.card : ℝ))

theorem positive_surcharge {K : ℕ}
    (m : Message K) (c₀ κ : ℝ)
    (hne : m ≠ ∅)
    (hsize : m.card + 1 < K)
    (hk : 0 < κ) :
    c₀ < partialFee K c₀ κ m := by
  have hcast : (m.card : ℝ) + 1 < (K : ℝ) := by
    exact_mod_cast hsize
  have hd : 0 < (K : ℝ) - 1 - m.card := by
    linarith
  rw [partialFee, ite_eq_right hne]
  exact lt_add_of_pos_right _ (mul_pos hk hd)

def denom (u L c : ℝ) : ℝ :=
  2 * L - (u + 1) * c

def posterior (u L c : ℝ) : ℝ :=
  2 * u * c / (2 * L + (u - 1) * c)

def odds (u L c : ℝ) : ℝ :=
  2 * u * c / denom u L c

def layerCost (G u L c : ℝ) : ℝ :=
  G * L * (2 * u * c) / denom u L c

def trapCost (G L c : ℝ) : ℝ :=
  G * L * c / (L - c)

def commitCost (G c c₀ V : ℝ) : ℝ :=
  G * c * (1 - c₀ / V)

def lastRisk (u L c : ℝ) : ℝ :=
  2 * c / (2 * L - (u - 1) * c)

theorem buyer_indifference (u L c : ℝ)
    (h : 0 < 2 * L + (u - 1) * c) :
    posterior u L c * L =
      (1 - posterior u L c) * u * c +
      posterior u L c * ((u + 1) / 2) * c := by
  have hp :
      posterior u L c * (2 * L + (u - 1) * c) =
        2 * u * c := by
    unfold posterior
    exact div_mul_cancel₀ _ h.ne'
  linarith only [hp]

theorem mass_feasibility (q u L c : ℝ)
    (h : 0 < 2 * L + (u - 1) * c) :
    q ≤ 1 - posterior u L c ↔
      q * (2 * u * c) ≤ (1 - q) * denom u L c := by
  unfold posterior denom
  have he :
      (q ≤ 1 - 2 * u * c / (2 * L + (u - 1) * c)) ↔
      2 * u * c / (2 * L + (u - 1) * c) ≤ 1 - q := by
    constructor <;> intro hq <;> linarith
  rw [he, div_le_iff₀ h]
  constructor <;> intro hq <;> linarith

theorem first_layer (G L c : ℝ)
    (h : c < L) :
    layerCost G 1 L c = trapCost G L c := by
  have hd : 0 < 2 * L - (1 + 1) * c := by
    linarith
  have he : 0 < L - c := sub_pos.mpr h
  unfold layerCost denom trapCost
  apply (div_eq_div_iff hd.ne' he.ne').mpr
  ring

theorem layer_strict (G u v L c : ℝ)
    (hG : 0 < G) (hL : 0 < L) (hc : 0 < c)
    (huv : u < v)
    (hu : 0 < denom u L c)
    (hv : 0 < denom v L c)
    (hbase : c < 2 * L) :
    layerCost G u L c < layerCost G v L c := by
  unfold layerCost
  rw [div_lt_div_iff₀ hu hv]
  have hp :
      0 < 2 * G * L * c * (v - u) * (2 * L - c) :=
    mul_pos
      (mul_pos (by positivity) (sub_pos.mpr huv))
      (sub_pos.mpr hbase)
  unfold denom
  linarith only [hp]

theorem last_risk_one (L c : ℝ) (hL : 0 < L) :
    lastRisk 1 L c = c / L := by
  unfold lastRisk
  have hd : 0 < 2 * L - (1 - 1) * c := by
    linarith
  apply (div_eq_div_iff hd.ne' hL.ne').mpr
  ring

theorem last_risk_strict (u L c : ℝ)
    (hu : 1 < u) (hL : 0 < L) (hc : 0 < c)
    (hd : 0 < 2 * L - (u - 1) * c) :
    c / L < lastRisk u L c := by
  unfold lastRisk
  rw [div_lt_div_iff₀ hL hd]
  have hp := mul_pos (sub_pos.mpr hu) (sq_pos_of_pos hc)
  nlinarith only [hp]

theorem canonical_layers :
    posterior 1 100 1 = 1 / 100 ∧
    posterior 2 100 1 = 4 / 201 ∧
    posterior 3 100 1 = 3 / 101 ∧
    odds 1 100 1 = 1 / 99 ∧
    odds 2 100 1 = 4 / 197 ∧
    odds 3 100 1 = 3 / 98 ∧
    layerCost (1 / 20) 1 100 1 = 5 / 99 ∧
    layerCost (1 / 20) 2 100 1 = 20 / 197 ∧
    layerCost (1 / 20) 3 100 1 = 15 / 98 := by
  norm_num [posterior, odds, layerCost, denom]

theorem layer_counterexamples :
    (99 : ℝ) / 100 ≤ 1 - posterior 1 100 1 ∧
    ¬ ((99 : ℝ) / 100 ≤ 1 - posterior 2 100 1) ∧
    (1 : ℝ) / 2 < posterior 2 100 1 * 100 ∧
    lastRisk 1 100 1 = 1 / 100 ∧
    lastRisk 2 100 1 = 2 / 199 := by
  norm_num [posterior, lastRisk]

def trianglePrice : ℝ :=
  (3 * layerCost (1 / 20) 2 100 1 +
    layerCost (1 / 20) 1 100 1) / 4

theorem triangle_ladder :
    trianglePrice = 6925 / 78012 ∧
    5 / 99 < trianglePrice ∧
    trianglePrice < 20 / 197 ∧
    (20 : ℝ) / 197 < 15 / 98 := by
  norm_num [trianglePrice, layerCost, denom]

def cycle (z : ℝ) : Fin 4 → ℝ :=
  ![z, 1 - z, z, 1 - z]

def CycleCover (w : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
  w 0 + w 1 = 1 ∧
  w 1 + w 2 = 1 ∧
  w 2 + w 3 = 1 ∧
  w 3 + w 0 = 1

theorem cycle_cover (z : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    CycleCover (cycle z) := by
  have hz' : 0 ≤ 1 - z ∧ 1 - z ≤ 1 :=
    ⟨by linarith, by linarith⟩
  have ha : z + (1 - z) = 1 := by ring
  have hb : (1 - z) + z = 1 := by ring
  refine ⟨?_, ha, hb, ha, hb⟩
  intro i
  fin_cases i
  · exact ⟨hz, hz1⟩
  · exact hz'
  · exact ⟨hz, hz1⟩
  · exact hz'

theorem cycle_injective : Function.Injective cycle := by
  intro z w h
  exact congrFun h 0

theorem distinct_cycle_covers (z w : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hne : z ≠ w) :
    CycleCover (cycle z) ∧
    CycleCover (cycle w) ∧ cycle z ≠ cycle w := by
  exact ⟨cycle_cover z hz hz1, cycle_cover w hw hw1,
    fun h => hne (cycle_injective h)⟩

/-! Local buyer inequality and its finite aggregation. -/

theorem local_mass_bound (L c g b B z : ℝ)
    (hL : 0 < L) (hc : 0 < c)
    (hsearch : c * (g + b) + z ≤ B)
    (haccept : B ≤ L * b) :
    c * L * g + L * z ≤ (L - c) * B := by
  have h₁ := mul_le_mul_of_nonneg_left hsearch hL.le
  have h₂ := mul_le_mul_of_nonneg_left haccept hc.le
  nlinarith only [h₁, h₂]

structure BuyerSupport (ι : Type) [Fintype ι]
    (G L c : ℝ) where
  good : ι → ℝ
  bad : ι → ℝ
  bill : ι → ℝ
  extra : ι → ℝ
  good_nonneg : ∀ i, 0 ≤ good i
  bad_nonneg : ∀ i, 0 ≤ bad i
  extra_nonneg : ∀ i, 0 ≤ extra i
  massA : G ≤ ∑ i, good i
  searchCost : ∀ i,
    c * (good i + bad i) + extra i ≤ bill i
  acceptOption : ∀ i, bill i ≤ L * bad i

theorem aggregate_bound
    {ι : Type} [Fintype ι] {G L c : ℝ}
    (s : BuyerSupport ι G L c)
    (hL : 0 < L) (hc : 0 < c) :
    c * L * G + L * (∑ i, s.extra i) ≤
      (L - c) * (∑ i, s.bill i) := by
  have hs :
      (∑ i, (c * L * s.good i + L * s.extra i)) ≤
      ∑ i, (L - c) * s.bill i := by
    apply Finset.sum_le_sum
    intro i _
    exact local_mass_bound L c _ _ _ _ hL hc
      (s.searchCost i) (s.acceptOption i)
  simp only [Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  have hg := mul_le_mul_of_nonneg_left s.massA
    (mul_nonneg hc.le hL.le)
  exact (add_le_add_left hg _).trans hs

theorem trap_lower_bound
    {ι : Type} [Fintype ι] {G L c : ℝ}
    (s : BuyerSupport ι G L c)
    (hc : 0 < c) (hLc : c < L) :
    trapCost G L c ≤ ∑ i, s.bill i := by
  have hL : 0 < L := hc.trans hLc
  have ha := aggregate_bound s hL hc
  have hz : 0 ≤ ∑ i, s.extra i :=
    Finset.sum_nonneg (fun i _ => s.extra_nonneg i)
  have hp := mul_nonneg hL.le hz
  unfold trapCost
  rw [div_le_iff₀ (sub_pos.mpr hLc)]
  nlinarith only [ha, hp]

theorem trap_strict_lower_bound
    {ι : Type} [Fintype ι] {G L c : ℝ}
    (s : BuyerSupport ι G L c)
    (hc : 0 < c) (hLc : c < L)
    (hex : ∃ i, 0 < s.extra i) :
    trapCost G L c < ∑ i, s.bill i := by
  have hL : 0 < L := hc.trans hLc
  have ha := aggregate_bound s hL hc
  obtain ⟨j, hj⟩ := hex
  have hz : 0 < ∑ i, s.extra i := by
    apply Finset.sum_pos'
    · exact fun i _ => s.extra_nonneg i
    · exact ⟨j, Finset.mem_univ j, hj⟩
  have hp := mul_pos hL hz
  unfold trapCost
  rw [div_lt_iff₀ (sub_pos.mpr hLc)]
  nlinarith only [ha, hp]

def canonicalSupport : BuyerSupport (Fin 1) (1 / 20) 100 1 where
  good := fun _ => 1 / 20
  bad := fun _ => 1 / 1980
  bill := fun _ => 5 / 99
  extra := fun _ => 0
  good_nonneg := by intro _; norm_num
  bad_nonneg := by intro _; norm_num
  extra_nonneg := by intro _; norm_num
  massA := by norm_num
  searchCost := by intro _; norm_num
  acceptOption := by intro _; norm_num

theorem empty_pool_tie :
    (1 : ℝ) / 2 * (1 - 99 / 100) * 100 =
      trapCost ((1 / 2) * (99 / 100)) 100 1 ∧
    trapCost ((1 / 2) * (99 / 100)) 100 1 = 1 / 2 := by
  norm_num [trapCost]

/-! Local IC / D1 argument. -/

def gainC (β Δ d y : ℝ) : ℝ :=
  Δ + (β - y) * d

def gainD (β Δ V slack y : ℝ) : ℝ :=
  Δ + (β - y) * V - slack

def Admissible (y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1

def DirectIC (β Δ d : ℝ) : Prop :=
  ∀ y, Admissible y → 0 < gainC β Δ d y

def D1Separation (β Δ d V slack : ℝ) : Prop :=
  (∀ y, Admissible y →
    0 ≤ gainD β Δ V slack y →
    0 < gainC β Δ d y) ∧
  (∃ y, Admissible y ∧
    0 < gainC β Δ d y ∧
    gainD β Δ V slack y < 0)

theorem D1_margin (Δ d V : ℝ)
    (hΔ : 0 < Δ) (hd : 0 < d) (hV : d < V) :
    V * (Δ / d - Δ / V) = Δ * (V / d - 1) ∧
    0 < Δ * (V / d - 1) := by
  have hVp : 0 < V := hd.trans hV
  constructor
  · rw [mul_sub, mul_comm V (Δ / V),
        div_mul_cancel₀ _ hVp.ne']
    ring
  · exact mul_pos hΔ (sub_pos.mpr ((one_lt_div hd).mpr hV))

theorem weakD_strictC (β Δ d V slack y : ℝ)
    (hΔ : 0 < Δ) (hd : 0 < d)
    (hV : d < V) (hs : 0 ≤ slack)
    (hw : 0 ≤ gainD β Δ V slack y) :
    0 < gainC β Δ d y := by
  unfold gainC
  unfold gainD at hw
  by_cases h : y ≤ β
  · have hp := mul_nonneg (sub_nonneg.mpr h) hd.le
    linarith
  · have h' : β < y := lt_of_not_ge h
    have hp := mul_pos (sub_pos.mpr h') (sub_pos.mpr hV)
    nlinarith only [hp, hw, hs]

theorem directIC_or_D1 (β Δ d V slack : ℝ)
    (hβ : 0 ≤ β) (_hβ1 : β ≤ 1)
    (hΔ : 0 < Δ) (hd : 0 < d)
    (hV : d < V) (hs : 0 ≤ slack) :
    DirectIC β Δ d ∨ D1Separation β Δ d V slack := by
  by_cases htop : (1 - β) * d < Δ
  · left
    intro y hy
    obtain ⟨_, hy1⟩ := hy
    unfold gainC
    have hp := mul_nonneg (sub_nonneg.mpr hy1) hd.le
    nlinarith only [htop, hp]
  · right
    constructor
    · intro y _ hw
      exact weakD_strictC β Δ d V slack y hΔ hd hV hs hw
    · have hdV : 0 < V + d := by linarith
      let t : ℝ := 2 * Δ / (V + d)
      have ht : 0 < t := by
        unfold t
        exact div_pos (by positivity) hdV
      have he : t * (V + d) = 2 * Δ := by
        unfold t
        exact div_mul_cancel₀ _ hdV.ne'
      have hm := mul_pos ht (sub_pos.mpr hV)
      have htd : t * d < Δ := by
        nlinarith only [he, hm]
      have htV : Δ < t * V := by
        nlinarith only [he, hm]
      have hy : β + t ≤ 1 := by
        by_contra! hb
        have hp := mul_pos (sub_pos.mpr hb) hd
        nlinarith only [hp, htop, htd]
      refine ⟨β + t, ⟨add_nonneg hβ ht.le, hy⟩, ?_, ?_⟩
      · unfold gainC
        nlinarith only [htd]
      · unfold gainD
        nlinarith only [htV, hs]

theorem occupied_leaf_deviation (β Δ d V slack y : ℝ)
    (hβ : 0 ≤ β)
    (hΔ : 0 < Δ) (hd : 0 < d)
    (hV : d < V) (hs : 0 ≤ slack)
    (hy : 0 ≤ y)
    (hoccupied : 0 < y → 0 ≤ gainD β Δ V slack y) :
    0 < gainC β Δ d y := by
  rcases eq_or_lt_of_le hy with he | hp
  · subst y
    unfold gainC
    have hm := mul_nonneg hβ hd.le
    nlinarith only [hm, hΔ]
  · exact weakD_strictC β Δ d V slack y
      hΔ hd hV hs (hoccupied hp)

theorem commitment_gap (G L c c₀ V : ℝ)
    (hG : 0 < G) (hc : 0 < c) (hL : c < L)
    (hV : 0 < V) (h₀ : c₀ < V) :
    trapCost G L c / commitCost G c c₀ V =
      L / ((L - c) * (1 - c₀ / V)) := by
  have ha : 0 < L - c := sub_pos.mpr hL
  have hb : 0 < 1 - c₀ / V :=
    sub_pos.mpr ((div_lt_one hV).mpr h₀)
  have hd : 0 < G * c * (1 - c₀ / V) :=
    mul_pos (mul_pos hG hc) hb
  unfold trapCost commitCost
  rw [div_eq_iff hd.ne', div_mul_eq_mul_div]
  apply (div_eq_div_iff ha.ne' (mul_pos ha hb).ne').mpr
  ring

end T29

/-! ============================================================
    THEOREM 30A
    Identical singleton marginals and independent paired probes.
    ============================================================ -/

namespace T30A

def bernKL (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) +
  (1 - p) * (Real.log (1 - p) - Real.log (1 - q))

theorem KL_self (p : ℝ) : bernKL p p = 0 := by
  simp [bernKL]

def staticMarginal (ε : ℝ) : ℝ := ε

def noiseMarginal (ε : ℝ) : ℝ :=
  ε * (1 - ε) + ε^2

theorem singleton_equal (ε : ℝ) :
    staticMarginal ε = noiseMarginal ε := by
  unfold staticMarginal noiseMarginal
  ring

theorem singleton_KL_zero (ε : ℝ) :
    bernKL (staticMarginal ε) (noiseMarginal ε) = 0 := by
  rw [singleton_equal, KL_self]

def agreement (ε : ℝ) : ℝ :=
  (1 - ε)^2 + ε^2

def independentPairs (ε : ℝ) (k : ℕ) : ℝ :=
  agreement ε ^ k

def sharedReference (ε : ℝ) : ℝ :=
  (1 - ε)^3 + ε^3

theorem agreement_identity (ε : ℝ) :
    agreement ε = 1 - 2 * ε * (1 - ε) := by
  unfold agreement
  ring

theorem pair_distinguishes (ε : ℝ)
    (h₀ : 0 < ε) (h₁ : ε < 1) :
    agreement ε < 1 := by
  rw [agreement_identity]
  have hp := mul_pos h₀ (sub_pos.mpr h₁)
  nlinarith only [hp]

theorem pair_counterexamples :
    agreement (1 / 4) = 5 / 8 ∧
    sharedReference (1 / 4) = 7 / 16 ∧
    independentPairs (1 / 4) 2 = 25 / 64 ∧
    sharedReference (1 / 4) ≠ independentPairs (1 / 4) 2 ∧
    agreement 0 = 1 ∧ agreement 1 = 1 := by
  norm_num [agreement, sharedReference, independentPairs]

theorem positive_filter_shift (C F Δ : ℝ)
    (hF : 0 < F) (hΔ : 0 < Δ) :
    C / Δ < (C + F) / Δ := by
  exact (div_lt_div_iff_of_pos_right hΔ).mpr
    (lt_add_of_pos_right C hF)

def fee (ρ : ℝ) (k : ℕ) : ℝ :=
  2 * (1 + ρ) * (k : ℝ) + 30 * ρ * (5 / 8 : ℝ)^k

def profitable (ρ : ℝ) (N : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 30 + fee ρ k < 2 * (N : ℝ)

theorem fee_half_min (k : ℕ) (hk : 1 ≤ k) :
    759 / 64 ≤ fee (1 / 2) k := by
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num [fee]
  · have hk4 : 4 ≤ k := by omega
    have he : (4 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk4
    have hp : 0 < (5 / 8 : ℝ)^k := by positivity
    unfold fee
    linarith only [he, hp]

theorem fee_half_attained :
    fee (1 / 2) 2 = 759 / 64 := by
  norm_num [fee]

theorem fee_one_min (k : ℕ) (hk : 1 ≤ k) :
    4947 / 256 ≤ fee 1 k := by
  by_cases h : k ≤ 4
  · interval_cases k <;> norm_num [fee]
  · have hk5 : 5 ≤ k := by omega
    have he : (5 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk5
    have hp : 0 < (5 / 8 : ℝ)^k := by positivity
    unfold fee
    linarith only [he, hp]

theorem fee_one_attained :
    fee 1 3 = 4947 / 256 := by
  norm_num [fee]

theorem activation_21 (N : ℕ) :
    profitable (1 / 2) N ↔ 21 ≤ N := by
  constructor
  · rintro ⟨k, hk, h⟩
    have hf := fee_half_min k hk
    by_contra! hn
    have hn20 : N ≤ 20 := by omega
    have he : (N : ℝ) ≤ 20 := by
      exact_mod_cast hn20
    linarith only [h, hf, he]
  · intro hn
    have he : (21 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hn
    refine ⟨2, by norm_num, ?_⟩
    rw [fee_half_attained]
    linarith

theorem activation_25 (N : ℕ) :
    profitable 1 N ↔ 25 ≤ N := by
  constructor
  · rintro ⟨k, hk, h⟩
    have hf := fee_one_min k hk
    by_contra! hn
    have hn24 : N ≤ 24 := by omega
    have he : (N : ℝ) ≤ 24 := by
      exact_mod_cast hn24
    linarith only [h, hf, he]
  · intro hn
    have he : (25 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hn
    refine ⟨3, by norm_num, ?_⟩
    rw [fee_one_attained]
    linarith

theorem canonical_gap :
    (30 : ℝ) / 2 = 15 ∧
    (15 : ℕ) < 21 ∧
    profitable (1 / 2) 21 ∧
    ¬ profitable (1 / 2) 20 ∧
    ¬ profitable 1 21 := by
  rw [activation_21, activation_21, activation_25]
  norm_num

theorem naive_strict_integer (N : ℕ) :
    30 < 2 * N ↔ 16 ≤ N := by
  omega

end T30A

/-! ============================================================
    THEOREM 30B
    Set Cover → binary certification trees.

    U = Fin m.
    f i x = true iff test i contains element x.
    The distinguished state answers false to every test.
    ============================================================ -/

namespace T30B

inductive Tree (I : Type) where
  | leaf (answer : Bool)
  | ask (test : I) (no yes : Tree I)

variable {I : Type} {m : ℕ}

def out (a : I → Bool) : Tree I → Bool
  | .leaf b => b
  | .ask i l r =>
      if a i then out a r else out a l

def depth (a : I → Bool) : Tree I → ℕ
  | .leaf _ => 0
  | .ask i l r =>
      (if a i then depth a r else depth a l) + 1

def zeroAnswer : I → Bool :=
  fun _ => false

def state (f : I → Fin m → Bool) (x : Fin m) : I → Bool :=
  fun i => f i x

def Correct (f : I → Fin m → Bool) (t : Tree I) : Prop :=
  out zeroAnswer t = false ∧
  ∀ x, out (state f x) t = true

def Cover (f : I → Fin m → Bool) (l : List I) : Prop :=
  ∀ x, ∃ i ∈ l, f i x = true

def Feasible (f : I → Fin m → Bool) : Prop :=
  ∀ x, ∃ i, f i x = true

def spine : Tree I → List I
  | .leaf _ => []
  | .ask i l _ => i :: spine l

theorem spine_length (t : Tree I) :
    (spine t).length = depth zeroAnswer t := by
  induction t with
  | leaf _ => rfl
  | ask _ _ _ ihl _ =>
      exact congrArg Nat.succ ihl

theorem miss_spine (t : Tree I) (a : I → Bool)
    (h : ∀ i ∈ spine t, a i = false) :
    out a t = out zeroAnswer t := by
  induction t with
  | leaf _ => rfl
  | ask i l r ihl _ =>
      have hi := h i (by simp [spine])
      have hl : ∀ j ∈ spine l, a j = false := by
        intro j hj
        exact h j (List.mem_cons_of_mem i hj)
      change (if a i then out a r else out a l) =
        out zeroAnswer l
      rw [hi]
      exact ihl hl

theorem extract_cover (f : I → Fin m → Bool) (t : Tree I)
    (ht : Correct f t) :
    Cover f (spine t) := by
  intro x
  by_contra h
  have hm : ∀ i ∈ spine t, state f x i = false := by
    intro i hi
    unfold state
    cases he : f i x with
    | false => rfl
    | true => exact False.elim (h ⟨i, hi, he⟩)
  have he := miss_spine t (state f x) hm
  rw [ht.2 x, ht.1] at he
  contradiction

def chain : List I → Tree I
  | [] => .leaf false
  | i :: l => .ask i (chain l) (.leaf true)

theorem chain_zero (l : List I) :
    out zeroAnswer (chain l) = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem chain_hit (a : I → Bool) (l : List I)
    (h : ∃ i ∈ l, a i = true) :
    out a (chain l) = true := by
  induction l with
  | nil =>
      simp at h
  | cons i l ih =>
      cases he : a i with
      | true =>
          simp [chain, out, he]
      | false =>
          have ht : ∃ j ∈ l, a j = true := by
            obtain ⟨j, hj, ha⟩ := h
            rcases List.mem_cons.mp hj with hji | hjl
            · subst j
              rw [he] at ha
              contradiction
            · exact ⟨j, hjl, ha⟩
          simpa [chain, out, he] using ih ht

theorem chain_correct (f : I → Fin m → Bool) (l : List I)
    (hl : Cover f l) :
    Correct f (chain l) := by
  refine ⟨chain_zero l, ?_⟩
  intro x
  exact chain_hit (state f x) l (hl x)

theorem chain_depth (a : I → Bool) (l : List I) :
    depth a (chain l) ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
      change (if a i then 0 else depth a (chain l)) + 1 ≤
        l.length + 1
      apply Nat.succ_le_succ
      split
      · exact Nat.zero_le _
      · exact ih

theorem cover_of_feasible (f : I → Fin m → Bool)
    (hf : Feasible f) :
    ∃ l : List I, Cover f l ∧ l.length ≤ m := by
  unfold Feasible at hf
  choose pick hpick using hf
  let l := (Finset.univ : Finset (Fin m)).toList.map pick
  refine ⟨l, ?_, ?_⟩
  · intro x
    refine ⟨pick x, ?_, hpick x⟩
    unfold l
    exact List.mem_map.mpr ⟨x, by simp, rfl⟩
  · simp [l]

theorem feasibility_iff_tree (f : I → Fin m → Bool) :
    Feasible f ↔ ∃ t : Tree I, Correct f t := by
  constructor
  · intro hf
    obtain ⟨l, hl, _⟩ := cover_of_feasible f hf
    exact ⟨chain l, chain_correct f l hl⟩
  · rintro ⟨t, ht⟩
    intro x
    obtain ⟨i, _, hi⟩ := extract_cover f t ht x
    exact ⟨i, hi⟩

theorem minimizeNat {α : Type}
    (P : α → Prop) (cost : α → ℕ)
    (hex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → cost a ≤ cost b := by
  have h : ∃ n : ℕ, ∃ a, P a ∧ cost a = n := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨cost a, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec h
  refine ⟨a, ha, ?_⟩
  intro b hb
  rw [he]
  exact Nat.find_min' h ⟨b, hb, rfl⟩

def OptCover (f : I → Fin m → Bool) (l : List I) : Prop :=
  Cover f l ∧ ∀ l', Cover f l' → l.length ≤ l'.length

theorem cover_optimizer (f : I → Fin m → Bool)
    (hf : Feasible f) :
    ∃ l, OptCover f l ∧ l.length ≤ m := by
  obtain ⟨w, hw, hwm⟩ := cover_of_feasible f hf
  obtain ⟨l, hl, hmin⟩ :=
    minimizeNat (Cover f) List.length ⟨w, hw⟩
  exact ⟨l, ⟨hl, hmin⟩, (hmin w hw).trans hwm⟩

def WorstBudget (f : I → Fin m → Bool) (n : ℕ) : Prop :=
  ∃ t : Tree I, Correct f t ∧
    depth zeroAnswer t ≤ n ∧
    ∀ x, depth (state f x) t ≤ n

theorem minimax_reduction (f : I → Fin m → Bool)
    (l : List I) (hl : OptCover f l) :
    IsLeast {n : ℕ | WorstBudget f n} l.length := by
  constructor
  · exact ⟨chain l, chain_correct f l hl.1,
      chain_depth zeroAnswer l,
      fun x => chain_depth (state f x) l⟩
  · rintro n ⟨t, ht, hzero, _⟩
    have h := hl.2 (spine t) (extract_cover f t ht)
    rw [spine_length] at h
    exact h.trans hzero

def delta (m : ℕ) : ℝ :=
  1 / (2 * ((m : ℝ) + 1))

def score (f : I → Fin m → Bool) (t : Tree I) : ℕ :=
  (2 * m + 1) * m * depth zeroAnswer t +
    ∑ x, depth (state f x) t

def expected (f : I → Fin m → Bool) (t : Tree I) : ℝ :=
  if m = 0 then
    (depth zeroAnswer t : ℝ)
  else
    (score f t : ℝ) / (2 * ((m : ℝ) + 1) * (m : ℝ))

theorem expected_distribution (f : I → Fin m → Bool)
    (t : Tree I) (hm : 0 < m) :
    expected f t =
      (1 - delta m) * (depth zeroAnswer t : ℝ) +
      delta m / (m : ℝ) *
        ((∑ x, depth (state f x) t : ℕ) : ℝ) := by
  have hmr : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm
  rw [expected, ite_eq_right hm.ne']
  unfold score delta
  push_cast
  field_simp [hmr.ne']
  ring

theorem delta_bounds (m : ℕ) :
    0 < delta m ∧ delta m < 1 := by
  unfold delta
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity :
      (0 : ℝ) < 2 * ((m : ℝ) + 1))).mpr
    have hm : (0 : ℝ) ≤ m := by positivity
    linarith

def OptExpected (f : I → Fin m → Bool) (t : Tree I) : Prop :=
  Correct f t ∧ ∀ s, Correct f s → expected f t ≤ expected f s

theorem expected_optimizer (f : I → Fin m → Bool)
    (hf : Feasible f) (hm : 0 < m) :
    ∃ t, OptExpected f t := by
  obtain ⟨t, ht, hmin⟩ :=
    minimizeNat (Correct f) (score f)
      ((feasibility_iff_tree f).mp hf)
  refine ⟨t, ht, ?_⟩
  intro s hs
  unfold expected
  simp only [ite_eq_right hm.ne']
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hmin s hs
  · positivity

theorem expected_lower (f : I → Fin m → Bool)
    (l : List I) (hl : OptCover f l)
    (t : Tree I) (ht : Correct f t)
    (hm : 0 < m) :
    (1 - delta m) * (l.length : ℝ) ≤ expected f t := by
  have h := hl.2 (spine t) (extract_cover f t ht)
  rw [spine_length] at h
  have hr : (l.length : ℝ) ≤ (depth zeroAnswer t : ℝ) := by
    exact_mod_cast h
  have hd := delta_bounds m
  rw [expected_distribution f t hm]
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left hr
      (sub_nonneg.mpr hd.2.le)
  · exact mul_nonneg
      (div_nonneg hd.1.le (by positivity))
      (by positivity)

theorem chain_score (f : I → Fin m → Bool) (l : List I) :
    score f (chain l) ≤ 2 * (m + 1) * m * l.length := by
  have hs :
      (∑ x, depth (state f x) (chain l)) ≤
        ∑ _x : Fin m, l.length := by
    apply Finset.sum_le_sum
    intro x _
    exact chain_depth (state f x) l
  have hs' :
      (∑ x, depth (state f x) (chain l)) ≤ m * l.length := by
    simpa using hs
  have hz := Nat.mul_le_mul_left ((2 * m + 1) * m)
    (chain_depth zeroAnswer l)
  unfold score
  calc
    _ ≤ (2 * m + 1) * m * l.length + m * l.length :=
      Nat.add_le_add hz hs'
    _ = _ := by ring

theorem expected_chain_upper (f : I → Fin m → Bool)
    (l : List I) (hm : 0 < m) :
    expected f (chain l) ≤ (l.length : ℝ) := by
  have hmr : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm
  have hp : (0 : ℝ) < 2 * ((m : ℝ) + 1) * m := by
    positivity
  rw [expected, ite_eq_right hm.ne', div_le_iff₀ hp]
  have hs :
      (score f (chain l) : ℝ) ≤
        2 * ((m : ℝ) + 1) * m * (l.length : ℝ) := by
    exact_mod_cast chain_score f l
  linarith only [hs]

theorem expected_reduction (f : I → Fin m → Bool)
    (l : List I) (hl : OptCover f l)
    (t : Tree I) (ht : OptExpected f t)
    (hm : 0 < m) :
    (1 - delta m) * (l.length : ℝ) ≤ expected f t ∧
    expected f t ≤ (l.length : ℝ) := by
  constructor
  · exact expected_lower f l hl t ht.1 hm
  · exact (ht.2 (chain l) (chain_correct f l hl.1)).trans
      (expected_chain_upper f l hm)

theorem recover_integer (m n : ℕ) (x : ℝ)
    (hn : n ≤ m)
    (hlo : (1 - delta m) * (n : ℝ) ≤ x)
    (hhi : x ≤ (n : ℝ)) :
    ⌈x⌉ = (n : ℤ) := by
  have hnm : (n : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hn
  have hgap : delta m * (n : ℝ) < 1 / 2 := by
    unfold delta
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity :
      (0 : ℝ) < 2 * ((m : ℝ) + 1))).mpr
    linarith
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · linarith only [hgap, hlo]
  · exact hhi

theorem expected_rounding (f : I → Fin m → Bool)
    (l : List I) (hl : OptCover f l)
    (hlm : l.length ≤ m)
    (t : Tree I) (ht : OptExpected f t)
    (hm : 0 < m) :
    ⌈expected f t⌉ = (l.length : ℤ) := by
  obtain ⟨hlo, hhi⟩ := expected_reduction f l hl t ht hm
  exact recover_integer m l.length (expected f t) hlm hlo hhi

theorem set_cover_reduction (f : I → Fin m → Bool)
    (hf : Feasible f) (hm : 0 < m) :
    ∃ (l : List I) (t : Tree I),
      OptCover f l ∧
      l.length ≤ m ∧
      IsLeast {n : ℕ | WorstBudget f n} l.length ∧
      OptExpected f t ∧
      (1 - delta m) * (l.length : ℝ) ≤ expected f t ∧
      expected f t ≤ (l.length : ℝ) ∧
      ⌈expected f t⌉ = (l.length : ℤ) := by
  obtain ⟨l, hl, hlm⟩ := cover_optimizer f hf
  obtain ⟨t, ht⟩ := expected_optimizer f hf hm
  obtain ⟨hlo, hhi⟩ := expected_reduction f l hl t ht hm
  exact ⟨l, t, hl, hlm, minimax_reduction f l hl,
    ht, hlo, hhi, expected_rounding f l hl hlm t ht hm⟩

theorem empty_universe (f : I → Fin 0 → Bool) :
    OptCover f [] ∧
    IsLeast {n : ℕ | WorstBudget f n} 0 ∧
    OptExpected f (.leaf false) ∧
    expected f (.leaf false) = 0 := by
  have hc : Cover f [] := by
    intro x
    exact Fin.elim0 x
  have ho : OptCover f [] :=
    ⟨hc, fun _ _ => Nat.zero_le _⟩
  have ht : Correct f (.leaf false) := by
    refine ⟨rfl, ?_⟩
    intro x
    exact Fin.elim0 x
  refine ⟨ho, minimax_reduction f [] ho, ⟨ht, ?_⟩, ?_⟩
  · intro s _
    simp [expected, depth]
  · simp [expected, depth]

def missingThird (i : Fin 2) (x : Fin 3) : Bool :=
  decide (i.val = x.val)

theorem missingThird_infeasible :
    ¬ Feasible missingThird := by
  intro h
  obtain ⟨i, hi⟩ := h 2
  fin_cases i <;> norm_num [missingThird] at hi

theorem missingThird_no_tree :
    ¬ ∃ t : Tree (Fin 2), Correct missingThird t := by
  rw [← feasibility_iff_tree]
  exact missingThird_infeasible

theorem unrestricted_rounding_counterexample :
    ⌈(19 : ℝ) / 5⌉ = (4 : ℤ) ∧ (4 : ℕ) < 5 := by
  constructor
  · rw [Int.ceil_eq_iff]
    norm_num
  · norm_num

end T30B

/-! ============================================================
    CHAPTER 6
    External semantic interface.
    No undocumented implication is introduced.
    ============================================================ -/

namespace Ch6

structure CrisisLevels (Situation : Type) where
  economicallyBeneficial : Situation → Prop
  algorithmicallyAttainable : Situation → Prop
  withinBudget : Situation → Prop

def AllThree {Situation : Type}
    (L : CrisisLevels Situation) (s : Situation) : Prop :=
  L.economicallyBeneficial s ∧
  L.algorithmicallyAttainable s ∧
  L.withinBudget s

end Ch6

/-! ============================================================
    CHAPTER 7
    Full cumulative cost and inter-turn accumulation.
    ============================================================ -/

namespace Ch7

def fullTax (T : ℕ) (D : ℝ) : ℝ :=
  (T : ℝ) * ((T : ℝ) + 1) / 2 * D

def interTax (T : ℕ) (D : ℝ) : ℝ :=
  (T : ℝ) * ((T : ℝ) - 1) / 2 * D

def totalWithPin (T : ℕ) (D pin : ℝ) : ℝ :=
  pin + fullTax T D

theorem inter_sum (T : ℕ) (D : ℝ) :
    (∑ t ∈ Finset.range T, (t : ℝ) * D) = interTax T D := by
  induction T with
  | zero =>
      simp [interTax]
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      unfold interTax
      push_cast
      ring

theorem full_sum (T : ℕ) (D : ℝ) :
    (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * D) =
      fullTax T D := by
  induction T with
  | zero =>
      simp [fullTax]
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      unfold fullTax
      push_cast
      ring

theorem decomposition (T : ℕ) (D : ℝ) :
    fullTax T D = (T : ℝ) * D + interTax T D := by
  unfold fullTax interTax
  ring

theorem one_turn_full (D : ℝ) :
    fullTax 1 D = D := by
  norm_num [fullTax]

theorem one_turn_inter (D : ℝ) :
    interTax 1 D = 0 := by
  norm_num [interTax]

theorem exact_compensation (D pin : ℝ) :
    fullTax 1 D - pin = 0 ↔ pin = D := by
  rw [one_turn_full]
  constructor <;> intro h <;> linarith

theorem zero_growth_quarantine (pin : ℝ) :
    totalWithPin 1 0 pin = pin := by
  rw [totalWithPin, one_turn_full]
  ring

theorem literal_tax_counterexample :
    fullTax 1 (7 / 3) = 7 / 3 ∧
    fullTax 1 (7 / 3) ≠ 0 ∧
    interTax 1 (7 / 3) = 0 ∧
    fullTax 1 (7 / 3) - 4 = -5 / 3 := by
  norm_num [fullTax, interTax]

end Ch7

end ActionSufficiency.Part2

end
