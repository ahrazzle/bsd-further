/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Param

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open OAI.NumberTheory.ShaFiniteness Real Set Filter

variable (p : Param)

/-- Horizontal marker width. -/
def A : ℝ := p.A0

/-- Upper cone-test threshold. -/
def gate : ℝ := p.P ^ (-0.2 : ℝ)

/-- Grid sector depth at marker width w. -/
def grain (w : ℝ) : ℝ := w / (p.D : ℝ)^2

/-- Total grid sector depth on the horizontal side. -/
def baseD : ℝ := p.d * grain p (A p)

/-- Score range height. -/
def height (w : ℝ) : ℝ := p.P * p.d * grain p w

/-- Relative width loss. -/
def loss (w c : ℝ) : ℝ := p.d * A p * c / w

/-- Cone-test increment corresponding to one age step. -/
def tick (n : ℕ) : ℝ := 2 / p.P / n

/-- Total vertical mesh rounding allowance. -/
def bump (w : ℝ) (m : ℕ) : ℝ := p.d * (grain p w / m)

/-- Vertical width works for weight c. -/
structure Wide (w c H : ℝ) : Prop where
  pos : 0 < w
  weight : 0 < c
  width : 1e8 * (p.d : ℝ)^2 * A p * c ≤ w
  ok : 20 * loss p w c ≤ c / (height p w + H)

/-- Meshes also work. -/
structure Fine (w c H : ℝ) (n m : ℕ) : Prop extends Wide p w c H where
  steps : 0 < n
  bins : 0 < m
  age : 1 / (n : ℝ) ≤ loss p w c
  mesh : bump p w m ≤ c * tick p n / 100

/-- Any threshold in range (chosen later). -/
def ZoneOK (e : ℝ) : Prop := e ∈ Icc (gate p / 2) (gate p)

lemma A_pos : 0 < A p := Nat.cast_pos.mpr p.A0_pos

lemma gate_pos : 0 < gate p := Real.rpow_pos_of_pos p.P_pos _

/-! ### Size bounds

We write every parameter as a power of `P = X ^ 100`: `d = P ^ 100`, `A = P ^ C` and
`D = P ^ B`, with `C = 2 * 10 ^ 7` and `B = 2 * 10 ^ 8`. A constant factor up to `10 ^ 6`
is absorbed by one extra power of `P` (`Param.mul_P_pow_le`). -/

/-- `A = P ^ C`. -/
lemma A_eq : A p = p.P ^ Param.C := p.A0_real

/-- `d = P ^ 100`. -/
lemma d_eq_P : (p.d : ℝ) = p.P ^ 100 := by rw [p.d_real, Param.P, ← pow_mul]

/-- `D = P ^ B`. -/
lemma D_eq_P : (p.D : ℝ) = p.P ^ Param.B := by rw [p.D_real, Param.P, ← pow_mul]

lemma one_le_d : (1 : ℝ) ≤ p.d := Nat.one_le_cast.mpr p.d_pos

lemma D_cast_pos : (0 : ℝ) < p.D := Nat.cast_pos.mpr p.D_pos

/-- `2 ^ 11 = 2048 ≤ 2 ^ t = X`, since `t ≥ 10 ^ 100 ≥ 11`. -/
lemma two_pow_11_le_X : 2048 ≤ p.X := by
  rw [p.X_eq]
  exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (le_trans (by norm_num) p.t_ge : 11 ≤ p.t))

/-- `gate = P ^ (-0.2) = X ^ (-20)`. -/
lemma gate_eq : gate p = 1 / p.X ^ 20 := by
  rw [gate, Param.P, ← Real.rpow_natCast, ← Real.rpow_mul p.X_pos.le,
    show ((100 : ℕ) : ℝ) * (-0.2) = -((20 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg p.X_pos.le, Real.rpow_natCast, one_div]

/-- `gate = P ^ (-0.2) ≤ P ^ 0 = 1`. -/
lemma gate_le_one : gate p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos p.one_lt_P.le (by norm_num)

/-- `1 / P = P ^ (-1) ≤ P ^ (-0.2) = gate`. -/
lemma inv_P_le_gate : 1 / p.P ≤ gate p := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le p.one_lt_P.le (by norm_num)

/-- `gate ≤ 1 ≤ P ^ C / 10 ^ 6`, since `10 ^ 6 * P ^ 0 ≤ P ^ C`. -/
lemma gate_small : gate p ≤ A p / 1e6 := by
  have h : (1000000 : ℝ) * p.P ^ 0 ≤ p.P ^ Param.C :=
    p.mul_P_pow_le le_rfl (by norm_num [Param.C])
  rw [A_eq, le_div_iff₀ (by norm_num)]
  nlinarith [gate_le_one p]

/-- `baseD = d * A / D ^ 2 ≤ 1 / (1000 * P) ≤ gate / 1000`, using
`1000 * P ^ (100 + C + 1) ≤ P ^ (2 * B)`. -/
lemma base_small : baseD p ≤ gate p / 1000 := by
  have h : (1000 : ℝ) * p.P ^ (100 + Param.C + 1) ≤ p.P ^ (2 * Param.B) :=
    p.mul_P_pow_le (by norm_num) (by norm_num [Param.C, Param.B])
  have hP := p.P_pos
  have hD : 0 < (p.D : ℝ) ^ 2 := pow_pos (D_cast_pos p) 2
  calc baseD p = p.d * A p / (p.D : ℝ) ^ 2 := by rw [baseD, grain]; ring
    _ ≤ 1 / p.P / 1000 := by
        rw [div_div, div_le_div_iff₀ hD (mul_pos hP (by norm_num)), one_mul, d_eq_P, A_eq,
          D_eq_P]
        calc p.P ^ 100 * p.P ^ Param.C * (p.P * 1000) = 1000 * p.P ^ (100 + Param.C + 1) := by
              ring
          _ ≤ p.P ^ (2 * Param.B) := h
          _ = (p.P ^ Param.B) ^ 2 := by ring
    _ ≤ gate p / 1000 := by gcongr; exact inv_P_le_gate p

/-- `P ^ (-0.1) = 1 / X ^ 10 ≤ 1 / L ^ 5`, since `L = 100 * log X ≤ 100 * X` and
`(100 * X) ^ 5 = 100 ^ 5 * X ^ 5 ≤ X ^ 10` for `X ≥ 100`. -/
lemma err : p.P ^ (-0.1 : ℝ) ≤ 1 / p.L ^ 5 := by
  have hX := p.X_pos
  have hX100 : 100 ≤ p.X := le_trans (by norm_num) (two_pow_11_le_X p)
  have hP : p.P ^ (-0.1 : ℝ) = 1 / p.X ^ 10 := by
    rw [Param.P, ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show ((100 : ℕ) : ℝ) * (-0.1) = -((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hX.le, Real.rpow_natCast, one_div]
  have hL : p.L ≤ 100 * p.X := by
    rw [Param.L, Param.h]
    linarith [Real.log_le_sub_one_of_pos hX]
  have hL5 : p.L ^ 5 ≤ p.X ^ 10 :=
    calc p.L ^ 5 ≤ (100 * p.X) ^ 5 := pow_le_pow_left₀ p.L_pos.le hL 5
      _ = 100 ^ 5 * p.X ^ 5 := by ring
      _ ≤ p.X ^ 5 * p.X ^ 5 := by gcongr
      _ = p.X ^ 10 := by ring
  rw [hP]
  exact one_div_le_one_div_of_le (pow_pos p.L_pos 5) hL5

lemma grain_pos {w : ℝ} (hw : 0 < w) : 0 < grain p w := div_pos hw (pow_pos (D_cast_pos p) 2)

/-- `grain w = w / D ^ 2 ≤ w / 1000`, since `D ^ 2 ≥ D ≥ X ≥ 1000`. -/
lemma grain_small {w : ℝ} (hw : 0 < w) : grain p w ≤ w / 1000 := by
  have hX : (1000 : ℝ) ≤ p.D := by
    rw [p.D_real]
    exact le_trans (le_trans (by norm_num) (two_pow_11_le_X p))
      (le_self_pow₀ p.one_lt_X.le (by norm_num [Param.B]))
  have hD : (1000 : ℝ) ≤ (p.D : ℝ) ^ 2 :=
    hX.trans (le_self_pow₀ (by linarith) (by norm_num))
  exact div_le_div_of_nonneg_left hw.le (by norm_num) hD

lemma height_pos {w : ℝ} (hw : 0 < w) : 0 < height p w :=
  mul_pos (mul_pos p.P_pos (Nat.cast_pos.mpr p.d_pos)) (grain_pos p hw)

lemma tick_pos {n : ℕ} (hn : 0 < n) : 0 < tick p n :=
  div_pos (div_pos two_pos p.P_pos) (Nat.cast_pos.mpr hn)

/-- `2 / P = 2 / X ^ 100 ≤ 1 / (1000 * X ^ 20) = gate / 1000`, since
`2000 * X ^ 20 ≤ X ^ 21 ≤ X ^ 100` for `X ≥ 2000`. -/
lemma whole_small : 2 / p.P ≤ gate p / 1000 := by
  have hX := p.X_pos
  have h : 2000 * p.X ^ 20 ≤ p.X ^ 100 :=
    calc 2000 * p.X ^ 20 ≤ p.X * p.X ^ 20 := by
          gcongr; exact le_trans (by norm_num) (two_pow_11_le_X p)
      _ = p.X ^ 21 := by ring
      _ ≤ p.X ^ 100 := pow_le_pow_right₀ p.one_lt_X.le (by norm_num)
  rw [gate_eq, Param.P, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `tick n = 2 / P / n ≤ 2 / P ≤ gate / 1000` for `n ≥ 1`. -/
lemma tick_small {n : ℕ} (hn : 0 < n) : tick p n ≤ gate p / 1000 :=
  (div_le_self (div_pos two_pos p.P_pos).le (Nat.one_le_cast.mpr hn)).trans (whole_small p)

/-- `40 * d ^ 2 * A * P = 40 * P ^ (200 + C + 1) ≤ P ^ (2 * B) = D ^ 2`. -/
lemma height_coef : 40 * (p.d : ℝ) ^ 2 * A p * p.P ≤ (p.D : ℝ) ^ 2 := by
  have h : (40 : ℝ) * p.P ^ (200 + Param.C + 1) ≤ p.P ^ (2 * Param.B) :=
    p.mul_P_pow_le (by norm_num) (by norm_num [Param.C, Param.B])
  rw [d_eq_P, A_eq, D_eq_P]
  calc 40 * (p.P ^ 100) ^ 2 * p.P ^ Param.C * p.P = 40 * p.P ^ (200 + Param.C + 1) := by ring
    _ ≤ p.P ^ (2 * Param.B) := h
    _ = (p.P ^ Param.B) ^ 2 := by ring

/-- With `20 * d * A * height w ≤ w / 2` (from `height_coef`) and
`20 * d * A * H ≤ w / 5`, we get `20 * loss w c * (height w + H) ≤ c * (w / 2 + w / 5) ≤ c`. -/
lemma wide {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    ∀ᶠ w in atTop, Wide p w c H := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (1e8 * (p.d : ℝ)^2 * A p * c),
    eventually_ge_atTop (100 * p.d * A p * H)] with w hw width bound
  refine ⟨hw, hc, width, ?_⟩
  have hd := Nat.cast_pos (α := ℝ) |>.mpr p.d_pos
  have hA := A_pos p
  have hD : 0 < (p.D : ℝ) ^ 2 := pow_pos (D_cast_pos p) 2
  have hh : 20 * p.d * A p * height p w ≤ w / 2 := by
    have := height_coef p
    rw [height, grain, show (20 : ℝ) * p.d * A p * (p.P * p.d * (w / (p.D : ℝ) ^ 2)) =
      w * (40 * (p.d : ℝ) ^ 2 * A p * p.P) / (p.D : ℝ) ^ 2 / 2 by ring]
    gcongr
    rw [div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left this hw.le
  have hpos : 0 < height p w + H := add_pos (height_pos p hw) hH
  rw [le_div_iff₀ hpos]
  calc 20 * loss p w c * (height p w + H)
        = c / w * (20 * p.d * A p * height p w + 20 * p.d * A p * H) := by rw [loss]; ring
    _ ≤ c / w * (w / 2 + w / 5) := by gcongr; linarith
    _ = c * (7 / 10) := by field_simp; ring
    _ ≤ c := by linarith

variable {p} {w c H e : ℝ} {n m : ℕ}

lemma Wide.loss_pos (h : Wide p w c H) : 0 < loss p w c :=
  div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr p.d_pos) (A_pos p)) h.weight) h.pos

/-- `d * A * c ≤ d ^ 2 * A * c`, since `d ≥ 1`. -/
lemma Wide.dAc_le (h : Wide p w c H) : (p.d : ℝ) * A p * c ≤ (p.d : ℝ) ^ 2 * A p * c := by
  have hAc : 0 ≤ (p.d : ℝ) * A p * c :=
    (mul_pos (mul_pos (Nat.cast_pos.mpr p.d_pos) (A_pos p)) h.weight).le
  calc (p.d : ℝ) * A p * c = 1 * ((p.d : ℝ) * A p * c) := (one_mul _).symm
    _ ≤ p.d * ((p.d : ℝ) * A p * c) := mul_le_mul_of_nonneg_right (one_le_d p) hAc
    _ = (p.d : ℝ) ^ 2 * A p * c := by ring

/-- `loss w c = d * A * c / w ≤ 1 / 100`, since
`100 * d * A * c ≤ 10 ^ 8 * d ^ 2 * A * c ≤ w`. -/
lemma Wide.loss_le (h : Wide p w c H) : loss p w c ≤ 1/100 := by
  rw [loss, div_le_iff₀ h.pos]
  have := h.dAc_le
  have hAc : 0 ≤ (p.d : ℝ) * A p * c :=
    (mul_pos (mul_pos (Nat.cast_pos.mpr p.d_pos) (A_pos p)) h.weight).le
  linarith [h.width]

/-- `A * c ≤ d * A * c ≤ d ^ 2 * A * c ≤ 10 ^ 8 * d ^ 2 * A * c ≤ w`. -/
lemma Wide.aw (h : Wide p w c H) : A p * c ≤ w := by
  have hAc : 0 ≤ A p * c := (mul_pos (A_pos p) h.weight).le
  have h1 : A p * c ≤ p.d * (A p * c) := le_mul_of_one_le_left hAc (one_le_d p)
  linarith [h.dAc_le, h.width]

/-- For `n ≥ 2 / loss` we have `1 / n ≤ loss / 2 ≤ loss`; for
`m ≥ 1000 * d * grain w / (c * tick n)` we have
`bump w m = d * grain w / m ≤ c * tick n / 1000 ≤ c * tick n / 100`. -/
lemma Wide.fine (h : Wide p w c H) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, Fine p w c H n m := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / loss p w c))]
    with n hn hnl
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1000 * p.d * grain p w / (c * tick p n)))]
    with m hm hmb
  have hl := h.loss_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hct : 0 < c * tick p n := mul_pos h.weight (tick_pos p hn)
  have hdg : 0 < (p.d : ℝ) * grain p w := mul_pos (Nat.cast_pos.mpr p.d_pos) (grain_pos p h.pos)
  rw [div_le_iff₀ hl] at hnl
  rw [div_le_iff₀ hct] at hmb
  refine ⟨h, hn, hm, ?_, ?_⟩
  · rw [div_le_iff₀ hn']
    nlinarith
  · rw [bump, mul_div_assoc', div_le_div_iff₀ hm' (by norm_num)]
    linarith

lemma fines (p : Param) (s : Finset ℝ) (hs : ∀ c ∈ s, 0 < c) (hH : 0 < H) :
    ∀ᶠ w in atTop, ∃ n m, ∀ c ∈ s, Fine p w c H n m := by
  have aux : ∀ᶠ w in atTop, ∀ c ∈ s, Wide p w c H :=
    (eventually_all_finset s).mpr (fun c hc => wide p (hs c hc) hH)
  filter_upwards [aux] with w hw
  have aux : ∀ᶠ n in atTop, ∀ c ∈ s, ∀ᶠ m in atTop, Fine p w c H n m :=
    (eventually_all_finset s).mpr (fun c hc => (hw c hc).fine)
  obtain ⟨n, hn⟩ := aux.exists
  have aux : ∀ᶠ m in atTop, ∀ c ∈ s, Fine p w c H n m :=
    (eventually_all_finset s).mpr hn
  exact ⟨n, aux.exists⟩

lemma ZoneOK.pos (he : ZoneOK p e) : 0 < e := lt_of_lt_of_le (half_pos (gate_pos p)) he.1

variable (p)

/-- Horizontal depth for lifting from an age prefix at step j. -/
def pass (n : ℕ) (e : ℝ) (j : ℕ) : ℝ :=
  e - (j+2) * tick p n

/-- Horizontal depth for the converse rank bound at age step j. -/
def over (n : ℕ) (e : ℝ) (j : ℕ) : ℝ :=
  e - (j:ℝ) * tick p n + tick p n

lemma over_anti (hn : 0 < n) : Antitone (over p n e) := by
  intro i j h
  unfold over
  have := tick_pos p hn
  gcongr

lemma pass_ok (he : ZoneOK p e) {j : ℕ} (hj : j < n) :
    pass p n e j ∈ Icc (baseD p) (gate p) := by
  have hn : 0 < n := by omega
  have ht := tick_pos p hn
  constructor
  · have : (j:ℝ) * tick p n ≤ gate p / 1000 := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr hj.le) ht.le) ?_
      rw [tick, mul_div_cancel₀ _ (by positivity)]
      exact whole_small p
    unfold pass
    linarith [tick_small p hn, he.1, base_small p]
  · exact (sub_le_self _ (by positivity)).trans he.2

lemma over_shift (j : ℕ) : over p n e (j+3) = pass p n e j := by
  unfold over pass
  push_cast
  ring

open scoped BigOperators

lemma over_le (n : ℕ) (e : ℝ) (f : ℝ → ℝ) (hf : ∀ t, f t ∈ Icc 0 1) :
    (𝔼 j : Fin n, f (over p n e j)) ≤
      (𝔼 j : Fin n, f (pass p n e j)) + 3/n := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun j => f (over p n e j)),
      Fin.sum_univ_eq_sum_range (fun j => f (pass p n e j))]
  calc
    _ ≤ ∑ j ∈ Finset.range (3+n), f (over p n e j) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun j _ _ => (hf _).1)
    _ ≤ _ := by
      rw [Finset.sum_range_add, add_comm]
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
      · rw [Nat.add_comm, over_shift]
      · exact (Finset.sum_le_sum fun j _ => (hf _).2).trans (by simp)

/-- Slightly enlarged vertical depth pool. -/
def slack (w c : ℝ) : ℝ := w + 2 * c * A p

/-- Fraction ratio from using slack vertical depth. -/
def stretch (w c : ℝ) : ℝ := (slack p w c / w)^p.d

variable {p}

lemma Wide.slack_pos (h : Wide p w c H) : 0 < slack p w c :=
  add_pos h.pos (mul_pos (mul_pos (by norm_num) h.weight) (A_pos p))

lemma Wide.stretch_le (h : Wide p w c H) :
    stretch p w c ≤ 1 + 3 * loss p w c := by
  have hratio : slack p w c / w ≤ exp (2*c*A p / w) := by
    rw [slack, add_div, div_self h.pos.ne', add_comm]
    exact add_one_le_exp _
  have hl := h.loss_pos
  have hh := h.loss_le
  refine (pow_le_pow_left₀ (div_pos h.slack_pos h.pos).le hratio p.d).trans ?_
  rw [← Real.exp_nat_mul,
    show (p.d : ℝ) * (2*c*A p/w) = 2 * loss p w c by unfold loss; ring]
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * loss p w c)]
  nlinarith

lemma Fine.ratio (h : Fine p w c H n m) (e : ℝ)
    (f : ℝ → ℝ) (hf : ∀ t, f t ∈ Icc 0 1) :
    stretch p w c * (𝔼 j : Fin n, f (over p n e j)) ≤
      (𝔼 j : Fin n, f (pass p n e j)) + c / (height p w + H) := by
  refine (mul_le_mul_of_nonneg_right h.stretch_le
    (Finset.expect_nonneg fun j _ => (hf _).1)).trans ?_
  rw [add_mul, one_mul]
  have : NeZero n := ⟨h.steps.ne'⟩
  refine (add_le_add (over_le p n e f hf) (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun j _ => (hf _).2)
    (by linarith [h.loss_pos]))).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans ?_ h.ok)
  rw [show (3:ℝ)/n = 3 * (1/n) by ring]
  linarith [h.age, h.loss_pos]

variable (p)

/-- Logarithmic parameter in amplified cost. -/
def powCount : ℕ := (100 * Param.B) * p.t

/-- With `gate ≥ 1 / P` this follows from
`10 ^ 10 * d ^ 3 * A * P = 10 ^ 10 * P ^ (300 + C + 1) ≤ P ^ (300 + C + 2) ≤ P ^ B = D`,
where `10 ^ 10 ≤ 2 ^ 40 ≤ P`. -/
lemma powers : 1e10 * (p.d : ℝ)^3 * A p ≤ 2 ^ powCount p * gate p := by
  have : (p.D : ℝ) = 2 ^ powCount p := by
    rw [p.D_dyadic, powCount]; push_cast; rfl
  rw [← this]
  have hP := p.P_pos
  have hc : (1e10 : ℝ) ≤ p.P := le_trans (by norm_num) (p.two_pow_le_P (k := 40) (by norm_num))
  have h : (1e10 : ℝ) * p.P ^ (300 + Param.C) * p.P ≤ p.P ^ Param.B :=
    calc (1e10 : ℝ) * p.P ^ (300 + Param.C) * p.P ≤ p.P * p.P ^ (300 + Param.C) * p.P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hP.le _)) hP.le
      _ = p.P ^ (300 + Param.C + 2) := by ring
      _ ≤ p.P ^ Param.B := pow_le_pow_right₀ p.one_lt_P.le (by norm_num [Param.C, Param.B])
  calc 1e10 * (p.d : ℝ) ^ 3 * A p = 1e10 * p.P ^ (300 + Param.C) * p.P * (1 / p.P) := by
        rw [d_eq_P, A_eq, mul_assoc _ p.P, mul_one_div_cancel hP.ne', mul_one]; ring
    _ ≤ p.P ^ Param.B * gate p :=
        mul_le_mul h (inv_P_le_gate p) (one_div_pos.mpr hP).le (pow_nonneg hP.le _)
    _ = p.D * gate p := by rw [D_eq_P]

/-- With `s = powCount + 1 = 100 * B * t + 1 ≤ 2 ^ 35 * X` (as `t < 2 ^ t = X`) and
`10 / P + gate ≤ 11 / X ^ 20`, the bracket is at most `3 + 11 * 2 ^ 70 / X ^ 18 ≤ 6`;
then `C * 6 ≤ 6 * t ≤ 100 * t * log 2 = L`. -/
lemma amplified {C : ℝ} (h : C ≤ (p.t : ℝ)) :
    C * (3 + (10/p.P + gate p) * (powCount p + 1 : ℝ)^2) ≤ p.L := by
  have hX := p.X_pos
  have hX1 := p.one_lt_X
  have ht : (p.t : ℝ) < p.X := by rw [p.X_eq]; exact_mod_cast Nat.lt_two_pow_self
  have ht1 : (1 : ℝ) ≤ p.t := by exact_mod_cast (le_trans (by norm_num) p.t_ge : 1 ≤ p.t)
  have hs : (powCount p + 1 : ℝ) ≤ 2 ^ 35 * p.X := by
    rw [powCount]
    push_cast
    norm_num [Param.B]
    linarith
  have hg : 10 / p.P + gate p ≤ 11 / p.X ^ 20 := by
    rw [gate_eq, Param.P]
    calc 10 / p.X ^ 100 + 1 / p.X ^ 20 ≤ 10 / p.X ^ 20 + 1 / p.X ^ 20 := by
          gcongr
          · exact hX1.le
          · norm_num
      _ = 11 / p.X ^ 20 := by ring
  have hF : (10 / p.P + gate p) * (powCount p + 1 : ℝ) ^ 2 ≤ 3 := by
    have h18 : (2048 : ℝ) ^ 18 ≤ p.X ^ 18 := pow_le_pow_left₀ (by norm_num) (two_pow_11_le_X p) 18
    calc (10 / p.P + gate p) * (powCount p + 1 : ℝ) ^ 2
          ≤ 11 / p.X ^ 20 * (2 ^ 35 * p.X) ^ 2 := by
            gcongr
      _ = 11 * 2 ^ 70 / p.X ^ 18 := by field_simp
      _ ≤ 3 := by
            rw [div_le_iff₀ (by positivity)]
            norm_num at h18 ⊢
            linarith
  have hL : 6 * (p.t : ℝ) ≤ p.L := by
    rw [Param.L, Param.h, p.X_eq, Real.log_pow]
    have h2 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      norm_num at this ⊢
      linarith
    nlinarith
  have hF0 : 0 ≤ 3 + (10 / p.P + gate p) * (powCount p + 1 : ℝ) ^ 2 :=
    add_nonneg (by norm_num) (mul_nonneg
      (add_nonneg (div_pos (by norm_num) p.P_pos).le (gate_pos p).le) (by positivity))
  calc C * (3 + (10 / p.P + gate p) * (powCount p + 1 : ℝ) ^ 2)
        ≤ p.t * (3 + (10 / p.P + gate p) * (powCount p + 1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h hF0
    _ ≤ p.t * 6 := by gcongr; linarith
    _ ≤ p.L := by linarith

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
