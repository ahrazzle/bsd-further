/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.TestBox
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HasMom
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Moment comparison forcing a positive score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

open TestBox MeasureTheory Gauss

/-- Evaluations against (1,0), (0,1), (1,1). -/
def probe (U : Block) : Fin 3 → ℝ := ![U.a, U.b, U.a + U.b + 2 * U.x]

/-- Dot product after swapping axes. -/
def cross : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 2]]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def delta (μ : Measure X) (ν : Measure Y) (f : X → Duo) (g : Y → Duo) (w : Duo → ℝ) : ℝ :=
  avg ν (fun y => w (g y)) - avg μ (fun x => w (f x))

theorem delta_law
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Duo} {g : Y → Duo} {B : ℝ} (first : ∀ b i, delta μ ν f g (fun d => probe (d b) i) = 0)
    (pure : ∀ b i j, delta μ ν f g (fun d => probe (d b) i * probe (d b) j) = 0)
    (mixed
      : ∀ i j, delta μ ν f g (fun d => probe (d false) i * probe (d true) j) = B * (cross i j) ^ 2)
    : delta μ ν f g quad = -(B / 4096) := by
  let D := delta μ ν f g
  have add (u v : Duo → ℝ) : D (fun d => u d + v d) = D u + D v := by
    simp only [D, delta, avg_add]; ring
  have sub (u v : Duo → ℝ) : D (fun d => u d - v d) = D u - D v := by
    simp only [D, delta, avg_sub]; ring
  have scale (c : ℝ) (u : Duo → ℝ) : D (fun d => c * u d) = c * D u := by
    simp only [D, delta, avg_const_mul, mul_sub]
  have right (c : ℝ) (u : Duo → ℝ) : D (fun d => u d * c) = D u * c := by
    simp only [D, delta, avg_mul_const, sub_mul]
  have const (c : ℝ) : D (fun _ => c) = 0 := by simp only [D, delta, avg_const, sub_self]
  have x (V : Block) :
      V.x = (-1 / 2) * probe V 0 + (-1 / 2) * probe V 1 + (1 / 2) * probe V 2 := by
    simp [probe]; ring
  have l (V : Block) :
      lin V = (7 / 64) * probe V 0 + (-17 / 1024) * probe V 1 + (1 / 64) * probe V 2 := by
    simp [lin, probe]; ring
  have a (V : Block) : V.a = probe V 0 := rfl
  have b (V : Block) : V.b = probe V 1 := rfl
  have swap (V : Block) (i) (c y : ℝ) : probe V i * (c * y) = c * (probe V i * y) :=
    mul_left_comm ..
  change D quad = _
  unfold quad
  simp only [Pi.add_apply, base, Block.add_a, Block.add_b, l, Block.det, x]
  simp only [a, b, sq, add_mul, mul_add, mul_assoc, swap, sub, add, scale, right, const]
  unfold D
  simp only [first, pure, mixed]
  simp [cross]
  ring

structure Bounded (μ : Measure X) (f : X → Duo) (m : ℝ) : Prop where
  fuel_int : Integrable (fun x => fuel (f x)) μ
  quad_int : Integrable (fun x => quad (f x)) μ
  fuel_le : avg μ (fun x => fuel (f x)) ≤ 6 * m

variable {μ : Measure X} {ν : Measure Y} {f : X → Duo} {g : Y → Duo} {m : ℝ}
private theorem avg_le'
    {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (le : ∀ᵐ x ∂μ, u x ≤ v x)
    : avg μ u ≤ avg μ v := by
  rw [avg_eq hu, avg_eq hv]
  exact integral_mono_ae hu hv le

def observed (f : X → Duo) (K : X → Duo → ℝ) (x : X) : ℝ := K x (base + f x)

structure Sample (μ : Measure X) (f : X → Duo) (m : ℝ) (K : X → Duo → ℝ) : Prop where
  bounds : Bounded μ f m
  law (x) : KLaw (K x)
  integrable : Integrable (observed f K) μ

variable {K : X → Duo → ℝ} {H : Y → Duo → ℝ}

theorem Sample.lower (h : Sample μ f m K) (exactK : ∀ x (u : Duo), u.Small 5 → K x u = u.model)
    : avg μ (fun x => quad (f x)) ≤ avg μ (observed f K) + C * (6 * m) := by
  calc
    _ ≤ avg μ (fun x => observed f K x + C * fuel (f x)) :=
      avg_le' h.bounds.quad_int (h.integrable.add (h.bounds.fuel_int.const_mul C))
        (.of_forall fun x => lane_lower (h.law x) (exactK x) (f x))
    _ ≤ _ := by
      rw [avg_add, avg_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bounds.fuel_le C_pos.le)

theorem Sample.upper
    (h : Sample μ f m K)
    {p : X → ℝ}
    (ip : Integrable p μ) (small : ∀ᵐ x ∂μ, 0 ≤ p x ∧ ∀ e, K x (test e) - (test e).model ≤ p x)
    : avg μ (observed f K) ≤ avg μ (fun x => quad (f x)) + avg μ p + C * (6 * m) := by
  calc
    _ ≤ avg μ (fun x => quad (f x) + p x + C * fuel (f x)) :=
      avg_le' h.integrable ((h.bounds.quad_int.add ip).add (h.bounds.fuel_int.const_mul C))
        (small.mono fun x h' => step_bound (h.law x) h'.1 h'.2 (f x))
    _ ≤ _ := by
      rw [avg_add, avg_add, avg_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bounds.fuel_le C_pos.le)

theorem positive [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε price β B : ℝ} (he : 0 < ε) (hp : 0 < price)
    (margin : ε + price * β + C * (12 * m) < B / 4096)
    (shift : delta μ ν f g quad = -(B / 4096))
    (lane : Sample μ f m K) (step : Sample ν g m H)
    (exactK : ∀ x (u : Duo), u.Small 5 → K x u = u.model)
    (compare : avg μ (observed f K) ≤ avg ν (observed g H))
    {cost : Y → ℝ} (ic : Integrable cost ν) (cheap : avg ν cost ≤ β) (nn : ∀ᵐ y ∂ν, 0 ≤ cost y)
    {P : Y → Prop} (ae : ∀ᵐ y ∂ν, P y)
    : ∃ e y, P y ∧ ε ≤ (H y (test e) - (test e).model) - price * cost y := by
  by_contra! bad
  have upper :=
    step.upper ((integrable_const ε).add (ic.const_mul price)) (by
      refine (ae.and nn).mono fun y hy => ?_
      change 0 ≤ ε + price * cost y ∧ ∀ e, H y (test e) - (test e).model ≤ ε + price * cost y
      exact
        ⟨add_nonneg he.le (mul_nonneg hp.le hy.2), fun e => sub_le_iff_le_add.mp (bad e y hy.1).le⟩)
  simp only [Pi.add_def, avg_add, avg_const_mul, avg_const] at upper
  unfold delta at shift
  linarith only [shift, lane.lower exactK, compare, upper, margin,
    mul_le_mul_of_nonneg_left cheap hp.le]

theorem choose_scale {β : ℝ} (hβ : 0 < β) (M : ℝ)
    : ∃ (n : ℕ),
      0 < (n : ℝ)
        ∧ ∃ price > (0 : ℝ), ∃ ε > (0 : ℝ),
          ε + price * β + C * (12 * (((n : ℝ)⁻¹) ^ 3 * M)) < (((n : ℝ)⁻¹) ^ 2 * β) / 4096 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((8192 * C * 12 * M) / β))
  have p := (le_max_left ..).trans_lt hn
  have r := (div_lt_iff₀ hβ).mp ((le_max_right ..).trans_lt hn)
  have t := inv_pos.mpr p
  have q : 0 < ((n : ℝ)⁻¹) ^ 2 / 16384 := div_pos (pow_pos t _) (by norm_num)
  refine ⟨n, p, _, q, _, mul_pos q hβ, ?_⟩
  have h := mul_lt_mul_of_pos_left r (pow_pos t 3)
  rw [← mul_assoc _ (n : ℝ) β, pow_succ, mul_assoc _ _ (n : ℝ), inv_mul_cancel₀ p.ne', mul_one] at h
  linarith only [h]

end OAI.NumberTheory.BSD.RADCOM.C05.Four
