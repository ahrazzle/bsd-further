/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Path
import OAI.NumberTheory.HeckeWeil.G.Box

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment

open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped Topology

variable {F : Frame} {X Y : F → Plate}
variable {D : ∀ A, Desk (X A) (Y A)}
variable {W : Web F} [Lat W] {pt : ∀ ⦃A⦄, X A → W A}
variable {t : Double X} {A : F} {x a : X A}

namespace Suitable

variable (h : Suitable D t pt)
include h

/-! ## Upper bound via auxiliary comparison -/

omit h in
/-- Minkowski's inequality in the plane, for the vectors `(d₁, d₂)` and `(√2 e, √2 e)`. -/
private lemma minkowski {d d₁ d₂ e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (q : d₁ ^ 2 + d₂ ^ 2 ≤ 4 * d ^ 2) :
    (d₁ + √2 * e) ^ 2 + (d₂ + √2 * e) ^ 2 ≤ 4 * (d + e) ^ 2 := by
  have two : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have sum : d₁ + d₂ ≤ 2 * √2 * d := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    linear_combination 2 * q + sq_nonneg (d₁ - d₂) - 4 * d ^ 2 * two
  have cross := mul_le_mul_of_nonneg_left sum (show 0 ≤ 2 * √2 * e by positivity)
  linear_combination q + cross + (4 * d * e + 2 * e ^ 2) * two

/-- Each doubling divides the additive error in the auxiliary distance by `√2`. -/
private lemma cube_le {K : ℝ} (hK : 0 ≤ K) {d} (k : Auxiliary D t d)
    (initial : ∀ ⦃B⦄ ⦃b c : X B⦄, (D B).Gen b → (D B).Gen c →
      (D B).rawHalf b c ≤ (d b c + K) ^ 2 / 2)
    (hx : (D A).Gen x) (ha : (D A).Gen a) (n : ℕ) :
    cube D t n x a ≤ (d x a + K / √2 ^ n) ^ 2 / 2 := by
  induction n generalizing A x a with
  | zero => simpa [cube] using initial hx ha
  | succ n ih =>
    have error : K / √2 ^ n = √2 * (K / √2 ^ (n + 1)) := by
      rw [pow_succ]
      field_simp
    rw [error] at ih
    have step := minkowski (k.nonneg hx ha)
      (show 0 ≤ K / √2 ^ (n + 1) by positivity) (k.quad hx ha)
    rw [cube]
    linear_combination
      ih (h.double hx hx) (h.double ha ha) / 4 +
      ih (h.double hx ha) (h.double ha hx) / 4 + step / 8

private lemma upper_aux {d} (k : Auxiliary D t d)
    (hx : (D A).Gen x) (ha : (D A).Gen a)
    {z : ℝ} (hz : d x a ^ 2 / 2 < z) :
    ∀ᶠ n in atTop, cube D t n x a < z := by
  obtain ⟨K, hK, b⟩ := k.bound
  have error : Tendsto (fun n : ℕ => K / √2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_sqrt_two)
  have lim := ((error.const_add (d x a)).pow 2).div_const 2
  rw [add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hz)] with n hn
  exact (h.cube_le hK k b hx ha n).trans_lt hn

/-! ## Exact cubing in new geometry -/

variable [∀ A, (D A).Laws] [AllTight W] [DisplAPI.{1}]

public lemma le_cube (hx : (D A).Gen x) (ha : (D A).Gen a) (n : ℕ) :
    dist (pt x) (pt a) ^ 2 / 2 ≤ cube D t n x a := by
  induction n generalizing A x a with
  | zero =>
    rw [cube, ← area_bt, area, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact integral_mono
      ((integrableOn_call ..).add (integrableOn_call ..))
      ((hx.toGood.rawCall_int ha.toGood).add (ha.toGood.rawCall_int hx.toGood))
      (fun s => add_le_add (h.gap hx ha s) (h.gap ha hx s))
  | succ n ih =>
    have r := add_le_add
      (ih (h.double hx hx) (h.double ha ha))
      (ih (h.double hx ha) (h.double ha hx))
    rw [h.ten hx hx, h.ten ha ha, h.ten hx ha, h.ten ha hx,
      ← add_div, (short (pt x) (pt a)).box] at r
    rw [cube]
    linear_combination r / 4

public lemma cubeLimit : CubeLimit D t pt := by
  intro A x a hx ha
  apply tendsto_order.2
  constructor
  · exact fun _ hz => Eventually.of_forall fun n => hz.trans_le (h.le_cube hx ha n)
  · intro z hz
    obtain ⟨_,k,l⟩ := h.approx hx ha hz
    exact h.upper_aux k hx ha l

end Suitable

/-! ## Cubing rectangular bound -/

variable {V : Web F} [Lat V] {py : ∀ ⦃A⦄, Y A → V A}
variable {u : Double Y} {y b : Y A}

namespace Squares

private lemma divide_step {f g h p : ℝ → ℝ} {r s z : ℝ}
    (hg : ∀ a, r < a → ∀ᶠ J in atTop, g J < a)
    (hh : ∀ a, s < a → ∀ᶠ J in atTop, h J < a)
    (hp : Tendsto p atTop (𝓝 4))
    (he : ∀ J, 0 < J → f J * p J = g J + h J)
    (hz : (r + s)/4 < z) :
    ∀ᶠ J in atTop, f J < z := by
  obtain ⟨a,ha,az⟩ := exists_between (show r < z*4-s from by linarith)
  obtain ⟨b,hb,bz⟩ := exists_between (show s < z*4-a from by linarith)
  filter_upwards [eventually_gt_atTop 0, hg a ha, hh b hb,
    hp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4)),
    (hp.const_mul z).eventually (lt_mem_nhds (by linarith : a+b < z*4))]
    with J hJ h₁ h₂ h₃ h₄
  rw [← mul_lt_mul_iff_left₀ h₃, he J hJ]
  exact (add_lt_add h₁ h₂).trans h₄

variable (sq : Squares D t u)
include sq

public lemma R (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) {J} (hJ : 0 < J) :
    (D _).R (t x a) (u y b) J = (D _).R x y J * (D _).R a b J := by
  unfold Desk.R
  rw [sq hx ha hy hb hJ, ENNReal.toReal_mul]

private lemma step (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) (J) (hJ : 0 < J) :
    (D A).rect x a y b J * ((D A).R x y J + (D A).R a b J +
      (D A).R a y J + (D A).R x b J) =
    (D _).rect (t x x) (t a a) (u y y) (u b b) J +
    (D _).rect (t x a) (t a x) (u y b) (u b y) J := by
  simp only [Desk.rect_T, Desk.T]
  rw [sq.R hx hx hy hy hJ, sq.R ha ha hb hb hJ,
    sq.R ha ha hy hy hJ, sq.R hx hx hb hb hJ,
    sq.R hx ha hy hb hJ, sq.R ha hx hb hy hJ,
    sq.R ha hx hy hb hJ, sq.R hx ha hb hy hJ]
  ring

variable [∀ A, (D A).Laws]
variable (h : Suitable D t pt) (k : Suitable (fun A => (D A).rev) u py)
include h k

private lemma upper (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) (n z)
    (hz : cube D t n x a + cube (fun A => (D A).rev) u n y b < z) :
    ∀ᶠ J in atTop, (D A).rect x a y b J < z := by
  induction n generalizing A x a y b z with
  | zero =>
    rw [cube, cube] at hz
    exact hx.toGood.rect_upper ha.toGood hy.toGood hb.toGood hz
  | succ n ih =>
    refine divide_step
      (ih (h.double hx hx) (h.double ha ha) (k.double hy hy) (k.double hb hb))
      (ih (h.double hx ha) (h.double ha hx) (k.double hy hb) (k.double hb hy))
      ?_ (sq.step hx ha hy hb) ?_
    · rw [show (4:ℝ) = 1+1+1+1 by norm_num]
      exact (((hx.toGood.R_lim hy.toGood).add (ha.toGood.R_lim hb.toGood)).add
        (ha.toGood.R_lim hy.toGood)).add (hx.toGood.R_lim hb.toGood)
    · rw [add_add_add_comm, add_div]
      rwa [cube, cube] at hz

public lemma rect_upper [AllTight W] [AllTight V] [DisplAPI.{1}]
    (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) {z}
    (hz : dist (pt x) (pt a)^2/2 + dist (py y) (py b)^2/2 < z) :
    ∀ᶠ J in atTop, (D A).rect x a y b J < z := by
  obtain ⟨n, hn⟩ := (((h.cubeLimit hx ha).add
    (k.cubeLimit hy hb)).eventually (gt_mem_nhds hz)).exists
  exact sq.upper h k hx ha hy hb n z hn

end Squares
end OAI.NumberTheory.BSD.RADCOM.Moment
