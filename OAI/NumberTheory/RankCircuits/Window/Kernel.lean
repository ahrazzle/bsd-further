/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Positivity

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

def width : ℝ := 1 / 10

def tent (x : ℝ) : ℝ := max (width - |x|) 0

/-- Pairs first- or second-power. -/
abbrev PPIdx := Nat.Primes × Bool

def ppow (q : PPIdx) : ℕ := if q.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := log (p.val : ℝ)

def shift (q : PPIdx) : ℝ := ppow q * logp q.1

def weight (q : PPIdx) : ℝ := logp q.1 * exp (- shift q / 2)

lemma width_pos : 0 < width := by norm_num [width]

lemma width_lt_half : width < (1:ℝ)/2 := by norm_num [width]

lemma half_le_logp (p : Nat.Primes) : (1:ℝ)/2 ≤ logp p := by
  have : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  exact this.trans (log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

lemma logp_pos (p : Nat.Primes) : 0 < logp p := by linarith [half_le_logp p]

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q :=
  le_mul_of_one_le_left (logp_pos q.1).le (by unfold ppow; split <;> norm_num)

lemma weight_pos (q : PPIdx) : 0 < weight q :=
  mul_pos (logp_pos _) (exp_pos _)

lemma finite_logp_le (x : ℝ) : Set.Finite {p : Nat.Primes | logp p ≤ x} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
  intro p (hp : logp p ≤ x)
  have : (p.val : ℝ) ≤ n :=
    calc
      _ = exp (logp p) := (exp_log (by exact_mod_cast p.property.pos)).symm
      _ ≤ exp x := exp_le_exp.mpr hp
      _ ≤ n := hn.le
  change p.val ≤ n
  exact_mod_cast this

lemma finite_shift_le (x : ℝ) : Set.Finite {q | shift q ≤ x} :=
  ((finite_logp_le x).prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset
    (fun q h => ⟨(logp_le_shift q).trans h, trivial⟩)

variable (S : Set Nat.Primes)

lemma patch_finite (d : ℝ) : Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d - shift q| ≤ 1} :=
  (finite_shift_le (d+1)).subset (by
    rintro q ⟨-, h⟩
    change shift q ≤ d + 1
    linarith [(abs_le.mp h).1])

def patch (d : ℝ) : Finset PPIdx := (patch_finite S d).toFinset

lemma mem_patch {d : ℝ} {q : PPIdx} : q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

def kernel (f : PPIdx → ℝ) (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q * tent (d - shift q) * f q

def tentMoment : ℝ := (∫ x in Set.Ioc 0 width, exp (x/2)) * (∫ x in Set.Ioc 0 width, exp (-x/2))

/-- Scalar prime error kernel on positive half-line. -/
def Z (d : ℝ) : ℝ := kernel S (fun _ => 1) d - tentMoment * (exp (d / 2) + exp (-d / 2))

/-- Angle at prime power. -/
def ppAngle (θ : Nat.Primes → ℝ) (q : PPIdx) : ℝ := ppow q * θ q.1

def K (θ : Nat.Primes → ℝ) : ℝ → ℝ := kernel S (fun q => 2 * cos (ppAngle θ q))

def boundedKernel (f : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C

def lap (f : ℝ → ℝ) (σ : ℝ) : ℝ := ∫ x in Set.Ioi (0:ℝ), exp (-σ*x) * f x

/-- Removing the constant leaves the forward difference of a bounded function. -/
def Difference (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ x, 0 ≤ x → |g x| ≤ B) ∧
    ∀ x, 0 ≤ x → f x + c = g (x+width) - g x

theorem Difference.bounded {f : ℝ → ℝ} (h : Difference f 0) : boundedKernel f := by
  obtain ⟨g,B,hB,b,d⟩ := h
  refine ⟨2*B+1, by positivity, fun x hx => ?_⟩
  rw [← add_zero (f x), d x hx]
  exact (abs_sub _ _).trans (by linarith [b x hx, b _ (add_nonneg hx width_pos.le)])

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

lemma tent_le (x : ℝ) : tent x ≤ width :=
  max_le (by linarith [abs_nonneg x]) width_pos.le

lemma tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 :=
  max_eq_right (by linarith)

lemma patch_mem_of_small {d : ℝ} {q : PPIdx} (hp : q.1 ∈ S)
    (h : |d - shift q| < width) : q ∈ patch S d :=
  (mem_patch S).mpr ⟨hp, by linarith [width_lt_half]⟩

/-- Sum the kernel over any finite range containing its support. -/
lemma kernel_eq_sum (f : PPIdx → ℝ) (d : ℝ) (s : Finset PPIdx)
    (hs : ∀ q ∈ s, q.1 ∈ S)
    (hs' : ∀ q : PPIdx, q.1 ∈ S → |d - shift q| < width → q ∈ s) :
    kernel S f d = ∑ q ∈ s, weight q * tent (d - shift q) * f q := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (hs' q ((mem_patch S).mp hm).1) hn))]
    simp
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (patch_mem_of_small S (hs q hm)) hn))]
    simp

end OAI.NumberTheory.RankCircuits.Window
