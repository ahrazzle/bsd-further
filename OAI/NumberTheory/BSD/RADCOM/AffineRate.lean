/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith

/-!
# Affine rates

Flow degrees and costs of stable strips both have translation-invariant
increments. After subtracting the initial value, each is a monotone additive
map on the reals. Boundedness on a neighborhood of zero gives continuity,
so the value at one determines the map.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

@[expose] def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v - u)

namespace HasRate
variable {f g : ℝ → ℝ} {s t : ℝ} (hf : HasRate f s)

theorem const (c : ℝ) : HasRate (fun _ ↦ c) 0 :=
  fun _ _ ↦ by simp

/-- An upper bound by a line on a positive ray bounds the slope. -/
theorem slope_le {a r b s : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → a + t * r ≤ b + t * s) : r ≤ s := by
  by_contra! lt
  have ab : a ≤ b := by simpa using h 0 le_rfl
  have pos := sub_pos.mpr lt
  let t := (b - a + 1) / (r - s)
  have : t * (r - s) = b - a + 1 := div_mul_cancel₀ _ pos.ne'
  have ht : 0 ≤ t := by
    unfold t
    positivity
  linarith only [this, h t ht]

/-- The bound in the other direction of the line gives the reverse inequality. -/
theorem slope_eq {a r b s : ℝ}
    (h : ∀ t : ℝ, a + t * r ≤ b + t * s) : r = s := by
  refine le_antisymm (slope_le (fun t _ => h t)) ?_
  apply slope_le (a := a) (b := b)
  intro t _
  linarith only [h (-t)]

include hf

theorem eq (x : ℝ) : f x = s * x + f 0 := by linarith only [hf 0 x]

theorem add (hg : HasRate g t) : HasRate (fun x ↦ f x + g x) (s + t) := by
  intro x y
  linarith only [hf x y, hg x y]

theorem sub (hg : HasRate g t) : HasRate (fun x ↦ f x - g x) (s - t) := by
  intro x y
  linarith only [hf x y, hg x y]

theorem cong (e : ∀ x, f x = g x) : HasRate g s :=
  fun x y ↦ by rw [← e, ← e, hf x y]

theorem eq_of_le (hg : HasRate g t) (h : ∀ x, f x ≤ g x) : s = t := by
  refine slope_eq (a := f 0) (b := g 0) ?_
  intro x
  simpa only [hf.eq x, hg.eq x, add_comm, mul_comm] using h x

theorem const_of_nonneg (h : ∀ x, 0 ≤ f x) (x y : ℝ) : f x = f y :=
  sub_eq_zero.mp (by rw [hf y x, ← (const 0).eq_of_le hf h, zero_mul])

omit hf

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {s : ι → ℝ} (A : Finset ι)
    (h : ∀ i ∈ A, HasRate (f i) (s i)) :
    HasRate (fun x ↦ ∑ i ∈ A, f i x) (∑ i ∈ A, s i) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi ↦ h i hi x y)

/-- A monotone function whose forward increments depend only on their length is affine. -/
theorem of_incr (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x + d) - f x = f (y + d) - f y) :
    HasRate f (f 1 - f 0) := by
  let g : ℝ →+ ℝ := {
    toFun x := f x - f 0
    map_zero' := sub_self _
    map_add' x y := by
      rcases le_total 0 y with h | h
      · have e := inc y h x 0
        rw [zero_add] at e
        linarith only [e]
      · have e := inc (-y) (neg_nonneg.mpr h) (x + y) y
        rw [add_neg_cancel_right, add_neg_cancel] at e
        linarith only [e]
  }
  have gm : Monotone g := fun _ _ h => sub_le_sub_right (mon h) _
  have gc := g.continuous_of_isBounded_nhds_zero
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (isCompact_Icc.isBounded.subset gm.image_Icc_subset)
  intro x y
  have e : f y - f x = g (y - x) := by
    rw [map_sub]
    simp [g]
  rw [e, mul_comm]
  change g (y - x) = (y - x) * g 1
  simpa only [smul_eq_mul, mul_one] using map_real_smul g gc (y - x) (1 : ℝ)

end HasRate

end OAI.NumberTheory.BSD.RADCOM
