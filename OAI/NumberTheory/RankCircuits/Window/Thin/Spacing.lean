/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

variable {ι : Type*}

/-- Pair and three-point separation for a finite sample. -/
structure Separated (x : ι → ℝ) : Prop where
  spaced : ∀ i j, i ≠ j → 100 < |x i - x j|
  avoid
    : ∀ i j k,
      i ≠ j → ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 → 10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

/-!
# Separated blocks

The two digits of a block label are an index and its square. There is no
carry in a weighted sum of total weight at most eight. Strict convexity
then rules out a third label at a weighted mean of two distinct labels.
-/

namespace Thin

variable {n M : ℕ}

def label (i : Fin (n+1)) : ℕ := 9 * n^2 * i.val + i.val^2

lemma label_lt {i j : Fin (n+1)} (h : i < j) : label i < label j := by
  have ij : i.val < j.val := h
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ ij.le)
    (Nat.pow_lt_pow_left ij (by decide))

private lemma convex {i j : Fin (n+1)} (k : Fin (n+1)) (hij : i ≠ j)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8) :
    a * label i + b * label j ≠ (a+b) * label k := by
  have hn : 0 < n := by
    have := i.isLt
    have := j.isLt
    omega
  have bound (u : Fin (n+1)) : u.val^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.le_of_lt_succ u.isLt) _
  let L := 9 * n^2
  have low : (a+b)*n^2 < L :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have left : a*i.val^2 + b*j.val^2 < L :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (bound i))
      (Nat.mul_le_mul_left _ (bound j))) (by rwa [← Nat.add_mul])
  have right := lt_of_le_of_lt (Nat.mul_le_mul_left (a+b) (bound k)) low
  intro eq
  have h : a*i.val^2 + b*j.val^2 + L*(a*i.val+b*j.val) =
      (a+b)*k.val^2 + L*((a+b)*k.val) := by
    unfold label at eq
    unfold L
    linear_combination eq
  have h₂ := congrArg (· % L) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at h₂
  rw [h₂] at h
  have h₁ := Nat.eq_of_mul_eq_mul_left (by unfold L; positivity : 0 < L) (Nat.add_left_cancel h)
  have h₁' : (a:ℝ)*i.val + b*j.val = (a+b:ℝ)*k.val := by exact_mod_cast h₁
  have h₂' : (a:ℝ)*i.val^2 + b*j.val^2 = (a+b:ℝ)*k.val^2 := by exact_mod_cast h₂
  have z : (a:ℝ)*(i.val-(k.val:ℝ))^2 + b*(j.val-(k.val:ℝ))^2 = 0 := by
    linear_combination h₂' - 2*(k.val:ℝ)*h₁'
  have ai : (a:ℝ) ≠ 0 := by positivity
  have bi : (b:ℝ) ≠ 0 := by positivity
  have e := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z
  simp [ai, bi, sub_eq_zero] at e
  exact hij (Fin.ext (e.1.trans e.2.symm))

def point (i : Fin (n+1)) (t : Fin M) : ℝ :=
  1000 * M * (label i : ℝ) + (t.val : ℝ) * width

private lemma margin (t : Fin M) : (t.val : ℝ) * width ≤ M := by
  exact (mul_le_of_le_one_right (by positivity) (width_lt_half.trans (by norm_num)).le).trans
    (by exact_mod_cast t.isLt.le)

lemma gap {i j : Fin (n+1)} (h : i < j) (s t : Fin M) : 100 < point j t - point i s := by
  have le : (label i : ℝ) + 1 ≤ label j := by exact_mod_cast label_lt h
  have one : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt t.isLt)
  unfold point
  linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) M),
    margin s, mul_nonneg (Nat.cast_nonneg (α := ℝ) t.val) width_pos.le]

lemma separated (t : Fin (n+1) → Fin M) : Separated (fun i => point i (t i)) := by
  refine ⟨fun i j hij => ?_, fun i j k hij a b ha hb hab => ?_⟩
  · rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      exact (gap h _ _).trans_le (le_abs_self _)
    · exact (gap h _ _).trans_le (le_abs_self _)
  · let A := a * label i + b * label j
    let B := (a+b) * label k
    have one : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt (t k).isLt)
    have h₈ : (a:ℝ)+b ≤ 8 := by exact_mod_cast hab
    have off (l : Fin (n+1)) := margin (t l)
    have pos (l : Fin (n+1)) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (t l).val) width_pos.le
    have hi := mul_le_mul_of_nonneg_left (off i) (Nat.cast_nonneg (α := ℝ) a)
    have hj := mul_le_mul_of_nonneg_left (off j) (Nat.cast_nonneg (α := ℝ) b)
    have hk := mul_le_mul_of_nonneg_left (off k) (by positivity : (0:ℝ) ≤ a+b)
    have hl := mul_le_mul_of_nonneg_left h₈ (Nat.cast_nonneg (α := ℝ) M)
    dsimp only [point]
    apply lt_abs.mpr
    rcases lt_or_gt_of_ne (convex k hij ha hb hab) with h|h
    · have h' : (A:ℝ)+1 ≤ B := by exact_mod_cast h
      have r := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) M)
      dsimp [A,B] at r
      push_cast at r
      right
      linarith only [r,one,hi,hj,hl,mul_nonneg (by positivity : (0:ℝ) ≤ a+b) (pos k)]
    · have h' : (B:ℝ)+1 ≤ A := by exact_mod_cast h
      have r := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) M)
      dsimp [A,B] at r
      push_cast at r
      left
      linarith only [r,one,hk,hl,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (pos i),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (pos j)]

lemma within (hn : 0 < n) (i : Fin (n+1)) (t : Fin M) :
    point i t ∈ Set.Icc 0 (10001 * (M:ℝ) * (n:ℝ)^3) := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w := width_pos
  have bound : (label i : ℝ) ≤ 10 * n^3 := by
    simp only [label, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 9 * (n:ℝ)^2 * n + (n:ℝ)^2 := by gcongr
      _ ≤ 10 * (n:ℝ)^3 := by linarith [pow_le_pow_right₀ one (show 2 ≤ 3 by decide)]
  unfold point
  refine ⟨by positivity, ?_⟩
  have hm := margin t
  linarith only [hm, mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) one) (Nat.cast_nonneg (α := ℝ) M)]

lemma range_fit {X : ℕ} (hx : 10001 ≤ (X : ℝ)) :
    10001 * ((X^12 : ℕ) : ℝ) * ((X^25 : ℕ) : ℝ)^3 ≤ (X:ℝ)^90 := by
  push_cast
  have h : (10001:ℝ) ≤ (X:ℝ)^3 :=
    hx.trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ X) (by decide))
  calc
    _ ≤ (X:ℝ)^3 * X^12 * (X^25)^3 := by gcongr
    _ = _ := by ring

end Thin
end OAI.NumberTheory.RankCircuits.Window
