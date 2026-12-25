/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-! Concentration on words, for both frame rotations and Euclidean meshes. -/

open Finset
open scoped BigOperators

namespace OAI.NumberTheory.HammingConcentration

variable {I : Type} {m : ℕ}

private lemma cons_expect [Fintype I] (g : (Fin (m + 1) → I) → ℝ) :
    𝔼 x, g x = 𝔼 a, 𝔼 y : Fin m → I, g (Fin.cons a y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => I)) _ _ (fun _ => rfl)).symm

private lemma cons_dist [DecidableEq I] (a b : I) (x y : Fin m → I) :
    hammingDist (Fin.cons a x : Fin (m + 1) → I) (Fin.cons b y) =
      (if a = b then 0 else 1) + hammingDist x y := by
  simp [hammingDist, card_filter, Fin.sum_univ_succ, ite_not]

variable [Fintype I] [Nonempty I]

private lemma sq_dev (g : I → ℝ) :
    (𝔼 x, g x ^ 2) = (𝔼 x, g x) ^ 2 + 𝔼 x, (g x - 𝔼 y, g y) ^ 2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]
  ring

variable [DecidableEq I]

/-- Conditioning on the first letter costs at most one squared Lipschitz constant. -/
private lemma variance {L : ℝ} (hL : 0 ≤ L) (g : (Fin m → I) → ℝ)
    (h : ∀ x y, g x - g y ≤ L * hammingDist x y) :
    (𝔼 x, g x ^ 2) ≤ (𝔼 x, g x) ^ 2 + m * L ^ 2 := by
  induction m with
  | zero =>
    have e : g = fun _ => g Fin.elim0 := funext fun _ => congrArg g (Subsingleton.elim ..)
    rw [e, Fintype.expect_const, Fintype.expect_const]
    simp
  | succ m ih =>
    let a i := 𝔼 x : Fin m → I, g (Fin.cons i x)
    have ha (i j) : a i - a j ≤ L := by
      unfold a
      rw [← expect_sub_distrib]
      refine expect_le univ_nonempty fun x _ => (h ..).trans ?_
      rw [cons_dist, hammingDist_self, add_zero]
      split <;> simp [hL]
    have first : (𝔼 i, (a i - 𝔼 j, a j) ^ 2) ≤ L ^ 2 := by
      refine expect_le univ_nonempty fun i _ => sq_le_sq' ?_ ?_
      · rw [neg_le_sub_iff_le_add]
        exact expect_le univ_nonempty fun j _ => sub_le_iff_le_add'.mp (ha j i)
      · rw [sub_le_comm]
        exact le_expect univ_nonempty fun j _ => sub_le_comm.mp (ha i j)
    rw [cons_expect, cons_expect]
    calc
      _ ≤ 𝔼 i, (a i ^ 2 + m * L ^ 2) := by
        refine expect_le_expect fun i _ => ih (fun x => g (Fin.cons i x)) fun x y => ?_
        simpa [cons_dist] using h (Fin.cons i x) (Fin.cons i y)
      _ ≤ (𝔼 i, a i) ^ 2 + ((m + 1 : ℕ) : ℝ) * L ^ 2 := by
        rw [expect_add_distrib, Fintype.expect_const, sq_dev a, Nat.cast_succ]
        linarith

/-- A square-root modulus in normalized Hamming distance gives mean deviation of
order `m^(-1/4)`. Use the Lipschitz minorant at the scale of `√m` letters. -/
public lemma center {n C : ℝ} (hn : 0 < n) (hm : (m : ℝ) = n ^ 4)
    (hC : 0 ≤ C) (f : (Fin m → I) → ℝ)
    (h : ∀ x y, |f x - f y| ≤ C * (Real.sqrt (hammingDist x y) / n ^ 2)) :
    ∃ a, (𝔼 x, |f x - a|) ≤ C / n + C / n := by
  let L := C / n ^ 3
  have hL : 0 ≤ L := by unfold L; positivity
  choose y _ low using fun x => univ.exists_min_image
    (fun y => f y + L * hammingDist x y) univ_nonempty
  let g x := f (y x) + L * hammingDist x (y x)
  have lip x z : g x - g z ≤ L * hammingDist x z := by
    have t : (hammingDist x (y z) : ℝ) ≤ hammingDist x z + hammingDist z (y z) := by
      exact_mod_cast hammingDist_triangle x z (y z)
    unfold g
    linarith [low x (y z) (mem_univ _), mul_le_mul_of_nonneg_left t hL]
  have near x : |f x - g x| ≤ C / n := by
    have le : g x ≤ f x := by simpa [g] using low x x (mem_univ _)
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    unfold g
    rw [sub_add_eq_sub_sub, sub_le_iff_le_add]
    refine ((le_abs_self _).trans (h x (y x))).trans ?_
    generalize hammingDist x (y x) = d
    calc
      _ = L * (Real.sqrt d * n) := by unfold L; field_simp
      _ ≤ L * (n ^ 2 + d) := by
        apply mul_le_mul_of_nonneg_left _ hL
        nlinarith [sq_nonneg (Real.sqrt d - n), Real.sq_sqrt (Nat.cast_nonneg d)]
      _ = _ := by rw [mul_add]; congr 1; unfold L; field_simp
  let a := 𝔼 x, g x
  refine ⟨a, (expect_le_expect (fun x _ => abs_sub_le _ (g x) a)).trans ?_⟩
  rw [expect_add_distrib]
  refine add_le_add (expect_le univ_nonempty fun x _ => near x) ?_
  have v := variance hL g lip
  rw [sq_dev, add_le_add_iff_left, hm] at v
  apply le_of_sq_le_sq _ (by positivity)
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x => |g x - a|) (fun _ => 1)
  exact (by simpa using cs : (𝔼 x, |g x - a|) ^ 2 ≤ 𝔼 x, (g x - a) ^ 2).trans
    (v.trans_eq (by unfold L; field_simp))

end OAI.NumberTheory.HammingConcentration
