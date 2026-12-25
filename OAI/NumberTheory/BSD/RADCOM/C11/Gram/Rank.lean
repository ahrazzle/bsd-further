/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Polarize
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Mass
public import OAI.NumberTheory.BSD.RADCOM.QMat.Split
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym

/-!
# Real Gram rank bound

Given a mass and the tree budget bound at direction x, the Gram of
columns tested along x has real rank at most 4a.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

variable {I : Type} [Fintype I]

open scoped RealInnerProductSpace

/-- Test on preimages of an orthonormal basis of the real column space. -/
private theorem range_bound
    (V : QMat I I)
    {a : ℕ} (ha : 0 < a)
    (h : ∀ (n : ℕ) (x : Fin n → I → ℤ),
      let y i := V.vec (fun j => x i j)
      (a : ℝ)⁻¹ * (∑ i, ⟪y i, y i⟫) ^ 2 ≤ 4 * ∑ i, ∑ j, ⟪y i, y j⟫ ^ 2)
    : Module.finrank ℝ V.vec.range ≤ 4 * a := by
  let d := Module.finrank ℝ V.vec.range
  let b := stdOrthonormalBasis ℝ V.vec.range
  choose t ht using fun i => LinearMap.mem_range.mp (b i).property
  have pair (i j : Fin d) : ⟪V.vec (t i), V.vec (t j)⟫ = if i = j then 1 else 0 := by
    rw [ht, ht]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have bound
      : (a : ℝ)⁻¹ * (∑ i, ⟪V.vec (t i), V.vec (t i)⟫) ^ 2
        ≤ 4 * ∑ i, ∑ j, ⟪V.vec (t i), V.vec (t j)⟫ ^ 2 := by
    refine of_scaled_integers
      (fun x : Fin d × I → ℝ =>
        (a : ℝ)⁻¹ * (∑ i, ⟪V.vec (fun j => x (i,j)), V.vec (fun j => x (i,j))⟫) ^ 2
          ≤ 4 * ∑ i, ∑ k, ⟪V.vec (fun j => x (i,j)), V.vec (fun j => x (k,j))⟫ ^ 2)
      ?_ ?_ (Function.uncurry t)
    · have := V.vec.continuous_of_finiteDimensional
      apply isClosed_le <;> fun_prop
    · intro r _ x
      let u (i : Fin d) := fun j => (x (i, j) : ℝ)
      have e (i j : Fin d)
          : ⟪V.vec (r • u i), V.vec (r • u j)⟫ = r ^ 2 * ⟪V.vec (u i), V.vec (u j)⟫ := by
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
      change (a : ℝ)⁻¹ * (∑ i, ⟪V.vec (r • u i), V.vec (r • u i)⟫) ^ 2
        ≤ 4 * ∑ i, ∑ j, ⟪V.vec (r • u i), V.vec (r • u j)⟫ ^ 2
      simp only [e, mul_pow, ← Finset.mul_sum]
      rw [mul_left_comm (a : ℝ)⁻¹, mul_left_comm 4]
      exact mul_le_mul_of_nonneg_left (h d (Function.curry x)) (sq_nonneg _)
  simp only [pair] at bound
  simp [ite_pow] at bound
  by_cases h0 : d = 0
  · exact h0.le.trans (Nat.zero_le _)
  rw [inv_mul_le_iff₀ (by positivity)] at bound
  have hle : (d : ℝ) ≤ 4 * a := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
    linarith only [bound]
  exact_mod_cast hle

/--
Real Gram rank bound in direction x.

Inputs: single mass value in joint support; state for each formal word
(geometrically evaluation of **twice** the word) with pencil moves;
feasible cost at this value and direction.
-/
theorem rank_bound
    {S : Type*} [AddCommMonoid S] [SplitRel S]
    {f : ThetaWord I → S} (h : Pencils f)
    {v : Mass I} (hv : IsMass v)
    {a : ℕ} (ha : 0 < a)
    {x : QCol I} (hc : GradesTo.Feasible (f 0) f (cost (fun u => (v u).quad x) (a : ℝ)⁻¹))
    : ∀ Y : QMat I I,
      Y.sq = v 1 → Module.finrank ℝ (Y * QMat.diag (fun i => x i ())).vec.range ≤ 4 * a := by
  intro Y hY
  let p (u) := (v u).quad x
  let V := Y * QMat.diag (fun i => x i ())
  let t (u : I → ℤ) := V.vec (fun i => (u i : ℝ))
  have he (u) : p (Channel.ofInt u) = ‖t u‖ ^ 2 := by
    rw [show p _ = _ from mass_int_quad hv u x, HMat.ev_real_self, ← hY, ← QMat.sq_mul,
      QMat.sq_quad]
    rfl
  have he' (u w : I → ℤ) : polar p (Channel.ofInt u) (Channel.ofInt w) = ⟪t u, t w⟫ := by
    have hw : Channel.ofInt u + Channel.ofInt w = Channel.ofInt (u + w) := by
      funext i
      simp
    have ht : t (u + w) = t u + t w := by
      unfold t
      rw [← map_add]
      congr 1
      funext i
      simp
    have hz := plus_two_polar p (Channel.ofInt u) (Channel.ofInt w)
    rw [hw, he, he, he, ht, norm_add_sq_real, smul_eq_mul] at hz
    linarith only [hz]
  apply range_bound V ha
  intro n z
  have hp : Para p := hv.para x
  have ha' : 0 ≤ (a : ℝ)⁻¹ := by positivity
  obtain ⟨q, hq⟩ := ticket h hp.zero ha' hc
  have htr := hq.trace_sq hp (hv.i_mul x) (hv.nonneg x) ha' (fun i => Channel.ofInt (z i))
  simpa only [he, he', real_inner_self_eq_norm_sq] using htr

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
