/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# From prices to spectral spaces

A price with trivial absolute value gives a logarithmic rate. Converting from natural
to binary logarithms preserves the width, including when the width is zero.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.Transcendence.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical

variable {S K : Type} [Field K] {W : Finset S → ℝ}

variable (p : Price W (trivAV K))

/--
Descend evaluation along the quotient by format isomorphism
(with all zeros identified).
-/
private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res) (p.val_le_of_res h.res))

private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm

private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)

private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..

private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X

private lemma quote_nonneg (x : Obj K S) : 0 ≤ (p.quoteVal x).unbotD 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.real_nonneg _ _

/-- Trivial absolute values assign a logarithmic price to each nonzero tensor. -/
public def toLabelPrice : LabelPrice K S where
  val x := (p.quoteVal x).unbotD 0 / Real.log 2
  zero := by rw [p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
  nonneg x := div_nonneg (p.quote_nonneg x) (Real.log_nonneg (by norm_num))
  mul := by
    intro x y hx hy
    have nx : p.quoteVal x ≠ ⊥ := mt p.quoteVal_bot.mp hx
    have ny : p.quoteVal y ≠ ⊥ := mt p.quoteVal_bot.mp hy
    rw [p.quoteVal_mul]
    cases e : p.quoteVal x with
    | bot => exact (nx e).elim
    | coe a =>
      cases e' : p.quoteVal y with
      | bot => exact (ny e').elim
      | coe b => exact add_div a b _
  res := by
    intro x y h
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    have u := p.quoteVal_res h
    have nn := p.quote_nonneg x
    cases ex : p.quoteVal x <;> cases ey : p.quoteVal y <;> simp [ex, ey] at u nn ⊢ <;> assumption
  label_eq := by
    intro I X _ _ _ _ g
    rw [p.quoteVal_label, p.quoteVal_label, WithBot.unbotD_coe, WithBot.unbotD_coe, Nat.card_fin,
      Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne', bits, Real.logb,
      mul_div_assoc]

/-- Agreement of width. -/
public theorem toLabelPrice_width {I : Type} [Finite I] [Nonempty I] (g : I → S)
    : p.toLabelPrice.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
