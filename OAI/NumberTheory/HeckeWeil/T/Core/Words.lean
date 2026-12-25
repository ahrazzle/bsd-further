/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Fold
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Polynomially many word types
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (scaleBot)
open Filter

lemma nsmul_bot {n : ℕ} (h : 0 < n) : n • (⊥ : WithBot ℝ) = ⊥ := by
  cases n with
  | zero => simp at h
  | succ n => rw [succ_nsmul, WithBot.add_bot]

lemma nsmul_eq_scaleBot {n : ℕ} (h : 0 < n) (x : WithBot ℝ) :
    n • x = scaleBot n x := by
  induction x with
  | bot => exact nsmul_bot h
  | coe x => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma le_of_dilute {x y : WithBot ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ n • x ≤ n • y + ↑((n : ℝ) * ε)) :
    x ≤ y := by
  have h' (ε : ℝ) (he : 0 < ε) : x ≤ y + ↑ε := by
    obtain ⟨n, hn, hxy⟩ := h ε he
    rwa [nsmul_eq_scaleBot hn, nsmul_eq_scaleBot hn, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (by positivity)] at hxy
  cases y with
  | bot => simpa using h' 1 one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x => exact WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add
        (fun ε he => WithBot.coe_le_coe.mp (h' ε he)))

/-- Formal letter counts. -/
abbrev Counts (I : Type) (n : ℕ) := I → Fin (n + 1)

lemma slowCounts (I : Type) [Finite I] (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, c * Real.log (Nat.card (Counts I n)) ≤ n * ε := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_bits_types I
    (show 0 < ε / ((|c| + 1) * Real.log 2) by positivity)] with n hn
  apply (mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c])
    (log_natCard_nonneg _)).trans
  rw [bits, Real.logb, div_le_iff₀ hp] at hn
  refine (mul_le_mul_of_nonneg_left hn (show 0 ≤ |c| + 1 by positivity)).trans ?_
  apply le_of_eq; field_simp

lemma le_of_counts (I : Type) [Finite I] (c : ℝ) {x y : WithBot ℝ}
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Nat.card (Counts I n)))) :
    x ≤ y := by
  refine le_of_dilute fun ε he => ?_
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop 0).and (slowCounts I c he)).exists
  exact ⟨n, hn, (h n).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hle))⟩

variable {I : Type} {n : ℕ}
variable {K X : Type} [Field K]

/-- Word tensor. -/
abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun i => T (f i))

variable [Fintype I]

lemma sum_word (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f : Fin n → I, word T f := by
  ext
  simp [word, tpow, Fintype.prod_sum]

end OAI.NumberTheory.HeckeWeil.T
