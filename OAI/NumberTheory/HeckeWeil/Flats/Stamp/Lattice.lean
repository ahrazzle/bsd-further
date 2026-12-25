/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Block
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# Transference from short dual obstructions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence
open scoped Classical

variable {X I : Type} [Fintype I]

/-- Short annihilators also kill g. -/
def Test [Fintype X] (h : ℕ) (w : I → X → ℚ) (g : X → ℚ) : Prop :=
  ∀ f : X → ℚ, (∀ x, Coeff h (f x)) → (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ g = 0

namespace Lattice

variable {w : I → X → ℚ} {h : ℕ}

variable {g : X → ℚ} {p q : ℕ}

lemma pow_coeff (d : ℕ) : Coeff d (2 ^ d) :=
  ⟨⟨2 ^ d, by simp⟩, by rw [abs_of_pos (by positivity : (0 : ℚ) < 2 ^ d)]⟩

lemma sub_coeff {x y} (hx : Coeff p x) (hy : Coeff p y) : Coeff (p + 1) (x - y) := by
  obtain ⟨a, rfl⟩ := hx.whole
  obtain ⟨b, rfl⟩ := hy.whole
  exact ⟨⟨a - b, by simp⟩, (abs_sub _ _).trans (by rw [pow_succ]; linarith [hx.bound, hy.bound])⟩

/-- Approximate 2^d g entrywise by a network combination plus 2^h multiples. -/
lemma transfer [Fintype X] {d : ℕ}
    (hx : Fintype.card X ≤ 2 ^ p) (hi : Fintype.card I ≤ 2 ^ p)
    (hg : ∀ x, Coeff 0 (g x))
    (hb : ∀ i x, Coeff q (w i x)) (ht : Test h w g)
    (hh : h ≤ 2 ^ p) (hd : 3 * p + q + 1 ≤ d) :
    ∃ (lo up : X → ℚ) (a : I → ℚ),
      (∀ x, Coeff (3 * p + q + 1) (lo x)) ∧
      (∀ x, Coeff (d + h + 2) (up x)) ∧
      (∀ i, Coeff h (a i)) ∧
      ∀ x, lo x + 2 ^ h * up x + ∑ i, a i * w i x = 2 ^ d * g x := by
  let N := 2 ^ h
  let P := 2 ^ (2 * p)
  let R := 2 ^ (3 * p + q + 1)
  let B := N / R + 1
  have hn : 0 < N := by unfold N; positivity
  have : NeZero N := ⟨hn.ne'⟩
  have hr : N ≤ B * R :=
    ((Nat.div_lt_iff_lt_mul (by unfold R; positivity)).mp (Nat.lt_succ_self _)).le
  have size : N ^ Fintype.card I ≤ 2 ^ P := by
    rw [show N = 2 ^ h from rfl, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    simpa [P, two_mul, pow_add] using Nat.mul_le_mul hh hi
  have cap : P * (B - 1) * 2 ^ (p + q) < N := by
    have le : P * (B - 1) * 2 ^ (p + q) * 2 ≤ N := by
      rw [mul_comm P, mul_assoc, mul_assoc, ← pow_succ,
        show P = 2 ^ (2 * p) from rfl, ← pow_add, show 2 * p + (p + q + 1) = 3 * p + q + 1 by omega]
      exact Nat.div_mul_le_self N R
    omega
  choose W ew using fun i x => (hb i x).whole
  choose G eg using fun x => (hg x).whole
  let A (i) (x) : ZMod N := -(W i x : ZMod N)
  let t (x) : ZMod N := 2 ^ d * G x
  obtain ⟨u, hu⟩ := Arith.approximate (P := P) A t hr (by unfold P; positivity) size (by
    intro f hf hfW
    have cs : P * (B - 1) < N :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) cap
    have short (x) : Coeff h (f x : ℚ) := by
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hh' : |f x| ≤ (N : ℤ) := (hf x).trans (by exact_mod_cast cs.le)
      exact_mod_cast (show |f x| ≤ (2 : ℤ) ^ h by simpa [N] using hh')
    have kill (i) : ∑ x, f x * W i x = 0 := by
      have dv : (N : ℤ) ∣ ∑ x, f x * W i x := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [A, dotProduct, Finset.sum_neg_distrib] using hfW i
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
      have bound : |∑ x, f x * W i x| < (N : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs ..).trans_lt ?_
        refine lt_of_le_of_lt (Finset.sum_le_sum (fun x _ => show |f x * W i x| ≤
          (P : ℤ) * (B - 1 : ℕ) * 2 ^ q from ?_)) ?_
        · rw [abs_mul]
          have hw := (hb i x).bound
          rw [ew] at hw
          exact mul_le_mul (hf x) (by exact_mod_cast hw) (abs_nonneg _) (by positivity)
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : Fintype.card X * (P * (B - 1) * 2 ^ q) < N := by
            rw [pow_add, ← mul_assoc, mul_comm (P * _) (2 ^ p), mul_assoc] at cap
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) cap
          exact_mod_cast hc
      rw [Int.abs_eq_natAbs] at bound
      exact_mod_cast bound
    have k : ∑ x, f x * G x = 0 := by
      have hfg := ht _ short (fun i => by
        simp only [dotProduct, ew]
        exact_mod_cast kill i)
      simp only [dotProduct, eg] at hfg
      exact_mod_cast hfg
    have eq := congrArg (fun z : ℤ => (z : ZMod N)) k
    change (fun x => (f x : ZMod N)) ⬝ᵥ ((2 : ZMod N) ^ d • fun x => (G x : ZMod N)) = _
    rw [dotProduct_smul]
    simp only [dotProduct, smul_eq_mul]
    push_cast at eq
    rw [eq, mul_zero])
  let a i : ℚ := (u i).val
  have ha (i) : Coeff h (a i) := by
    refine ⟨⟨(u i).val, by simp [a]⟩, ?_⟩
    dsimp [a]; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show (u i).val ≤ 2 ^ h from (u i).val_lt.le)
  let z (x) := t x + ∑ i, u i * A i x
  let lo (x) : ℚ := (z x).valMinAbs
  have low (x) : Coeff (3 * p + q + 1) (lo x) := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    have le : |(z x).valMinAbs| ≤ (2 : ℤ) ^ (3 * p + q + 1) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hu x
    unfold lo; exact_mod_cast le
  have div (x) : (N : ℤ) ∣ 2 ^ d * G x - ∑ i, (u i).val * W i x - (z x).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [z, t, A, sub_eq_add_neg]
  choose b eb using div
  have total (x) : lo x + 2 ^ h * b x + ∑ i, a i * w i x = 2 ^ d * g x := by
    rw [eg]; simp_rw [ew]
    unfold lo a
    have e := eb x
    simp only [N, Nat.cast_pow, Nat.cast_ofNat] at e
    exact_mod_cast (show (z x).valMinAbs + 2 ^ h * b x + ∑ i, (u i).val * W i x = 2 ^ d * G x by
      linarith)
  let sum (x) := ∑ i, a i * w i x
  have cs (x) : Coeff (d + h) (sum x) :=
    Coeff.sum (fun i => (ha i).mul (hb i x)) (by
      rw [Nat.card_eq_fintype_card]
      have : Nat.clog 2 (Fintype.card I) ≤ p := (Nat.clog_le_iff_le_pow (by decide)).mpr hi
      omega)
  have gt (x) : Coeff (d + h) (2 ^ d * g x) :=
    ((pow_coeff d).mul (hg x)).mono (by omega)
  refine ⟨lo, fun x => b x, a, low, ?_, ha, total⟩
  intro x
  have bnd : Coeff (d + h + 2) (2 ^ h * b x) := by
    rw [show (2 : ℚ) ^ h * b x = (2 ^ d * g x - sum x) - lo x by
      unfold sum; linarith [total x]]
    exact sub_coeff (sub_coeff (gt x) (cs x)) ((low x).mono (by omega))
  exact ⟨⟨_, rfl⟩, le_trans (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ h)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) bnd.bound⟩

end Lattice

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
