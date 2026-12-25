/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.FracSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit cone fractions

Unary formula, change of one cap (in the linear range for that axis),
and simplex volume formula.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Event

open MeasureTheory Set

variable {t : Test} {x : ℝ × ℝ} {h k : ℕ → ℝ} {H K : ℕ → ℝ → ℝ} {i : ℕ}

theorem share_cone_zero (hh : ∀ j ∈ t.s, 0 ≤ h j) (hx : t.price.surplus x < 0)
    : (cone t).share h x = 0 := by
  apply share_zero
  intro u hu hm
  exact hx.not_ge <|
    le_trans (Finset.sum_nonneg fun j hj => mul_nonneg (hu j).1.le (hh j hj)) (holds_cone.mp hm)

theorem share_cone_empty (ht : t.s = ∅) (hx : 0 ≤ t.price.surplus x) : (cone t).share h x = 1 := by
  apply share_one
  intro u _
  simpa only [holds_cone, Test.Holds, ht, Finset.sum_empty]

theorem mul_share_cone (hh : ∀ j ∈ t.s, 0 ≤ h j) (hi : i ∈ t.s)
    : h i * (cone t).share h x
      = ∫ d in Ioc 0 (min (h i) (t.price.q x)),
        (cone ⟨t.s.erase i, t.price.sub (fun _ => d)⟩).share h x := by
  rw [mul_share (hh _ hi)]
  simp_rw [slice_cone, Test.slice_of_mem hi]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl (min_le_left ..)) ?_
  rintro d ⟨⟨hd, hdi⟩, nd⟩
  apply share_cone_zero (fun j hj => hh j (Finset.mem_of_mem_erase hj))
  simpa only [Price.surplus_sub, sub_neg] using
    (lt_of_not_ge fun le : d ≤ t.price.surplus x => nd ⟨hd, le_min hdi (le.trans (le_max_left ..))⟩)

private theorem le_surplus {P : Price} {d : ℝ} (hd : 0 < d) (hq : d ≤ P.q x) : d ≤ P.surplus x :=
  (le_max_iff.mp hq).resolve_right hd.not_ge

theorem share_singleton (ht : t.s = {i}) (hi : 0 < h i)
    : (cone t).share h x = min 1 (t.price.q x / h i) := by
  rw [← div_self hi.ne', min_div_div_right hi.le, eq_div_iff hi.ne', mul_comm]
  have hh : ∀ j ∈ t.s, 0 ≤ h j := by simpa [ht] using hi.le
  rw [mul_share_cone hh (by simp [ht]),
    setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ioc ?_, setIntegral_const,
    Real.volume_real_Ioc_of_le (le_min hi.le Price.q_nonneg), sub_zero, smul_eq_mul, mul_one]
  intro d hd
  apply share_cone_empty (by simp [ht])
  simpa only [Price.surplus_sub, sub_nonneg] using le_surplus hd.1 ((le_min_iff.mp hd.2).2)

theorem frac_singleton (ht : t.s = {i}) (hi : 0 < H i x.1)
    : (cone t).frac H x = min 1 (t.price.q x / H i x.1) :=
  share_singleton ht hi

private theorem simplex
    {n : ℕ} (hn : t.s.card = n) (hx : n = 0 → 0 ≤ t.price.surplus x)
    (hh : ∀ i ∈ t.s, 0 < h i) (small : ∀ i ∈ t.s, t.price.q x ≤ h i)
    : (cone t).share h x = t.price.q x ^ n / (n.factorial * ∏ i ∈ t.s, h i) := by
  induction n generalizing t with
  | zero =>
    rw [share_cone_empty (Finset.card_eq_zero.mp hn) (hx rfl)]
    simp [Finset.card_eq_zero.mp hn]
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp ((Nat.succ_pos n).trans_le hn.ge)
    have card : (t.s.erase i).card = n := Nat.succ.inj ((Finset.card_erase_add_one hi).trans hn)
    rw [← Finset.prod_erase_mul _ _ hi, ← mul_assoc, ← div_div, eq_div_iff (hh i hi).ne', mul_comm,
      mul_share_cone (fun j hj => (hh j hj).le) hi, min_eq_right (small i hi)]
    rw [setIntegral_congr_fun
      (g := fun d => (t.price.q x - d) ^ n / (n.factorial * ∏ j ∈ t.s.erase i, h j))
      measurableSet_Ioc ?_]
    · rw [integral_div, ← intervalIntegral.integral_of_le Price.q_nonneg,
        intervalIntegral.integral_comp_sub_left (fun y => y ^ n)]
      rw [integral_pow, sub_self, sub_zero, zero_pow (Nat.succ_ne_zero n), sub_zero,
        Nat.factorial_succ]
      push_cast
      rw [div_div, mul_assoc]
    · intro d hd
      let t' : Test := ⟨t.s.erase i, t.price.sub (fun _ => d)⟩
      have le := le_surplus hd.1 hd.2
      have surplus : t'.price.surplus x = t.price.surplus x - d := Price.surplus_sub
      have nn : 0 ≤ t'.price.surplus x := by rw [surplus]; exact sub_nonneg.mpr le
      have q : t'.price.q x = t.price.q x - d := by
        rw [Price.q, max_eq_left nn, surplus, Price.q, max_eq_left (hd.1.le.trans le)]
      have sm : ∀ j ∈ t'.s, t'.price.q x ≤ h j := by
        intro j hj
        rw [q]
        exact (sub_le_self _ hd.1.le).trans (small j (Finset.mem_of_mem_erase hj))
      change (cone t').share h x = _
      rw [ih card (fun _ => nn) (fun j hj => hh j (Finset.mem_of_mem_erase hj)) sm, q]

theorem share_simplex
    (ht : t.s.Nonempty) (hh : ∀ i ∈ t.s, 0 < h i) (small : ∀ i ∈ t.s, t.price.q x ≤ h i)
    : (cone t).share h x = t.price.q x ^ t.s.card / (t.s.card.factorial * ∏ i ∈ t.s, h i) :=
  simplex rfl (fun e => (ht.card_pos.ne' e).elim) hh small

theorem frac_simplex
    (ht : t.s.Nonempty) (hh : ∀ i ∈ t.s, 0 < H i x.1) (small : ∀ i ∈ t.s, t.price.q x ≤ H i x.1)
    : (cone t).frac H x = t.price.q x ^ t.s.card / (t.s.card.factorial * ∏ i ∈ t.s, H i x.1) :=
  share_simplex ht hh small

end OAI.NumberTheory.BSD.RADCOM.Cones.Event
