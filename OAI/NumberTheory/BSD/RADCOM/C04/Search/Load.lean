/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Path

/-! Null duration accounting.

For candidate walks preceding a selected candidate we specify a rejection
duration for each. Show most total product probability remains when these
durations are required to fit on the factor tape in each position.
Use the exponential rejection bound from HW.M.Walk at the same tilt as
the concentration estimate for total rejection duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Real

variable {g n k : ℕ} {I : ℝ}

namespace Trial

variable (t : Trial g n I)
include t

lemma ticket_sum (k : ℕ) :
    ∑ a, ticket g n k I a =
      1 - (nullModel g n I).P.real ((nullRoute g n I).pass k) := by
  let w := (nullRoute g n I).walk t
  exact (Finset.sum_attach (ticks (horizon g n))
      (fun a => (nullModel g n I).P.real (w.reject (η k) a))).trans
    (w.reject_sum (η k) (nullModel g n I))

lemma ticket_hi (k : ℕ) : ∑ a, ticket g n k I a ≤ 1 := by
  rw [t.ticket_sum]
  exact sub_le_self _ measureReal_nonneg

variable (h : Env g n k)
include h

lemma pass_le :
    (nullModel g n I).P.real ((nullRoute g n I).pass k) ≤ T g n ^ (-20 : ℝ) := by
  apply (Walk.pass_upper (η k) (t.coins.brownian t)).trans
  change exp (η k / 2 - horizon g n * dt g n I / 8) ≤ _
  have a : 2 * T g n ^ (0.01:ℝ) ≤ horizon g n * dt g n I / 8 := by
    lcash only [t.1, h.T_huge] unfold [dt]
  have b : η k / 2 ≤ T g n ^ (0.01:ℝ) := by lcash only [h.big, h.T_huge] unfold [η]
  apply (exp_le_exp.mpr (show _ ≤ -(T g n ^ (0.01:ℝ)) by linarith only [a,b])).trans
  exact (exp_decay h.T_huge le_rfl).trans (by lcash only [h.T_huge])

lemma ticket_lo : 1 - T g n ^ (-20 : ℝ) ≤ ∑ a, ticket g n k I a := by
  rw [t.ticket_sum]
  exact sub_le_sub_left (t.pass_le h) _

/-- At drift `√T / I`, half the drift times the walk time is exactly
`√T / sizeN` per tick. The remaining slack absorbs large overshoots. -/
lemma ticket_exp :
    ∑ a : Duration g n, exp (√(T g n) / sizeN g n * a.val) * ticket g n k I a ≤
      exp (√(T g n) / I * (η k + η k ^ 2)) := by
  let α := √(T g n) / I
  let ε := η k ^ 3
  have ap : 0 ≤ α := div_nonneg (sqrt_nonneg _) t.pos.le
  have step : dt g n I / 2 ≤ ε := by lcash only [t.2, h.big, h.reserve] unfold [η, dt]
  have small : α * (horizon g n * dt g n I) / 2 ≤ ε := by
    lcash only [t.pos, h.big, h.reserve] unfold [η, dt]
  have cost := Walk.exp_cost (t.coins.brownian t) h.ηpos.le (pow_nonneg h.ηpos.le 3) ap step small
  apply le_of_mul_le_mul_left _ (exp_pos (-(α * (η k + 3 * ε))))
  rw [Finset.mul_sum, ← exp_add]
  refine le_trans (le_of_eq ?_) (cost.trans ?_)
  · conv => rhs; rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← exp_add]
    change exp _ * ticket g n k I a = exp (α * (a.val * dt g n I / 2 - (η k + 3 * ε))) * _
    congr 2
    have := t.pos
    unfold α dt
    field_simp
    ring
  · change 1 + horizon g n * exp (ε - ε ^ 2 / (2 * dt g n I)) ≤ _
    have decay : T g n ^ (0.01 : ℝ) ≤ ε ^ 2 / (2 * dt g n I) - ε := by
      rw [le_sub_iff_add_le]
      apply add_le_halves <;> lcash only [t.pos, t.2, h.big, h.reserve] unfold [η, dt]
    have d := exp_decay h.T_huge decay
    rw [neg_sub] at d
    rw [add_comm 1]
    refine le_trans (add_le_add_left ?_ _) (add_one_le_exp _)
    have err : horizon g n * exp (ε - ε ^ 2 / (2 * dt g n I)) ≤ α * ε := by
      lcash only [d, t.pos, t.2, h.big, h.reserve] unfold [η]
    have slack : 4 * ε ≤ η k ^ 2 := by lcash only [h.big] unfold [η]
    linear_combination err + α * slack

end Trial

namespace Load

variable {C : Type*} [Fintype C]

def mass (k : ℕ) (info : C → ℝ) (a : C → Duration g n) : ℝ :=
  ∏ c, ticket g n k (info c) (a c)

lemma mass_nonneg (k : ℕ) (info : C → ℝ) (a : C → Duration g n) :
    0 ≤ mass k info a :=
  Finset.prod_nonneg fun _ _ => ticket_nonneg ..

variable {info : C → ℝ} (t : ∀ c, Trial g n (info c))
include t

variable (h : Env g n k)
include h

section
variable [DecidableEq C]

lemma sum_lo (bound : (Fintype.card C : ℝ) ≤ T g n ^ 6) :
    1 - T g n ^ (-10 : ℝ) ≤ ∑ a : C → Duration g n, mass k info a := by
  unfold mass
  rw [← Fintype.prod_sum (fun c => ticket g n k (info c))]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by lcash only [h.rich] unfold [η, δ, dt, Trial])
    (fun c _ => (t c).ticket_lo h))
  rw [Finset.prod_const, Finset.card_univ, sub_eq_add_neg 1 (_ ^ (-20 : ℝ))]
  refine le_trans ?_ (one_add_mul_le_pow (by lcash only [h.rich] unfold [η, δ, dt, Trial]) _)
  lcash only [h.rich, bound] unfold [η, δ, dt, Trial]

lemma tilt_sum (s : Finset C) (e : ∀ c ∈ s, info c = I) :
    ∑ a : C → Duration g n,
      exp (√(T g n) / sizeN g n * ∑ c ∈ s, ((a c).val : ℝ)) * mass k info a ≤
        exp (s.card * (√(T g n) / I * (η k + η k ^ 2))) := by
  let f c (z : Duration g n) :=
    (if c ∈ s then exp (√(T g n) / sizeN g n * z.val) else 1) *
    ticket g n k (info c) z
  calc
    _ = ∑ a : C → Duration g n, ∏ c, f c (a c) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold f mass
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, ← exp_sum, Finset.mul_sum]
    _ ≤ _ := by
      rw [← Fintype.prod_sum]
      rw [exp_nat_mul, ← Finset.prod_const, ← Fintype.prod_ite_mem s]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by split <;> positivity) (ticket_nonneg ..)) (fun c _ => ?_)
      split
      · next hc =>
          rw [← e c hc]
          simpa only [f, ite_eq_left hc] using (t c).ticket_exp h
      · next hc =>
          simpa only [f, ite_eq_right hc, one_mul] using (t c).ticket_hi k

lemma overload (s : Finset C) (e : ∀ c ∈ s, info c = I) (bound : s.card ≤ seats g n k I) :
    ∑ a : C → Duration g n,
      (if horizon g n + ∑ c ∈ s, (a c).val ≤ sizeN g n then 0 else mass k info a) ≤
        T g n ^ (-20 : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · have : horizon g n ≤ sizeN g n := by lcash only [h.big, h.reserve] unfold [η, δ, dt, Trial]
    simp [this]
    positivity
  have tI : Trial g n I := (e c hc) ▸ (t c)
  let b := √(T g n) * (1 - 1 / T g n)
  apply le_of_mul_le_mul_left _ (exp_pos b)
  refine le_trans (le_trans ?_ (tilt_sum t h s e)) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split
    · rw [mul_zero]
      exact mul_nonneg (exp_pos _).le (mass_nonneg ..)
    · next over =>
        apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (mass_nonneg ..)
        have le : (sizeN g n : ℝ) - horizon g n ≤ ∑ c ∈ s, ((a c).val : ℝ) := by
          rw [sub_le_iff_le_add']
          exact_mod_cast (not_le.mp over).le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
        apply le_of_eq
        unfold b
        rw [cast_size, cast_horizon]
        have := T_pos g n
        field_simp
  · have rate : (s.card : ℝ) * (√(T g n) / I * (η k + η k ^ 2)) ≤
        √(T g n) * ((1 - δ k 0.9) * (1 + η k)) := by
      refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr bound).trans (tI.count h))
        (by lcash only [tI.pos, h.big] unfold [η, δ, dt, Trial])).trans_eq ?_
      have := tI.pos
      have := h.kpos
      unfold η
      field_simp
    apply (exp_le_exp.mpr rate).trans
    have e' : (1 - δ k 0.9) * (1 + η k) ≤ (1 - 1 / T g n) - η k := by
      have : 1 / T g n + 2 * η k ≤ δ k 0.9 := by
        apply add_le_halves <;> lcash only [h.big, h.reserve] unfold [δ, η]
      have nn : 0 ≤ δ k 0.9 * η k := by lcash only [h.big] unfold [η, δ, dt, Trial]
      linear_combination this + nn
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e' (sqrt_nonneg _))).trans
    rw [mul_sub, sub_eq_add_neg, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    apply le_trans _ (show T g n ^ (-100:ℝ) ≤ T g n ^ (-20:ℝ) by lcash only [h.T_huge])
    apply exp_decay h.T_huge
    lcash only [h.big, h.reserve] unfold [η]

end

/-- Sum product weight over admissible durations. A constraint set `s i`
is the candidates preceding selection at one position. -/
lemma fit {P : Type*} [Fintype P]
    (cb : (Fintype.card C : ℝ) ≤ T g n ^ 6)
    (pb : (Fintype.card P : ℝ) ≤ T g n ^ 6)
    (s : P → Finset C) (I : P → ℝ)
    (e : ∀ i, ∀ c ∈ s i, info c = I i)
    (bound : ∀ i, (s i).card ≤ seats g n k (I i))
    (Good : (C → Duration g n) → Prop) [Fintype (Subtype Good)]
    (fit : ∀ a, (∀ i, horizon g n + ∑ c ∈ s i, (a c).val ≤ sizeN g n) → Good a) :
    1 - η k ≤ ∑ a : Subtype Good, mass k info a.val := by
  classical
  let bad i (a : C → Duration g n) := if horizon g n + ∑ c ∈ s i, (a c).val ≤ sizeN g n
    then 0 else mass k info a
  have nn i a : 0 ≤ bad i a := by unfold bad; split; exact le_rfl; exact mass_nonneg ..
  have cover (a : C → Duration g n) : mass k info a ≤
      (if Good a then mass k info a else 0) + ∑ i, bad i a := by
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nn ..)
    · next no =>
        obtain ⟨i, hi⟩ := not_forall.mp (mt (fit a) no)
        rw [zero_add]
        exact le_trans (le_of_eq (ite_eq_right hi : bad i a = _).symm)
          (Finset.single_le_sum (fun j _ => nn j a) (Finset.mem_univ i))
  have l := (sum_lo t h cb).trans (Finset.sum_le_sum (fun a _ => cover a))
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_subtype _ (by simp : ∀ x, _ ↔ Good x), Finset.sum_comm] at l
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (overload t h (s i) (e i) (bound i) : ∑ a, bad i a ≤ _))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
  have slack : T g n ^ (-10 : ℝ) + Fintype.card P * T g n ^ (-20 : ℝ) ≤ η k := by
    apply add_le_halves <;> lcash only [h.big, h.reserve, pb] unfold [η]
  linarith only [l,u,slack]

end Load

end OAI.NumberTheory.BSD.RADCOM.Find.Search
