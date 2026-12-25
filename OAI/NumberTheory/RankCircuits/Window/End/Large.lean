/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.End.Gaps
public import OAI.NumberTheory.RankCircuits.Window.Thin.Lift

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma tiny_jitter {C : ℝ}
    (hp : ∀ d, 0 ≤ d → MixedBound S θ d C) :
    ∀ᶠ X in atTop, ∀ d ≥ 0,
      |jitWeight X * Palette.mixedAvg X S θ (jitter X) d| ≤ X⁻¹ / 4 := by
  have dec : Tendsto (fun X => C * (X * exp (-X))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
  filter_upwards [eventually_gt_atTop 0,dec.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with X hx h d hd
  rw [abs_mul, abs_of_nonneg (jitWeight_nonneg _)]
  refine (mul_le_mul (jitWeight_le hx.le) (Palette.mixedAvg_bound X _ _ _ (hp d hd))
    (abs_nonneg _) (exp_pos _).le).trans ?_
  apply le_of_mul_le_mul_right _ hx
  rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
  linarith only [h]

lemma SepBound.weaken {U D : ℝ} {F G} (h : SepBound U D F)
    (hle : ∀ d, d ∈ Set.Icc 0 U → G d ≤ F d) :
    SepBound U D G := by
  intro n x hx hs
  apply le_trans _ (h n x hx hs)
  apply Finset.sum_le_sum
  intro p hp
  apply hle
  have ⟨hi,hi'⟩ := hx p.1
  have ⟨hj,hj'⟩ := hx p.2
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith,by linarith⟩⟩

private lemma CellBound.wide (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : Difference (Z S) 0) {C : ℝ} (hp : ∀ d, 0 ≤ d → MixedBound S θ d C)
    {X U D c} (h : CellBound S θ X U D c) (hx : 0 < X)
    (hj : ∀ d ≥ 0, |jitWeight X * Palette.mixedAvg X S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (Thin.profile S X (Palette.zCoeff X) (width^2*c) (Palette.angular X S θ)) := by
  obtain ⟨B,_,hz⟩ := hf.bounded
  let H := |Palette.zCoeff X| * B + jitWeight X * C + C
  have hg (d : ℝ) (hd : 0 ≤ d) : |Palette.cellAvg X S θ 1 d| ≤ H := by
    rw [Palette.cellAvg, one_mul, Palette.angular, Palette.scalar]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ?_ ?_)) (Palette.mixedAvg_bound X _ _ _ (hp d hd)))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz d hd) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (jitWeight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Palette.mixedAvg_bound X _ _ _ (hp d hd)) (jitWeight_nonneg _)
  have dec : Tendsto (fun g => exp (-g/2) * H) atTop (𝓝 0) := by
    simpa only [zero_mul,neg_div,Function.comp_apply,id_eq] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id (α := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 2))).mul_const H
  have he : 0 < X⁻¹ / 4 := by positivity
  obtain ⟨g,⟨hu,hg'⟩,hb⟩ := h.gap hS ht ((eventually_ge_atTop U).and
    (dec.eventually (ge_mem_nhds he)))
  have low (d : ℝ) (hd : 0 ≤ d) : -(X⁻¹ / 4) ≤ exp (-g/2)*Palette.cellAvg X S θ 1 d := by
    refine (abs_le.mp ?_).1
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hg d hd) (exp_pos _).le).trans hg'
  apply (hb.sep ht).weaken
  intro d hd
  obtain ⟨hd₀,hd₁⟩ := hd
  have hl := low (g+d) (by linarith)
  have hr := low (g-d) (by linarith)
  rw [Thin.profile, Palette.echoAvg, one_mul, Palette.cellAvg, Palette.scalar, one_mul]
  linarith only [hl,hr,(abs_le.mp (hj d hd₀)).1]

lemma z_size : ∀ᶠ X in atTop, |Palette.zCoeff X| ≤ X^11 := by
  filter_upwards [eventually_ge_atTop (10^12)] with X hx
  have hx' : 1 ≤ X := by linarith
  calc
    _ ≤ (2*(bank X * 2))^2 := Palette.zCoeff_le _
    _ = (4*10^5)^2 * X^8 := by unfold bank; ring
    _ ≤ X^3 * X^8 := by
      gcongr
      exact ((by norm_num : (4*(10:ℝ)^5)^2 ≤ 10^12).trans hx).trans
        (le_self_pow₀ hx' (by decide))
    _ = _ := by ring

private lemma Palette.angular_close (X : ℝ) {ε M d : ℝ}
    (hm : M ≤ 2 * X^4) (hu : ∀ a ≥ M, ∀ b ≥ M, |mixed S θ d a b - K S θ d| ≤ ε) :
    |Palette.angular X S θ d - K S θ d| ≤ ε := by
  have hc (a : Style) : M ≤ Palette.C X a :=
    hm.trans (le_mul_of_one_le_left (by positivity) (Palette.z_lower _))
  let F (a : Two) := mixed S θ d (Palette.C X a.1) (Palette.C X a.2)
  have hi := Palette.intable_weighted (F := F) (by unfold F; fun_prop) (fun _ => mixed_bound ..)
  have h := Palette.abs_weighted (F := fun a => F a - K S θ d) (fun a => hu _ (hc a.1) _ (hc a.2))
  simp_rw [mul_sub] at h
  rw [integral_sub hi (Palette.ff_int.mul_const _), integral_mul_const, Palette.int_ff, one_mul] at h
  simp only [Palette.angular, Palette.mixedAvg_int, div_one]
  exact h

theorem CellTests.largeBounds {r} (h : CellTests S θ r)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hf : Difference (Z S) 0)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d C) (hu : ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
      |mixed S θ x a b - K S θ x| ≤ ε) : LargeBounds S θ r := by
  obtain ⟨C,_,hp⟩ := hp
  intro c hc
  obtain ⟨c₁, hc₁, h₁⟩ := exists_between hc
  obtain ⟨c', hc', hl⟩ := h c₁ h₁
  obtain ⟨M, hu⟩ := hu _ (mul_pos (pow_pos width_pos 2) (sub_pos.mpr hc₁))
  filter_upwards [hl, eventually_ge_atTop 1, eventually_ge_atTop M, z_size, tiny_jitter hp]
    with X hl hx hm hz hj
  have hx₀ := zero_lt_one.trans_le hx
  refine ⟨Palette.zCoeff X, hz, (hl.wide hS ht hf hp hx₀ hj).weaken ?_⟩
  intro d hd
  have hM : M ≤ 2 * X ^ 4 :=
    hm.trans ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)))
  have hK := (abs_le.mp (Palette.angular_close X hM (hu d hd.1))).1
  unfold Thin.profile
  linarith only [hK, mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

end OAI.NumberTheory.RankCircuits.Window
