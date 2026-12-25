/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW

open Filter Set Window DirSeries
open scoped Topology

/-- Continue the differential equation, avoiding division by L at a possible zero.
If F has a zero of finite positive order, the derivative loses one order,
whereas multiplication by the analytic function G can only add zeros. -/
private lemma continue_log {F G : ℂ → ℂ} (d : Differentiable ℂ F)
    (g : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ G z)
    (right : ∀ x : ℝ, 1 < x → F x ≠ 0 ∧ logDeriv F x = G x) :
    ∀ s : ℂ, 0 < s.re → F s ≠ 0 := by
  intro s hs
  let U := {z : ℂ | 0 < z.re}
  have hg : AnalyticOnNhd ℂ G U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (g z hz).differentiableWithinAt) (half_open _)
  have eq : EqOn (deriv F) (G * F) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ => (d.analyticAt z).deriv) (fun z hz => (hg z hz).mul (d.analyticAt z))
      (half_conn 0) (z₀ := ((1 : ℝ) : ℂ)) (by simp [U]) (axis_freq _ 1 ?_)
    intro x hx
    exact (div_eq_iff (right x hx).1).mp (right x hx).2
  intro hz
  have ht : analyticOrderAt F s ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ d.analyticAt]
    exact fun e => (right 2 (by norm_num)).1 (congrFun e ((2 : ℝ) : ℂ))
  have h : analyticOrderAt (deriv F) s + 1 = analyticOrderAt F s := by
    simpa [hz] using (d.analyticAt s).analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_congr (eq.eventuallyEq_of_mem ((half_open _).mem_nhds hs)),
    analyticOrderAt_mul (hg s hs) (d.analyticAt s)] at h
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ht
  rw [← hk] at h
  have q : (k : ℕ∞) + 1 ≤ k := (add_le_add_left (le_add_self) _).trans h.le
  exact (Nat.not_succ_le_self k) (by exact_mod_cast q)

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (transform transform_lap ampl_sum)

/-- On the real axis the prime-power series itself is real. -/
private lemma tone_real (T : Table) {a : ℝ} (ha : 1 < a) :
    ((T.tone a).re : ℂ) = T.tone a := by
  have habs := T.tone_abs (s := (a : ℂ)) (by simpa using (by linarith : 1 / 2 < a))
  refine (Complex.ofRealCLM.hasSum (ampl_sum T habs)).unique
    (habs.hasSum.congr_fun (fun q => ?_))
  rw [← T.ampl_term]
  simp

/-- No prime power lies within one step of zero. -/
lemma transform_zero (A : PP → ℝ) (x : ℝ) (hx : x ≤ width) : transform A x = 0 := by
  have he (q : PP) : max (x - q.y) 0 = 0 := by
    have hy : width ≤ q.y := width_lt_half.le.trans ((half_le_logp q.p).trans
      (le_mul_of_one_le_left (logp_pos q.p).le (by exact_mod_cast q.k_pos)))
    exact max_eq_right (sub_nonpos.mpr (hx.trans hy))
  simp [transform, he]

/-- A bounded second difference continues the logarithmic derivative.
Only its values at real arguments greater than one are needed. -/
theorem continue_ramps {T : Table} {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hlog : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s)
    (hb : boundedKernel (second (transform T.ampl))) :
    ∀ s : ℂ, 0 < s.re → L (s + 1) ≠ 0 := by
  let f := transform T.ampl
  have hc : Continuous f := (transform_lap T (s := 2) (by norm_num)).continuous
  have hd : Continuous (second f) := by
    unfold second
    fun_prop
  -- Undo the Laplace multiplier. It has no zero in the open right half-plane.
  let G := fun s => -(xlap (second f) s * s ^ 2) / multiplier s
  have hg (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ G s :=
    ((xlap_diff hd hb hs).mul (differentiableAt_id.pow 2)).neg.div
      (by
        unfold multiplier
        fun_prop) (multiplier_ne hs)
  refine continue_log (hL.comp (differentiable_id.add_const _)) hg ?_
  intro a ha
  have ht := hlog a (by simpa using (by linarith : 1 / 2 < a))
  refine ⟨ht.1, ?_⟩
  change logDeriv (fun z => L (z + 1)) (a : ℂ) = G a
  have eq := xlap_second (transform_lap T ha) (transform_zero T.ampl) (by linarith)
  rw [tone_real T ha] at eq
  rw [logDeriv_apply, deriv_comp_add_const]
  change logDeriv L (a + 1) = _
  rw [ht.2]
  unfold G f
  rw [eq, eq_div_iff (multiplier_ne (by simpa using (by linarith : 0 < a)))]
  ring

end OAI.NumberTheory.RankCircuits.HW
