/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Sigma

/-!
# Division by a simple zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

namespace Theta

variable {T : Theta} {d e : ℤ} {z w : Z} {f g : Z → ℂ}

/-- First derivative in local trivialization. -/
def diff (T : Theta) (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : ℂ := deriv (T.trace d z f x) 0

lemma diff_period (hp : Period d f) (z) : Period d (T.diff d z f) := by
  intro l hl x
  rw [diff, T.trace_period hp hl, diff, deriv_const_mul_field]

lemma Sec.diff_mul (hf : T.Sec d z f) {e w} (hg : T.Sec e w g) (x) :
    T.diff (d + e) (z + w) (fun u ↦ f u * g u) x =
      T.diff d z f x * g x + f x * T.diff e w g x := by
  unfold diff
  rw [trace_mul, deriv_fun_mul (hf.hol x).ana.differentiableAt
    (hg.hol x).ana.differentiableAt, trace_zero, trace_zero]

lemma Sec.diff_pull (hf : T.Sec d z f) (n : ℕ) (x) :
    T.diff ((n : ℤ) ^ 2 * d) (n • z) (fun u ↦ f (n • u)) x =
      T.diff d z f (n • x) * n := by
  have e := T.trace_pull d z f n x
  simp only [natCast_zsmul, nsmul_eq_mul] at e
  rw [diff, e]
  have a := (hf.hol (n • x)).ana.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id' (0 : ℂ)).const_mul (n : ℂ)) (by simp)
  simpa [Function.comp_def, diff] using! a.deriv

lemma ana_dslope {f : ℂ → ℂ} {x} (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (dslope f x) x :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_dslope h

lemma Sec.divide (hf : T.Sec d z f) (hg : T.Sec e w g)
    (h : ∀ x, g x = 0 → f x = 0 ∧ T.diff e w g x ≠ 0) :
    ∃ v, T.Sec (d-e) (z-w) v ∧ ∀ x, f x = g x * v x := by
  classical
  let v := fun x ↦ if g x = 0 then T.diff d z f x / T.diff e w g x else f x / g x
  have eq (x) : f x = g x * v x := by
    by_cases hx : g x = 0
    · rw [hx,zero_mul]; exact (h x hx).1
    · simp [v,hx]; field_simp
  refine ⟨v, ⟨?_,?_⟩, eq⟩
  · intro l hl x
    unfold v
    simp only [show g (l+x) = 0 ↔ g x = 0 from hg.per.zero_iff (by simp [hl])]
    split
    · exact ((diff_period hf.per z).div (diff_period hg.per w)) hl x
    · exact (hf.per.div hg.per) hl x

  · intro x
    rcases ne_or_eq (g x) 0 with hx|hx
    · refine ((hf.hol x).div (hg.hol x) hx).congr ?_
      exact ((hg.hol x).eventually_ne hx).mono fun y hy ↦ (ite_eq_right hy).symm
    obtain ⟨hfx,hd⟩ := h x hx
    have hd' : dslope (T.trace e w g x) 0 0 ≠ 0 := by rwa [dslope_same]
    have ag := ana_dslope (hg.hol x).ana
    refine ((ana_dslope (hf.hol x).ana).div ag hd').congr ?_
    filter_upwards [ag.continuousAt.eventually_ne hd'] with t ht
    rw [Pi.div_apply]
    rcases ne_or_eq t 0 with ht'|rfl
    · rw [div_eq_iff ht, dslope_of_ne _ ht', dslope_of_ne _ ht',
          slope_def_field,slope_def_field,trace_zero,trace_zero,hfx,hx,sub_zero,sub_zero]
      have hh := congrFun (T.trace_mul e (d-e) w (z-w) g v x) t
      rw [add_sub_cancel,add_sub_cancel,←funext eq] at hh
      rw [hh]; ring
    · rw [dslope_same,dslope_same,trace_zero]; exact (ite_eq_left hx).symm

lemma Sec.divide_psi (hf : T.Sec d z f) {a} (ha : f (-a) = 0) :
    ∃ v, T.Sec (d-1) (z-a) v ∧ ∀ x, f x = T.psi a x * v x := by
  refine hf.divide (T.sec_psi a) ?_
  intro x hx
  rw [psi_eq_zero] at hx
  have e : pr x = pr (-a) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hx
  refine ⟨(hf.per.zero_iff e).mpr ha, ?_⟩
  rw [diff, (T.deriv_trace_psi_period (by rw [map_add,hx])).deriv]
  exact mul_ne_zero (eps_ne _) (phase.ne_zero _ _)

lemma sec_local {f} (h : ∀ x, ∃ e w g, T.Sec e w g ∧
    T.Sec (d+e) (z+w) (fun y ↦ f y * g y) ∧ g x ≠ 0) : T.Sec d z f where
  per l hl x := by
    obtain ⟨e,w,g,hg,hfg,hx⟩ := h x
    apply mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero e (mult_ne l x)) hx)
    rw [←hg.per hl]
    have a := hfg.per hl x
    rw [a,zpow_add₀ (mult_ne l x), hg.per hl]; ac_rfl
  hol x := by
    obtain ⟨e,w,g,hg,hfg,hx⟩ := h x
    have a := (hfg.hol x).div (hg.hol x) hx
    rw [add_sub_cancel_right,add_sub_cancel_right] at a
    exact a.congr (((hg.hol x).eventually_ne hx).mono fun _ hy ↦ mul_div_cancel_right₀ _ hy)

/-- Gluing compatible fractions with no common base point. -/
lemma sec_glue {ι : Type*} {e : ι → ℤ} {w : ι → Z} {g f : ι → Z → ℂ}
    (hg : ∀ i, T.Sec (e i) (w i) (g i))
    (hf : ∀ i, T.Sec (d+e i) (z+w i) (f i))
    (compat : ∀ i j x, f i x * g j x = f j x * g i x)
    (cover : ∀ x, ∃ i, g i x ≠ 0) :
    ∃ v, T.Sec d z v ∧ ∀ i x, f i x = v x * g i x := by
  choose k hk using cover
  let v := fun x ↦ f (k x) x / g (k x) x
  have eq (i x) : f i x = v x * g i x := by
    unfold v
    rw [div_mul_eq_mul_div, eq_div_iff (hk x)]
    exact compat i (k x) x
  exact ⟨v, sec_local fun x ↦ ⟨_,_,_,hg _,(hf _).congr (eq _),hk x⟩, eq⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC
