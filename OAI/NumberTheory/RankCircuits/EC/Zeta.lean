/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Coord

/-!
# Meromorphicity criterion for zeta sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open Filter Topology Classical OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

/-- Arch nonholomorphic correction at a chart increment. -/
def tail : ℂ →+ ℂ where
  toFun t := 2 * Real.pi * Complex.I * Z.v (T.chart.symm t) / T.s
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, add_div]

lemma zeta_near (P) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ),
      T.zeta (P + pr (T.chart.symm t)) - T.tail t =
        (if P = 0 then 1 / t else 0) + g t := by
  rcases eq_or_ne P 0 with rfl|hp
  · let g := fun t ↦ L0 T.tau (t/T.s) / T.s
    refine ⟨g, ((L0_joint _).slice.comp_of_eq (analyticAt_id.div_const)
      (zero_div T.s)).div_const, ?_⟩
    rw [←nhdsNE_sup_pure, eventually_sup]
    refine ⟨?_, by simp [g,L0_zero]⟩
    have a := (T.tends_inc_ne 0).eventually (eventually_pr_ne 0 0)
    simp only [zero_add] at a
    filter_upwards [a,self_mem_nhdsWithin] with t ht ht0
    change t ≠ 0 at ht0
    rw [zero_add,T.zeta_coord ht,L_regular ((T.coord_lat _).not.mpr ht),
      coord_chart_symm]
    simp [tail,g]

    field_simp [T.sne]; ring
  · obtain ⟨x,rfl⟩ := pr_surjective P
    refine ⟨fun t ↦ (L T.tau (T.coord x+t/T.s)+2*Real.pi*Complex.I*Z.v x)/T.s, ?_, ?_⟩
    · exact (((L_joint ((T.coord_lat _).not.mpr hp)).slice.comp_of_eq
        (analyticAt_const.add analyticAt_id.div_const) (by simp)).add analyticAt_const).div_const
    · have a := ((continuous_pr.tendsto x).comp (T.tendsto_inc x)).eventually_ne hp
      filter_upwards [a] with t ht
      rw [←map_add,T.zeta_coord ht,ite_eq_right hp]
      simp [tail]; ring

/-- f(u) ζ(nu+P), filled at poles (assumes f vanishes over them). -/
def withZeta (d : ℤ) (z : Z) (f : Z → ℂ) (n : ℤ) (P : Pt) (u : Z) : ℂ :=
  if n • pr u + P = 0 then T.diff d z f u / n else f u * T.zeta (n • pr u + P)

/-- Holomorphic up to a tail term. -/
structure Mild (d : ℤ) (z : Z) (f g : Z → ℂ) : Prop where
  per : Period d f
  ana : ∀ x, AnalyticAt ℂ (fun t ↦ T.trace d z f x t - T.tail t * T.trace d z g x t) 0

variable {T} {d : ℤ} {z : Z} {f g f' g' : Z → ℂ}

lemma trace_const_mul (T : Theta) (d z) (c : ℂ) (f x t) :
    T.trace d z (fun u ↦ c * f u) x t = c * T.trace d z f x t :=
  mul_div_assoc ..

lemma Sec.mild (hf : T.Sec d z f) : T.Mild d z f (fun _ ↦ 0) where
  per := hf.per
  ana x := by simpa [trace] using! (hf.hol x).ana

lemma Mild.sec (h : T.Mild d z f g) (e : ∀ u, g u = 0) : T.Sec d z f where
  per := h.per
  hol x := by unfold Hol; simpa [trace,e] using! h.ana x

lemma Mild.add (h : T.Mild d z f g) (h' : T.Mild d z f' g') :
    T.Mild d z (fun u ↦ f u + f' u) (fun u ↦ g u + g' u) where
  per := h.per.add h'.per
  ana x := ((h.ana x).add (h'.ana x)).congr (.of_forall fun t ↦ by
    simp only [Pi.add_apply,trace_add]; ring)

lemma Mild.const_mul (h : T.Mild d z f g) (c : ℂ) :
    T.Mild d z (fun u ↦ c * f u) (fun u ↦ c * g u) where
  per l hl x := by dsimp; rw [h.per hl]; ring
  ana x := (analyticAt_const (v := c) |>.mul (h.ana x)).congr
    (.of_forall fun t ↦ by simp only [Pi.mul_apply,trace_const_mul]; ring)

lemma Mild.sub (h : T.Mild d z f g) (h' : T.Mild d z f' g') :
    T.Mild d z (fun u ↦ f u - f' u) (fun u ↦ g u - g' u) := by
  simpa [sub_eq_add_neg] using h.add (h'.const_mul (-1))

lemma Mild.sum {ι : Type*} {s : Finset ι} {f g : ι → Z → ℂ}
    (h : ∀ i ∈ s, T.Mild d z (f i) (g i)) :
    T.Mild d z (fun u ↦ ∑ i ∈ s, f i u) (fun u ↦ ∑ i ∈ s, g i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using (T.sec_zero d z).mild
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj ↦ h _ (by simp [hj]))

lemma withZeta_of_ne (T : Theta) (d z f) {n : ℤ} {P : Pt} {u}
    (h : n • pr u + P ≠ 0) :
    T.withZeta d z f n P u = f u * T.zeta (n • pr u + P) := ite_eq_right h

lemma Sec.withZeta (hf : T.Sec d z f) (n : ℤ) (P : Pt)
    (hv : ∀ u, n • pr u + P = 0 → f u = 0) :
    T.Mild d z (T.withZeta d z f n P) (fun u ↦ n * f u) := by
  constructor
  · intro l hl x
    simp only [Theta.withZeta,map_add,hl,zero_add]
    split
    · rw [diff_period hf.per z hl,mul_div_assoc]
    · rw [hf.per hl,mul_assoc]
  intro x
  let Q := n • pr x + P
  obtain ⟨g,hg,eg⟩ := T.zeta_near Q
  have an : AnalyticAt ℂ (fun t : ℂ ↦ n • t) 0 := by
    simp only [zsmul_eq_mul]; fun_prop
  have tr := (hf.hol x).ana
  -- For Q = 0 and n ≠ 0, the trace vanishes at zero and cancels the pole of 1 / (n * t).
  have ha := (tr.mul (hg.comp_of_eq an (smul_zero _))).add
    ((analyticAt_const (v := if Q = 0 then (n:ℂ)⁻¹ else 0)).mul (ana_dslope tr))
  refine ha.congr ?_
  simp only [EventuallyEq,Pi.add_apply,Pi.mul_apply,Function.comp_apply,trace_const_mul]
  have shift (t) : n • pr (x + T.chart.symm t) + P =
      Q + pr (T.chart.symm (n • t)) := by
    dsimp [Q]; rw [map_add, smul_add,map_zsmul,map_zsmul]; abel
  have tn : Tendsto (fun t : ℂ ↦ n • t) (𝓝 0) (𝓝 0) := by
    simpa using an.continuousAt.tendsto
  -- Near zero the only chart increment that can reach the pole is n • t = 0.
  have isolated := eventually_nhdsWithin_iff.mp
    ((T.tends_inc_ne 0).eventually (eventually_pr_ne 0 (-Q)))
  filter_upwards [tn.eventually eg, tn.eventually isolated] with t e away
  by_cases pole : n • pr (x + T.chart.symm t) + P = 0
  · have ht : n • t = 0 := by
      by_contra h
      rw [shift] at pole
      exact away h (by rw [zero_add, eq_neg_of_add_eq_zero_right pole])
    rcases smul_eq_zero.mp ht with rfl | rfl
    · simp at pole
      subst P
      simp at hv
      simp [Theta.withZeta, trace, hv]
    rw [map_zero, add_zero] at pole
    rw [dslope_same, trace_zero, trace_zero, map_zero, zero_mul, sub_zero,
      hv x pole, Theta.withZeta, ite_eq_left pole, ite_eq_left (show Q = 0 from pole), diff]
    ring
  conv_rhs =>
    lhs
    rw [trace, T.withZeta_of_ne _ _ _ pole, shift, sub_eq_iff_eq_add.mp e, map_zsmul]
  split
  · rename_i h
    have ht : t ≠ 0 := by
      rintro rfl
      apply pole
      rwa [map_zero, add_zero]
    rw [dslope_of_ne _ ht, slope_def_field, trace_zero, hv x h]
    simp only [trace, zsmul_eq_mul]
    ring
  · simp only [trace, zsmul_eq_mul]
    ring

/-- Translation case. -/
noncomputable def residue (T : Theta) (d : ℤ) (z : Z) (f : Z → ℂ) (P : Pt) := T.withZeta d z f 1 P

lemma residue_eq (T : Theta) (d z f P x) :
    T.residue d z f P x =
    if pr x + P = 0 then T.diff d z f x else f x * T.zeta (pr x + P) := by
  simp [residue, withZeta]

lemma Sec.residue (hf : T.Sec d z f) (P : Pt) (hv : ∀ u, pr u + P = 0 → f u = 0) :
    T.Mild d z (T.residue d z f P) f := by
  simpa [Theta.residue] using hf.withZeta 1 P (by simpa)

lemma diff_psi (T : Theta) (a) : T.diff 1 a (T.psi a) (-a) = 1 := by
  rw [diff, (T.deriv_trace_psi_period (by simp)).deriv]
  simp [phase.neg_right]

lemma sec_zeta_pair (T : Theta) {a b} (hab : pr a ≠ pr b) :
    ∃ f, T.Sec 2 (a+b) f ∧ f (-a) = T.psi b (-a) ∧
      ∀ u, pr u + pr a ≠ 0 → pr u + pr b ≠ 0 →
        f u = T.psi a u * T.psi b u * (T.zeta (pr u + pr a) - T.zeta (pr u + pr b)) := by
  let g := fun u ↦ T.psi a u * T.psi b u
  have hg : T.Sec 2 (a+b) g := (T.sec_psi a).mul (T.sec_psi b)
  let r := T.residue 2 (a+b) g
  have rs : T.Sec 2 (a+b) (fun u ↦ r (pr a) u - r (pr b) u) :=
    ((hg.residue (pr a) (by intro u h; simp [g,h])).sub
      (hg.residue (pr b) (by intro u h; simp [g,h]))).sec fun _ ↦ sub_self _
  have hne : pr (-a) + pr b ≠ 0 := by rw [map_neg]; exact mt neg_add_eq_zero.mp hab
  have dg : T.diff 2 (a+b) g (-a) = T.psi b (-a) := by
    simpa [diff_psi,show T.psi a (-a) = 0 by simp] using
      (T.sec_psi a).diff_mul (T.sec_psi b) (-a)
  refine ⟨_,rs,?_,?_⟩
  · dsimp only [r]
    rw [residue_eq, ite_eq_left (by simp), residue_eq, ite_eq_right hne,dg,
      show g (-a) = 0 by simp [g],zero_mul,sub_zero]
  · intro u hu hu'
    dsimp only [r]
    rw [residue_eq,ite_eq_right hu,residue_eq,ite_eq_right hu',←mul_sub]

lemma Sec.zeta_pair {a b} (hf : T.Sec 2 (a+b) f) (hab : pr a ≠ pr b) :
    ∃ c : ℂ, ∀ u, pr u + pr a ≠ 0 → pr u + pr b ≠ 0 →
      f u / (T.psi a u * T.psi b u) = c + f (-a) / T.psi b (-a) *
        (T.zeta (pr u + pr a) - T.zeta (pr u + pr b)) := by
  obtain ⟨g,hg,h0,e⟩ := T.sec_zeta_pair hab
  let k := f (-a) / T.psi b (-a)
  have ne : T.psi b (-a) ≠ 0 := by rwa [Ne,psi_eq_zero,map_neg,neg_add_eq_zero]
  obtain ⟨v,hv,ev⟩ := (hf.sub (hg.const_mul k)).divide_psi (a := a) (by simp [k,h0,ne])
  norm_num at hv
  obtain ⟨c,ec⟩ := hv.factor_one
  refine ⟨c, fun u hu hu' ↦ ?_⟩
  rw [div_eq_iff (by simp [hu,hu']),sub_eq_iff_eq_add.mp (ev u),ec]
  rw [e u hu hu']
  unfold k; ring

end Theta
end OAI.NumberTheory.RankCircuits.EC
