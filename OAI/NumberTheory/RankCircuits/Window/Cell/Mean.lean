/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

/-- Mean obtained exactly by averaging finitely many translates. -/
inductive ShiftMean : (ℝ → ℝ) → ℝ → Prop
  | const (c) : ShiftMean (fun _ => c) c
  | step {f c} (d : ℝ) : ShiftMean (fun t => (f t + f (t + d)) / 2) c → ShiftMean f c

namespace ShiftMean

variable {f g : ℝ → ℝ} {c b : ℝ}

lemma of_eq (h : ∀ t, f t = c) : ShiftMean f c := by
  rw [show f = (fun _ => c) by ext; apply h]
  exact const c

lemma of_step (d : ℝ) (h : ∀ t, (f t + f (t+d))/2 = c) : ShiftMean f c :=
  step d (of_eq h)

lemma congr (h : ShiftMean f c) (he : ∀ t, g t = f t) : ShiftMean g c := funext he ▸ h

lemma le (h : ShiftMean f c) (hb : ∀ t, f t ≤ b) : c ≤ b := by
  induction h with
  | const => exact hb 0
  | step d _ ih => exact ih (fun t => by linarith [hb t, hb (t+d)])

lemma affine (h : ShiftMean f c) (a z : ℝ) :
    ShiftMean (fun t => z + a * f t) (z+a*c) := by
  induction h with
  | const => exact const _
  | step d _ ih => exact step d (ih.congr (by intro; ring))

lemma avg (h : ShiftMean f c) (d : ℝ) :
    ShiftMean (fun t => (f t + f (t+d))/2) c := by
  induction h with
  | const => exact of_eq (by intro; ring)
  | step e _ ih =>
      exact step e (ih.congr (by intro t; rw [add_right_comm t e d]; ring))

lemma add (h : ShiftMean f c) (k : ShiftMean g b) :
    ShiftMean (fun t => f t + g t) (c+b) := by
  induction h generalizing g with
  | const z => simpa using k.affine 1 z
  | step d _ ih => exact step d ((ih (k.avg d)).congr (by intro; ring))

lemma mul (h : ShiftMean f c) (a : ℝ) : ShiftMean (fun t => a * f t) (a*c) := by
  simpa using h.affine a 0

end ShiftMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrate at each translation, then take the shift mean. -/
structure IntegralMean (μ : Measure Ω) (f : ℝ → Ω → ℝ) (c : ℝ) : Prop where
  int : ∀ t, Integrable (f t) μ
  mean : ShiftMean (fun t => ∫ a, f t a ∂μ) c

/-- Mean over the product measure `μ.prod μ` and the translation parameter. -/
abbrev TwinMean (μ : Measure Ω) := IntegralMean (μ.prod μ)

namespace IntegralMean

variable {μ : Measure Ω} {f g : ℝ → Ω → ℝ} {c b : ℝ}

lemma comp {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {p : Ω' → Ω}
    (h : IntegralMean μ f c) (hp : MeasurePreserving p ν μ) :
    IntegralMean ν (fun t a => f t (p a)) c :=
  ⟨fun t => hp.integrable_comp_of_integrable (h.int t),
    h.mean.congr (fun t => int_map hp (f t) (h.int t).aestronglyMeasurable)⟩

lemma le [IsProbabilityMeasure μ] (h : IntegralMean μ f c) (hb : ∀ t a, f t a ≤ b) :
    c ≤ b := by
  apply h.mean.le
  intro t
  simpa using integral_mono (h.int t) (integrable_const b) (hb t)

lemma const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : IntegralMean μ (fun _ _ => c) c :=
  ⟨fun _ => integrable_const _, ShiftMean.of_eq (by simp)⟩

lemma add (h : IntegralMean μ f c) (k : IntegralMean μ g b) :
    IntegralMean μ (fun t a => f t a + g t a) (c + b) :=
  ⟨fun t => (h.int t).add (k.int t),
    (h.mean.add k.mean).congr (fun _ => integral_add (h.int _) (k.int _))⟩

lemma mul (h : IntegralMean μ f c) (w : ℝ) :
    IntegralMean μ (fun t a => w * f t a) (w * c) :=
  ⟨fun t => (h.int t).const_mul _, (h.mean.mul w).congr (fun _ => integral_const_mul ..)⟩

lemma sub (h : IntegralMean μ f c) (k : IntegralMean μ g b) :
    IntegralMean μ (fun t a => f t a - g t a) (c - b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ → Ω → ℝ} {C : ι → ℝ}

lemma sum (h : ∀ i ∈ s, IntegralMean μ (F i) (C i)) :
    IntegralMean μ (fun t a => ∑ i ∈ s, F i t a) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => integrable_zero .., ShiftMean.of_eq (by simp)⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have rest := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (h i (Finset.mem_insert_self ..)).add rest

end IntegralMean

end OAI.NumberTheory.RankCircuits.Window
