/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Lap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open DirSeries Window MeasureTheory Set Filter

/-- Bounded prime power readings. -/
structure Table where
  a : PP → ℝ
  bound : ∀ q, |a q| ≤ 2

namespace Table

variable (T : Table)

def coeff (q : PP) : ℂ := T.a q / q.k

lemma coeff_norm (q : PP) : ‖T.coeff q‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ q.k := by exact_mod_cast q.k_pos
  simp [coeff]
  cash [T.bound q]

lemma coeff_diff (q : PP) : diff T.coeff q = (T.a q : ℂ) * (logp q.p : ℂ) := by
  unfold diff coeff PP.y
  change _ * ((q.k * logp q.p : ℝ) : ℂ) = _
  push_cast
  have hp : (q.k : ℂ) ≠ 0 := by exact_mod_cast q.k_pos.ne'
  field_simp

lemma coeff_abs {σ : ℝ} (h : 1 < σ) : Abs T.coeff σ :=
  abs_of_bound h 2 (by norm_num) T.coeff_norm

def tone (s : ℂ) : ℂ := total (diff T.coeff) (s+1/2)

lemma tone_abs {s : ℂ} (hs : 1/2 < s.re) : Abs (diff T.coeff) (s+1/2).re := by
  obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; cash)
  exact (T.coeff_abs hu).diff h

end Table

def inc (i : PPIdx) : PP := (i.1, ⟨ppow i, by unfold ppow; split <;> decide⟩)

lemma inc_inj : Function.Injective inc := by
  rintro ⟨p,_|_⟩ ⟨q,_|_⟩ <;> simp [inc, ppow]

lemma inc_small (i : PPIdx) : (inc i).k ≤ 2 := by
  change ppow i ≤ 2
  unfold ppow; split <;> decide

lemma inc_exists (q : PP) (h : q.k ≤ 2) : ∃ i, inc i = q := by
  obtain h₁ | h₂ : q.k = 1 ∨ q.k = 2 := by have := q.k_pos; omega
  · exact ⟨(q.p,false), Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · exact ⟨(q.p,true), Prod.ext rfl (Subtype.ext h₂.symm)⟩

namespace Table

variable (T : Table)

def ampl (q : PP) : ℝ := T.a q * logp q.p * Real.exp (-q.y/2)

lemma ampl_term (s : ℂ) (q : PP) :
    (T.ampl q : ℂ) * Complex.exp (-s*q.y) = term (diff T.coeff) (s+1/2) q := by
  rw [ampl, term, coeff_diff]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, show -(q.y : ℂ)/2 + -s*q.y = -(s+1/2)*q.y by ring]

end Table
end OAI.NumberTheory.RankCircuits.HW
