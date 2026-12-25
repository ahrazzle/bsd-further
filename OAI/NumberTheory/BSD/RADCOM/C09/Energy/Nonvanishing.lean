/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.ClippedControl
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.RealParts

noncomputable section
open Filter Set
open scoped Quaternion
namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy
namespace Model

open OAI.NumberTheory.RankCircuits
open Window DirSeries HW

variable {B : EvalBase} {G : QGroup} (m : Model B G) {tr : Nat.Primes → ℤ}

private lemma phase (hR : m.R.Trace tr) (p : B.good) (ω : B.Ω p) :
    (m.R.h p ω : ℍ).re = Real.cos (Real.arccos ((tr p : ℝ) / (2 * Real.sqrt p.val.val))) := by
  have hn := qRe_le (m.R.h p ω : ℍ)
  rw [QGroup.norm_coe] at hn
  have hpos : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.prop.pos
  rw [← hR p ω, mul_div_cancel_left₀ _ (by positivity),
    Real.cos_arccos (abs_le.mp hn).1 (abs_le.mp hn).2]

public theorem trace_control (hG : (-1 : ℍ) ∈ G) (hR : m.R.Trace tr)
    (hz : boundedKernel (Window.Z B.good))
    {V : Set Nat.Primes} (hV : Vᶜ.Finite) :
    let θ (p : Nat.Primes) := Real.arccos ((tr p : ℝ) / (2 * Real.sqrt p.val))
    (∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → MixedBound V θ d C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
      |mixed V θ x a b - K V θ x| ≤ ε := by
  intro θ
  apply m.clipped_control hG hz hV (θ := θ)
  · intro p j hj ω
    let g := m.R.h p ω
    have he : (g : ℍ).re = Real.cos (θ p) := m.phase hR p ω
    rcases Finset.mem_Icc.mp hj with ⟨hl,hu⟩
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · simpa using he
    · change ((g ^ 2 : G) : ℍ).re = _
      have e := QGroup.re_mul_pair (g : ℍ) g
      rw [mul_inv_cancel₀ (QGroup.coe_ne_zero _), Quaternion.re_one] at e
      rw [pow_two, Nat.cast_ofNat, Real.cos_two_mul, ← he]
      change ((g : ℍ) * (g : ℍ)).re = _
      linarith

/-- Polynomial control of the trace kernel continues the elliptic logarithm. -/
public theorem price_nonvanishing (hG : (-1 : ℍ) ∈ G) (hR : m.R.Trace tr)
    (hz : boundedKernel (Window.Z B.good)) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    {T : Table} (hag : ∀ᶠ p in cofinite, ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = pairTrace tr p j.val)
    (hlog : ∀ s : ℂ, 1 / 2 < s.re → L (s + 1) ≠ 0 ∧ logDeriv L (s + 1) = - T.tone s)
    : ∀ z : ℂ, 1 < z.re → L z ≠ 0 := by
  let θ (p : Nat.Primes) := Real.arccos ((tr p : ℝ) / (2 * Real.sqrt p.val))
  obtain ⟨⟨C, hC, h⟩, _⟩ := m.trace_control hG hR hz B.cofinite
  -- Passing to the limit at each distance keeps the same bound.
  have hk : boundedKernel (K B.good θ) := by
    refine ⟨C, hC, fun d hd => ?_⟩
    exact le_of_tendsto (mixed_tendsto B.good θ d).abs
      (.of_forall fun t => h d hd t.1 t.2)
  -- Apply the finite correction once, on the original set of good primes.
  have full := bounded_second B.good B.cofinite (T := T) (b := pairTrace tr) hag
    (f := fun i => 2 * Real.cos (ppAngle θ i)) (by
      intro i hi
      apply match_powers
      let p : B.good := ⟨i.1, hi⟩
      obtain ⟨ω⟩ : Nonempty (B.Ω p) := (B.μ p).nonempty_of_neZero
      exact (congrArg (2 * Real.sqrt i.1.val * ·) (m.phase hR p ω).symm).trans (hR p ω)) hk
  intro z hz
  simpa only [sub_add_cancel] using continue_ramps hL hlog full (z - 1) (by simpa)

end Model
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
