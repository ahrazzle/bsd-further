/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Inner product rigidity

Two crossed placements bound pairs of derivatives of the norm. Testing those
derivatives on the diagonals of a parallelogram gives the parallelogram law.
See `ShiftedCrossingCost.innerProductSpace`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Shorten

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement.
-/
@[expose]
public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E),
    ‖x‖ = 1 → ‖y‖ = 1
      → ∀ t u δ : ℝ,
        0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2
          → ∀ p m : E,
            t + u
              ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
                (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) (h : r < ‖L‖)
    : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  exact hz.elim (fun h ↦ ⟨z, h⟩) fun h ↦ ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt
    {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y) (hz : r * ‖z‖ < t * f z + u * g z)
    : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (- f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (- g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * - f z + u * - g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using
      ((dx.const_mul t).add (dy.const_mul u)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs :=
    hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
      |>.limsup_slope_le' (Set.notMem_Ioi.mpr le_rfl)
        (show t * - f z + u * - g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/--
Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease.
-/
theorem ShiftedCrossingCost.smooth_dual
    {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hf : HasFDerivAt (‖·‖) f x)
    (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    : ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A :=
    (Real.sqrt_lt (by linarith) hA₀).mpr (by dsimp [δ]; linarith)
  have hminus : Real.sqrt (S - δ) < B :=
    (Real.sqrt_lt (by linarith) hB₀).mpr (by dsimp [δ]; linarith)
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em :=
    eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
      (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m))) (max_lt h₁ h₂)

end

end

end

section -- Norm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/--
At differentiability points the two derivatives norm their own vectors.
Testing the dual estimate on the diagonals and using continuity gives the
lower parallelogram bound everywhere.
-/
private theorem ShiftedCrossingCost.parallelogram_ge
    [FiniteDimensional ℝ V] (cost : ShiftedCrossingCost V) (x y : V)
    : 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have hd := dense_differentiableAt_norm (E := V)
  refine (hd.prod hd).induction
    (P := fun z : V × V => 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ ‖z.1 + z.2‖ ^ 2 + ‖z.1 - z.2‖ ^ 2)
    ?_ (isClosed_le (by fun_prop) (by fun_prop)) (x, y)
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  change DifferentiableAt ℝ (‖·‖) a at ha
  change DifferentiableAt ℝ (‖·‖) b at hb
  dsimp only
  refine (eq_or_ne a 0).elim (fun h ↦ by simp [h, two_mul]) fun h ↦ ?_
  refine (eq_or_ne b 0).elim (fun k ↦ by simp [k, two_mul]) fun k ↦ ?_
  have normed (z : V) (hz : z ≠ 0) (hd : DifferentiableAt ℝ (‖·‖) z) :=
    hd.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hz))
  have dual :=
    cost.smooth_dual (norm_smul_inv_norm (𝕜 := ℝ) h) (norm_smul_inv_norm (𝕜 := ℝ) k) (normed a h ha)
      (normed b k hb) (norm_pos_iff.mpr h) (norm_pos_iff.mpr k)
  let f := ‖a‖ • fderiv ℝ (‖·‖) a
  let g := ‖b‖ • fderiv ℝ (‖·‖) b
  have bound (L : V →L[ℝ] ℝ) (z : V) : 2 * L z ≤ ‖L‖ ^ 2 + ‖z‖ ^ 2 := by
    nlinarith [(Real.le_norm_self (L z)).trans (L.le_opNorm z), sq_nonneg (‖L‖ - ‖z‖)]
  have hp := bound (f + g) (a + b)
  have hm := bound (f - g) (a - b)
  simp only [map_add, map_sub, add_apply, sub_apply, smul_apply, smul_eq_mul, f, g,
      ha.fderiv_norm_self, hb.fderiv_norm_self]
    at hp hm
  linarith only [hp,hm,dual]

/-- The two crossed placements force the norm to come from a real inner product. -/
public theorem ShiftedCrossingCost.innerProductSpace
    [FiniteDimensional ℝ V] (cost : ShiftedCrossingCost V)
    : Nonempty (InnerProductSpace ℝ V) := by
  refine ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ ?_⟩
  have h := cost.parallelogram_ge (a + b) (a - b)
  have hp : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hm : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h
  linarith only [h, cost.parallelogram_ge a b]

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
