/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frames.Minimum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Minkowski's theorem and lattice point counting for real frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory Module
open scoped Pointwise

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Form represented by a frame. -/
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g

theorem eval_gram (g : GL n ℝ) (x : n → ℝ) : (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by
  simp [gram, eval_pull]

theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull]

theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det ^ 2 := by simp [mat_gram, det_mul, sq]

theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g * k) := pull_pull ..

theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp)]

/-- Basis of `ℝⁿ` formed by the columns of a frame `g`. -/
private def frameBasis (g : GL n ℝ) : Basis n ℝ (n → ℝ) :=
  (Pi.basisFun ℝ n).map (GeneralLinearGroup.toLin g).toLinearEquiv

/-- Lattice `g(ℤⁿ)` spanned by the columns of `g`. -/
private abbrev frameLat (g : GL n ℝ) : AddSubgroup (n → ℝ) :=
  (Submodule.span ℤ (Set.range (frameBasis g))).toAddSubgroup

private theorem frameBasis_apply (g : GL n ℝ) (i : n)
    : frameBasis g i = g.val *ᵥ Pi.single i 1 := by
  simp [frameBasis, GeneralLinearGroup.toLin]

private theorem vol_fund (g : GL n ℝ)
    : volume (ZSpan.fundamentalDomain (frameBasis g)) = ENNReal.ofReal |g.val.det| := by
  have h : Matrix.of (frameBasis g) = g.valᵀ := by ext i j; simp [frameBasis_apply, mulVec_single]
  rw [ZSpan.volume_fundamentalDomain, h, det_transpose]

private theorem frameLat_mem (g : GL n ℝ) (x : n → ℝ)
    : x ∈ frameLat g ↔ ∃ z : n → ℤ, x = g.val *ᵥ zv z := by
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun z => ?_
  have h : ∑ i, z i • frameBasis g i = g.val *ᵥ zv z := by
    ext i; simp [frameBasis_apply, mulVec_single, mulVec, dotProduct, mul_comm]
  rw [h, eq_comm]

theorem minkowski [Nonempty n] (p : SPD n)
    : (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g, rfl⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have ht : t ^ 2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  -- Enough to show `t ^ card n ≤ |det g|`; otherwise Minkowski finds a nonzero
  -- vector of `g(ℤⁿ)` in the open sup-norm ball of radius `t` (volume `(2t) ^ card n`).
  suffices hdet : t ^ Fintype.card n ≤ |g.val.det| by
    change (minSq (gram g) / c) ^ Fintype.card n ≤ _
    rw [← ht, pow_right_comm, ← gram, det_gram, ← sq_abs g.val.det]
    exact pow_le_pow_left₀ (pow_nonneg tp.le _) hdet 2
  by_contra! hlt
  have hvol
      : volume (ZSpan.fundamentalDomain (frameBasis g)) * 2 ^ finrank ℝ (n → ℝ)
        < volume (Metric.ball (0 : n → ℝ) t) := by
    rw [vol_fund, finrank_pi, Real.volume_pi_ball 0 tp, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    rw [mul_pow, mul_comm (2 ^ _)]
    exact mul_lt_mul_of_pos_right hlt (by positivity)
  -- The `ℤ`-span of a basis is a discrete subgroup, hence countable (Mathlib).
  have : Countable (frameLat g) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (frameBasis g))))
  obtain ⟨x, hx0, hx⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (frameBasis g) volume)
      (fun _ hy => by simpa using hy)
      (convex_ball 0 t) hvol
  obtain ⟨z, hz⟩ := (frameLat_mem g x).mp x.2
  have hz0 : z ≠ 0 := fun h => hx0 (Subtype.ext (by simp [hz, h]))
  have hnorm : ‖g.val *ᵥ zv z‖ < t := by simpa [hz] using hx
  have hsmall : (gram g).eval (zv z) < minSq (gram g) := by
    rw [eval_gram]
    exact (dot_le_sup_sq _).trans_lt <|
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero) cp).trans_eq
        (by rw [ht, mul_div_cancel₀ _ cp.ne'])
  exact (minSq_le (gram g) hz0).not_gt hsmall

theorem minSq_mul_dual [Nonempty n] (p : SPD n)
    : minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ) ^ 2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h :=
    mul_le_mul (minkowski p) (minkowski p⁻¹) (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _)
      p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv, Ring.inverse_eq_inv,
      mul_inv_cancel₀ p.det_pos.ne']
    at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h

def ballPts (g : GL n ℝ) (R : ℝ) : Set (n → ℤ) := {z | ‖g.val *ᵥ zv z‖ ≤ R}

theorem finite_ballPts (g : GL n ℝ) (R : ℝ) : (ballPts g R).Finite := by
  refine (finite_z_sublevel (gram g) (Fintype.card n * R ^ 2)).subset ?_
  intro z hz
  change (_ : ℝ) ≤ _
  rw [eval_gram]
  exact (dot_le_sup_sq _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _))

open Filter in
theorem card_ballPts (g : GL n ℝ)
    : ∀ᶠ R in atTop,
      (Nat.card (ballPts g R) : ℝ) ≤ (4*R)^Fintype.card n / |g.val.det| := by
  let b := frameBasis g
  let F := ZSpan.fundamentalDomain b
  filter_upwards [eventually_ge_atTop (∑ i, ‖b i‖), eventually_ge_atTop 0] with R hR hR0
  let := (finite_ballPts g R).fintype
  -- Translate `F` by each `g z ∈ g(ℤⁿ)` with `‖g z‖ ≤ R`; these are disjoint inside `closedBall 0 (2R)`.
  let v (z : ballPts g R) : frameLat g := ⟨g.val *ᵥ zv z.val, (frameLat_mem g _).mpr ⟨z.val, rfl⟩⟩
  let f (z : ballPts g R) := v z +ᵥ F
  have meas z : NullMeasurableSet (f z) volume :=
    ((ZSpan.fundamentalDomain_measurableSet b).const_vadd _).nullMeasurableSet
  have vol z : volume (f z) = ENNReal.ofReal |g.val.det| := by rw [measure_vadd, vol_fund]
  have inj : Function.Injective v := fun z w eqv => Subtype.ext (zv_injective (by
    simpa [v, mulVec_mulVec] using congrArg (g⁻¹.val *ᵥ ·) (congrArg Subtype.val eqv)))
  have disj : Pairwise (Function.onFun (AEDisjoint volume) f) :=
    (ZSpan.isAddFundamentalDomain' b volume).aedisjoint.comp_of_injective inj
  have sub : (⋃ z, f z) ⊆ Metric.closedBall (0 : n → ℝ) (2 * R) := by
    refine Set.iUnion_subset fun z => ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y‖ ≤ ∑ i, ‖b i‖ := ZSpan.fract_eq_self.mpr hy ▸ ZSpan.norm_fract_le b y
    simpa [Metric.mem_closedBall, dist_zero_right, v, two_mul] using
      (norm_add_le _ _).trans (add_le_add z.property (hy'.trans hR))
  have bound := measure_mono (μ := volume) sub
  rw [measure_iUnion₀ disj meas, tsum_fintype, Real.volume_pi_closedBall 0 (by linarith),
      show 2 * (2 * R) = 4 * R by ring]
    at bound
  simp only [vol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  have hdet : 0 < |g.val.det| := abs_pos.mpr g.det.ne_zero
  rw [le_div_iff₀ hdet, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.card_eq_fintype_card]
  exact bound

end OAI.NumberTheory.RankCircuits.Frames
