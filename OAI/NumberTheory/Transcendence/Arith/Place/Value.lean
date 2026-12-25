/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.RingTheory.Valuation.Integral

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Uniqueness, integral elements and finite support.
-/

@[expose] public section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-!
All facts about `v.abv` below are read off from Mathlib's absolute value
`v.mathlib = v.abv ^ v.deg` (`abv_pow_deg`), which sends `x` to `N(v) ^ n`
when the valuation of `x` is `exp n`.
-/

lemma mathlib_apply (x : K) :
    v.mathlib x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K x) : ℝ) := by
  rw [mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding']

private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

lemma abv_pow_deg_of_valuation {x : K} {n : ℤ} (h : v.valuation K x = exp n) :
    v.abv x ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ n := by
  rw [abv_pow_deg, mathlib_apply, h, toNNReal_exp, NNReal.coe_natCast]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', abv_pow_deg, mathlib_apply,
    NNReal.coe_le_one]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

/-- Since `N(v) = p ^ f` and `v(p) = exp (-e)`, we get `|p|_v ^ (e * f) = p ^ (-(e * f))`. -/
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (by positivity) v.deg_pos.ne').mp
  rw [v.abv_pow_deg_of_valuation v.valuation_resPrime, absNorm_eq, Nat.cast_pow, zpow_neg,
    zpow_natCast, ← pow_mul, inv_pow, deg, mul_comm v.e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

/-- An ultrametric absolute value, viewed as a valuation. -/
private def ultraVal {R : Type*} [CommRing R] [Nontrivial R] {w : AbsoluteValue R ℝ}
    (hw : IsNonarchimedean w) : Valuation R ℝ≥0 where
  toFun x := ⟨w x, w.nonneg x⟩
  map_zero' := Subtype.ext (map_zero w)
  map_one' := Subtype.ext (map_one w)
  map_mul' x y := Subtype.ext (map_mul w x y)
  map_add_le_max' x y := le_max_iff.mpr (le_max_iff.mp (hw x y))

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 :=
  (Valuation.integer.integers (ultraVal hw)).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

/-- The prime ideal is the one below the maximal ideal of the valuation ring of `w`. -/
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let O := (ultraVal hw).valuationSubring
  let I : Ideal (𝓞 K) := (IsLocalRing.maximalIdeal O).comap
    ((algebraMap (𝓞 K) K).codRestrict O hle)
  have mem (x : 𝓞 K) : x ∈ I ↔ w x < 1 :=
    Ideal.mem_comap.trans (ultraVal hw).mem_maximalIdeal_iff
  have bot : I ≠ ⊥ := by
    obtain ⟨z, z0, hz⟩ := hn.exists_abv_lt_one
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    obtain ⟨x0, y0⟩ := div_ne_zero_iff.mp z0
    rw [map_div₀, div_lt_one (w.pos y0)] at hz
    exact I.ne_bot_iff.mpr ⟨x, (mem x).mpr (hz.trans_le (hle y)), fun h => x0 (by simp [h])⟩
  let v : FinPlace K := ⟨I, inferInstance, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr mem⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

end FinPlace

namespace PPlace

lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

namespace Place

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

end Place

end OAI.NumberTheory.Transcendence.Arith
