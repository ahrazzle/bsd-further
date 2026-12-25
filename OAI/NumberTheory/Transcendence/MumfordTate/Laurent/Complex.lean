/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.LaurentSeries
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex Laurent series and meromorphic germs

Basic `LaurentSeries` algebra (`HasOrder`, `mapHom`, `expand`, `rescale`), plus
the `scoped instance low` fix for `HahnSeries.powerSeriesAlgebra` under
`open scoped LaurentSeries`, and the bridge between formal Laurent series and
`MeromorphicAt` via `HasSumAt`, `Represents`, and `AtZero`.
-/

@[expose] public section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open HahnSeries Set Filter Topology Metric OAI.NumberTheory.Transcendence
open scoped PowerSeries

/-! ## Algebra instances -/

section Algebra
open scoped Polynomial RatFunc

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

scoped instance [CharZero R] : CharZero R⸨X⸩ := charZero_of_injective_ringHom (C_injective (R := R))

end Algebra

/-! ## Order lower bounds, coefficient maps, expansion, and rescaling -/

section Basic
variable {R S : Type*} [CommRing R] [CommRing S] {x : R⸨X⸩} {m n : ℤ}

/-- `x.HasOrder n` means `x` has order at least `n`. -/
def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop

lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]

lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) : x.coeff i = 0 :=
  hasOrder_iff.mp hx i h

lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) : HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, ite_eq_left hi]

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) : IsUnit x := by
  refine isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ (AddGroup.isAddUnit _)
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isUnit_of_subsingleton _
  have h : x ≠ 0 := fun e => hu.ne_zero (by simp [e])
  have hm := (order_le_of_coeff_ne_zero hu.ne_zero).antisymm ((hasOrder_iff_of_ne_zero h).mp hx)
  rwa [leadingCoeff_eq, hm]

/-- Coefficient ring homomorphism induced by `f : R →+* S`. -/
def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

variable (f : R →+* S)

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) : (mapHom f x).coeff i = f (x.coeff i) := rfl

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  HahnSeries.map_single f.toZeroHom

variable {f}

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    classical
    choose a ha using h
    refine ⟨⟨fun i => if y.coeff i = 0 then 0 else a i,
      y.isPWO_support.mono fun i hi e => hi (ite_eq_left e)⟩, ?_⟩
    ext i
    change f (if y.coeff i = 0 then 0 else a i) = y.coeff i
    split_ifs with hi <;> simp [hi, ha]

/-- Substitute `X ↦ X ^ e`. -/
def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ)) (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))

variable (e : ℕ+)

@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) : (expand e x).coeff ((e : ℤ) * i) = x.coeff i :=
  embDomain_coeff

lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 :=
  embDomain_of_notMem_range fun ⟨j, h⟩ => hi ⟨j, h.symm⟩

lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rcases ‹(e : ℤ) ∣ i› with ⟨j, rfl⟩
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›

/-- Substitute `X ↦ u * X` for a unit `u`. -/
def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun x := ⟨fun i => ↑(u ^ i) * x.coeff i, x.isPWO_support.mono fun _ h => right_ne_zero_of_mul h⟩
  map_zero' := by ext i; exact mul_zero _
  map_one' := by
    ext i
    exact show ↑(u ^ i) * (1 : R⸨X⸩).coeff i = (1 : R⸨X⸩).coeff i by
      rw [coeff_one]; split <;> simp [*]
  map_add' _ _ := by ext; simp only [coeff_add]; exact mul_add ..
  commutes' r := by
    ext i
    exact show ↑(u ^ i) * (C r).coeff i = (C r).coeff i by
      rw [C_apply, coeff_single]; split <;> simp [*]
  map_mul' x y := by
    ext i
    change ↑(u ^ i) * (x * y).coeff i = _
    rw [coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp [Finset.mem_antidiagonal, Units.mul_right_eq_zero])
      fun j hj => ?_
    change ↑(u ^ i) * (x.coeff j.1 * y.coeff j.2)
      = (↑(u ^ j.1) * x.coeff j.1) * (↑(u ^ j.2) * y.coeff j.2)
    rw [mul_mul_mul_comm _ (x.coeff j.1), ← Units.val_mul, ← zpow_add,
      (Finset.mem_antidiagonal.mp hj).2.2]

@[simp]
lemma coeff_rescale (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

end Basic

/-! ## Evaluation on `ℂ` -/

/-- Summation at a point. Meaningful for nonzero `z`; at zero returns the constant coefficient. -/
def HasSumAt (s : ℂ⸨X⸩) (z w : ℂ) : Prop := HasSum (fun n : ℤ => s.coeff n * z ^ n) w

variable {s t : ℂ⸨X⸩} {z x y : ℂ}

lemma HasSumAt.unique (hs : s.HasSumAt z x) (ht : s.HasSumAt z y) : x = y := HasSum.unique hs ht
lemma HasSumAt.zero : HasSumAt 0 z 0 := by simp [HasSumAt]

lemma HasSumAt.add (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s + t) z (x + y) := by
  simpa only [HasSumAt, coeff_add, add_mul] using HasSum.add hs ht

lemma HasSumAt.neg (hs : s.HasSumAt z x) : HasSumAt (-s) z (-x) := by
  simpa only [HasSumAt, coeff_neg, neg_mul] using HasSum.neg hs

lemma HasSumAt.sub (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s - t) z (x - y) := by simpa [sub_eq_add_neg] using hs.add ht.neg

lemma HasSumAt.smul (c : ℂ) (hs : s.HasSumAt z x) : HasSumAt (c • s) z (c * x) := by
  simpa only [HasSumAt, coeff_smul, smul_eq_mul, mul_assoc] using HasSum.mul_left c hs

lemma HasSumAt.single (i : ℤ) (c : ℂ) : HasSumAt (single i c) z (c * z ^ i) := by
  simpa [HasSumAt, coeff_single] using
    hasSum_single i (f := fun n => (HahnSeries.single i c).coeff n * z ^ n) fun n hn => by simp [hn]

lemma HasSumAt.C (c : ℂ) : HasSumAt (C c) z c := by
  simpa [C_apply] using HasSumAt.single (z := z) 0 c
lemma HasSumAt.one : HasSumAt 1 z 1 := by simpa using HasSumAt.C (z := z) 1

lemma HasSumAt.mul (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) (hz : z ≠ 0) :
    HasSumAt (s * t) z (x * y) := by
  unfold HasSumAt at *
  have h := hs.mul ht <| .of_norm <| by
    simpa only [norm_mul] using hs.summable.norm.mul_of_nonneg ht.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let F (i : ℤ) := Finset.antidiagonal s.isPWO_support t.isPWO_support i
  have inj : Function.Injective (fun p : (i : ℤ) × F i => (p.2 : ℤ × ℤ)) := by
    rintro ⟨i, ij, hi⟩ ⟨j, jk, hj⟩ (rfl : ij = jk)
    obtain rfl := (Finset.mem_antidiagonal.mp hi).2.2
    obtain rfl := (Finset.mem_antidiagonal.mp hj).2.2
    rfl
  refine ((inj.hasSum_iff ?_).mpr h).sigma fun i => ?_
  · intro p hp
    by_cases h1 : s.coeff p.1 = 0
    · simp [h1]
    by_cases h2 : t.coeff p.2 = 0
    · simp [h2]
    exact (hp ⟨⟨_, p, Finset.mem_antidiagonal.mpr ⟨h1, h2, rfl⟩⟩, rfl⟩).elim
  · rw [coeff_mul, Finset.sum_mul, ← Finset.sum_attach (F i)]
    refine (hasSum_fintype _).congr_fun fun j => ?_
    dsimp only [Function.comp_def]
    rw [mul_mul_mul_comm, ← zpow_add₀ hz, (Finset.mem_antidiagonal.mp j.2).2.2]

lemma HasSumAt.pow (hs : s.HasSumAt z x) (hz : z ≠ 0) (n : ℕ) :
    HasSumAt (s ^ n) z (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hs hz

lemma HasSumAt.sum {ι : Type*} (S : Finset ι) {s : ι → ℂ⸨X⸩} {x : ι → ℂ}
    (h : ∀ i ∈ S, HasSumAt (s i) z (x i)) :
    HasSumAt (∑ i ∈ S, s i) z (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma hasSumAt_coe (p : ℂ⟦X⟧) :
    HasSumAt p z x ↔ HasSum (fun n => PowerSeries.coeff n p * z ^ n) x := by
  unfold HasSumAt
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff]
  · simp [Function.comp_def, coeff_coe_powerSeries]
  · intro i hi
    have : i < 0 := lt_of_not_ge fun h => hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    rw [(hasOrder_coe p).coeff_eq_zero this, zero_mul]

lemma hasSumAt_expand (e : ℕ+) :
    HasSumAt (expand e s) z x ↔ HasSumAt s (z ^ (e : ℕ)) x := by
  unfold HasSumAt
  rw [← (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0)).hasSum_iff]
  · simp only [Function.comp_def, coeff_expand_mul, zpow_mul, zpow_natCast]
  · intro i h
    rw [coeff_expand_of_not_dvd e s fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩, zero_mul]

lemma hasSumAt_rescale (u : ℂˣ) :
    HasSumAt (rescale u s) z x ↔ HasSumAt s (u * z) x := by
  simp [HasSumAt, coeff_rescale, mul_zpow, mul_assoc, mul_left_comm]

/-- Sum if it exists; zero otherwise. -/
def sumAt (s : ℂ⸨X⸩) (z : ℂ) : ℂ := ∑' n, s.coeff n * z ^ n

lemma HasSumAt.sumAt (hs : HasSumAt s z x) : s.sumAt z = x := HasSum.tsum_eq hs

/-! ## Punctured disks and meromorphic germs -/

/-- The Laurent expansion on a punctured disk. -/
def Represents (s : ℂ⸨X⸩) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖z‖ < r → HasSumAt s z (f z)

/-- The Laurent expansion as a meromorphic germ at `0`. -/
def AtZero (s : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasSumAt s z (f z)

/-- Open punctured disk around `0`. -/
def punctured (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

variable {r : ℝ} {f g : ℂ → ℂ}

private lemma isOpen_punctured : IsOpen (punctured r) := by
  have : punctured r = ball (0 : ℂ) r \ {0} := by ext z; simp [punctured, and_comm]
  exact this ▸ isOpen_ball.sdiff isClosed_singleton

lemma punctured_mem (hr : 0 < r) : punctured r ∈ 𝓝[≠] (0 : ℂ) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
    with z h₁ h₂ using ⟨h₂, by simpa using h₁⟩

private lemma Represents.atZero (hs : Represents s r f) (hr : 0 < r) : AtZero s f :=
  mem_of_superset (punctured_mem hr) fun _ h => hs h.1 h.2

private lemma Represents.congr (hs : Represents s r f) (eq : EqOn f g (punctured r)) :
    Represents s r g := fun _ hz h => eq ⟨hz, h⟩ ▸ hs hz h

private lemma AtZero.congr (hs : AtZero s f) (eq : f =ᶠ[𝓝[≠] 0] g) : AtZero s g :=
  (eq.and hs).mono fun _ ⟨e, h⟩ => e ▸ h

private lemma AtZero.zero : AtZero 0 0 := Eventually.of_forall fun _ => .zero
private lemma AtZero.one : AtZero 1 1 := Eventually.of_forall fun _ => .one
private lemma AtZero.single (i : ℤ) (c : ℂ) : AtZero (single i c) (fun z => c * z ^ i) :=
  Eventually.of_forall fun _ => .single i c

private lemma AtZero.sub (hs : AtZero s f) (ht : AtZero t g) : AtZero (s - t) (f - g) :=
  (hs.and ht).mono fun _ h => h.1.sub h.2

private lemma AtZero.mul (hs : AtZero s f) (ht : AtZero t g) : AtZero (s * t) (f * g) := by
  filter_upwards [self_mem_nhdsWithin, hs, ht] with _ hz h₁ h₂ using h₁.mul h₂ hz

lemma Represents.normal (hs : Represents s r f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
      EqOn f (fun z => z ^ s.order * g z) (punctured r) ∧
      g 0 = s.coeff s.order := by
  classical
  let g z := if z = 0 then s.coeff s.order else z ^ (-s.order) * f z
  refine ⟨g, analyticOnNhd_ball_of_hasSum (a := fun n => PowerSeries.coeff n s.powerSeriesPart) ?_,
    fun z hz => by simp [g, hz.1, mul_inv_cancel_left₀ (zpow_ne_zero _ hz.1)], ite_eq_left rfl⟩
  intro z hz
  simp only [sub_zero, ← hasSumAt_coe]
  by_cases h : z = 0
  · subst z
    simp only [g, ite_eq_left]
    have h₀ : (s.powerSeriesPart : ℂ⸨X⸩).coeff 0 = s.coeff s.order := by
      rw [show (0 : ℤ) = ↑(0 : ℕ) from rfl, coeff_coe_powerSeries, powerSeriesPart_coeff]; simp
    simpa [HasSumAt, h₀] using hasSum_single (f := fun i => (s.powerSeriesPart : ℂ⸨X⸩).coeff i * 0 ^ i) 0
      fun i hi => by rw [zero_zpow _ hi, mul_zero]
  · simp only [g, ite_eq_right h]
    have eq : HahnSeries.single (-s.order) 1 * s = (s.powerSeriesPart : ℂ⸨X⸩) := by
      nth_rw 2 [← single_order_mul_powerSeriesPart s]; rw [← mul_assoc, single_mul_single]; simp
    simpa [eq] using (HasSumAt.single (-s.order) 1).mul (hs h (by simpa using hz)) h

private lemma AtZero.normal (hs : AtZero s f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      f =ᶠ[𝓝[≠] 0] (fun z => z ^ s.order * g z) ∧
      g 0 = s.coeff s.order := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨g, hg, e, h₀⟩ := Represents.normal (fun z hz hzr => h ⟨by simpa using hzr, hz⟩)
  exact ⟨g, hg _ (mem_ball_self hr), e.eventuallyEq_of_mem (punctured_mem hr), h₀⟩

lemma AtZero.eventuallyEq (hs : AtZero s f) (ht : AtZero s g) : f =ᶠ[𝓝[≠] 0] g :=
  (hs.and ht).mono fun _ h => h.1.unique h.2

lemma AtZero.meromorphicAt (hs : AtZero s f) : MeromorphicAt f 0 := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  exact (((MeromorphicAt.id _).zpow s.order).mul hg.meromorphicAt).congr e.symm

lemma AtZero.orderTop (hs : AtZero s f) : s.orderTop = meromorphicOrderAt f 0 := by
  by_cases h : s = 0
  · subst s; rw [orderTop_zero]
    exact (meromorphicOrderAt_eq_top_iff.mpr (hs.eventuallyEq .zero)).symm
  obtain ⟨g, hg, e, h₀⟩ := hs.normal
  rw [← order_eq_orderTop_of_ne_zero h]; symm
  exact (meromorphicOrderAt_eq_int_iff hs.meromorphicAt).mpr
    ⟨g, hg, h₀ ▸ coeff_order_eq_zero.not.mpr h, by simpa [EventuallyEq, smul_eq_mul] using e⟩

lemma AtZero.unique (hs : AtZero s f) (ht : AtZero t f) : s = t := by
  simpa [meromorphicOrderAt_eq_top_iff, sub_eq_zero] using (hs.sub ht).orderTop

lemma Represents.differentiableOn (hs : Represents s r f) :
    DifferentiableOn ℂ f (punctured r) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  refine fun z hz => (AnalyticAt.congr ?_
    (e.symm.eventuallyEq_of_mem (isOpen_punctured.mem_nhds hz))).differentiableAt.differentiableWithinAt
  exact (analyticAt_id.zpow hz.1).mul (hg _ (by simpa using hz.2))

lemma AtZero.taylor (hf : AnalyticAt ℂ f 0) : AtZero (taylorSeries 0 f) f :=
  ((eventually_hasSum_taylorSeries hf).filter_mono nhdsWithin_le_nhds).mono fun _ hz => by
    simpa [hasSumAt_coe] using hz

private lemma exists_represents (hf : MeromorphicAt f 0)
    (hd : DifferentiableOn ℂ f (punctured r)) : ∃ s, Represents s r f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  have d : DifferentiableOn ℂ (fun z => z ^ n * f z) (ball 0 r) := fun z hz => by
    by_cases h₀ : z = 0
    · subst z; exact h.differentiableAt.differentiableWithinAt
    · exact ((differentiableAt_id.pow _).mul
        (hd.differentiableAt (isOpen_punctured.mem_nhds ⟨h₀, by simpa using hz⟩))).differentiableWithinAt
  have rep : Represents (single (-(n : ℤ)) (1 : ℂ) * (taylorSeries 0 (fun z => z ^ n * f z) : ℂ⸨X⸩)) r
      (fun z => (1 * z ^ (-(n : ℤ))) * (z ^ n * f z)) := fun z hz hzr =>
    (HasSumAt.single _ 1).mul ((hasSumAt_coe _).mpr <| by simpa using hasSum_taylorSeries d (by simpa using hzr)) hz
  exact ⟨_, rep.congr fun z hz => by simp [inv_mul_cancel_left₀ (pow_ne_zero n hz.1)]⟩

lemma AtZero.represents (hs : AtZero s f) (hd : DifferentiableOn ℂ f (punctured r)) :
    Represents s r f := by
  intro z hz hz'
  obtain ⟨t, ht⟩ := exists_represents hs.meromorphicAt hd
  rw [hs.unique (ht.atZero ((norm_nonneg z).trans_lt hz'))]
  exact ht hz hz'

lemma AtZero.eventually_ne (hs : AtZero s f) (hn : s ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hs.meromorphicAt).mp (by rw [← hs.orderTop]; simpa)

lemma AtZero.inv (hs : AtZero s f) : AtZero s⁻¹ f⁻¹ := by
  by_cases hn : s = 0
  · subst s; rw [inv_zero]
    exact AtZero.zero.congr <| (hs.eventuallyEq .zero).mono fun _ hz => by simp [hz]
  obtain ⟨n, h⟩ := hs.meromorphicAt.inv
  simp only [sub_zero, smul_eq_mul] at h
  have ⟨t, ht⟩ : ∃ t, AtZero t f⁻¹ :=
    ⟨_, ((AtZero.single (-(n : ℤ)) 1).mul (.taylor h)).congr <|
      Eventually.mono self_mem_nhdsWithin fun z hz => by
        simp [inv_mul_cancel_left₀ (pow_ne_zero n (show z ≠ 0 from hz))]⟩
  have hmul : t * s = 1 := (ht.mul hs).unique <| AtZero.one.congr <|
    (hs.eventually_ne hn).mono fun _ hz => by simp [hz]
  rwa [← eq_inv_of_mul_eq_one_left hmul]

lemma exists_represents_of_moderate (hr : 0 < r) (hd : DifferentiableOn ℂ f (punctured r))
    (n : ℕ) (C : ℝ) (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    ∃ s, Represents s r f := by
  refine exists_represents ⟨n + 1, ?_⟩ hd
  simp only [sub_zero, smul_eq_mul]
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · exact mem_of_superset (punctured_mem hr) fun _ hz =>
      (differentiableAt_id.pow _).mul (hd.differentiableAt (isOpen_punctured.mem_nhds hz))
  · unfold ContinuousAt
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul]
    refine squeeze_zero_norm' (a := fun z => ‖z‖ * C) ?_
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).norm.mul_const C)
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
    by_cases e : z = 0
    · simp [e]
    rw [norm_mul, norm_pow, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz e) (norm_nonneg _)

end LaurentSeries
