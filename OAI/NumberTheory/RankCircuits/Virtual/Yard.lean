/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Completion

/-!
# Filtration to a seminormed algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

/-- Height bounds (higher = stronger), on a possibly partial domain. -/
structure Yard (L : Type) [NormedField L] (A : Type*) [CommRing A] [Algebra L A] where
  High : A → ℝ → Prop
  scalar (r : L) (a : ℝ) (h : ‖r‖ ≤ exp (-a)) : High (algebraMap L A r) a
  weaken {z a b} : High z a → b ≤ a → High z b
  sub {z w a} : High z a → High w a → High (z-w) a
  mul {z w a b} : High z a → High w b → High (z*w) (a+b)
  root {z a b} (n : ℕ) : 0 < n → High z b → High (z^n) (n*a) → High z a

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A) {z w : A} {a b : ℝ}

lemma high_zero (a) : Y.High 0 a := by simpa using Y.scalar 0 a (by rw [norm_zero]; positivity)

lemma neg (h : Y.High z a) : Y.High (-z) a := by simpa using Y.sub (Y.high_zero a) h

lemma add (h : Y.High z a) (g : Y.High w a) : Y.High (z+w) a := by
  simpa using Y.sub h (Y.neg g)

end Yard

lemma exp_surj {r : ℝ} (hr : 0 < r) : ∃ a, r = exp (-a) :=
  ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩

lemma exp_close {r : ℝ} (hr : 0 ≤ r) {P : ℝ → Prop}
    (hc : IsClosed {t | P t}) (h : ∀ a, r < exp (-a) → P (exp (-a))) : P r :=
  hc.closure_subset <| closure_mono (show Ioi r ⊆ {t | P t} from by
    intro t ht
    obtain ⟨a,rfl⟩ := exp_surj (hr.trans_lt ht)
    exact h a ht) (by simp)

lemma exp_test {r t : ℝ} (hr : 0 ≤ r) (h : ∀ a, r < exp (-a) → t ≤ exp (-a)) : t ≤ r :=
  exp_close hr isClosed_Ici h

lemma exp_bound (r : ℝ) : ∃ a, r ≤ exp (-a) := by
  obtain ⟨a,h⟩ := exp_surj (show 0 < max 1 r by cash)
  exact ⟨a,h ▸ le_max_right _ _⟩

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A)

def Bound (z : A) := ∃ a, Y.High z a

def bounded : Subalgebra L A where
  carrier := {z | Y.Bound z}
  algebraMap_mem' r := by
    obtain ⟨a,h⟩ := exp_bound ‖r‖
    exact ⟨a,Y.scalar r a h⟩
  add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨min a b,Y.add (Y.weaken h (min_le_left ..)) (Y.weaken g (min_le_right ..))⟩
  mul_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨_,Y.mul h g⟩

def Part := {z // Y.Bound z}

instance : CommRing Y.Part := inferInstanceAs (CommRing Y.bounded)
instance : Algebra L Y.Part := inferInstanceAs (Algebra L Y.bounded)

def out : Y.Part →ₐ[L] A := Y.bounded.val

lemma inj_out : Function.Injective Y.out := Subtype.val_injective

lemma bound (x : Y.Part) : Y.Bound (Y.out x) := x.2

def gauge (x : Y.Part) : ℝ := sInf {r | ∃ a, Y.High (Y.out x) a ∧ exp (-a) = r}

lemma gauge_lower (x : Y.Part) {r} (h : ∀ a, Y.High (Y.out x) a → r ≤ exp (-a)) :
    r ≤ Y.gauge x := by
  obtain ⟨a,ha⟩ := Y.bound x
  refine le_csInf ⟨_,a,ha,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩; exact h b hb

lemma gauge_nn (x : Y.Part) : 0 ≤ Y.gauge x := Y.gauge_lower x (by intros; positivity)

lemma gauge_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : Y.gauge x ≤ exp (-a) := by
  refine csInf_le ⟨0,?_⟩ ⟨a,h,rfl⟩
  rintro _ ⟨b,-,rfl⟩; exact (Real.exp_pos _).le

lemma of_gauge {x : Y.Part} {a} (h : Y.gauge x < exp (-a)) : Y.High (Y.out x) a := by
  by_contra hn
  refine h.not_ge (Y.gauge_lower x fun b hb => ?_)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact le_of_not_ge fun hab => hn (Y.weaken hb hab)

lemma gauge_add (x y : Y.Part) : Y.gauge (x+y) ≤ max (Y.gauge x) (Y.gauge y) := by
  refine exp_test ((Y.gauge_nn x).trans (le_max_left ..)) fun a h => Y.gauge_le ?_
  rw [map_add]
  exact Y.add (Y.of_gauge (max_lt_iff.mp h).1) (Y.of_gauge (max_lt_iff.mp h).2)

lemma gauge_neg (x : Y.Part) : Y.gauge (-x) ≤ Y.gauge x :=
  Y.gauge_lower x fun _ h => Y.gauge_le (by rw [map_neg]; exact Y.neg h)

lemma gauge_mul (x y : Y.Part) : Y.gauge (x*y) ≤ Y.gauge x * Y.gauge y := by
  refine exp_close (Y.gauge_nn x) (P := fun r => _ ≤ r * _)
      (isClosed_le continuous_const (continuous_id'.mul continuous_const)) ?_
  intro a h
  refine exp_close (Y.gauge_nn y) (P := fun r => _ ≤ _ * r)
      (isClosed_le continuous_const (continuous_const.mul continuous_id')) ?_
  intro b g
  rw [← Real.exp_add,← neg_add]
  exact Y.gauge_le (by rw [map_mul]; exact Y.mul (Y.of_gauge h) (Y.of_gauge g))

def seminorm : AddGroupSeminorm Y.Part where
  toFun := Y.gauge
  map_zero' := le_antisymm
    (exp_test le_rfl (fun a _ => Y.gauge_le (by rw [map_zero]; exact Y.high_zero a)))
    (Y.gauge_nn _)
  add_le' x y := (Y.gauge_add x y).trans (by cash [Y.gauge_nn x,Y.gauge_nn y])
  neg' x := le_antisymm (Y.gauge_neg x) (by simpa using Y.gauge_neg (-x))

instance : SeminormedCommRing Y.Part :=
  { (inferInstance : CommRing Y.Part), Y.seminorm.toSeminormedAddCommGroup with
    norm_mul_le := Y.gauge_mul }

lemma norm_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : ‖x‖ ≤ exp (-a) := Y.gauge_le h

lemma of_lt {x : Y.Part} {a} (h : ‖x‖ < exp (-a)) : Y.High (Y.out x) a := Y.of_gauge h

lemma norm_map (r : L) : ‖algebraMap L Y.Part r‖ ≤ ‖r‖ :=
  exp_test (norm_nonneg _) fun a h => Y.norm_le (by rw [AlgHom.commutes]; exact Y.scalar r a h.le)

instance : NormedAlgebra L Y.Part where
  norm_smul_le r z := by
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (Y.norm_map _) (norm_nonneg _))

lemma unit : ‖(1 : Y.Part)‖ ≤ 1 := by simpa using Y.norm_map 1

lemma ultra (x y : Y.Part) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := Y.gauge_add x y
lemma power (x : Y.Part) (n : ℕ) (hn : 0 < n) : ‖x^n‖ = ‖x‖^n := by
  refine (norm_pow_le' x hn).antisymm (exp_test (norm_nonneg _) fun a h => ?_)
  obtain ⟨d,rfl⟩ : ∃ d : ℝ, a = n*d := ⟨a/n, by cash⟩
  obtain ⟨b,hb⟩ := Y.bound x
  have hh := Y.of_lt h
  rw [map_pow] at hh
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (Y.norm_le (Y.root n hn hb hh)) _

/-! ## Evaluation on the separated algebra

For each filtration, project its bounded elements to the separation quotient.
Both the height test and the algebra laws then descend from the same map.
-/

open SeparationQuotient

def Fiber := SeparationQuotient Y.Part

instance : NormedCommRing Y.Fiber := by unfold Fiber; infer_instance

instance : NormedAlgebra L Y.Fiber :=
  SeparationQuotient.instNormedAlgebra (E := Y.Part) L

def point : Y.Part →ₐ[L] Y.Fiber where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

lemma point_on : Function.Surjective Y.point := surjective_mk

lemma norm_point (q) : ‖Y.point q‖ = ‖q‖ := norm_mk q

lemma fiber_unit : ‖(1 : Y.Fiber)‖ ≤ 1 := by
  rw [← map_one Y.point, Y.norm_point]
  exact Y.unit

lemma fiber_ultra (a b : Y.Fiber) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a, rfl⟩ := Y.point_on a
  obtain ⟨b, rfl⟩ := Y.point_on b
  rw [← map_add, norm_point, norm_point, norm_point]
  exact Y.ultra a b

lemma fiber_power (a : Y.Fiber) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n := by
  obtain ⟨a, rfl⟩ := Y.point_on a
  rw [← map_pow, norm_point, norm_point]
  exact Y.power a n hn

instance : IsUltrametricDist Y.Fiber := ⟨by
  intro a b c
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  simpa using Y.fiber_ultra (a - b) (b - c)⟩

/-- Evaluation of a bounded element. Outside the domain the value is set to zero. -/
def value (z : A) : Y.Fiber :=
  if h : Y.Bound z then Y.point ⟨z, h⟩ else 0

lemma exists_eval (a : Y.Fiber) : ∃ z, Y.Bound z ∧ Y.value z = a := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Y.point_on a
  exact ⟨z, hz, dite_eq_left hz⟩

lemma eval_zero : Y.Bound 0 := ⟨0, Y.high_zero _⟩
lemma eval_scalar (r : L) : Y.Bound (algebraMap L A r) := Y.bounded.algebraMap_mem _
lemma eval_one : Y.Bound 1 := Y.bounded.one_mem

variable {Y} {z w : A} {a : ℝ}

lemma Bound.val (h : Y.Bound z) : Y.value z = Y.point ⟨z, h⟩ := dite_eq_left h

lemma value_le (h : Y.High z a) : ‖Y.value z‖ ≤ exp (-a) := by
  rw [Bound.val (Y := Y) (z := z) ⟨a, h⟩]
  exact (Y.norm_point ⟨z, ⟨a, h⟩⟩).le.trans (Y.norm_le h)

lemma Bound.high (h : Y.Bound z) (g : ‖Y.value z‖ < exp (-a)) : Y.High z a := by
  rw [h.val] at g
  exact Y.of_lt (x := ⟨z, h⟩) ((Y.norm_point ⟨z, h⟩).symm.trans_lt g)

lemma Bound.zero_iff (h : Y.Bound z) : Y.value z = 0 ↔ ∀ t, Y.High z t :=
  ⟨fun he _ => h.high (by rw [he, norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => value_le (g a))⟩

lemma Bound.add (hz : Y.Bound z) (hw : Y.Bound w) : Y.Bound (z + w) :=
  Y.bounded.add_mem hz hw

lemma Bound.sub (hz : Y.Bound z) (hw : Y.Bound w) : Y.Bound (z - w) :=
  Y.bounded.sub_mem hz hw

lemma Bound.mul (hz : Y.Bound z) (hw : Y.Bound w) : Y.Bound (z * w) :=
  Y.bounded.mul_mem hz hw

lemma Bound.smul (hz : Y.Bound z) (r : L) : Y.Bound (r • z) :=
  Y.bounded.smul_mem hz r

lemma Bound.val_add (hz : Y.Bound z) (hw : Y.Bound w) :
    Y.value (z + w) = Y.value z + Y.value w := by
  rw [(hz.add hw).val, hz.val, hw.val]
  exact map_add Y.point ⟨z, hz⟩ ⟨w, hw⟩

lemma Bound.val_sub (hz : Y.Bound z) (hw : Y.Bound w) :
    Y.value (z - w) = Y.value z - Y.value w := by
  rw [(hz.sub hw).val, hz.val, hw.val]
  exact map_sub Y.point ⟨z, hz⟩ ⟨w, hw⟩

lemma Bound.val_mul (hz : Y.Bound z) (hw : Y.Bound w) :
    Y.value (z * w) = Y.value z * Y.value w := by
  rw [(hz.mul hw).val, hz.val, hw.val]
  exact map_mul Y.point ⟨z, hz⟩ ⟨w, hw⟩

lemma Bound.val_smul (hz : Y.Bound z) (r : L) : Y.value (r • z) = r • Y.value z := by
  rw [(hz.smul r).val, hz.val]
  exact map_smul Y.point r ⟨z, hz⟩

variable (Y)

lemma val_zero : Y.value 0 = 0 := Y.eval_zero.val.trans (map_zero Y.point)
lemma val_one : Y.value 1 = 1 := Y.eval_one.val.trans (map_one Y.point)

lemma val_scalar (r : L) : Y.value (algebraMap L A r) = algebraMap L Y.Fiber r :=
  (Y.eval_scalar r).val.trans (Y.point.commutes r)

end Yard
end OAI.NumberTheory.RankCircuits.Virtual
