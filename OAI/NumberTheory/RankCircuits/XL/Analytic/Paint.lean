/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Width
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Shape
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# The weak ring in X

The injection from weak functions and its image. Elements `f : X`
with `Light f` (i.e. in that image) have a function representation
`face f`. We often prefer a predicate for working with the ring to a
separate type.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {N : ℕ} [NeZero N] {f g : ℍ → ℂ}

lemma shape_qxp (hf : Weak N 0 f) :
    qxp (shape f) = widen N (expansion N f) := by
  let t := widen N (expansion N f)
  have ht : t ∈ chart 0 :=
    IntermediateField.subset_adjoin _ _ (show t ∈ palette 0 from
      ⟨N, inferInstance, dvd_zero _, f, hf, rfl⟩)
  obtain ⟨x, hx⟩ := (range_qxp t).mpr ht
  have hh : ∃ x, ∃ M, ∃ _ : NeZero M, Weak M 0 f ∧ qxp x = widen M (expansion M f) :=
    ⟨x, N, inferInstance, hf, hx⟩
  obtain ⟨M, _, hw, e⟩ := Classical.epsilon_spec hh
  exact e.trans (widen_eq hw.has hf.has)

lemma shape_full (hf : Weak N 0 f) : shape f ∈ full N := by
  rw [mem_full, shape_qxp hf]
  exact IntermediateField.subset_adjoin _ _ (show _ ∈ palette N from
    ⟨N, inferInstance, dvd_rfl, f, hf, rfl⟩)

lemma works (hf : Weak N 0 f) : Works f := ⟨N, NeZero.pos N, hf⟩

lemma qxp_inj : Function.Injective qxp := qxp.injective

lemma widen_inj (N : ℕ) [NeZero N] : Function.Injective (widen N) :=
  (widen N).injective

namespace Works

lemma level (h : Works f) : ∃ N, ∃ _ : NeZero N, Weak N 0 f := by
  obtain ⟨m, hm, hf⟩ := h
  exact ⟨m, ⟨hm.ne'⟩, hf⟩

lemma pair (h : Works f) (h' : Works g) :
    ∃ N, ∃ _ : NeZero N, Weak N 0 f ∧ Weak N 0 g := by
  obtain ⟨m, _, hf⟩ := h.level
  obtain ⟨n, _, hg⟩ := h'.level
  exact ⟨m*n, inferInstance, hf.mono (dvd_mul_right ..), hg.mono (dvd_mul_left ..)⟩

lemma eq (h : Works f) (h' : Works g) (e : shape f = shape g) : f = g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact hf.ext hg (widen_inj m (by rw [← shape_qxp hf, ← shape_qxp hg, e]))

lemma const (c : ℂ) : Works (fun _ => c) :=
  works (Weak.const (N := 1) c)

lemma zero : Works 0 := const 0
lemma one : Works 1 := const 1

lemma add (h : Works f) (h' : Works g) : Works (f+g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.add hg)

lemma mul (h : Works f) (h' : Works g) : Works (f*g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.mul hg)

lemma pow (h : Works f) (n : ℕ) : Works (f^n) := by
  obtain ⟨m, _, hf⟩ := h.level
  exact works ((hf.pow n).cast (zero_mul _))

lemma sub (h : Works f) (h' : Works g) : Works (f-g) := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  exact works (hf.sub hg)

lemma shape_add (h : Works f) (h' : Works g) : shape (f+g) = shape f + shape g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  apply qxp_inj
  rw [shape_qxp (hf.add hg), map_add, shape_qxp hf, shape_qxp hg,
    (hf.has.add hg.has).eq, map_add]

lemma shape_mul (h : Works f) (h' : Works g) : shape (f*g) = shape f * shape g := by
  obtain ⟨m, _, hf, hg⟩ := h.pair h'
  apply qxp_inj
  rw [shape_qxp (hf.mul hg), map_mul, shape_qxp hf, shape_qxp hg,
    (hf.has.mul hg.has).eq, map_mul]

lemma shape_sub (h : Works f) (h' : Works g) : shape (f-g) = shape f - shape g := by
  rw [eq_sub_iff_add_eq, ← (h.sub h').shape_add h', sub_add_cancel]

end Works

lemma shape_const (c : ℂ) : shape (fun _ => c) = constX c := by
  apply qxp_inj
  rw [shape_qxp (Weak.const (N := 1) _), (HasExpansion.C c).eq, widen_C, qxp_constX]

lemma shape_zero : shape 0 = 0 := (shape_const _).trans (map_zero _)
lemma shape_one : shape 1 = 1 := (shape_const _).trans (map_one _)

lemma Works.shape_pow (h : Works f) (n : ℕ) : shape (f^n) = (shape f)^n := by
  induction n with
  | zero => simp only [pow_zero, shape_one]
  | succ n ih => rw [pow_succ, pow_succ, (h.pow n).shape_mul h, ih]

lemma Works.shape_ne (h : Works f) (hn : f ≠ 0) : shape f ≠ 0 :=
  fun e => hn (h.eq .zero (e.trans shape_zero.symm))

/-- Predicate for X elements from weak forms, not requiring denominators. -/
def Light (x : X) : Prop := ∃ f, Works f ∧ shape f = x

def face (x : X) : ℍ → ℂ := Classical.epsilon fun f => Works f ∧ shape f = x

lemma Works.light (h : Works f) : Light (shape f) := ⟨f, h, rfl⟩

namespace Light

variable {x y : X}

lemma works (h : Light x) : Works (face x) := (Classical.epsilon_spec h).1

lemma shape_face (h : Light x) : shape (face x) = x := (Classical.epsilon_spec h).2

lemma eq (h : Light x) (h' : Light y) (e : face x = face y) : x = y := by
  rw [← h.shape_face, e, h'.shape_face]

lemma const (c : ℂ) : Light (constX c) := ⟨_, .const _, shape_const _⟩
lemma zero : Light 0 := ⟨0, .zero, shape_zero⟩
lemma one : Light 1 := ⟨1, .one, shape_one⟩

lemma add (h : Light x) (h' : Light y) : Light (x+y) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨_, hu.add hv, hu.shape_add hv⟩

lemma mul (h : Light x) (h' : Light y) : Light (x*y) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨_, hu.mul hv, hu.shape_mul hv⟩

lemma face_add (h : Light x) (h' : Light y) : face (x+y) = face x + face y :=
  (h.add h').works.eq (h.works.add h'.works)
    (by rw [(h.add h').shape_face, h.works.shape_add h'.works, h.shape_face, h'.shape_face])

lemma face_mul (h : Light x) (h' : Light y) : face (x*y) = face x * face y :=
  (h.mul h').works.eq (h.works.mul h'.works)
    (by rw [(h.mul h').shape_face, h.works.shape_mul h'.works, h.shape_face, h'.shape_face])

end Light

lemma Works.face_shape (h : Works f) : face (shape f) = f :=
  h.light.works.eq h h.light.shape_face

lemma face_const (c : ℂ) : face (constX c) = fun _ => c := by
  rw [← shape_const]
  exact (Works.const c).face_shape

lemma face_zero : face 0 = 0 := by
  rw [← shape_zero]
  exact Works.zero.face_shape

lemma face_one : face 1 = 1 := by
  rw [← shape_one]
  exact Works.one.face_shape

/-- The weak ring. -/
def lightAlg : Subalgebra ℂ X where
  carrier := {x | Light x}
  add_mem' := Light.add
  mul_mem' := Light.mul
  algebraMap_mem' := Light.const

/-- Its analytic realization. -/
def animate : lightAlg →ₐ[ℂ] (ℍ → ℂ) where
  toFun x := face x
  map_zero' := face_zero
  map_one' := face_one
  map_add' x y := Light.face_add x.prop y.prop
  map_mul' x y := Light.face_mul x.prop y.prop
  commutes' c := face_const c

namespace Light

variable {x y : X}

lemma pow (h : Light x) (n : ℕ) : Light (x^n) :=
  pow_mem (show x ∈ lightAlg from h) _

lemma sub (h : Light x) (h' : Light y) : Light (x-y) :=
  sub_mem (show x ∈ lightAlg from h) h'

lemma face_pow (h : Light x) (n : ℕ) : face (x^n) = (face x)^n :=
  map_pow animate ⟨x, h⟩ _

lemma face_sub (h : Light x) (h' : Light y) : face (x-y) = face x - face y :=
  map_sub animate ⟨x, h⟩ ⟨y, h'⟩

lemma face_ne (h : Light x) (hn : x ≠ 0) : face x ≠ 0 :=
  fun e => hn (h.eq .zero (e.trans face_zero.symm))

end Light

/-! The fraction presentation. -/

lemma full_induction {x} (hx : x ∈ full N)
    {P : X → Prop}
    (weak : ∀ f, Weak N 0 f → P (shape f))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y))
    (inv : ∀ x, P x → P x⁻¹) : P x := by
  have ex (s : Series) (hs : s ∈ chart N) : ∃ y, P y ∧ qxp y = s := by
    induction hs using IntermediateField.adjoin_induction with
    | mem t ht =>
        obtain ⟨m, _, d, f, hf, rfl⟩ := ht
        exact ⟨_, weak f (hf.mono d), shape_qxp hf⟩
    | algebraMap c =>
        exact ⟨_, weak _ (.const c), by rw [shape_const]; exact qxp.commutes c⟩
    | add _ _ _ _ h g =>
        obtain ⟨a, ha, rfl⟩ := h
        obtain ⟨b, hb, rfl⟩ := g
        exact ⟨_, add a b ha hb, map_add ..⟩
    | mul _ _ _ _ h g =>
        obtain ⟨a, ha, rfl⟩ := h
        obtain ⟨b, hb, rfl⟩ := g
        exact ⟨_, mul a b ha hb, map_mul ..⟩
    | inv _ _ h =>
        obtain ⟨a, ha, rfl⟩ := h
        exact ⟨_, inv a ha, map_inv₀ ..⟩
  obtain ⟨y, hy, e⟩ := ex _ (mem_full.mp hx)
  exact qxp_inj e ▸ hy

lemma light_fraction {x} (hx : x ∈ full N) :
    ∃ a ∈ full N, ∃ b ∈ full N, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  refine full_induction hx (P := fun x => ∃ a ∈ full N, ∃ b ∈ full N,
    Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x) ?_ ?_ ?_ ?_
  · exact fun f hf => ⟨_, shape_full hf, _, one_mem _, (works hf).light,
      .one, one_ne_zero, div_one _⟩
  · rintro _ _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩ ⟨c, cm, d, dm, hc, hd, dn, rfl⟩
    rw [div_add_div _ _ bn dn]
    exact ⟨_, add_mem (mul_mem am dm) (mul_mem bm cm), _, mul_mem bm dm,
      (ha.mul hd).add (hb.mul hc), hb.mul hd, mul_ne_zero bn dn, rfl⟩
  · rintro _ _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩ ⟨c, cm, d, dm, hc, hd, dn, rfl⟩
    exact ⟨_, mul_mem am cm, _, mul_mem bm dm, ha.mul hc, hb.mul hd, mul_ne_zero bn dn,
      (div_mul_div_comm ..).symm⟩
  · rintro _ ⟨a, am, b, bm, ha, hb, bn, rfl⟩
    by_cases an : a = 0
    · exact ⟨a, am, b, bm, ha, hb, bn, by rw [an, zero_div, inv_zero]⟩
    exact ⟨b, bm, a, am, hb, ha, an, (inv_div ..).symm⟩

lemma light_surj (x : X) : ∃ a b, Light a ∧ Light b ∧ b ≠ 0 ∧ a/b = x := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, _, b, _, h⟩ := light_fraction hx
  exact ⟨a, b, h⟩

lemma fractionRing : IsFractionRing lightAlg X := by
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  obtain ⟨a, b, ha, hb, _, h⟩ := light_surj z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩

lemma lift_map {L : Type*} [Field L]
    (g : lightAlg →+* L) (hg : Function.Injective g) :
    ∃ φ : X →+* L, ∀ x : lightAlg, φ x = g x := by
  have := fractionRing
  exact ⟨IsFractionRing.lift hg, fun x =>
    IsFractionRing.lift_algebraMap (K := X) hg x⟩

/-- Extend absolute values constructed on the weak ring (using the
unbundled predicate): a valuation extends to the fraction field. -/
lemma extend_abs (v : X → ℝ)
    (zero : v 0 = 0)
    (one : v 1 = 1)
    (pos : ∀ x, Light x → x ≠ 0 → 0 < v x)
    (mul : ∀ x y, Light x → Light y → v (x*y) = v x * v y)
    (add : ∀ x y, Light x → Light y → v (x+y) ≤ max (v x) (v y)) :
    ∃ w : AbsoluteValue X ℝ, IsNonarchimedean w ∧ ∀ x, Light x → w x = v x := by
  have := fractionRing
  have nn (x : lightAlg) : 0 ≤ v x := by
    by_cases h : (x : X) = 0
    exacts [(h ▸ zero).ge, (pos x x.2 h).le]
  let u : Valuation lightAlg NNReal := {
    toFun x := ⟨v x, nn x⟩
    map_zero' := NNReal.eq zero
    map_one' := NNReal.eq one
    map_mul' x y := NNReal.eq (mul x y x.2 y.2)
    map_add_le_max' x y := add x y x.2 y.2 }
  have hu : nonZeroDivisors lightAlg ≤ u.supp.primeCompl := fun x hx h =>
    (pos x x.2 (by simpa using nonZeroDivisors.ne_zero hx)).ne' (congrArg NNReal.toReal h)
  let w := u.extendToLocalization hu X
  have na : IsNonarchimedean fun x => (w x : ℝ) := fun x y => w.map_add x y
  exact ⟨{
    toFun x := w x
    map_mul' x y := by simp
    nonneg' x := (w x).2
    eq_zero' x := by simp
    add_le' x y := (na x y).trans (max_le_add_of_nonneg (w x).2 (w y).2) }, na,
    fun x h => congrArg NNReal.toReal (u.extendToLocalization_apply_map_apply hu X ⟨x, h⟩)⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
