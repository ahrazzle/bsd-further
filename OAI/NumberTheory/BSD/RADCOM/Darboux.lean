/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Subdivision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.BSD.RADCOM.Midpoint

/-!
# Comparing integrals of antitone profiles

A finite subdivision works for an arbitrary filter. Only the comparison at
the two endpoints of each subinterval needs to hold eventually.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Darboux
open Filter MeasureTheory Set Topology

variable {a b d : ℝ}

export Subdivision (march)

/-- Chain a comparison on short intervals by joining adjacent pieces. -/
lemma march_trans (hd : 0 < d) {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (short : ∀ x y, a ≤ x → x ≤ y → y - x ≤ d → P x y)
    (join : ∀ x y, a ≤ x → x ≤ y → P a x → P x y → P a y) :
    P a b :=
  march hd hab (fun x hx h => short a x le_rfl hx (by linarith)) fun x hx hp =>
    have hxy : x ≤ x + d := le_add_of_nonneg_right hd.le
    join x (x + d) hx hxy hp (short _ _ hx hxy (by linarith))

variable {f : ℝ → ℝ}

lemma upper (hf : Antitone f) (hab : a ≤ b) :
    (∫ u in a..b, f u) ≤ (b - a) * f a := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab hf.intervalIntegrable intervalIntegrable_const fun u hu => hf hu.1

lemma lower (hf : Antitone f) (hab : a ≤ b) :
    (b - a) * f b ≤ ∫ u in a..b, f u := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab intervalIntegrable_const hf.intervalIntegrable fun u hu => hf hu.2

lemma telescope (hf : Antitone f) (a b c : ℝ) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable

/-- A right endpoint lower bound on each increment pays for the entire integral.
The left endpoint bounds the integral from above. The gap between the two
estimates is the length times the drop of f, so it disappears by bisection. -/
theorem integral_le_increment (hf : Antitone f) (ℓ : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ ℓ y - ℓ x) :
    (∫ u in a..b, f u) ≤ ℓ b - ℓ a := by
  have e := le_of_drop_bound (fun x => ℓ x - ∫ u in a..x, f u) f hab (by
    intro x y hx hxy hy
    linarith only [upper hf hxy, h x y hx hxy hy, telescope hf a x y])
  rw [intervalIntegral.integral_same, sub_zero] at e
  linarith only [e]

/-- Compare two antitone families against the drop of a fixed antitone profile.
On each short interval the error is bounded by the mesh times the drop,
plus the endpoint tolerance times the length. Both quantities telescope. -/
theorem integral_sub_lt {ι : Type*} {L : Filter ι} {u v : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Ici a))
    (hu : ∀ᶠ i in L, AntitoneOn (u i) (Ici a))
    (hv : ∀ᶠ i in L, AntitoneOn (v i) (Ici a))
    (point : ∀ x y, a ≤ x → x ≤ y → ∀ z, f x - f y < z → ∀ᶠ i in L, u i x - v i y ≤ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, (∫ t in a..b, u i t) - (∫ t in a..b, v i t) < ε := by
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hε (f a - f b + (b - a))
  have int {g : ℝ → ℝ} (hg : AntitoneOn g (Ici a)) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable g volume x y :=
    (hg.mono (by
      rw [uIcc_of_le hxy]
      exact fun _ ht => hx.trans ht.1)).intervalIntegrable
  let P (x y : ℝ) := ∀ᶠ i in L, (∫ t in x..y, u i t) - (∫ t in x..y, v i t) ≤
    (f x - f y + (y - x)) * d
  suffices P a b from this.mono fun _ h => h.trans_lt small
  refine march_trans hd hab ?_ ?_
  · intro x y hx hxy width
    filter_upwards [hu, hv, point x y hx hxy _ (lt_add_of_pos_right _ hd)] with i h k gap
    rw [← intervalIntegral.integral_sub (int h hx hxy) (int k hx hxy)]
    have top : (∫ t in x..y, u i t - v i t) ≤ ∫ _ in x..y, f x - f y + d :=
      intervalIntegral.integral_mono_on hxy ((int h hx hxy).sub (int k hx hxy))
        intervalIntegrable_const fun t ht =>
          (sub_le_sub (h hx (hx.trans ht.1) ht.1) (k (hx.trans ht.1) (hx.trans hxy) ht.2)).trans gap
    rw [intervalIntegral.integral_const, smul_eq_mul] at top
    have drop := sub_nonneg.mpr (hf hx (hx.trans hxy) hxy)
    linarith only [top, mul_le_mul_of_nonneg_right width drop]
  · intro x y hx hxy left right
    filter_upwards [hu, hv, left, right] with i h k l r
    rw [← intervalIntegral.integral_add_adjacent_intervals (int h le_rfl hx) (int h hx hxy),
      ← intervalIntegral.integral_add_adjacent_intervals (int k le_rfl hx) (int k hx hxy)]
    linarith only [l, r]

/-- Pointwise limits commute with integration on a finite interval for eventually
antitone profiles. A single finite subdivision works for the whole filter. -/
theorem tendsto_integral {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ι} [l.NeBot]
    (hab : a ≤ b) (hm : ∀ᶠ i in l, AntitoneOn (f i) (Ici a))
    (ht : ∀ x, a ≤ x → Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, g x)) := by
  have gm : AntitoneOn g (Ici a) :=
    fun _ hx _ hy h => le_of_tendsto_of_tendsto (ht _ hy) (ht _ hx)
      (hm.mono (fun _ hm => hm hx hy h))
  refine Metric.tendsto_nhds.mpr fun ε hp => ?_
  -- Apply the same endpoint comparison in both directions.
  have fixed : ∀ᶠ _ in l, AntitoneOn g (Ici a) := Eventually.of_forall fun _ => gm
  have upper := integral_sub_lt (u := f) (v := fun _ => g) hab gm hm fixed
    (fun x y hx _ z hz => (((ht x hx).sub_const (g y)).eventually_lt_const hz).mono
      fun _ hi => hi.le) hp
  have lower := integral_sub_lt (u := fun _ => g) (v := f) hab gm fixed hm
    (fun x y hx hxy z hz => (((ht y (hx.trans hxy)).const_sub (g x)).eventually_lt_const hz).mono
      fun _ hi => hi.le) hp
  filter_upwards [upper, lower] with i up lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [lo], up⟩

theorem quadrature {a b δ r : ℝ} {f g F : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b)) (hg : AntitoneOn g (Icc a b))
    (h : ∀ {t u}, a ≤ t → t ≤ u → u ≤ b →
      F t - F u ≤ (u - t) * (f t - g u) + δ)
    (hd : 0 ≤ δ) (hr : 0 < r) {t u : ℝ} (ht : a ≤ t) (le : t ≤ u) (hu : u ≤ b) :
    F t - F u ≤ (∫ v in t..u, f v - g v) +
      r * ((f t - f u) + (g t - g u)) + (1 + (u - t) / r) * δ := by
  have hi {x y} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable (fun v => f v - g v) volume x y := by
    have sub : uIcc x y ⊆ Icc a b := by
      rw [uIcc_of_le hxy]
      exact Icc_subset_Icc hx hy
    exact (hf.mono sub).intervalIntegrable.sub (hg.mono sub).intervalIntegrable
  have short {x y} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (hs : y - x ≤ r) :
      F x - F y ≤ (∫ v in x..y, f v - g v) +
        r * ((f x - f y) + (g x - g y)) + δ := by
    have xm : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
    have ym : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
    have bnd := intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_const (c := f y - g x)) (hi hx hxy hy) (by
        intro v hv
        have vm := Icc_subset_Icc hx hy hv
        exact sub_le_sub (hf vm ym hv.2) (hg xm vm hv.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at bnd
    linarith only [h hx hxy hy, bnd,
      mul_le_mul_of_nonneg_right hs (add_nonneg
        (sub_nonneg.mpr (hf xm ym hxy)) (sub_nonneg.mpr (hg xm ym hxy)))]
  let P (x : ℝ) : Prop := x ≤ u →
    F t - F x ≤ (∫ v in t..x, f v - g v) +
      r * ((f t - f x) + (g t - g x)) + (1 + (x - t) / r) * δ
  refine (march hr (P := P) le ?_ ?_) le_rfl
  · intro x hx hx' hxu
    have hδ := mul_nonneg (div_nonneg (sub_nonneg.mpr hx) hr.le) hd
    linarith only [short ht hx (hxu.trans hu) (by linarith), hδ]
  · intro x hx ih hxu
    have hxy : x ≤ x + r := le_add_of_nonneg_right hr.le
    have hxb : x ≤ b := hxy.trans (hxu.trans hu)
    have hstep := short (ht.trans hx) hxy (hxu.trans hu) (by linarith)
    have h₀ := ih (hxy.trans hxu)
    have he : (x + r - t) / r = (x - t) / r + 1 := by
      rw [show x + r - t = x - t + r by ring, add_div, div_self hr.ne']
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi ht hx hxb) (hi (ht.trans hx) hxy (hxu.trans hu)), he]
    linarith only [h₀, hstep]


end OAI.NumberTheory.BSD.RADCOM.Darboux
