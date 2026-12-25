/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Diagonal
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Local

/-!
# Mixing translates

A continuous family of profiles with bounded square price can
be integrated then clipped with another profile of finite square
price. The proof approximates by positive finite sums, using the
L¹ topology.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

namespace Mix

variable {f : Z G → Profile G} {K : Set (Z G)}

/-- Pointwise integral. -/
def avg (f : Z G → Profile G) (K : Set (Z G)) (z : Z G) : ℝ := ∫ y in K, f y z ∂kappa G

variable (hc : Continuous f) (hm : Measurable (fun x : Z G × Z G => f x.1 x.2)) (hK : IsCompact K)
include hc hm hK

lemma integrable {s : Set (Z G)} (hs : s ⊆ K) :
    Integrable (fun x : Z G × Z G => f x.1 x.2)
      (((kappa G).restrict s).prod (kappa G)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun y => (f y).integrable, ?_⟩
  simp only [Real.norm_of_nonneg (Profile.nonneg _ _)]
  exact ((Profile.continuous_mass.comp hc).continuousOn.integrableOn_compact hK).mono_set hs

lemma integrable_avg {s : Set (Z G)} (hs : s ⊆ K) :
    Integrable (avg f s) (kappa G) :=
  (integrable hc hm hK hs).integral_prod_right

lemma one_piece {s : Set (Z G)} (hs : s ⊆ K) (hs' : MeasurableSet s)
    {P : Profile G} {e : ℝ} (h : ∀ y ∈ s, dist P (f y) ≤ e) :
    ∫ z, |P.scale ((kappa G).real s) z - avg f s z| ∂kappa G ≤ (kappa G).real s * e := by
  have : IsFiniteMeasure ((kappa G).restrict s) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (measure_mono hs).trans_lt hK.measure_lt_top⟩
  have hi := integrable hc hm hK hs
  have hd : Integrable (fun x : Z G × Z G => |P x.2 - f x.1 x.2|)
      (((kappa G).restrict s).prod (kappa G)) :=
    ((P.integrable.comp_snd _).sub hi).abs
  calc
    _ ≤ ∫ z, ∫ y in s, |P z - f y z| ∂kappa G ∂kappa G := by
      apply integral_mono_ae
        ((P.scale _).integrable.sub (integrable_avg hc hm hK hs)).abs hd.integral_prod_right
      filter_upwards [hi.prod_left_ae] with z hz
      change |P.scale ((kappa G).real s) z - avg f s z| ≤ _
      rw [P.scale_apply_of_nonneg measureReal_nonneg, ← smul_eq_mul, ← setIntegral_const,
        avg, ← integral_sub (integrable_const _) hz]
      exact abs_integral_le_integral_abs
    _ ≤ _ := by
      rw [← integral_integral_swap (show Integrable
        (Function.uncurry (fun y z => |P z - f y z|)) _ from hd),
        ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hd.integral_prod_left (integrable_const _) hs' (fun y hy =>
        (P.dist_eq _).symm.trans_le (h y hy))

lemma union {s t : Set (Z G)} (hs : s ⊆ K) (ht : t ⊆ K) (ht' : MeasurableSet t)
    (hd : Disjoint s t) (P Q : Profile G) :
    ∫ z, |(P+Q) z - avg f (s ∪ t) z| ∂kappa G ≤
      (∫ z, |P z - avg f s z| ∂kappa G) + ∫ z, |Q z - avg f t z| ∂kappa G := by
  have hi := (P.integrable.sub (integrable_avg hc hm hK hs)).abs
  have hj := (Q.integrable.sub (integrable_avg hc hm hK ht)).abs
  rw [← integral_add]
  · apply integral_mono_ae
      ((P+Q).integrable.sub (integrable_avg hc hm hK (union_subset hs ht))).abs (hi.add hj)
    filter_upwards [(integrable hc hm hK hs).prod_left_ae,
      (integrable hc hm hK ht).prod_left_ae] with z hzs hzt
    change |(P+Q) z - avg f (s ∪ t) z| ≤ _
    rw [Profile.add_apply, avg, setIntegral_union hd ht' hzs hzt, add_sub_add_comm]
    exact abs_add_le ..
  · exact hi
  · exact hj

variable {m : Model B G} {I : Band} {c : ℝ} (hf : ∀ y ∈ K, m.Can I (f y) c)
include hf

lemma approx {e : ℝ} (he : 0 < e) :
    ∃ P : Profile G, m.Can I P ((kappa G).real K * c) ∧
      ∫ z, |P z - avg f K z| ∂kappa G ≤ (kappa G).real K * e := by
  refine C12.of_local_preimage measurable_id hK hK.measurableSet Subset.rfl
    (fun s => ∃ P : Profile G, m.Can I P ((kappa G).real s * c) ∧
      ∫ z, |P z - avg f s z| ∂kappa G ≤ (kappa G).real s * e) ?_ ?_ ?_
  · exact ⟨0, by simpa using Model.Can.zero, by simp [avg]⟩
  · rintro s t _ hmt hs ht hd ⟨P, hP, h₁⟩ ⟨Q, hQ, h₂⟩
    rw [measureReal_union hd hmt ((measure_mono hs).trans_lt hK.measure_lt_top).ne
      ((measure_mono ht).trans_lt hK.measure_lt_top).ne, add_mul, add_mul]
    exact ⟨P + Q, hP.add hQ, (union hc hm hK hs ht hmt hd P Q).trans (add_le_add h₁ h₂)⟩
  · intro y hy
    refine ⟨{x | dist (f y) (f x) < e},
      (isOpen_lt (continuous_const.dist hc) continuous_const).mem_nhds (by simpa using he),
      fun s hms hs near => ?_⟩
    exact ⟨(f y).scale ((kappa G).real s), (hf y hy).scale measureReal_nonneg,
      one_piece hc hm hK hs hms fun _ hx => le_of_lt (near hx)⟩

lemma clipped {P Q : Profile G} {b : ℝ} (hp : m.Can I P b) (hq : Local I Q)
    (heq : ∀ z, Q z = min (P z) (avg f K z)) :
    m.Can I Q (b + (kappa G).real K * c) := by
  choose S hS h using fun n : ℕ =>
    approx hc hm hK hf (show 0 < 1/(n+1 : ℝ) by positivity)
  apply Model.Can.limit hq (fun n => hp.inf (hS n)) _
    (fun n z => le_trans (min_le_left ..) (P.le_height z))
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (kappa G).real K * (1/(n+1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((kappa G).real K)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) ht
  rw [Profile.dist_eq]
  refine le_trans ?_ (h n)
  apply integral_mono ((P ⊓ S n).integrable.sub Q.integrable).abs
    ((S n).integrable.sub (integrable_avg hc hm hK (Subset.refl _))).abs
  intro z
  change |(P ⊓ S n) z - Q z| ≤ |S n z - avg f K z|
  rw [Profile.inf_apply, heq]
  grind

end Mix
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
