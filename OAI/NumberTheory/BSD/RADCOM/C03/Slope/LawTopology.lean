/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# First-moment topology

Convergence on calls and puts. Equivalent to convergence at rational strikes,
or convergence on calls, mass and moment.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a b}
open Topology

lemma tendsto_iff : Tendsto f l (𝓝 a) ↔
    (∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) ∧
    (∀ t, Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t))) := by
  have he : IsInducing (fun a : SLaw ↦ (a.call, a.put)) := ⟨rfl⟩
  rw [he.tendsto_nhds_iff]
  exact ⟨fun h ↦ ⟨tendsto_pi_nhds.mp (h.fst_nhds : _), tendsto_pi_nhds.mp (h.snd_nhds : _)⟩,
    fun h ↦ (tendsto_pi_nhds.mpr h.1).prodMk_nhds (tendsto_pi_nhds.mpr h.2)⟩

lemma _root_.Filter.Tendsto.slCall (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  (tendsto_iff.mp h).1 t
lemma _root_.Filter.Tendsto.slPut (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t)) :=
  (tendsto_iff.mp h).2 t
lemma _root_.Filter.Tendsto.slDev (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).dev t) l (𝓝 (a.dev t)) := by
  simpa only [call_add_put] using (h.slCall t).add (h.slPut t)

lemma _root_.Filter.Tendsto.slMoment (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment) := by
  simpa only [← moment_eq] using (h.slCall 0).sub (h.slPut 0)

lemma _root_.Filter.Tendsto.slMass (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass) := by
  simpa only [parity, mul_one, sub_sub_cancel] using h.slMoment.sub ((h.slCall 1).sub (h.slPut 1))

lemma tendsto_of_call (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hM : Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment))
    (hc : ∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨hc, fun t ↦ ?_⟩
  simp only [put_eq]
  exact (hc t).sub (hM.sub (hm.mul_const t))

@[fun_prop] lemma continuous_mass : Continuous mass :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slMass

lemma _root_.Filter.Tendsto.slCall₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).call (g i)) l (𝓝 (a.call t)) := by
  apply (h.slCall t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).call_lip t (g i)) ?_
  simpa using h.slMass.mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma continuous_call (t) : Continuous (fun a : SLaw ↦ a.call t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slCall t

@[fun_prop] lemma continuous_call₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).call (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slCall₂ (hg.tendsto x)

lemma _root_.Filter.Tendsto.slPut₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).put (g i)) l (𝓝 (a.put t)) := by
  apply (h.slPut t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).put_lip t (g i)) ?_
  simpa using h.slMass.mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma continuous_put (t) : Continuous (fun a : SLaw ↦ a.put t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slPut t

@[fun_prop] lemma continuous_put₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).put (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slPut₂ (hg.tendsto x)

lemma tendsto_of_dense_antitone {g : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i, Antitone (g i)) (hs : Dense s)
    (ht : ContinuousAt G t)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ g i r) l (𝓝 (G r))) :
    Tendsto (fun i ↦ g i t) l (𝓝 (G t)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_gt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Ioi (a := t)))
      (((frequently_gt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_gt_nhds (hU hxU))] with i hi
    exact hi.trans_le (hg i (le_of_lt hx))
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_lt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Iio (a := t)))
      (((frequently_lt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_lt_nhds (hU hxU))] with i hi
    exact (hg i (le_of_lt hx)).trans_lt hi

lemma tendsto_call_of_dense {s : Set ℝ} (hs : Dense s)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r))) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  tendsto_of_dense_antitone (fun i ↦ (f i).call_antitone) hs a.call_continuous.continuousAt h

lemma tendsto_of_dense {s : Set ℝ} (hs : Dense s)
    (hc : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r)))
    (hp : ∀ r ∈ s, Tendsto (fun i ↦ (f i).put r) l (𝓝 (a.put r))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨tendsto_call_of_dense hs hc, fun t ↦ ?_⟩
  have H := tendsto_of_dense_antitone (g := fun i x ↦ -(f i).put x) (G := fun x ↦ -a.put x)
    (fun i _ _ h ↦ neg_le_neg ((f i).put_monotone h)) hs
    (a.put_continuous.neg.continuousAt (x := t)) (fun r hr ↦ (hp r hr).neg)
  simpa using H.neg

lemma isEmbedding_rat :
    IsEmbedding (fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)) := by
  let F := fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)
  change IsEmbedding F
  constructor
  · rw [isInducing_iff_nhds]
    intro a
    apply le_antisymm
    · exact map_le_iff_le_comap.mp (show Tendsto F (𝓝 a) _ from
        tendsto_pi_nhds.mpr fun q ↦ (tendsto_id.slCall q).prodMk_nhds (tendsto_id.slPut q))
    · rw [← tendsto_id']
      have h : Tendsto F (comap F (𝓝 (F a))) (𝓝 (F a)) := tendsto_comap
      apply tendsto_of_dense Rat.denseRange_cast
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).fst_nhds : _)
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).snd_nhds : _)
  · intro a b h
    apply call_ext
    exact congrFun (Rat.denseRange_cast.equalizer a.call_continuous b.call_continuous
      (funext (fun q ↦ congrArg Prod.fst (congrFun h q))))

instance : SecondCountableTopology SLaw := isEmbedding_rat.secondCountableTopology
instance : TopologicalSpace.MetrizableSpace SLaw := isEmbedding_rat.metrizableSpace

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → SLaw} :
    Continuous f ↔ (∀ t, Continuous (fun x ↦ (f x).call t)) ∧
      (∀ t, Continuous (fun x ↦ (f x).put t)) :=
  ⟨fun h ↦ ⟨fun _ ↦ (continuous_call _).comp h, fun _ ↦ (continuous_put _).comp h⟩,
    fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff.mpr
      ⟨fun t ↦ (h.1 t).tendsto x, fun t ↦ (h.2 t).tendsto x⟩⟩

instance : ContinuousAdd SLaw where
  continuous_add := by
    rw [continuous_iff]
    simp only [call_add, put_add]
    constructor <;> intros <;> fun_prop

instance : ContinuousSMul ℝ≥0 SLaw where
  continuous_smul := by
    rw [continuous_iff]
    simp only [call_smul, put_smul]
    constructor <;> intros <;> fun_prop

@[fun_prop] lemma continuous_dirac : Continuous dirac := by
  rw [continuous_iff]
  simp only [call_dirac, put_dirac]
  constructor <;> intros <;> fun_prop

@[fun_prop] lemma continuous_reflect : Continuous reflect := by
  rw [continuous_iff]
  simp only [call_reflect, put_reflect]
  exact ⟨fun _ ↦ continuous_put _, fun _ ↦ continuous_call _⟩

@[fun_prop] lemma continuous_shift {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).shift (g x)) := by
  rw [continuous_iff]
  simp only [call_shift, put_shift]
  constructor <;> intros <;> fun_prop

@[fun_prop] lemma continuous_scale {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).scale (g x)) := by
  unfold scale; fun_prop

lemma _root_.Filter.Tendsto.slShift (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) : Tendsto (fun i ↦ (f i).shift (g i)) l (𝓝 (a.shift t)) :=
  ((continuous_shift continuous_fst continuous_snd).tendsto _).comp (h.prodMk_nhds hg)

section
variable {X : Type*} [TopologicalSpace X] {f g : X → SLaw} {u : X → ℝ}

lemma isClosed_upper (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Upper (u x)} := by
  simp only [upper_iff]; exact isClosed_eq (continuous_call₂ hf hu) continuous_const
lemma isClosed_lower (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Lower (u x)} := by
  simp only [lower_iff]; exact isClosed_eq (continuous_put₂ hf hu) continuous_const

end

section
variable [l.NeBot] {g : ι → SLaw} {u : ι → ℝ}

lemma upper_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Upper (u i)) : a.Upper t :=
  (isClosed_upper continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma lower_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Lower (u i)) : a.Lower t :=
  (isClosed_lower continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

end

lemma eventually_Ici_lt (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : a.μ.real (Ici t) < r) :
    ∀ᶠ i in l, (f i).μ.real (Ici (g i)) < r := by
  obtain ⟨s, hsr, hst⟩ := (((a.call_secant_left t).eventually (eventually_lt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hst' : s < t := hst
  have hsec := ((h.slCall s).sub (h.slCall₂ hg)).div (hg.sub_const s) (sub_pos.mpr hst').ne'
  filter_upwards [hsec.eventually (eventually_lt_nhds hsr),
    hg.eventually (eventually_gt_nhds hst')] with i hi hi'
  exact ((f i).call_secant hi').1.trans_lt hi

lemma eventually_lt_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : r < a.μ.real (Ioi t)) :
    ∀ᶠ i in l, r < (f i).μ.real (Ioi (g i)) := by
  obtain ⟨s, hsr, hts⟩ := (((a.call_secant_right t).eventually (eventually_gt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hts' : t < s := hts
  have hsec := ((h.slCall₂ hg).sub (h.slCall s)).div (hg.const_sub s) (sub_pos.mpr hts').ne'
  filter_upwards [hsec.eventually (eventually_gt_nhds hsr),
    hg.eventually (eventually_lt_nhds hts')] with i hi hi'
  exact hi.trans_le ((f i).call_secant hi').2

/-! Restrictions with moving boundary. -/

lemma call_error (a : SLaw) (s t) :
    |a.call s - a.mass * max (t - s) 0| ≤ a.dev t := by
  rw [call, mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub (a.call_int _) (integrable_const _), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm ..).trans
  refine integral_mono ((a.call_int _).sub (integrable_const _)).norm (a.dev_int _) ?_
  intro x
  simp only [Real.norm_eq_abs]
  exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])

lemma tendsto_dirac_scale {m : ℝ} (hm : 0 ≤ m)
    (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 m))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 ((dirac t).scale m)) := by
  apply tendsto_of_call
  · simpa [mass_scale _ hm]
  · rw [moment_scale _ hm, moment_dirac]
    apply (h.mul_const t).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).le_dev t
  · intro s
    rw [call_scale _ hm, call_dirac]
    apply (h.mul_const _).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).call_error s t

lemma tendsto_dirac (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 1))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 (dirac t)) := by simpa [scale] using tendsto_dirac_scale zero_le_one h hd

end OAI.NumberTheory.BSD.RADCOM.SLaw
