/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein

/-!
# Uniform integrability and compactness

`UI` along a filter means eventual mass bound and both first-moment tails small
eventually, at a cutoff depending on desired tolerance. For ultrafilters,
this exactly characterizes existence of a limit.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {f g : ι → SLaw} {a b}

namespace UI

lemma mass (h : UI f l) : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M := h.1
lemma tails (h : UI f l) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε ∧ (f i).put (-t) ≤ ε := h.2 ε hε

lemma mk' (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).put t ≤ ε) : UI f l := by
  refine ⟨hm, fun ε hε ↦ ?_⟩
  obtain ⟨s,hs⟩ := hc ε hε
  obtain ⟨t,ht⟩ := hp ε hε
  refine ⟨max s (-t), ?_⟩
  filter_upwards [hs,ht] with i hi hj
  exact ⟨((f i).call_antitone (le_max_left ..)).trans hi,
    ((f i).put_monotone (neg_le.mp (le_max_right ..))).trans hj⟩

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : UI f l := by
  apply mk'
  · exact ⟨_, (h.slMass.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.call_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((h.slCall t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.put_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((h.slPut t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩

lemma const (a : SLaw) (l : Filter ι) : UI (fun _ ↦ a) l :=
  of_tendsto tendsto_const_nhds

lemma dev (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).dev t ≤ M := by
  obtain ⟨M,hm⟩ := h.mass
  obtain ⟨s,hs⟩ := h.tails zero_lt_one
  refine ⟨2 + M * |t - s| + M * |t - -s|, ?_⟩
  filter_upwards [hm,hs] with i hi hcp
  have hc := (abs_le.mp ((f i).call_lip t s)).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  have hp := (abs_le.mp ((f i).put_lip t (-s))).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  rw [← call_add_put]
  linarith [hcp.1,hcp.2]

lemma call (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).call t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (call_le_dev ..).trans hi⟩
lemma put (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).put t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (put_le_dev ..).trans hi⟩

lemma comp (h : UI f l) {u : κ → ι} (hu : Tendsto u k l) : UI (fun i ↦ f (u i)) k :=
  ⟨h.mass.imp fun _ ↦ hu.eventually, fun _ hε ↦ (h.tails hε).imp fun _ ↦ hu.eventually⟩

lemma mono (h : UI f l) {l' : Filter ι} (h' : l' ≤ l) : UI f l' :=
  h.comp (tendsto_id.mono_left h')

lemma of_dom (h : UI g l)
    (he : ∀ᶠ i in l, (f i).CallLE (g i) ∧ (f i).PutLE (g i)) : UI f l :=
  ⟨h.mass.imp fun _ hM ↦ (he.and hM).mono fun _ hi ↦ hi.1.1.mass.trans hi.2,
    fun _ hε ↦ (h.tails hε).imp fun _ ht ↦ (he.and ht).mono fun _ hi ↦
      ⟨(hi.1.1 _).trans hi.2.1, (hi.1.2 _).trans hi.2.2⟩⟩

lemma congr (h : UI f l) (he : f =ᶠ[l] g) : UI g l :=
  h.of_dom (he.mono fun i hi ↦ by rw [hi]; exact ⟨.rfl,.rfl⟩)

private lemma ultrareal {u : Ultrafilter ι} {g : ι → ℝ} (hn : ∀ i, 0 ≤ g i)
    (hb : ∃ M, ∀ᶠ i in (u : Filter ι), g i ≤ M) :
    ∃ x, Tendsto g u (𝓝 x) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), g i ∈ Icc 0 M
      from hM.mono fun i hi ↦ ⟨hn i,hi⟩))
  exact ⟨x,hx⟩

lemma ultralimit {u : Ultrafilter ι} (h : UI f u) : ∃ a, Tendsto f u (𝓝 a) := by
  obtain ⟨r,hr⟩ := ultrareal (fun i ↦ (f i).mass_nonneg) h.mass
  choose C hc using fun t ↦ ultrareal (fun i ↦ (f i).call_nonneg t) (h.call t)
  choose P hp using fun t ↦ ultrareal (fun i ↦ (f i).put_nonneg t) (h.put t)
  have hc0 (t) := ge_of_tendsto' (hc t) (fun i ↦ (f i).call_nonneg t)
  have hp0 (t) := ge_of_tendsto' (hp t) (fun i ↦ (f i).put_nonneg t)
  have hca : Antitone C := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hc _) (hc _) (fun i ↦ (f i).call_antitone hst)
  have hpm : Monotone P := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hp _) (hp _) (fun i ↦ (f i).put_monotone hst)
  have hm : Tendsto (fun i ↦ (f i).moment) u (𝓝 (C 0 - P 0)) := by
    simpa only [← moment_eq] using (hc 0).sub (hp 0)
  have ex : ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = r ∧ a.moment = C 0 - P 0 := by
    refine exists_law (ge_of_tendsto' hr (fun i ↦ (f i).mass_nonneg)) hc0 hp0 hca hpm ?_ ?_ ?_ ?_
    · intro t
      apply tendsto_nhds_unique ((hc t).sub (hp t))
      simpa only [parity] using hm.sub (hr.mul_const t)
    · refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      exact le_of_tendsto_of_tendsto' (hc _) (((hc x).const_mul a).add ((hc y).const_mul b))
        (fun i ↦ (f i).call_convex.2 hx hy ha hb hab)
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hc0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hc t) (ht.mono fun _ hi ↦ hi.1)
      filter_upwards [eventually_ge_atTop t] with s hs
      exact (hca hs).trans_lt (ht'.trans_lt (half_lt_self he))
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hp0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hp (-t)) (ht.mono fun _ hi ↦ hi.2)
      filter_upwards [eventually_le_atBot (-t)] with s hs
      exact (hpm hs).trans_lt (ht'.trans_lt (half_lt_self he))
  obtain ⟨a,hac,hap,-⟩ := ex
  exact ⟨a,tendsto_iff.mpr (by rw [hac,hap]; exact ⟨hc,hp⟩)⟩

lemma tendsto {u : Ultrafilter ι} (h : UI f u) : Tendsto f u (𝓝 (limUnder ↑u f)) :=
  tendsto_nhds_limUnder h.ultralimit

private lemma of_ultra_directed {p : ℝ → ι → Prop} (hp : Monotone p)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∃ t, ∀ᶠ i in (u : Filter ι), p t i) :
    ∃ t, ∀ᶠ i in l, p t i := by
  by_contra! hh
  let F (t) := l ⊓ 𝓟 {i | ¬p t i}
  have hd : Antitone F := fun _ _ hst ↦
    inf_le_inf le_rfl (principal_mono.mpr fun _ hi ↦ mt (hp hst _) hi)
  have : (⨅ t, F t).NeBot :=
    iInf_neBot_of_directed' hd.directed_ge (fun t ↦ frequently_iff_neBot.mp (hh t))
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (⨅ t, F t)
  obtain ⟨t,ht⟩ := h u (hu.trans ((iInf_le F 0).trans inf_le_left))
  have hnt : ∀ᶠ i in (u : Filter ι), ¬p t i :=
    le_principal_iff.mp (hu.trans ((iInf_le F t).trans inf_le_right))
  obtain ⟨i,hi,ni⟩ := (ht.and hnt).exists
  exact ni hi

lemma of_ultra (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → UI f u) : UI f l := by
  constructor
  · exact of_ultra_directed (fun _ _ hst _ hi ↦ le_trans hi hst) (fun u hu ↦ (h u hu).mass)
  · intro ε he
    refine of_ultra_directed ?_ (fun u hu ↦ (h u hu).tails he)
    intro s t hst i hi
    exact ⟨((f i).call_antitone hst).trans hi.1,
      ((f i).put_monotone (neg_le_neg hst)).trans hi.2⟩

lemma iff_ultra : UI f l ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
    ∃ a, Tendsto f u (𝓝 a) :=
  ⟨fun h _ hu ↦ (h.mono hu).ultralimit,
    fun h ↦ of_ultra fun u hu ↦ (h u hu).elim fun _ ↦ of_tendsto⟩

lemma continuous (h : UI f l) {F : SLaw → SLaw} (hF : Continuous F) :
    UI (fun i ↦ F (f i)) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hF.tendsto _).comp (h.mono hu).tendsto)

lemma add (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i + g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.add (hg.mono hu).tendsto)
lemma mul (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i * g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.mul (hg.mono hu).tendsto)

lemma of_compact {S : Set SLaw} (hS : IsCompact S) (h : ∀ᶠ i in l, f i ∈ S) : UI f l := by
  refine iff_ultra.mpr fun u hu ↦ ?_
  obtain ⟨a,-,ha⟩ := hS.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), f i ∈ S from h.filter_mono hu))
  exact ⟨a,ha⟩

lemma dirac {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI (fun i ↦ SLaw.dirac (x i)) l :=
  of_compact (isCompact_Icc.image continuous_dirac)
    (h.mono fun _ hi ↦ mem_image_of_mem _ (abs_le.mp hi))

lemma shift (hf : UI f l) {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI (fun i ↦ (f i).shift (x i)) l := hf.mul (dirac h)

lemma scale (hf : UI f l) {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, x i ≤ C) :
    UI (fun i ↦ (f i).scale (x i)) l := by
  have H : UI (fun i ↦ (1 : SLaw).scale (max (x i) 0)) l :=
    of_compact (isCompact_Icc.image (continuous_scale continuous_const continuous_id'))
      (h.mono fun _ hi ↦ mem_image_of_mem _ (show max _ 0 ∈ Icc 0 (max C 0)
        from ⟨le_max_right .., max_le_max hi le_rfl⟩))
  have e (x : ℝ) : (max x 0).toNNReal = x.toNNReal := by
    rcases le_total x 0 with h|h
    · symm; simp [h]
    · simp [max_eq_left h]
  simpa [SLaw.scale, e, smul_mul_assoc] using H.mul hf

end UI

lemma isCompact_iff {S : Set SLaw} :
    IsCompact S ↔ IsClosed S ∧ UI id (𝓟 S) := by
  refine ⟨fun h ↦ ⟨h.isClosed, UI.of_compact h (mem_principal_self S)⟩, fun h ↦ ?_⟩
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have ht := (h.2.mono hu).tendsto
  exact ⟨_, h.1.mem_of_tendsto ht (le_principal_iff.mp hu), tendsto_id'.mp ht⟩

lemma isCompact_supported (M l u : ℝ) :
    IsCompact {a : SLaw | a.mass ≤ M ∧ a.Lower l ∧ a.Upper u} := by
  rw [isCompact_iff]
  constructor
  · exact (isClosed_le continuous_mass continuous_const).inter
      ((isClosed_lower continuous_id continuous_const).inter
        (isClosed_upper continuous_id continuous_const))
  · apply UI.mk'
    · exact ⟨M, eventually_principal.mpr fun _ ha ↦ ha.1⟩
    · exact fun _ he ↦ ⟨u, eventually_principal.mpr fun a ha ↦ ha.2.2.call.trans_le he.le⟩
    · exact fun _ he ↦ ⟨l, eventually_principal.mpr fun a ha ↦ ha.2.1.put.trans_le he.le⟩

lemma UI.of_bounds {g₁ g₂ : ι → SLaw} (h₁ : UI g₁ l) (h₂ : UI g₂ l)
    (he : ∀ᶠ i in l, (f i).CallLE (g₁ i) ∧ (f i).PutLE (g₂ i)) : UI f l :=
  (h₁.add h₂).of_dom (he.mono fun i hi ↦
    ⟨hi.1.trans (by simp [CallLE, call_nonneg]),
     hi.2.trans (by simp [PutLE, put_nonneg])⟩)

end OAI.NumberTheory.BSD.RADCOM.SLaw
