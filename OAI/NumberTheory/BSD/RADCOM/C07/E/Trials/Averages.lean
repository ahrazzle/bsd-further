/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Clock
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.BlockLimit

/-!
# Bounded RVs and block averaging

* `RV`: measurable and in a compact, for easy integration.
* `ArrayLaw.ae_limit`: the almost everywhere limit of block averages, from
  `Split.Exchange.ArrayLaw`, can be chosen to be an `RV`.
-/

@[expose] public section
open MeasureTheory Filter Set Topology Finset

namespace OAI.NumberTheory.BSD.RADCOM.Trials

variable
  {Ω' : Type*} [MeasurableSpace Ω']
  {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]

@[fun_prop]
structure RV (f : Ω' → X) : Prop where
  meas : Measurable f
  compact : ∃ K : Set X, IsCompact K ∧ ∀ ω, f ω ∈ K

@[fun_prop]
lemma RV.const (x : X) : RV (fun _ : Ω' => x) :=
  ⟨measurable_const, {x}, isCompact_singleton, fun _ => mem_singleton _⟩

@[fun_prop]
lemma RV.pair {f : Ω' → X} {g : Ω' → Y} (hf : RV f) (hg : RV g) :
    RV (fun ω => (f ω, g ω)) := by
  refine ⟨hf.meas.prodMk hg.meas, ?_⟩
  obtain ⟨s,h,c⟩ := hf.compact
  obtain ⟨t,k,d⟩ := hg.compact
  exact ⟨_, h.prod k, fun ω => ⟨c ω, d ω⟩⟩

@[fun_prop]
lemma RV.comp [OpensMeasurableSpace X] [BorelSpace Y]
    {f : Ω' → X} {g : X → Y} (hf : RV f) (hg : Continuous g) : RV (fun ω => g (f ω)) := by
  refine ⟨hg.measurable.comp hf.meas, ?_⟩
  obtain ⟨s,h,c⟩ := hf.compact
  exact ⟨_, h.image hg, fun ω => mem_image_of_mem _ (c ω)⟩

@[fun_prop]
lemma RV.indicator [Zero X] {f : Ω' → X} (hf : RV f) {s} (hs : MeasurableSet s) :
    RV (fun ω => s.indicator f ω) := by
  refine ⟨hf.meas.indicator hs, ?_⟩
  obtain ⟨t,h,c⟩ := hf.compact
  refine ⟨insert 0 t, h.insert _, fun ω => ?_⟩
  by_cases m : ω ∈ s <;> simp [m, c]

variable {E : Type*} [NormedAddCommGroup E]

section
variable [MeasurableSpace E]

lemma RV.bound {f : Ω' → E} (hf : RV f) : ∃ C, ∀ ω, ‖f ω‖ ≤ C := by
  obtain ⟨s,h,p⟩ := hf.compact
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun ω => hC _ (p ω)⟩

variable [BorelSpace E] [SecondCountableTopology E]

lemma RV.int {μ : Measure Ω'} [IsFiniteMeasure μ] {f : Ω' → E} (hf : RV f) :
    Integrable f μ :=
  let ⟨C,hC⟩ := hf.bound
  .of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall hC)

@[fun_prop]
lemma RV.sum {ι : Type*} (s : Finset ι) {f : ι → Ω' → E} (hf : ∀ i, RV (f i)) :
    RV (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RV.const (Ω' := Ω') (0 : E))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact ((hf i).pair ih).comp (g := fun p => p.1 + p.2) (by fun_prop)

end

end OAI.NumberTheory.BSD.RADCOM.Trials

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange
open Trials

variable
  {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- The limit of the block averages can be chosen measurable and inside a closed ball. -/
lemma ArrayLaw.ae_limit {f : ℕ → Ω' → E} {c : ℝ} (h : ArrayLaw μ f c) :
    ∃ g, RV g ∧ ∀ᵐ ω ∂μ, Tendsto (blockAvg (f · ω)) atTop (𝓝 (g ω)) := by
  obtain ⟨C, b⟩ := h.bounded
  obtain ⟨g, mg, l⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop)
    (fun n => (aestronglyMeasurable_blockAvg h.meas n).aemeasurable) h.ae_exists_limit
  let s := {ω | ‖g ω‖ ≤ C}
  refine ⟨s.indicator g, ⟨mg.indicator (measurableSet_le mg.norm measurable_const),
    insert 0 (Metric.closedBall 0 C), (isCompact_closedBall _ _).insert 0, fun ω => ?_⟩, ?_⟩
  · by_cases p : ω ∈ s
    · rw [indicator_of_mem p]
      exact .inr (mem_closedBall_zero_iff.mpr p)
    · exact .inl (indicator_of_notMem p g)
  · filter_upwards [l] with ω l
    have p : ω ∈ s := le_of_tendsto' l.norm fun n => norm_blockAvg_le fun i _ => b i ω
    rwa [indicator_of_mem p]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
