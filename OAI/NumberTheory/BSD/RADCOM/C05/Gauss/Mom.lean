/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HasMom

/-!
# All moments: API and composition with pleasant functions
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable
  {X Y Z : Type*} [MeasurableSpace X]
  {μ : Measure X} [PseudoMetricSpace Y] [Zero Y] [PseudoMetricSpace Z] [Zero Z]
  {f : X → Y}

namespace HasMom

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable {g : X → E} (hg : HasMom μ g) : Integrable g μ :=
  (hg.moments 1).mono' hg.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp)

theorem integrable_comp {g : Y → E} (hf : HasMom μ f) (hg : Pleasant g)
    : Integrable (fun x ↦ g (f x)) μ := by
  obtain ⟨C, n, _, h⟩ := hg.growth
  exact ((hf.moments n).const_mul C).mono'
    (hg.comp_stronglyMeasurable hf.stronglyMeasurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [dist_zero_right] using h (f x))

@[fun_prop]
theorem comp {g : Y → Z} (hf : HasMom μ f) (hg : Pleasant g) : HasMom μ (fun x ↦ g (f x)) where
  stronglyMeasurable := hg.comp_stronglyMeasurable hf.stronglyMeasurable
  moments n := hf.integrable_comp (g := fun y ↦ (1 + dist (g y) 0) ^ n) (by fun_prop)

section
variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)] [∀ i, Zero (F i)]

end

end HasMom

@[fun_prop]
theorem Pleasant.prod {ι : Type*} (s : Finset ι) {g : ι → Y → ℝ} (hg : ∀ i ∈ s, Pleasant (g i))
    : Pleasant (fun y ↦ ∏ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Pleasant.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (by simp)).mul (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
