/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
import OAI.NumberTheory.HeckeWeil.AR.Rank
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Age charts: closure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {L : Type*} [RankLat L]

lemma tendsto_real_of_ae_eventually_iff [IsFiniteMeasure μ] {e : ℕ → Set Ω} {f : Set Ω}
    (he : ∀ n, NullMeasurableSet (e n) μ)
    (h : ∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ e n ↔ r ∈ f) :
    Tendsto (fun n => μ.real (e n)) atTop (𝓝 (μ.real f)) := by
  classical
  have hf := nullMeasurableSet_of_tendsto_indicator atTop he h
  have aux {a : Set Ω} (ha : NullMeasurableSet a μ) :
      μ.real a = ∫ r, a.indicator (fun _ => (1 : ℝ)) r ∂μ := by
    rw [integral_indicator₀ ha, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [aux (he _), aux hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => aestronglyMeasurable_const.indicator₀ (he n)) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun r => ?_
    by_cases hr : r ∈ e n <;> simp [hr]
  · filter_upwards [h] with r hr using
      tendsto_const_nhds.congr' (hr.mono fun n hn => by simp [indicator, hn])

namespace Prechart

variable (C : Prechart L μ)

/-- Close a prechart under limits. -/
inductive Ext : Set Ω → L → Prop
  | base {e x} : C.Has e x → Ext e x
  | lim {e : ℕ → Set Ω} {x : ℕ → L} {f y}
    : (∀ n, Ext (e n) (x n)) → (∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ e n ↔ r ∈ f) → Tendsto x atTop (𝓝 y)
      → Ext f y

namespace Ext

variable {C} {e f : Set Ω} {x y : L}

lemma nullMeasurable (h : C.Ext e x) : NullMeasurableSet e μ := by
  induction h with
  | base h => exact h.nullMeasurable
  | lim _ hae _ ih => exact nullMeasurableSet_of_tendsto_indicator atTop ih hae

lemma len_eq [IsFiniteMeasure μ] (h : C.Ext e x) :
    len x = len C.lo + C.scale * μ.real e := by
  induction h with
  | base h => exact h.len_eq
  | lim h hae hx ih =>
    apply tendsto_nhds_unique hx.len
    simp_rw [ih]
    have ht := tendsto_real_of_ae_eventually_iff (fun n => (h n).nullMeasurable) hae
    exact (ht.const_mul _).const_add _

lemma union (h : C.Ext e x) (g : C.Ext f y) : C.Ext (e ∪ f) (x ⊔ y) := by
  induction h with
  | base h =>
    induction g with
    | base g => exact .base (h.union g)
    | lim _ hae hy ih =>
      exact .lim ih (hae.mono fun _ he => he.mono fun _ hn => or_congr Iff.rfl hn)
        (tendsto_const_nhds.sup_nhds hy)
  | lim _ hae hx ih =>
    exact .lim ih (hae.mono fun _ he => he.mono fun _ hn => or_congr hn Iff.rfl)
      (hx.sup_nhds tendsto_const_nhds)

lemma inter (h : C.Ext e x) (g : C.Ext f y) : C.Ext (e ∩ f) (x ⊓ y) := by
  induction h with
  | base h =>
    induction g with
    | base g => exact .base (h.inter g)
    | lim _ hae hy ih =>
      exact .lim ih (hae.mono fun _ he => he.mono fun _ hn => and_congr Iff.rfl hn)
        (tendsto_const_nhds.inf_nhds hy)
  | lim _ hae hx ih =>
    exact .lim ih (hae.mono fun _ he => he.mono fun _ hn => and_congr hn Iff.rfl)
      (hx.inf_nhds tendsto_const_nhds)

end Ext

section

variable [IsFiniteMeasure μ]

/-- Event chart associated to a prechart. -/
def extend : EventChart L μ where
  lo := C.lo
  hi := C.hi
  scale := C.scale
  scale_nonneg := C.scale_nonneg
  Has := C.Ext
  empty := .base C.empty
  univ := .base C.univ
  nullMeasurable h := h.nullMeasurable
  len_eq h := h.len_eq
  has_union h g := h.union g
  has_inter h g := h.inter g
  closed h hae hx := .lim h hae hx

@[simp] lemma lo_extend : C.extend.lo = C.lo := rfl

@[simp] lemma hi_extend : C.extend.hi = C.hi := rfl

@[simp] lemma scale_extend : C.extend.scale = C.scale := rfl

lemma Has.extend {C : Prechart L μ} {e x} (h : C.Has e x) : C.extend.Has e x :=
  Ext.base h

end

lemma finset_inf {ι : Type*} {e : ι → Set Ω} {x : ι → L} {s : Finset ι}
    (hs : s.Nonempty) (h : ∀ i ∈ s, C.Has (e i) (x i)) : C.Has (⋂ i ∈ s, e i) (s.inf x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (by simp)
  | cons i s _ _ ih =>
    rw [Finset.cons_eq_insert] at h ⊢
    rw [Finset.inf_insert, Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self ..)).inter (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Prechart

namespace EventChart

lemma has_iInter_nat (C : EventChart L μ) {e : ℕ → Set Ω} {x : ℕ → L}
    (h : ∀ n, C.Has (e n) (x n)) : C.Has (⋂ n, e n) (⨅ n, x n) := by
  let s (n : ℕ) := Finset.range (n + 1)
  have hn n : n ∈ s n := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have sm : Monotone s := fun _ _ h => Finset.range_mono (Nat.add_le_add_right h 1)
  refine C.closed (fun n => C.finset_inf ⟨n, hn n⟩ (fun i _ => h i))
    (Eventually.of_forall fun r => ?_) ?_
  · simp only [mem_iInter]
    by_cases hr : ∀ n, r ∈ e n
    · exact Eventually.of_forall fun _ => iff_of_true (fun n _ => hr n) hr
    · obtain ⟨n, hn'⟩ := not_forall.mp hr
      exact (eventually_ge_atTop n).mono fun _ hle =>
        iff_of_false (fun h => hn' (h n (sm hle (hn n)))) hr
  · have eq : ⨅ n, x n = ⨅ n, (s n).inf x :=
      le_antisymm (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le x i)
        (iInf_mono fun n => Finset.inf_le (hn n))
    rw [eq]
    exact tendsto_atTop_iInf fun _ _ h => Finset.inf_mono (sm h)

variable {ι : Sort*} [Countable ι]

lemma has_iInter (C : EventChart L μ) [Nonempty ι] {e : ι → Set Ω} {x : ι → L}
    (h : ∀ i, C.Has (e i) (x i)) : C.Has (⋂ i, e i) (⨅ i, x i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp, ← hf.iInf_comp]
  exact C.has_iInter_nat fun i => h (f i)

end EventChart

end OAI.NumberTheory.BSD.RADCOM
end
end
