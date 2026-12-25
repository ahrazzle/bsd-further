/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Logic
public import OAI.NumberTheory.RankCircuits.Virtual.Recover
public import OAI.NumberTheory.RankCircuits.Virtual.Charge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip NumberField

variable {K α : Type} [Field K] {m : Sensor K α} {x : ℝ} {v : K →+* L}

def Integral (v : K →+* L) := ∀ i : 𝓞 K, ‖v i‖ ≤ 1

abbrev Interior (m : Sensor K α) (x) := x ∈ Ioo m.minus m.plus

lemma Interior.size (h : Interior m x) : 0 < m.size := by
  cash [h.1,h.2] unfold [Sensor.minus,Sensor.plus]

abbrev peak (m : Sensor K α) := (m.band.a+m.band.b)/2

lemma peak_pos (m : Sensor K α) : 0 < peak m := by cash [m.band.pos,m.band.pos'] unfold [peak]

abbrev rightH (m : Sensor K α) := -(m.band.a*m.size)
abbrev leftH (m : Sensor K α) := m.band.b*m.size

abbrev readVal (v : K →+* L) (m : Sensor K α) := fun i => v (m.read i)
abbrev readWord (S : Scene) (v : K →+* L) (m : Sensor K α) : Word S L α := .leaf (readVal v m)

end OAI.NumberTheory.RankCircuits.Virtual

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField MeasureTheory Momentum

variable {K α : Type} [Field K] {m : Sensor K α} {x d : ℝ}
  {F : Frame S} {v : K →+* L}

abbrev slide (m : Sensor K α) (d) := { m with center := m.center + d }

lemma Interior.lo (h : Interior m x) : 0 < m.lo x :=
  div_pos (mul_pos m.band.pos h.size) (sub_pos.mpr h.2)

lemma Interior.hi (h : Interior m x) : 0 < m.hi x :=
  div_pos (mul_pos m.band.pos' h.size) (sub_pos.mpr h.1)

lemma Interior.band (h : Interior m x) (r) :
    0 < m.tent x r ↔ r ∈ Ioo (m.lo x) (m.hi x) := by
  rw [Sensor.tent, lt_min_iff,mem_Ioo,Sensor.lo, Sensor.hi,
    div_lt_iff₀ (sub_pos.mpr h.2), lt_div_iff₀ (sub_pos.mpr h.1)]
  constructor <;> intro <;> constructor <;> cash

lemma slide_tent (m : Sensor K α) (d x r) :
    (slide m d).tent x r = m.tent x r + d*r := by
  unfold Sensor.tent Sensor.plus Sensor.minus
  simp only [← min_add_add_right]
  congr 1 <;> ring


lemma toll (F : Frame S) (h : Interior m x) (hd : 0 ≤ d) :
    ∃ g : F.M → ℝ, Integrable g (Λ F.M) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ k : F.M, 0 < m.tent x k.fst → d*k.fst ≤ g k) ∧
      ∫ k, g k ∂(Λ F.M) ≤ d * max 0 (Real.log (m.hi x / m.lo x)) := by
  rcases lt_or_ge (m.lo x) (m.hi x) with l|l
  · let i : Band := ⟨_,_,h.lo,l⟩
    obtain ⟨a,b⟩ := charge_info (F.slab_window i) 0 d
    refine ⟨_,a,charge_nn (fun k hk => by cash [hk.1,i.pos]), fun k hk => ?_, ?_⟩
    · rw [charge,indicator_of_mem (show k ∈ F.slab i from (h.band _).mp hk), zero_add]
    · rw [b,fee,mul_zero,zero_add,F.moment_slab,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hd
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, ?_, by rw [integral_zero]; cash⟩
    simp [h.band, Ioo_eq_empty_of_le l]

end OAI.NumberTheory.RankCircuits.Virtual
