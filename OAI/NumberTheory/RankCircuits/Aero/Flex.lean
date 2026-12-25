/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Board
public import OAI.NumberTheory.RankCircuits.Aero.Moving

/-! # Flexing the board -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable {u : ℝ} (hu : u ∈ Icc 0 1)
  {t w j : Extras S R L α}

lemma solder_stasis (e : Extra S R L α) :
    Convoy (d.window hu i) (d.solder i n e) (d.solder i n e) (d.solder i n e) 0 := by
  cases e with
  | tap => exact convoy_port_refl ..
  | split =>
    rw [solder,fork,packet,bank_singleton,bank_sum]
    exact (((convoy_sum fun _ _ => convoy_port_refl ..).plus (convoy_port_refl ..)).plus
      (convoy_port_refl ..)).plus (convoy_coin_refl _)

lemma solders_stasis (t : Extras S R L α) :
    Convoy (d.window hu i) (d.solders i n t) (d.solders i n t) (d.solders i n t) 0 := by
  induction t using Multiset.induction_on with
  | empty => rw [map_zero]; exact convoy_zero
  | cons e t ih =>
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_stasis i n hu e).plus ih

variable (r : d.Rep S)

lemma prong_convoy (z : Signal R L α) (x y : ℝ) {a b e : ℝ} (h : e ≤ (1-u)*a + u*b) :
    ∀ᶠ i in r.f, Convoy (d.window hu i)
      (d.prong i ⟨S.core x,a⟩ z)
      (d.prong i ⟨S.core y,b⟩ z)
      (d.prong i ⟨S.core ((1-u)*x+u*y),e⟩ z) 0 := by
  filter_upwards [d.core_path hu r x y] with i hi
  refine convoy_port _ hi ?_
  change e / _ ≤ (1-u)*(a/_) + u*(b/_)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma solders_convoy (h : Mix u t w j) :
    ∀ᶠ i in r.f, Convoy (d.window hu i)
      (d.solders i n t) (d.solders i n w) (d.solders i n j) 0 := by
  induction h with
  | refl => exact .of_forall fun i => d.solders_stasis i n hu _
  | add _ _ h g =>
    filter_upwards [h,g] with i a b
    rw [map_add,map_add,map_add]
    exact a.plus b
  | tap =>
    simp only [solders_one,solder]
    exact d.prong_convoy hu r _ _ _ le_rfl
