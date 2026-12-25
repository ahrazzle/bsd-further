/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Split
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defect
import OAI.NumberTheory.BSD.RADCOM.Midpoint
import Mathlib.Tactic.LinearCombination

/-!
# Degree-rate lower bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

def cost (s : Seed W) (B : Box) (u v : ℝ) := (W.place s.a).totalDefect (s.rad B s.a u v)

namespace Late

variable (l : s.Late B u)
include l

theorem cost_shift (uv : u ≤ v) (hx : 0 ≤ x) : s.cost B u (u + x) = s.cost B v (v + x) := by
  have u' := le_add_of_nonneg_right (a := u) hx
  have v' := le_add_of_nonneg_right (a := v) hx
  have uv' : u + x ≤ v + x := by gcongr
  exact (l.isog s.ha u').total_square _ (l.isog s.hb uv) ((l.mono u').isog s.hb uv')
    ((l.mono uv).isog s.ha v') (l.first.iso s.hb s.ab le_rfl uv) (l.first.iso s.hb s.ab u' uv')
    (rad_comm l.toGood (l.mono u').toGood (l.mono uv).toGood (l.mono (uv.trans v')).toGood _ _
      (by ring))

theorem cost_floor (hx : 0 ≤ x)
    : s.slope B * max (x - B.h * logPrime s.a) 0 ≤ s.cost B u (u + x) := by
  rw [slope, Box.vol, mul_assoc, mul_right_comm B.h]
  rw [← mul_assoc]
  apply Band.mul_dNu_le (mul_nonneg (show 0 ≤ s.T.mult from W.r_nonneg _)
    (mul_nonneg B.h_nonneg (le_max_right ..)))
  intro ι _ Y part
  obtain ⟨v, uv, d, hd, hit⟩ :=
    ((eventually_ge_atTop u).and (s.eventual_floor s.ha (Box.split_withBand part) hx)).exists
  rw [l.cost_shift uv hx, Finset.mul_sum]
  refine le_trans ?_
    (hit.trans (((l.mono uv).isog s.ha (le_add_of_nonneg_right hx)).defect_le_total _ hd))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  change _ = max (x - B.h * logPrime s.a) 0 * (Y i).nuLo * (s.T.mult * (B.h * (Y i).ell))
  ring

/-- The floor estimate bounds the deficit by a constant. Subadditivity
and translation invariance at least double it on a doubled interval. -/
theorem cost_rate (hx : 0 ≤ x) : s.slope B * x ≤ s.cost B u (u + x) := by
  let deficit (t : ℝ) := s.slope B * t - s.cost B u (u + t)
  refine sub_nonpos.mp (le_of_double (P := fun t : ℝ => 0 ≤ t) (f := deficit)
    (B := s.slope B * (B.h * logPrime s.a)) ?_ ?_ hx)
  · intro t ht
    have nn : 0 ≤ s.slope B := mul_nonneg (show 0 ≤ s.T.mult from W.r_nonneg _) B.vol_nonneg
    have floor := (mul_le_mul_of_nonneg_left (le_max_left ..) nn).trans (l.cost_floor ht)
    unfold deficit
    linear_combination floor
  · intro t ht
    have h₁ : u ≤ u + t := le_add_of_nonneg_right ht
    have h₂ : u + t ≤ u + t + t := le_add_of_nonneg_right ht
    have e := (l.isog s.ha h₁).total_comp_le ((l.mono h₁).isog s.ha h₂) (W.place s.a)
    rw [rad_comp l.toGood _ h₁ h₂] at e
    change s.cost B u (u + t + t) ≤ s.cost B (u + t) (u + t + t) + s.cost B u (u + t) at e
    rw [← l.cost_shift h₁ ht] at e
    refine ⟨t + t, add_nonneg ht ht, ?_⟩
    unfold deficit
    rw [← add_assoc u t t]
    linear_combination e

end Late

/-! ## Degree intercept -/

def offset (s : Seed W) (B : Box) (u : ℝ) := W.d (s.U B u) - s.slope B * u

def intercept (s : Seed W) (B : Box) := ⨆ u : { u | s.Late B u }, s.offset B u.1

theorem Late.offset_bound (l : s.Late B u) : s.offset B u ≤ s.slope B * (s.c * B.allowance) := by
  rw [offset]
  linarith [l.bound]

theorem Late.offset_le (l : s.Late B u) : s.offset B u ≤ s.intercept B :=
  le_ciSup
    (f := fun u : {u | s.Late B u} ↦ s.offset B u.1)
    ⟨_, Set.forall_mem_range.mpr fun u ↦ Late.offset_bound u.2⟩ ⟨u, l⟩

theorem late_nonempty (s : Seed W) (B) : Nonempty {u | s.Late B u} :=
  let ⟨u, h⟩ := (s.late B).exists; ⟨⟨u, h⟩⟩

theorem intercept_le (s : Seed W) (B) : s.intercept B ≤ s.slope B * (s.c * B.allowance) :=
  have := s.late_nonempty B
  ciSup_le fun u ↦ Late.offset_bound u.2

theorem Late.offset_mono (l : s.Late B u) (le : u ≤ v) : s.offset B u ≤ s.offset B v := by
  have rate := l.cost_rate (sub_nonneg.mpr le)
  rw [add_sub_cancel] at rate
  have := rate.trans ((l.isog s.ha le).total_le _)
  unfold offset
  linarith

theorem tendsto_offset (s : Seed W) (B) : Tendsto (s.offset B) atTop (𝓝 (s.intercept B)) := by
  have := s.late_nonempty B
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨⟨u, l⟩, hu⟩ := exists_lt_of_lt_ciSup hx
    filter_upwards [eventually_ge_atTop u] with v hv
    exact lt_of_lt_of_le hu (Late.offset_mono l hv)
  · intro x hx
    filter_upwards [s.late B] with u l
    exact lt_of_le_of_lt l.offset_le hx

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
