/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Midpoint
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rules
import OAI.NumberTheory.BSD.RADCOM.C14.Back.PriceRules
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import Mathlib.Tactic.LinearCombination

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut BackLocalData

namespace Place
variable {s h : ℝ}

variable {W : Coh} [W.Strict] (v : W.Place) {A : W.C.Ob}

lemma chord (hs : 0 ≤ s) (l : s ≤ h) (k : v.Killed h A) :
    s * W.d A ≤ h * (W.d A - W.charge (v.power s A)) := by
  have m := secant_of_midpoint (f := fun x => W.charge (v.power x A)) (B := W.d A)
    hs l (fun x _ _ => k.tor.strict.mono_le le_rfl (v.power_le ..)) (by
    intro t x ht hx _
    have g := (k.tor.shift v (-t)).strict.gap_map_le (v.incoming t A)
      (v.shiftCut_le_full _ (v.power_le x A)) (v.shiftCut (-t) (v.power (t+x) A))
    have htx := add_nonneg ht hx
    have m := fun (y : ℝ) (hy : 0 ≤ y) => v.power_anti hy (le_add_of_nonneg_left ht) A
    rw [v.map_incoming_shift _ (v.power_le ..), v.map_incoming_shift _ (v.power_le ..),
      ← v.power_add ht hx, ← v.power_add ht htx,
      Charge.gap_of_ge _ (m _ htx), Charge.gap_of_ge _ (v.shiftCut_mono _ (m x hx)),
      k.tor.charge_shiftCut v _ (v.power_le ..), k.tor.charge_shiftCut v _ (v.power_le ..)] at g
    linarith only [g])
  simp only [k.power, W.charge.zero, v.power_zero, W.charge_full, sub_zero] at m
  linarith only [m]

variable [BackAPI]
attribute [local instance] sliceRules

lemma prefix_le (hs : 0 ≤ s) (l : s ≤ h) {U} (hu : U ≤ (v.bred h A).full) :
    s * W.bmass U ≤ h * W.bmass (v.frontPart s h A U) := by
  have p := orth_le (v.red h A) U
  have g := v.chord hs l ((v.killed_red (hs.trans l) A).quot ((v.red h A).orth U))
  rw [W.d_quot p, ← v.map_power_of_epi s (proj_on ..) (epi_proj ..),
    W.charge.map_proj p (v.power_le ..), Charge.gap] at g
  rw [frontPart, W.bmass.comap_mono_arr (v.mono_paste hs l A),
    bmass_orth hu, bmass_orth (inf_le_of_right_le hu),
    orth_inf, paste, (v.down_on hs l A).orth_im, ker_down]
  refine g.trans_eq (congrArg (h * ·) ?_)
  linear_combination W.charge.val (v.power s (v.red h A)) ((v.red h A).orth U)

variable (W) in
theorem prefixRules : PrefixRules W where
  prefix_bound v hs le _ hu := v.prefix_le hs le hu
  map_im_paste_le {s _ _ _ f} v _ _ rf := by
    rw [paste, ← im_comp, ← f.back_front, ← back_comp, v.down_nat s rf.front_eq, back_comp, paste]
    exact im_comp_le_im ..

end Place

attribute [local instance] Place.redRules Place.productRules

/-- Dual local laws from the sheet duality API and primal arithmetic. -/
public theorem BackLocal.proved [BackAPI] : BackLocal where
  redRules := Place.redRules
  barRules := Place.barRules
  normalRules := Place.normalRules
  productRules := Place.productRules
  sliceRules := Place.sliceRules
  partRules := Place.partRules
  prefixRules W _ := Place.prefixRules W
  restrictRules W _ := Place.restrictRules W
  chargeRules W _ := Place.chargeRules W
  towardRules W _ := Place.towardRules W

end OAI.NumberTheory.BSD.RADCOM.Coh
