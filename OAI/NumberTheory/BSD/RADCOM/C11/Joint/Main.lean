/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Eval
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Center
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Forward
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Grade

universe u
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L : Type u} [RankLat L] {d h : Deg L ℝ}

private lemma Subdegree.grade_energy_eq (q : d.Subdegree h)
    (hd : d.EBase) (hh : h.EBase)
    (he : ∀ x, d.FinReg x → (d.charge x 1).energy = (h.charge x 1).energy)
    {k : FChain L} (rd : d.ChainReg k) :
    (d.grade k).energy = (h.grade k).energy := by
  refine le_antisymm (q.grade rd).energy_le ?_
  refine energy_le_iff.mpr fun x hx => ?_
  by_contra! bad
  obtain ⟨b, lo, hi⟩ := EReal.exists_between_coe_real bad
  rw [EReal.coe_lt_coe_iff, Deg.obj] at hi
  -- Translate far enough to concatenate x and charge at the translated origin.
  obtain ⟨s, hs⟩ := k.exists_strictAnti
  obtain ⟨t, cat, ht⟩ := ((k.eventually_canCatF_translate hx.simple.capped hs).and
    (Filter.eventually_ge_atTop 0)).exists
  let u := t • s
  change k.CanCatF (WProd.translate u x) at cat
  have cent := k.canCatF_center (s := u) fun _ _ h => mul_le_mul_of_nonneg_left (hs.antitone h) ht
  let A := k.catF (k.center u)
  have ha := hd.finReg_center rd u
  have z : k.center u = WProd.translate u 0 := (WProd.translate_zero _).symm
  -- The same translation constant occurs on both sides of the energy identity.
  have bound : (d.charge A 1).energy ≤
      ((b + (d.grade k).fd (k.center u) + size A ^ 2 / 2 : ℝ) : EReal) := by
    refine energy_le_coe_iff.mpr fun y hy => ?_
    have ry : d.FinReg y := hy
    let p := WProd.translate (-u) (k.gradeF y)
    have hp : (d.grade k).FinReg p := (hd.finReg_grade rd ry).grade_translate _
    have e : k.gradeF y = WProd.translate u p := by
      unfold p
      rw [WProd.translate_translate, neg_add_cancel, WProd.zero_translate]
    have le := hd.le_fd_grade rd ry
    rw [e, hp.fd_grade_translate hd rd] at le
    have cost := cost_obj hd A ry
    have dist_y : dist y A = size p := by
      unfold A
      rw [dist_comm, cent.dist_catF, e, z, WProd.dist_translate, dist_comm, dist_origin]
    rw [dist_y] at cost
    have ub := energy_le_coe_iff.mp lo.le p hp
    rw [Deg.obj] at ub
    linarith only [le, cost, ub]
  rw [he A (hd.finReg_cat cent ha), (q.grade rd).fd_fin ha] at bound
  have rx := hh.finReg_cat cat (hx.grade_translate u)
  have ub := energy_le_coe_iff.mp bound _ rx
  have cost := cost_obj hh A rx
  have dist_x : dist (k.catF (WProd.translate u x)) A = size x := by
    unfold A
    rw [cat.dist_catF_catF cent, z, WProd.dist_translate, dist_origin]
  rw [hh.fd_cat cat, hx.fd_grade_translate hh (q.chainReg rd), dist_x] at cost
  linarith only [ub, cost, hi]

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.Energy.Two

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable
  {β : Beta} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {L : Type u} [RankLat L]
  {d : Deg L (β.Form R)} {g : Deg L ((1 : Beta).Form S)}

local notation "L₁" => β.Form R
local notation "L₂" => Beta.Form 1 S

open Deg
variable
  {e : β.Euler R} {r : (1 : Beta).Euler S} {m : Mix β R S}
  (h : Forward d g m) (hd : d.EIGood e) (hg : g.EIGood r)
  {c : FChain L} (hc : (degree d g).ChainReg c)
include h hd hg hc

lemma Forward.energy_left {X : L₁} (hx : 0 ≤ X) :
    (((degree d g).grade c).test (inl S X)).energy = ((d.grade c).test X).energy := by
  have hj := h.ei hd hg
  have hk : 0 ≤ inl S X := by simp [nonneg_iff, hx]
  rw [grade_test, grade_test]
  refine (sub_test_inl d g X).grade_energy_eq (hj.toEBase.test hk)
    (hd.toEBase.test hx) ?_ (hc.test _)
  intro f hf
  rw [charge_eq_charges, charge_eq_charges]
  exact (h.opt_left hd hg (w := fun _ : Unit => f)
    (fun _ => hj.adm hf) hx (a := 1) zero_le_one).2.2

lemma Forward.energy_right {Y : L₂} (hy : 0 ≤ Y) :
    (((degree d g).grade c).test (inr β R Y)).energy = ((g.grade c).test Y).energy := by
  have hj := h.ei hd hg
  have hk : 0 ≤ inr β R Y := by simp [nonneg_iff, hy]
  rw [grade_test, grade_test]
  refine (sub_test_inr d g Y).grade_energy_eq (hj.toEBase.test hk)
    (hg.toEBase.test hy) ?_ (hc.test _)
  intro f hf
  rw [charge_eq_charges, charge_eq_charges]
  exact (h.opt_right hd hg (w := fun _ : Unit => f)
    (fun _ => hj.adm hf) hy (a := 1) zero_le_one).2.2

end OAI.NumberTheory.BSD.RADCOM.Energy.Two

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable
  {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
  {W : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {g : Grid W I Λ}
  (A : Atlas I Λ)
variable [C.Tensor] [C.Rectangle] {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} {β : Beta}
variable [C11EC.CodeFacts]

public theorem Raw.Valid.joint (hw : w.Valid β) (hg : ∀ x, g.Integral (w.words.letter x))
    : w.JointGood β g A := by
  have hd := hw.ei_letter_single
  have hc := g.centered_good A hw.rk
  have h : Two.Forward (w.primary β) (g.centered A) _ := hw.forward A hg
  refine ⟨h.ei hd hc, fun hk _ => h.energy_left hd hc hk, ?_⟩
  intro c hk Y hy h0
  refine (h.energy_right hd hc hk hy).trans ?_
  have e : (g.centered A).test Y = (g.dLat A).test Y := by
    refine Deg.ext (fun _ => .rfl) fun x => ?_
    rw [Deg.deg_test, Deg.deg_test, Grid.centered_deg, map_sub, map_smul, h0, smul_zero, sub_zero]
  rw [Deg.grade_test, Deg.grade_test, e]

end OAI.NumberTheory.BSD.RADCOM.C11
