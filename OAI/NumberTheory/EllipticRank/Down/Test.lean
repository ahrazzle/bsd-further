/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Desk.Album
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive
public import OAI.NumberTheory.RankCircuits.Freeze.Flare
public import OAI.NumberTheory.EllipticRank.Bisq.Ticket
public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.RankCircuits.Assembly.Coupon
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.Analytic.HW
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.SQ.Carrier
public import OAI.NumberTheory.RankCircuits.SQ.Tight
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Contract

import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT
import OAI.NumberTheory.RankCircuits.Assembly.Sink
import OAI.NumberTheory.RankCircuits.Place.Calibrate
import OAI.NumberTheory.RankCircuits.Torque.Ballet.Finale
import OAI.NumberTheory.RankCircuits.Torque.Keel.Gauges
import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Choreo
import OAI.NumberTheory.EllipticRank.Shield.Main

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits NSA Growth Square Assembly

public theorem arithmetic
    [SQ.Eng.Engine]
    (rh : Zeta.RH ℚ) (setup : Desk.Arranges)
    (flare : ∀ {z : Archive}, Album z.main (Ramp.ticket z.E) → Nonempty (Igneous.Freeze.Flare z))
    (coupons : ∀ {z : Archive} (F : Cab z), F.Coupons) :
    Arithmetic := by
  apply OAI.NumberTheory.RankCircuits.HW.arithmetic_of_window rh

  intro E
  obtain ⟨k,k1,start⟩ := setup
  have kl : 1 ≤ std k := by standardize; linarith only [k1]
  obtain ⟨a,rfl,ak,⟨air⟩⟩ := Filing.exists_air E AdFrame.calibrates (Zeta.effective rh) (std k) ⟨kl,by trop⟩
  obtain ⟨d,⟨album⟩,hist⟩ := start a ak (Ramp.ticket a.E)
  let z : Archive := ⟨a,d⟩
  obtain ⟨t⟩ := flare (z := z) album
  have : Keeps z := ⟨Shield.wear hist⟩

  let F : Cab z := ⟨t,air⟩
  have lit : F.Lit := ⟨F.pas,F.lease,Ink.gauges F F.pas F.portEnd,coupons F⟩
  have b := F.airBudget lit (Ink.choreo F F.pas F.portEnd) Ballet.performance
  exact b.tests

end OAI.NumberTheory.EllipticRank.Down
