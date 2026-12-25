/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.ShortRank
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.InputDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood

namespace OAI.NumberTheory.BSD.RADCOM.C09

public class Spine [EvalTheory] [Sheet.UPTheory] : Prop where
  /-- The same rotation controls the upper bound for every order and
  supplies the lower-bound construction when the order is positive. -/
  bounds {E : Curve} {a : ℕ} (hord : PrimeEstimates E.tr a)
    {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.Monster] [W.Scaled] [W.TorComplete]
    {P : GoodSet} {G : QGroup} (hG : G.Full)
    {R : Rotation (W.evalBase P) G}
      (htrace : R.Trace E.tr)
      (hready : ∃ F : PhaseRF W P G, F.Ready R) :
    Module.rank ℤ (E.weier ℚ).toAffine.Point ≤ (a : Cardinal) ∧
    (0 < a → R.rotor.HasTapes ∧ ∃ r : C10.Room W G a, r.Φ = R.rotor.action ∧ r.Good)

end OAI.NumberTheory.BSD.RADCOM.C09
