/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Recovery
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Moment
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Covariance
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room

/-! # Limit laws and moments -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

public theorem Room.limitLaw [TensorPressureTheory]
    [UPTheory] {W : Coh} [W.Core] {G : QGroup}
    {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.limit.Law := by
  have rank := Kernel.rankLaw r.limit
  obtain ⟨pp, rk, ll⟩ := PP.laws r.limit
  have := r.moments
  have := r.rawPress
  exact ⟨inferInstance, rank, inferInstance, inferInstance, pp, rk, ll, r.starLaw⟩

end OAI.NumberTheory.BSD.RADCOM.C10
