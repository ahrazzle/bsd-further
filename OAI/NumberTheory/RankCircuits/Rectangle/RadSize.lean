/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth
theorem rad_sized (z : Station) {s} (hs : z.Live s) : (z.rad s).Sized s :=
  ⟨z.rad_on hs,zero_le_one,by rtrop,fun c => by rw [z.rad_rank hs c,one_mul]⟩

end OAI.NumberTheory.RankCircuits.Square.Station
