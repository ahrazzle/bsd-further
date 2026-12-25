/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Setup
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Primed
public import OAI.NumberTheory.BSD.RADCOM.C12.Aligned
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI

/-!
# Stage interface: translation

From the PhaseV data and the aligned lane pencils,
produce a mixed system with simultaneous matched translations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open Mix

class Stage : Prop where
  exists_mix
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords] [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps] [EvalTheory]
    {G : QGroup}
    (i : W.Strong D) [i.Coords]
    (Q : Tests T W.N) (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (A : Lane n → Pen T D.C)
    : Setup T D R → PhaseV.PrimedAll Q K R
      → AlignedSeed A (Q.c.push i.c) i.toMap (·.Ready R) (·.Ready (R.push i))
      → ∃ M : Mix T D n, M.Core ∧ M.Energy ∧ M.Transfer ∧ M.Translates Ps

end OAI.NumberTheory.BSD.RADCOM.C13
