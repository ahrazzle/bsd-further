/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Axis
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Ops

/-!
# Axis translation task
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open Translation

section
variable
  {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W D : Coh} [W.Coords] [D.Coords] [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
  {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps] [EvalTheory]
  {G : QGroup}
  (i : W.Strong D) [i.Coords]
  (Q : Tests T W.N) (R : Rotation (W.evalBase Ps) G) (K : ℝ)
  {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy] [M.Transfer]
  (j : Fin n) (o : Renew.Output W D Ps G T)
  {d : ℕ}
  (v : PhaseV T W Ps G) (V : Vertical T D) (Q' : Tests T D.N) (s : PhaseV T D Ps G)

/-- Setup including that s is the pushforward. -/
structure Stock : Prop extends Axis i Q R K M j o (d := d) v V Q' s where
  push [RFTransport] : s = v.push i

end

end OAI.NumberTheory.BSD.RADCOM.C13
