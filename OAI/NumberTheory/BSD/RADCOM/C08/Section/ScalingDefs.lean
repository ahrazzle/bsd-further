/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs

/-!
# Capacity and pressure scaling for core actions

Two flavors of scaling:

* `CapScaling`: capacity on arbitrary core domains.
* `PScaling`: pressure on the whole bundle with code targets.

Both used on the way to proving `Optimal`. One can explain these results
by extremal optimizer transport, but it is important to prove them
independently and *before* constructing core optimizers.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

class CapScaling : Prop where
  cap_tr {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ)
    : W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t

variable {Φ}

theorem Core.cap_tr [Φ.CapScaling] {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ)
    : W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t :=
  CapScaling.cap_tr h z t

end OAI.NumberTheory.BSD.RADCOM.CoreAction
