/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Room
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CfgPulse
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Probe
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C09 Filter Topology OAI.NumberTheory.HeckeWeil.AR

/-- NW outer index, inner j. -/
abbrev NW.total (Uj : Ultrafilter ℕ) : Ultrafilter (NW × ℕ) := fubiniOn NW.ul (fun _ => Uj) Prod.mk

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a) (d : Desk)

/-- Queried core. -/
def zone (i : NW) (p : d.I → Pulse) : W.G.Cut := r.query i d.shade d.atom p

/-- Actual column of a pulse query. -/
def pulseCol {I : Type} [Finite I] (p : I → Pulse) : QCol I :=
  .ofMatrix (Matrix.of fun k _ => (p k).q)

/-- Shift for the queried core: actual cost plus actual variance. -/
def shift (i : NW) (p : d.I → Pulse) : ℝ := r.due i p + (r.kit i).M d.P.floor (pulseCol p)

variable (q : d.I → Cfg G NW) (ij : NW × ℕ)

/-- Queried core (for the configuration). -/
def zCut : W.G.Cut := r.zone d ij.1 fun k => (q k).pulse ij.1 ij.2

/-- Actual shift (for the configuration). -/
def zShift : ℝ := r.shift d ij.1 fun k => (q k).pulse ij.1 ij.2

/--
Degree shifted by the actual shift and restricted to the queried core
(times the exterior).
-/
def zDeg (y : W.N.Ob) : Deg W.G.Cut ℝ :=
  ((W.D (d.board (r.kit ij.1) * y).widen).restrict (· ≤ r.zCut d q ij * (W.νη.ob y).full)).shift
    (r.zShift d q ij)

variable [UPTheory]

/--
Exterior cut representatives used as targets on board-times-exterior.

(Matrix notation suppressed: these are cuts on the whole board-times-exterior,
not necessarily pure tensors.)
-/
structure RepCut (y : NW → W.N.Ob) (u : NW → W.N.Cut) (U : r.limit.N.Cut) : Prop where
  le : ∀ᶠ i in (NW.ul : Filter NW), u i ≤ (d.board (r.kit i) * y i).full
  eq : UP.cut NW.ul u = U

/-- Realized penalties. -/
def realPens {ι : Type} (w : ι → ℝ) (us : ι → NW → W.N.Cut) (i : NW) : Pens ι W.G.Cut :=
  ⟨w, fun k => W.νη.cut (us k i)⟩

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
