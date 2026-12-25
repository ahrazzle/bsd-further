/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RawPress
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Joint

/-! # Numerical estimates for actual signals -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

/-- The domain at one actual index: core query with spectator. -/
def domain (d : Desk) (i : NW) (p : d.I → Pulse) (y : W.N.Ob) : W.G.Cut :=
  r.zone d i p * (W.νη.ob y).full

/-- Shifted degree on the domain. -/
def testD (d : Desk) (i : NW) (p : d.I → Pulse) (y : W.N.Ob) : Deg W.G.Cut ℝ :=
  ((W.D (d.board (r.kit i) * y).widen).restrict (· ≤ r.domain d i p y)).shift (r.shift d i p)

/-- Pulse sequence of signals. -/
def ask {I : Type} (σ : I → Signal) (i : NW) : I → Pulse := fun k => (σ k).val i

section
variable [UPTheory]

/-- First-moment rules. -/
class Moments : Prop where
  testD_dev
    (d : Desk) (hd : d.P.base.PosDef) (σ : d.I → Signal) {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y)
    : Tendsto (fun i => (r.testD d i (ask σ i) (y i)).slope.dev 0) NW.ul (𝓝 0)
  /--
  Orthogonality: lower rate on a joint, when link zero on its extra atom's
  anchor support.
  -/
  orth
    {d : Desk} (hd : d.P.base.PosDef)
    {I : Type} [Fintype I]
    {f : I ↪ d.I}
    (B : Atom I)
    {σ : d.I → Signal} (hz : QMat.select f * (d.P.floor.mat * sigCol σ) = 0)
    : ∀ c < 0,
      ∀ᶠ i in (NW.ul : Filter NW),
        let A := d.combine f B
        let U := r.query i d.shade A (ask σ i)
        c < W.deg ((r.kit i).board d.shade A).widen U + r.shift d i (ask σ i) * len U

end

end OAI.NumberTheory.BSD.RADCOM.C10.Room
