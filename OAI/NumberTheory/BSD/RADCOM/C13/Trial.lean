/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Axes
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Retrofit
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Packet
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer

/-!
# Diagonal looms and pricing objects

The widths `a` and `c` determine the vertical and horizontal factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
variable {n d : ℕ} {D : Coh} (p : Fin d → Post n)

abbrev vw (d : ℕ) (w : ℚ) := yWidth (d := d) (fun _ => w)
abbrev hw (A : ℚ) := zWidth p (fun _ => A)

section
variable {Λ : Type*} [Add Λ] (l : Loom D Λ) (B : Box) (e L : ℝ)

abbrev cone (τ : ℕ → Λ) := (l.net B B.mass).cone B (offset p τ) (.const (Y d) e L)

abbrev join (S : D.C.Ob) {ι : Type*} (u : Finset ι) (τ : ι → ℕ → Λ) (U : ι → D.G.Cut) :=
  l.pairedTest B B.mass (Y d) (mate p) (D.η.ob S) u τ U e L

end

variable
  [D.Coords]
  {Ps : GoodSet} [D.RRegular Ps]
  {E : Curve} (q : PacketRF D Ps E)
  (R : HMat ℕ → D.C.RF)

/-- Diagonal loom for geometry and pricing. -/
abbrev raw (a c : ℚ) := q.loom E .E (vw d a) (hw p c)

/-- Retrofit pricing object. -/
abbrev basis (E : Curve) (B : Box) (a c : ℚ) := (R (vw d a)).S B B.mass * D.horiz E (hw p c)

end

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
