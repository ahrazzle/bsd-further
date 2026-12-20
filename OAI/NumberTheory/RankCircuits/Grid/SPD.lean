/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Topology
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-!
# Internal SPD operations

Transfer larger statements as needed with `standardize`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w


@[internal] def HSPD (I : Obj) : Obj := ★(SPD I)
@[internal] def stdSPD {i : Type*} (x : SPD i) : HSPD (fixed i) := ★(x)

variable {I : Obj}

@[internal] def pmat (p : HSPD I) : HMatrix I I ℝ := ★(p.mat)

variable [HIdx I]

instance : One (HSPD I) := ⟨★ᵢ[I](1)⟩
instance : Inv (HSPD I) := ⟨fun p => ★ᵢ[I](p⁻¹)⟩

@[internal] def peval (p : HSPD I) (x : I ⟶ᵢ ℝˢ) : ℝˢ := ★ᵢ[I](p.eval x)
@[internal] def plogdet (p : HSPD I) : ℝˢ := ★ᵢ[I](p.logdet)
@[internal] def ppull (p : HSPD I) (g : HGL I ℝ) : HSPD I := ★ᵢ[I](p.pull g)

@[internal] def pscale (p : HSPD I) (c : ℝˢ) : HSPD I := ★ᵢ[I](p.scale c)
@[internal] def pdiag (x : I ⟶ᵢ ℝˢ) : HSPD I := ★ᵢ[I](SPD.diagE x)
@[internal] def pflat (g : HGL I ℝ) (x : I ⟶ᵢ ℝˢ) : HSPD I := ★ᵢ[I](SPD.flat g x)

@[internal] def pdist (p q : HSPD I) : ℝˢ := ★ᵢ[I](dist p q)
@[internal] def pchord (p q : HSPD I) (t : ℝˢ) : HSPD I := ★ᵢ[I](p.chord q t)
@[internal] def plogm (p : HSPD I) : HMatrix I I ℝ := ★ᵢ[I](p.logm)

variable (p q : HSPD I)

end OAI.NumberTheory.RankCircuits.NSA
