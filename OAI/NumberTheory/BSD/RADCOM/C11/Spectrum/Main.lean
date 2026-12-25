/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Correct
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.RowProj
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Coupled
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Shear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open C11EC
open scoped Matrix

section
variable {I : Type} [Fintype I] [DecidableEq I]

def shearScore (x : QCol I) (z : BVec) (ε : I → ℤ) (B : BMat) (r : SVal I) : ℝ :=
  -((qval B.adjugate z : ℝ) / B.det) * (r.1 (fun i => ε i)).quad x
    + quadM (GVal.wordG r.2) (probeVec x z)

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {W : C.Ob} [Nonempty I]
variable [C.Ab] [C.Linear KB] {β : Beta}

structure Sheared (P : WordOps W) (unc : Plane β W) (J : Label (W.word I).End (SVal I)) : Prop where
  shear
    (x : QCol I)
    (z : BVec) (hz : IsCoprime (z 0) (z 1))
    (ε : I → ℤ)
    {B : BMat} (hB : B.det ≠ 0)
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {U : AG.Bundle surf κ} (h : Shear B U)
    {e} (he : (P.point I).Frame (U.pull (aff 0 (rowProj ε)ᵀ)) e)
    : let c := unc.words.chart (colProbe x z)
      let A :=
        (P.point I).obj c.famShapes (W.word I).familyBase ((W.word I).colsStack κ)
          (U.pull (aff 0 (rowProj ε)ᵀ)) e
      (J.cols κ).Scored (c.free.D A) (shearScore x z ε B)

end

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
