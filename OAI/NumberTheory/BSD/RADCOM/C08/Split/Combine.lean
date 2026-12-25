/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.UpgradeBuild
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.InstallBuild
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.ExecuteBuild
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.AmplifyBuild
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.ReduceBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Comm
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Polarize
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Splitting theorem: combining ingredients
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

universe u

open C08.Approx

variable [UPTheory] [VenueTask]

private theorem split_equiv
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type u} [Small.{1} ι]
    (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D)
    [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv] [C.FullScale] [C.Sat] [Splitting C]
    (char : ℚ →+* (1 : C.Ob).End)
    : RepSplitting D := by
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have : FreeUl V := FreeUl.of_nat (Ultrafilter.of_le _)
  have : C.Biexact := ProductLength.biexact
  have scale (r : ℝ) (h : 0 < r) := C.exists_rk_eq h.le
  have tail := Upgrade.tail (C := C) V
  have epiLift := Upgrade.epiLift V (Polarize.split scale)
  have exactComm := Upgrade.exactComm V (C08.Approx.comm scale char epiLift)
  apply reduce
  intro K _ _ _ _ _ _ bi align X₀ hX L hL
  obtain ⟨X, rfl⟩ := Map.UPLink.tgt_surjective (F := F) X₀
  obtain ⟨S, A, H, hS, hA, hH, T, hT, lim⟩ := install C U D F char epiLift exactComm K bi X hX L hL
  have hLS := amp_cocycle hX hS hL
  have hXS : 0 < (X.tgt * S.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hX hS
  have hLB := amp_cocycle hXS hA hLS
  have hB : 0 < (X.tgt * S.tgt * A.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hXS hA
  rw [Slot.ampTest, Slot.comp_lab] at lim
  obtain ⟨_, split⟩ := execute C U D F tail K align (X * S * A) H hB hH _ hLB T hT lim
  have desc := pass C U D F
  obtain ⟨_, split'⟩ := descend_split desc hXS hA split
  exact descend_split desc hX hS split'

public theorem theory : Theory.{u} where
  splitting := by
    intro C _ _ _ _ _ _ _ _ _ char _ _ U _
    exact split_equiv C U _ (UP U (fun _ => C)).idMap char

end OAI.NumberTheory.BSD.RADCOM.Split
