/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCatService
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Production
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extraction
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Asymptotic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Axes
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Agree
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Extend
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Transport
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.GeomWall
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MixOutput
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.RealExtend
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.ScaleBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.MRP.CatalyticUP
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Complete

/-!
# Coupling: assembly

Working backwards through

* preparation and choice of axes,
* producing a world,
* producing grids,
* extraction,
* volume coupling,
* collapse.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable [UPTheory] {T : Tower} [T.Laws] {p : Pairs} {b : ℕ} {c : Color}

private theorem up_sep [Sep.Transfer] {D₀ : ℕ → ℕ}
    {C : Sheet} [C.Length] [C.Ab] [C.Linear KB]
    (U : Ultrafilter ℕ) (h : Sep.CatSep D₀ C) : Sep.CatSep D₀ (UPow U C) :=
  fun r hr => Sep.Transfer.map (UP.diag U C) ⟨C.restrictLinear ℚ KB⟩
    ⟨(UPow U C).restrictLinear ℚ KB⟩ (h r hr)

omit [UPTheory] in
private theorem exists_ul : ∃ U : Ultrafilter ℕ, FreeUl U :=
  ⟨Ultrafilter.of Filter.atTop, FreeUl.of_nat (Ultrafilter.of_le _)⟩

variable
  {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]
  [C.Compatible KB]
variable {W : World T C} [W.Good]

variable [MRP.RecordLaws] [MRP.RecordEstimate] [MRP.RecordSelection]

private theorem of_world
    [C.Complete] [C.Catalytic]
    (scales : Scales C) (hp : p.Valid W.k W.pool) (hc : ∀ i ∈ W.pool, W.k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b) (hbase : W.base.IsTwo W.k W.pool true)
    (htri : TensorTriangles W.empty W.k W.pool) (hperm : HasPerm C)
    : CanExtend T W.empty (p.axisSet false b) p.pad := by
  obtain ⟨U, _⟩ := exists_ul
  have hin := Realize.production (W := W) scales hp hperm htri U
  have hstd : W.empty.IsStd p.pad true := (hbase.isStd false).mono hp.pad_subset
  let d := UP.diag U C
  let W' := W.transport d
  have : W'.Good := World.good_transport d W (UP.injective_diag_ob U)
  obtain ⟨V, _, hout⟩ := gridExtraction hp (W'.tail _ hp.pad_sub) hin
  let e := UP.diag V (UPow U C)
  let W'' := W'.transport e
  have : W''.Good := World.good_transport e W' (UP.injective_diag_ob V)
  have hs := (scales.map d).map e
  have ht : W''.empty.IsStd p.pad true :=
    (hstd.map d (UP.injective_diag_ob U)).map e (UP.injective_diag_ob V)
  let := Couple.ambient hs
  obtain ⟨_, _, _, h⟩ := Couple.coupledLimit (Y := W'') hp hc hout hb (FreeUl.le_atTop U)
  apply CanExtend.of_up (V := U)
  apply CanExtend.of_up (V := V)
  exact PairData.collapse ⟨_, _, _, _, hp, _, ha⟩ hs ht h

variable [WallFreezeTheory]
variable {pool : Set ℕ} {k : Kinds} {D₀ : ℕ → ℕ}

private theorem of_two
    [C.Complete] [C.Catalytic]
    (scales : Scales C) (hsep : Sep.CatSep D₀ C) (hp : p.Valid k pool)
    (hc : ∀ i ∈ pool, k i = true → color i = c) (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    {P : Padded T C} (hbase : P.IsTwo k pool true) (htri : TensorTriangles P.toTensorWalls k pool)
    : CanExtend T P.toTensorWalls (p.axisSet false b) p.pad := by
  obtain ⟨Y, rfl, _⟩ := Generation.worldGeneration hbase hp.pool_infinite
  let := C.restrictLinear ℚ KB
  have hperm := Permutations.hasPerm hsep
  exact of_world (W := ⟨Y, k, pool⟩) scales hp hc ha hb hbase htri hperm

variable [Sep.Transfer]

omit [C.Biexact] in
private theorem from_pairs
    [T.CouplingInput] [C.Ranked]
    (hsep : Sep.CatSep D₀ C)
    {Y : TensorWalls C} (hstd : Y.IsStd pool false) (htri : Y.Triangle pool)
    (hp : p.Valid k pool) (hc : ∀ i ∈ pool, k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    : CanExtend T Y (p.axisSet false b) p.pad := by
  have sub (b) : side k b pool ⊆ pool := fun _ h ↦ h.1
  obtain ⟨U, _, P, mark, right⟩ :=
    Geom.exists_marked T (hstd.mono (sub true)) (fun i hi ↦ hc i hi.1 hi.2)
  let M : Mix T (UPow U C) k pool := {
    L := ⟨_, (hstd.mono (sub false)).map (UP.diag U C) (UP.injective_diag_ob ..)⟩
    P := P
    marked := mark
  }
  have both := M.triangles ((htri.mono (sub false)).map _) right
  obtain ⟨V, hbase, ag⟩ := realExtend M.two U
  have triangles : TensorTriangles V.toTensorWalls k pool := fun d ↦
    (ag.mono (sub d)).triangle ((both d).map _)
  have scales := (hbase.isStd true).scales (hp.pool_infinite true).nonempty
  have : (UPow U (UPow U C)).Catalytic := UP.catalytic scales.small
  have h := of_two scales (up_sep U (up_sep U hsep)) hp hc ha hb hbase triangles
  apply CanExtend.of_up (V := U)
  apply CanExtend.of_up (V := U)
  exact h.agree (((ag.mono (sub false)).trans (M.agree_false.map _)).mono hp.pad_subset)

public theorem coupling : Coupling where
  extension := by
    intro T _ _ C _ _ _ _ _ _ _ _ _ _ _ _ hsep hstd htri _ _ _ hz hp hd hb hc hinf
    obtain ⟨_, _, hv, hc', ha, e, rfl⟩ := choosePairs hz hp hd hc hinf
    rw [← e]
    exact from_pairs (T := T) hsep hstd htri hv hc' ha hb

end OAI.NumberTheory.BSD.RADCOM.C05
