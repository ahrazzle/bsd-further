/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.SimultaneousReturns
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagLattice
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.OneTest
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Link
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Bank
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Pairs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Proof
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Combine
import OAI.NumberTheory.BSD.RADCOM.C15.Force
import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Found
import OAI.NumberTheory.BSD.RADCOM.Mix.Restoration

namespace OAI.NumberTheory.BSD.RADCOM.C15
open Mix Filter Sheet LitMult C14

variable {a : ℕ}

/--
Five lanes per axis: 0 (final), 1 (return), 2 (key),
3 and 4 (comparison low/high).
-/
private def post (n : ℕ) (i : Fin a) : Post a := ⟨i + a * n, (i, n)⟩

private lemma twin {n m : ℕ} (h : n ≠ m) (i : Fin a) :
    (post n i).Twin (post m i) := by
  have e : a*n ≠ a*m := mt (Nat.eq_of_mul_eq_mul_left i.pos) h
  refine ⟨Post.apart_iff.mpr ?_, rfl⟩
  simpa [post] using And.intro e h

private lemma five (i : Fin a) : List.Pairwise Post.Twin
    [post 1 i, post 0 i, post 2 i, post 3 i, post 4 i] := by
  have : List.Pairwise (· ≠ ·) [1, 0, 2, 3, (4 : ℕ)] := by decide
  change List.Pairwise _ (List.map (fun n => post n i) [1,0,2,3,4])
  exact List.pairwise_map.mpr (this.imp (fun h => twin h i))

public theorem stage
    [ReturnsThm] [Pen.Steps] [BackAPI] [Coh.FlagLattice] [Mix.PacketAPI] [AlignAPI]
    [Arithmetic] [WallGeometry] [Duo.API] [Coh.BackLocal] [DrumAPI]
    [C14.PacketAPI] [OneTest] [Tower.BaseMultAPI] : Stage := by
  constructor
  intro T _ _ _ W _ _ _ Ps _ a M _ _ _ _ h
  have : M.Restores := Restoration.restores M h.scalars
  apply Endpoint.independence M h.pos
  obtain ⟨p, hp⟩ := Ps.exists_mem
  obtain ⟨R₁, prop⟩ := propagates M
  obtain ⟨R₂, comp⟩ := Compare.comparison Ps M
  have returns := ReturnsThm.simultaneous M h hp (200 * a) (post 1)
  have ready := (eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop R₁).and (eventually_ge_atTop R₂))
  obtain ⟨R, hc, rpos, r1, r2⟩ := (returns.and_eventually ready).exists
  refine ⟨R, rpos, fun i => ?_⟩
  obtain ⟨c, large, ret⟩ := hc i
  obtain ⟨found⟩ := prop R r1 (W.place_weight _) (W.extended _) (five i) ret
  have pair : (post 3 i).Twin (post 4 i) := twin (by decide) _
  have cmp := comp R r2 p hp c pair
  refine ⟨c, ?_, found.support rpos pair.apart cmp⟩
  simpa only [Rat.cast_intCast] using large.le

end OAI.NumberTheory.BSD.RADCOM.C15
