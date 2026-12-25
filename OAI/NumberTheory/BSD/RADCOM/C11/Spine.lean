/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Stage
public import OAI.NumberTheory.BSD.RADCOM.C11.Installer
public import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.Proof
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Main
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.MomentPf
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Horizontal
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Real
public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Main
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provide
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Net
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Seal
import OAI.NumberTheory.BSD.RADCOM.C11.World.Neutral
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Coh Diag Filter

private theorem validCenter
    {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Linear KB] [C.Complete]
    {X : C.Ob} {β : Beta} {v : Plane β X} (hv : v.WithGood 0) (hn : v.words.Nonpos)
    : v.Valid where
  toLaw := hv.toLaw
  nonpos := hn
  ei q A := by simpa [Energy.Euler.amp, Energy.Euler.word] using hv.ei q A

theorem stage
    [Limit.Theory.{0}] [Limit.FlattenTheory.{0, 1, 1}] [UPTheory] [PadTheory.{1}]
    [C11EC.CodeFacts] [C11EC.PathFacts] [C11EC.IncidenceFacts] [TensorPressureTheory]
    : Stage where
  realize
      _ {_}
      {_ _ _} _ _ _ _ _ _ {_} _
      hs
      {u} _ {_}
      δ
      _ _ {_ _} _ {_} _ _
      r
      {a β}
      ha hb
      {_}
      hA hg := by
    have hu := FreeUl.le_atTop u
    obtain ⟨S, s, P, _, hv, hg', hp⟩ := CAL.exists_samples hu (r.worldGuard_valid β) (hA.mono hu) hg
    obtain ⟨hu', D, _, _, _, _, M, N, ν, R, r', _, _, hr, _, _, hf⟩ := exists_outerLimit r u
    refine ⟨_, _, hu', D, inferInstance, inferInstance, N, inferInstance, inferInstance, r', ?_⟩
    -- Both limits live on the link of the same graded objects.
    obtain ⟨E, hE⟩ := hv.world
    have real i := (hv.valid i).realize hs (hg' i)
    have fit : UP.Fits u (fun i => (s i).fil.gr) :=
      ⟨1, .of_forall fun i => (hE.unc.stage i).rk.le⟩
    let link := M.g.upLink fit
    obtain ⟨v, h₁⟩ := Plane.exists_vertical hu hr hE.unc (l := link) rfl
    obtain ⟨z, h₂⟩ := Plane.exists_vertical hu hr hE.cen (l := link) rfl
    obtain ⟨_, vv, va, _⟩ :=
      Build.horizontal hu hf hE.unc h₁ False (fun i => (real i).1) False.elim
    obtain ⟨m, zv, za, hfinal⟩ :=
      Build.horizontal hu hf hE.cen h₂ True (fun i => (real i).2) (fun _ => ⟨rfl, hv.vanish⟩)
    obtain ⟨hm, hpad⟩ := hfinal trivial
    have unc := (Build.Seal.mk (M := M) hE.unc h₁ vv va).finish
    have cen := (Build.Seal.mk (M := M) hE.cen h₂ zv za).finish
    let w : Step M.g β := ⟨link, v, z, E⟩
    have hw : w.Valid s :=
      ⟨hE, unc, validCenter cen hm.nonpos, h₂.cx, h₁.toLink, h₂.toLink⟩
    obtain ⟨l, hl⟩ := exists_gradeStep hu hv hw
    obtain ⟨A, p, Q, hq⟩ := exists_opStep hv hw hp hl
    have : NeZero (4 * a) := ⟨by omega⟩
    obtain ⟨e, he⟩ := exists_frames hu hv hw hl hq ha hb (Fintype.card_fin (4 * a))
    have := outDescent_const δ N
    obtain ⟨p, hp⟩ := hpad
    exact Ferry.calibration hw.cen hm hp hq.rich he

end OAI.NumberTheory.BSD.RADCOM.C11
