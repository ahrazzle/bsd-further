/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.StageE
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Incidence
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Proof
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.PassagePf
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Closure
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.ProbePf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Moment
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Main

/-!
# Assemble the moment comparison
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Moment
open Sheet Energy Filter MeasureTheory

namespace Moment
variable {B : Blocks} {v : Dims B} {C D : Sheet}

private theorem Stage.Valid.symm [C.Length] [C.Complete] {s : Stage C v} (h : s.Valid)
    : s.e.IsSymm := by
  have := (h.raw_ei s.W.oneCol).symm
  change ((Nat.card Unit : ℝ) • s.e).IsSymm at this
  simpa using this

private theorem Corridor.Valid.symm
    [UPTheory] [C.Length] [C.Complete]
    {u : Ultrafilter ℕ} [D.Length]
    {F : (UP u (fun _ => C)).Map D} [F.PP]
    {r : Corridor F v} (h : r.Valid)
    : r.e.IsSymm := fun _ _ =>
  tendsto_nhds_unique_of_eventuallyEq
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (.of_forall fun i => (h.stage i).symm _ _)

end Moment

/-- For each word, a valid corridor and its trial passages give the moment bound.
The album construction uses these bounds and the grade laws to build the frames. -/
public theorem exists_frames
    [C11EC.CodeFacts] [C11EC.IncidenceFacts] [C11EC.PathFacts]
    [UPTheory]
    {u : Ultrafilter ℕ} {C D : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB] [D.Ab] [D.Tensor]
    [D.Rectangle] [D.Biexact] [D.PureRects] [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB]
    [D.Compatible KB] [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
    {F : (UP u (fun _ => C)).Map D}
    [F.Total] [F.PP] [F.Sym] [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
    {β : Beta} {S : Finset TBin} [Nonempty S]
    {s : ℕ → Sample C β} {w : Step F β} {L : Label w.l.tgt.End GVal}
    (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s) (hw : w.Valid s)
    (hl : GradeStep S s w L)
    {A p Q} (hq : OpStep S s w L A p Q)
    {a : ℕ} (ha : 0 < a) (hb : (β : ℝ) = (a : ℝ)⁻¹)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (hc : Fintype.card I = 4 * a)
    : ∃ e : StageE w.l.tgt a I, e.Valid w.cen.words Q := by
  choose labels tagged corr shear using
    Spectrum.exists_label hw.cen hw.unc.toLaw hl.coupled hq.rich
  refine Album.assemble ha hb hw.cen hq.rich (j := ⟨labels⟩) ⟨corr, tagged, fun I => ?_⟩ hc
  intro _ _ _
  let J := labels I
  have ht := tagged I
  have hc := corr I
  have hshear := shear I
  have := FreeUl.of_nat hu
  have hr := corridor_valid I hu hs hw
  have hlaw : MeasurePreserving Prod.snd J.law J.snd.law :=
    ⟨measurable_snd, (Label.law_map J measurable_snd).symm⟩
  have hg := hl.coupled.grade.gradeLaw.piSum I
  rw [← Label.law_power, ← ht] at hg
  have grade := hg.comp hlaw
  refine ⟨?_, hc.mass, grade⟩
  intro ε hε
  refine Chamber.claim grade ?_ ?_ hr.symm ?_ ?_
  · let a : PairChannel I := (Channel.ofInt ε, 0)
    have hm := (hc.theta ones fstDir ⟨1, 0, by simp⟩ (FreeAbelianGroup.of a)).integrable
    simpa [a, zipChannel] using! hm
  · exact hc.mass.mono fun x hx => hx.nonneg _ _
  · refine (integral_from_law hlaw (hg.integrable_q _)).trans ?_ |>.symm
    dsimp only [J]
    rw [ht]
    simpa only [GVal.g, Prod.fst_sum, id_eq] using! hl.euler I
  · intro pos
    filter_upwards [exists_passage hw hl hq ht hshear hr ε hε pos]
      with n hn
    intro T htT hT
    obtain ⟨_, hp⟩ := hn htT hT
    exact hr.outcome htT hp

end OAI.NumberTheory.BSD.RADCOM.C11
