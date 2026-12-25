/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Pad
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Alien

/-!
# Padding a graded realization

Equalize the shifts across grade cells by tensoring with a
neutral padding asset of appropriate shift in each cell.
This constructs post V, ready as required.

By design post bundles in all modes now have cellwise spectator
decompositions (`Coh.ShadowStack`), with neutral (not necessarily
fixed) spectator bundles. Thus shadowing on columns of words
holds on split cuts.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.RealStep
open Sheet Coh Diag Realize
universe u

variable [UPTheory]
  {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} [F.Here] {L : Joint U T D} [Shifted L]
  {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
  {M : Rig F L Φ} {P γ : Type} [Zero P] [Finite γ]
  {f : D.G.Fil γ} {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}
  (h : RealStep f t σ w w' r r') (shift : ∀ p z, σ (t p z) = z.R • σ p) (hr : r.Ready M)
include h shift hr

private theorem splitV {S : Pack F L} (hs : Pads Φ S) (x : P) :
    ∃ B, (∃ c, M.Ready c (S * r'.blank) B) ∧
      ∀ z, D.ShadowStack f.stack S.base (r'.V x z) (B z) := by
  have hp : PackGrade f (σ 0) r.blank r'.blank := (h.letter .blank).pack trivial
  have hQ : Pack.Stable f.stack (fun i => r.blank.slice (f.cell i)) r'.blank := by
    simpa only [h.zero, Pi.zero_apply, Pack.shift_zero] using hp.stable
  choose a ha hb using fun z => (h.letter (.V x z)).bundle.slicing
  obtain ⟨c, hc⟩ := hr.ready x
  let A i (z : ZSeq G ι) := (D.place none).shift ((z.lim U).R * σ x i) (a z i)
  have stableA z : D.Stable f.stack (fun i => A i z) (r'.V x z) := by
    have e := hb z
    rw [WaveCfg.effective_V, shift] at e
    exact e
  obtain ⟨b, hb⟩ := (Set.finite_range (σ x)).bddAbove
  let e i (_ : ι) := b - σ x i
  choose J t ht hj using fun i => hs.at_shift (e i)
    (fun _ => sub_nonneg.mpr (hb (Set.mem_range_self i)))
  have hready i := M.ready (ht i)
  have alien i z : D.Alien S.base (J i z) :=
    ⟨⟨(hready i).bundle z, (hready i).eta z⟩, hj i z, hs.rank⟩
  have cells (i) : M.Ready (fun t => c t + b) (S * r.blank.slice (f.cell i)) (J i * A i) := by
    rw [show (fun t => c t + b) = e i + fun t => c t + σ x i by
      funext t; simp only [e, Pi.add_apply]; ring]
    exact (hready i).mul ((hc.sliced (C := fun z => a z i) ((hp.ok i).nl h.old.blank)
      (hp.ok i).sliced (fun z => ha z i)).shift _)
  have stable z :=
    D.stable_total (f.stack.tensorLeft S.base) (fun i => (alien i z).form.mul ((stableA z).part i))
  exact ⟨_, ⟨_, Rig.Ready.stable cells (hs.nl.mul h.blank) (hQ.tensorLeft rfl) stable⟩,
    fun z => ⟨_, _, stableA z, fun i => alien i z, stable z⟩⟩

public theorem padded [PadTheory.{u}] (law : w'.Law)
    (supply : Φ.PadSupply) :
    r'.Padded M f.gr (fun _ => (w'.chart 0).Reg) := by
  obtain ⟨S, hs⟩ := PadTheory.exists_pads F L Φ supply
  choose B hb hcell using h.splitV shift hr hs
  let p : Pad G F L P := ⟨S, B⟩
  have alien : D.Alien S.base S.tgt := ⟨⟨S.bundle, rfl⟩, hs.nl.neutral, hs.rank⟩
  have letter m : D.ShadowStack f.stack S.base (r'.obj m) ((p.post r').obj m) := by
    by_cases hm : WaveCfg.IsH m
    · obtain ⟨_, _, ha⟩ := (h.letter m).bundle.slicing
      rw [p.post_obj r' hm]
      exact .tensor alien ha
    · cases m with
      | blank | H => exact (hm trivial).elim
      | V x z => exact hcell x z
  refine ⟨p, hs.nl, hs.rank, hb, fun m => (letter m).slope, ?_⟩
  intro I _ _ _ m A
  have word : D.ShadowStack (f.stack.word I) (p.base.word I) (r'.wordObj m) (p.word r' f.gr m) :=
    ShadowStack.tensors (fun i => letter (m i))
  exact (word.amp A rfl).shadow (fun hx => h.agreement.reg A m ((law.reg 0 _ A _).mp hx))
    (fun hx => (((h.grade.toCol_same 0 A).iff _).mp hx).1)

end OAI.NumberTheory.BSD.RADCOM.C11.RealStep
