/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Mean
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealProvider
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Correction
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Grade
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Prefixes
import OAI.NumberTheory.BSD.RADCOM.C11.World.Pull
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Simultaneous realizations through sample grading
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet Diag

variable {β : Beta} {G : QGroup}

section
variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete] (s : Sample C β)

theorem shift_translate (p : PProbe) (z : Z G) : s.shift (p.translate z) = z.R • s.shift p := by
  funext i
  simp [shift, Form.quad, -Form.bilin_self]
  rw [← mul_assoc, ← sq, z.norm_s_sq]

variable [C.Ab]

omit [C.Complete] in
theorem corr_unc : s.e.correction.Grades β s.plane.words s.fil 0 s.e.correction where
  eq _ := by simp [wordShift]

variable [C.Rectangle] [C.Linear KB] [C.Biexact] [C.PureRects] [C.ProductLength] {s}

theorem Valid.corr_cen (h : s.Valid)
    : s.e.correction.Grades β s.plane.words s.fil s.shift s.centeredE.correction where
  eq {I} _ _ _ p := by
    let X := β.sq (PProbe.xs p)
    change s.centeredE.word I X X = s.e.word I X X + _
    rw [h.centeredE_word, sub_apply, sub_apply, sub_eq_add_neg, sum_apply, sum_apply,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, smul_eq_mul, X, β.Q_sq_self, Form.bilin_self, h.power_mass,
      h.power_degree, shift_word]
    ring
end

theorem Valid.realize
    [UPTheory] [PadTheory.{1}]
    {W T D : Coh} [W.Here] [T.Here] [D.Here] [D.G.Linear KB]
    {Φ : CoreAction W G} [Φ.Optimal]
    (hs : Φ.PadSupply)
    {F : W.Strong T} [F.Here]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L]
    {R : Rig F L Φ} {s : Sample D.G β} (h : s.Valid) (hg : (R.worldGuard β).Holds s.raw)
    : s.unc.Realizable s.e R False ∧ s.cen.Realizable s.centeredE R True := by
  obtain ⟨r, hr, hd⟩ := hg
  have hr' : (r.pull (PProbe.image s.A)).Sim s.plane.words PProbe.translate β s.e.correction := by
    rw [pull_words, pull_correction]
    exact hr.pull _ (PProbe.image_zero _) (PProbe.image_translate _)
  have grade {w : Words s.gr PProbe} {σ : PProbe → s.chain.ι → ℝ} {c : Corr PProbe}
      (hg : s.plane.words.Grades s.fil σ w) (hz : σ 0 = 0)
      (hc : s.e.correction.Grades β s.plane.words s.fil σ c) :
      ∃ r', Realize.Sim r' w PProbe.translate β c ∧
        RealStep s.fil PProbe.translate σ s.plane.words w (r.pull (PProbe.image s.A)) r' := by
    obtain ⟨r', a⟩ := RealStep.exists_step (f := s.fil) hr'.valid hr'.agrees h.plane.law hg hz
    exact ⟨r', ⟨a.valid, a.agreement, a.prefixes PProbe.translate_one hr'.prefixes,
      a.compared s.fil_chain.chainable β.pos hc hr'.compared⟩, a⟩
  obtain ⟨u, hu, _⟩ := grade h.grades_unc rfl s.corr_unc
  obtain ⟨v, hv, a⟩ := grade h.grades_cen s.shift_zero h.corr_cen
  exact ⟨⟨u, hu, False.elim⟩,
    ⟨v, hv, fun _ => a.padded s.shift_translate (hd.pull _) h.facts_cen.law hs⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Sample
