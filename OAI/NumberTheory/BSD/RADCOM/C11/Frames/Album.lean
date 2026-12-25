/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Mass
public import OAI.NumberTheory.BSD.RADCOM.C11.StageE
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Correct
public import OAI.NumberTheory.BSD.RADCOM.C11.Dimension
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Algebra

/-!
# Gram-compatible spectral systems

Given single-word labels, read Gram matrices. Two facts yield frames:

* `Album.coherent`: Gram labels are exactly coherent for
  principal blocks.
* `Album.thin`: real rank bound in all directions.

Also here: integer theta scores at first-column probes,
to use both for coherence and Stage E.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

section

variable {C : Sheet} [C.Tensor] [C.Length] [C.Ranked]

structure Album (W : C.Ob) where
  spec (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Label (W.word I).End (SVal I)

variable [C.Ab] [C.Linear KB] {W : C.Ob} {β : Beta}

def Album.Correct (j : Album W) (w : Plane β W) (P : WordOps W) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], Spectrum.Correct P w (j.spec I)

structure Album.Valid (j : Album W) (w : Plane β W) (P : WordOps W) (L : Label W.End GVal)
    : Prop where
  correct : j.Correct w P
  tagged (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Spectrum.Tagged L (j.spec I)
  stat (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Dimension.Law β (j.spec I).law

end
end OAI.NumberTheory.BSD.RADCOM.C11

namespace OAI.NumberTheory.BSD.RADCOM.C11.Album

section System

variable {C : Sheet} [C.Tensor] [C.Length] [C.Ranked] {W : C.Ob}
variable (j : Album W)

def gram (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Label (W.word I).End (HMat I) :=
  (j.spec I).map SVal.gram

def Coherent : Prop :=
  ∀ {I J K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K] (e : J ⊕ K ≃ I),
    ((j.gram I).map (fun H => (H.select (e ∘ Sum.inl), H.select (e ∘ Sum.inr)))).Intertwines
      ((j.gram J).tensor (j.gram K)) (W.wordSplit e)

def Thin (a : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], ∀ᵐ v ∂(j.spec I).law, Frames.Thin a v.gram

end System

section Scores

open scoped Quaternion
open StageE C11EC

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem measurable_quad (x : QCol I) : Measurable (fun H : HMat I => H.quad x) := by
  apply Continuous.measurable
  simpa only [Function.comp_def, id_eq] using
    HMat.continuous_quad.comp ((continuous_id (X := HMat I)).prodMk (continuous_const (y := x)))

def castTimes (x : I → ℤ) (z : I → ℍ) : QCol I :=
  QMat.ofMatrix (Matrix.of fun i _ => (x i : ℍ) * z i)

theorem castTimes_apply (x : I → ℤ) (z : I → ℍ) (i) : castTimes x z i () = (x i : ℍ) * z i := rfl

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Length] [C.Complete] [C.Linear KB]
variable {W : C.Ob} {β : Beta} {w : Plane β W} {P : WordOps W} {j : Album W}
variable [DecidableEq I] [Nonempty I]

set_option synthInstance.maxSize 1024 in
theorem Correct.scored_int (hj : j.Correct w P) (x : I → ℤ) (z : I → ℍ) (n : ℤ)
    : (j.gram I).Scored (P.evalD w.words (probe ∘ z) (n • unaryLine x))
      (fun H => n • H.quad (castTimes x z)) := by
  let v : QCol I := QMat.ofMatrix (Matrix.of fun i _ => z i)
  let t : PairChannel I := (Channel.ofInt x, 0)
  have h := (hj I).theta v fstDir (by exact ⟨1, 0, by simp⟩) (n • FreeAbelianGroup.of t)
  have he : theta.pull (pairMark t) = unaryLine x := by
    rw [show pairMark t = mark x by rw [pairMark_left, markG_ofInt]; rfl]; rfl
  rw [map_zsmul, wordLine_of, he] at h
  refine h.map SVal.continuous_gram.measurable ?_ ?_
  · exact (measurable_quad _).const_smul n
  · filter_upwards [(hj I).mass] with y hy
    rw [map_zsmul, Mass.score_of,
      show zipChannel fstDir t = Channel.ofInt x by simp [t, zipChannel], Gram.mass_int hy,
      HMat.pull_quad]
    have e : QMat.diag (fun i => (x i : ℍ)) * v = castTimes x z := by
      ext i ⟨⟩ : 1
      rw [QMat.diag_mul_apply]
      rfl
    rw [e]
    rfl

theorem Correct.scored (hj : j.Correct w P) (x : I → ℤ) (z : I → ℍ)
    : (j.gram I).Scored (P.evalD w.words (probe ∘ z) (unaryLine x))
      (fun H => H.quad (castTimes x z)) := by
  simpa only [one_smul] using hj.scored_int x z 1

theorem eval_law
    [C.Rectangle] (hw : w.Valid) (hP : P.Rich w.words) (v : I → PProbe) (M)
    : (P.evalD w.words v M).Law :=
  (Chart.FreeTheory.law (hw.law.law v)).law (hP.toValid.ok_evalL v M)

end Scores

end OAI.NumberTheory.BSD.RADCOM.C11.Album
