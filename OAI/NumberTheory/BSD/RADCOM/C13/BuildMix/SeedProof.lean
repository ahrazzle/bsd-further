/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Synthesis
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Seeding Mix with realizations of aligned vectors

Choose a realization directly on each lane and tag its objects with a lane marker.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet C12 C12.Axes

open scoped Quaternion

/-- Quaternionic row vectors assigned on all lanes. -/
@[expose] public def row (a : ℕ) : ℕ → Fin a → ℍ :=
  Function.extend (Function.uncurry μ)
    (fun p : Lane a × Fin 4 => Pi.single p.1.1 (qb p.2))
    (fun _ => 0)

public lemma row_μ {a : ℕ} (l : Lane a) (j) :
    row a (μ l j) = Pi.single l.1 (qb j) := by
  have h : Function.Injective (Function.uncurry (μ (a := a))) := by
    rintro ⟨l, i⟩ ⟨m, j⟩ e
    exact Prod.ext (μ_inj.mp e).1 (μ_inj.mp e).2
  exact h.extend_apply _ _ (l, j)

variable {T : Tower} {W : Coh} {a : ℕ}

section
variable [W.Strict]

private def tagged (F : Pen T W.C) (t : ℝ) : Pen T W.C := F.relabel (fun u => (F.obj u).enter t)

private lemma tagged_iso (F : Pen T W.C) (t : ℝ) (D) :
    F.IsoOn (tagged F t) (fun u => (F.obj u).enter t) D :=
  Pen.isoOn_relabel F (fun _ _ => Ob.src_enter ..) fun _ _ => Ob.iso_enter ..

private lemma tagged_obj (F : Pen T W.C) (t : ℝ) (u) :
    (tagged F t).obj u = (F.obj u).tag t :=
  Ob.tgt_enter ..

end

variable [T.Laws] [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB] [Pen.Laws] [Eul.GramTheory]
variable {H : Oven T W PUnit} [H.Laws] {desk : Desk T W} {d : desk.Realization} {o : Fin a → d.L}

private lemma tagged_shows
    {F v} (h : Exhibits H d o F v) (t : ℝ) :
    Exhibits H d o (tagged F t) v := by
  have i := tagged_iso F t F.dom
  have fam := h.diag.family
  apply h.iso (tagged_iso F t _) _ rfl
  refine ⟨i.symm.ex_congr fam.ex rfl rfl, i.symm.linear fam.linear (by rfl), ?_, fam.dom⟩
  intro u hu
  rw [tagged_obj]
  exact (fam.bun hu).of_iso (Ob.enter_on ..) (Ob.iso_enter ..)

public theorem exists_seed (hh : Hot desk.Y H) (hor : ∀ v, Shows H d (fun _ => eval o v)) :
    ∃ A, Seed A ∧ ∀ l : Lane a, Exhibits H d o (A l) (row a) := by
  choose F hF hs using fun l : Lane a =>
    Exhibits.rich hh hor (s := μsupp {l}) (fun _ => color_μsupp) (row a)
  let t : Lane a → ℝ := fun l => μ l 0
  let A := fun l => tagged (F l) (t l)
  have h (l) : Exhibits H d o (A l) (row a) := tagged_shows (hF l) _
  have fam l := (h l).diag.family
  refine ⟨
    A,
    {
      supp := hs
      dom := fun l => (fam l).dom.trans (congrArg Pen.all (hs l))
      ex := fun l => (fam l).ex
      linear := fun l => (fam l).linear
      bundle := fun l => (fam l).bun
      colors := ?_
    },
    h
  ⟩
  intro l u _
  dsimp only [A]
  rw [tagged_obj]
  exact Ob.Colors.tag _ ⟨μ l 0, by simp, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Mix
