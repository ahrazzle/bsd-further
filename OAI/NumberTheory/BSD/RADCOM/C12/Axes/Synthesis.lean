/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Proof
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Embed
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Semi
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Axes
open scoped Quaternion RealInnerProductSpace
open Eul

section
variable
  {T : Tower} {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  {a : ℕ} {desk : Desk T W}
  (H : Oven T W PUnit)
  (D : desk.Realization) (o : Fin a → D.L)

/--
Horizontal realization in the common space with the chosen frame, including
oven evidence (kept baked horizontal diagrams).
-/
structure Exhibits (F : Pen T W.C) (v : ℕ → Fin a → ℍ) : Prop where
  diag : desk.Diagonal F
  axis : ∀ i ∈ F.supp, color i = .E
  kept : H.Kept (fun _ => F)
  value : ∀ i ∈ F.supp, D.vec F i = eval o (v i)

variable {F G : Pen T W.C} {v : ℕ → Fin a → ℍ}

variable [T.Laws] [Pen.Laws] [GramTheory]

namespace Exhibits

variable {H D o}

variable [H.Laws]

lemma iso (hf : Exhibits H D o F v) {f} (he : F.Iso G f)
    (hg : G.Family) (eq : G.supp = F.supp) : Exhibits H D o G v where
  diag := ((desk.transform_self hf.diag.based).iso he hg eq).diagonal hf.diag
  axis := eq.symm ▸ hf.axis
  kept := hf.kept.iso (fun _ => eq)
    (fun _ => by rw [hg.dom, hf.diag.family.dom, eq]) (fun _ => ⟨_,he⟩)
  value i hi := by
    rw [D.clip_all ((desk.transform_self hf.diag.based).iso he hg eq) hf.diag eq,
      hf.value i (eq ▸ hi)]

lemma prod (hf : Exhibits H D o F v) (hg : Exhibits H D o G v)
    (hd : Disjoint F.supp G.supp) : Exhibits H D o (F.prod G) v where
  diag := hf.diag.prod hg.diag hd
  axis i hi := (Finset.mem_union.mp hi).elim (hf.axis i) (hg.axis i)
  kept := hf.kept.prod hg.kept (fun _ => hf.diag.family.sound)
    (fun _ => hg.diag.family.sound) hd
  value i hi := by
    rcases Finset.mem_union.mp hi with h | h
    · rw [D.prod_left hf.diag hg.diag hd h, hf.value i h]
    · rw [D.prod_right hf.diag hg.diag hd h, hg.value i h]

omit [H.Laws] in
lemma empty (hh : Hot desk.Y H) (v) : Exhibits H D o (desk.Y.c ∅) v where
  diag := desk.diagonal_one hh.emp
  axis := by simp [hh.emp.supp]
  kept := hh.kept .empty
  value := by simp [hh.emp.supp]

lemma rich (hh : Hot desk.Y H) (hor : ∀ v, Shows H D (fun _ => eval o v))
    {s : Finset ℕ} (he : ∀ i ∈ s, color i = .E) (v) :
    ∃ F, Exhibits H D o F v ∧ F.supp = s := by
  induction s using Finset.induction with
  | empty => exact ⟨_, empty hh _, hh.emp.supp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hg,rfl⟩ := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have ci := he i (Finset.mem_insert_self ..)
    obtain ⟨f,k,d,s,vf⟩ := hor (v i) i ci
    have hf : Exhibits H D o (f .unit) v :=
      ⟨d _, by simpa [s], k, by simpa [s] using vf .unit⟩
    exact ⟨_, hf.prod hg (by simpa [s]), by simp [s]⟩

lemma of_one (hh : Hot desk.Y H) (hf : F.IsOne) :
    Exhibits H D o F v := by
  have d := (desk.diagonal_one hh.emp).family
  have g := (desk.diagonal_one hf).family
  obtain ⟨_, he, _⟩ := (hf.joint_right d.act d.linear).compare
    (hh.emp.joint_left g.act g.linear) d.lex g.lex d.fine.board g.fine.board
  exact (empty hh v).iso he g (by rw [hf.supp, hh.emp.supp])

lemma joint {K : Pen T W.C} (hf : Exhibits H D o F v) (hg : Exhibits H D o G v)
    (j : Pen.Joint K F G) (hk : K.Family) : Exhibits H D o K v := by
  have f := hf.diag.family
  have g := hg.diag.family
  have p := hf.prod hg j.disjoint
  obtain ⟨_, he, _⟩ := (f.product g j.disjoint).toJoint.compare j
    p.diag.family.lex hk.lex f.fine.board g.fine.board
  exact p.iso he hk j.supp

lemma slice (hf : Exhibits H D o F v) {s} (sub : s ⊆ F.supp) :
    Exhibits H D o (F.slice s 0) v := by
  obtain ⟨d, h, k, f⟩ := hf
  have m := desk.transform_slice d.based sub
  exact ⟨m.diagonal d, fun i hi => h i (sub hi), k.slice,
    fun i hi => (D.clip m d hi).trans (f i (sub hi))⟩

end Exhibits

lemma unary_gram {K : Pen T W.C} (d : desk.Diagonal K)
    {x : ℕ} (hs : K.supp = {x}) (hk : D.L.H (D.vec K x) (D.vec K x) = 1) :
    desk.hg K = HMat.diagId {x} := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [← D.gram d, HMat.mat_diagId, QMat.diagId_apply]
  have off (i) (h : i ≠ x) : D.vec K i = 0 := D.off d (by simp [hs, h])
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · simp [hj,hk]
    · simp [off j hj,Ne.symm hj]
  · simp [off i hi,hi]

end

variable {T : Tower} {W : Coh} [W.Linear KB] [W.Metric] [W.TensorCompat]
variable {Y : Tests T W.N} {Z : Type 1}

lemma hot {V : Oven T W Z} (hy : Y.Good) (h : V.Heat (Y.push W.NIncl)) : Hot Y V where
  toHeat := h
  supp := hy.valid_c.supp
  sound hb := (hy.valid_c.fine hb).sound (fun _ _ => (Y.neutral ..).bundle)
  emp := hy.valid_c.emp

end OAI.NumberTheory.BSD.RADCOM.C12.Axes
