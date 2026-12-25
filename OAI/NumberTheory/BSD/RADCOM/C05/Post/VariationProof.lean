/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Border
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Avoid
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Control
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Grade
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Elimination

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open OAI.NumberTheory.HeckeWeil.AR Sheet HMat Filter Topology

variable
  {T : Tower} [T.BasicLaws]
  {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB]
  {W : World T C} [hW : W.Good]
  {s t : Finset ℕ} {l : Lane C} {c d : Carrier C} {u : Ev C.Cut}

section
include hW

theorem control (hs : W.Has s) : Control W s s := by
  obtain ⟨_, hr, hd, f⟩ := exists_fills W s
  exact (Control.of_fills (hs.refl.union hr) f).restrict hs.refl hd

theorem Term.fraction_face
    (hu : Term W s l.single u) {F A B} (ha : W.Test s t F A) (hb : W.Valid t B) (le : A ≤ B)
    : len (u t F A) * (l.X W t F B).rk ≤ len (u t F B) * (l.X W t F A).rk := by
  have hx : Term W t (l.freeze F 0).single (u.freeze F 0) :=
    hu.freeze (ha.withWidth Kinds.Valid.zero)
  simpa [Lane.X_freeze] using (control ha.above.has).fraction hx ha.valid hb le

omit [T.BasicLaws] [C.Biexact] [C.Compatible KB] in
theorem Term.len_disjoint
    (hu : Term W s c u) {F A B} (ha : W.Valid s A) (hb : W.At t F B) (hd : Disjoint s t)
    : len (u (s ∪ t) F (A + B)) = len (u s ∅ A) * (diagId t).capacity F.cost B := by
  classical
  simpa using hu.len_split (.base hu.valid.has ha) hb hd

theorem Term.base_limit (hu : Term W s c u) {A} (ha : W.Valid s A)
    : Tendsto (fun x : ℝ => len (u s ∅ (A - x • diagId s))) (𝓝[>] 0) (𝓝 (len (u s ∅ A))) := by
  have h : Continuous (fun x : ℝ => A - x • diagId s) := by fun_prop
  apply (((control hu.valid.has).jet hu).lip.continuousOn _ ha).tendsto.comp
    (f := fun x : ℝ => A - x • diagId s)
  rw [tendsto_nhdsWithin_iff]
  exact ⟨
    by simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds,
    Eventually.of_forall fun _ => ha.sub (Kinds.Valid.diagId.real_smul _)
  ⟩

namespace Elimination

variable (e : Elimination W s)

/--
Compare fractions from a strict retreat of base width to joint width.
Split along fresh axes with a width small enough to be dominated.
-/
theorem retreat
    (hu : Term W s l.single u) (hp : 0 < e.weight)
    {A} (ha : W.Valid s A) (hs : (diagId s).Strict (e.base - A))
    : len (u s ∅ A) * (l.X W (s ∪ e.t) e.F e.joint).rk
      ≤ len (u (s ∪ e.t) e.F e.joint) * (l.X W s ∅ A).rk := by
  obtain ⟨B, hb, pos, le⟩ := e.dominates_width hp ha hs
  have g := e.fresh.withWidth hb
  have hl := Carrier.valid_single.mp hu.valid
  have rk
      : (l.X W (s ∪ e.t) e.F (A + B)).rk = (l.X W s ∅ A).rk * (diagId e.t).capacity e.F.cost B :=
    hl.term.len_disjoint ha g e.disjoint
  have h := hu.fraction_face (e.test.withWidth (ha.add_union hb)) e.valid_joint le
  rw [hu.len_disjoint ha g e.disjoint, rk, mul_right_comm, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h pos

theorem lower_lane (hu : Term W s l.single u)
    : e.weight * len (u s ∅ e.base) ≤ len (u (s ∪ e.t) e.F e.joint) := by
  rcases e.weight_nonneg.eq_or_lt with h | hp
  · rw [← h, zero_mul]; exact Cut.len_nonneg _
  rcases (Cut.len_nonneg (u s ∅ e.base)).eq_or_lt with h | pos
  · rw [← h, mul_zero]; exact Cut.len_nonneg _
  have hl := Carrier.valid_single.mp hu.valid
  have r : 0 < (l.X W s ∅ e.base).rk := pos.trans_le (len_mono (hu.le e.test_base))
  refine le_of_mul_le_mul_right ?_ r
  rw [mul_comm e.weight, mul_assoc, ← e.lane hl]
  apply le_of_tendsto_of_tendsto ((hu.base_limit e.valid_base).mul_const _)
    ((hl.term.base_limit e.valid_base).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact e.retreat hu hp (e.valid_base.sub (Kinds.Valid.diagId.real_smul x))
    (by rw [sub_sub_cancel]; exact strict_smul_self _ hx)

theorem lower (hu : Term W s c u)
    : e.weight * len (u s ∅ e.base) ≤ len (u (s ∪ e.t) e.F e.joint) := by
  let : LinearOrder c.idx := IsWellOrder.linearOrder WellOrderingRel
  rw [← hu.sum_len_grade e.test_base, Finset.mul_sum, ← hu.sum_len_grade e.test]
  exact Finset.sum_le_sum fun i _ => e.lower_lane (hu.grade i)

omit [T.BasicLaws] [C.Ranked] [C.Biexact] [C.Compatible KB] in
theorem carrier (hc : c.Valid W s)
    : (c.X W (s ∪ e.t) e.F e.joint).rk = e.weight * (c.X W s ∅ e.base).rk := by
  rw [Carrier.rk_sum, Carrier.rk_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => e.lane (hc.lane i)

theorem kernel (hu : Kernel W s c u)
    : len (u (s ∪ e.t) e.F e.joint) = e.weight * len (u s ∅ e.base) := by
  apply le_antisymm _ (e.lower hu.term)
  obtain ⟨_, f, hf, he⟩ := hu
  have eq {t F A} (h : W.Test s t F A) : len (u t F A) = (c.X W t F A).rk - len (f t F A).im := by
    rw [he h, ← (hf.on h).src, ← Arr.len_add_ker, Arr.len_im, add_sub_cancel_left]
  rw [eq e.test, eq e.test_base, mul_sub, e.carrier hf.src]
  exact sub_le_sub_left (e.lower hf.im) _

theorem formula (hu : Term W s c u)
    : len (u (s ∪ e.t) e.F e.joint) = e.weight * len (u s ∅ e.base) := by
  obtain ⟨_, _, _, a, b, h⟩ := hu.len_eq_sub
  rw [h e.test, h e.test_base, mul_sub, e.kernel a, e.kernel b]

end Elimination

public theorem Term.continuous_len (hu : Term W s c u)
    : ContinuousOn (fun A => len (u s ∅ A)) {A | W.Valid s A} :=
  ((control hu.valid.has).jet hu).lip.continuousOn

public theorem Term.len_mono (hu : Term W s c u)
    {A B} (ha : W.Valid s A) (hb : W.Valid s B) (le : A ≤ B)
    : len (u s ∅ A) ≤ len (u s ∅ B) :=
  (control hu.valid.has).mono hu ha hb le

public theorem Term.fraction (hu : Term W s l.single u)
    {A B} (ha : W.Valid s A) (hb : W.Valid s B) (le : A ≤ B)
    : len (u s ∅ A) * (l.X W s ∅ B).rk ≤ len (u s ∅ B) * (l.X W s ∅ A).rk :=
  (control hu.valid.has).fraction hu ha hb le

public theorem Term.dec_add (hu : Term W s c u)
    {A P Q} (ha : W.Valid s A) (hp : W.Valid s P) (hq : W.Valid s Q) (nn : 0 ≤ P) (nn' : 0 ≤ Q)
    : dec u s A (P + Q) = dec u s A P + dec u s A Q :=
  ((control hu.valid.has).jet hu).add ha hp hq nn nn'

public theorem Term.dec_smul (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P)
    {a : ℝ} (h : 0 ≤ a)
    : dec u s A (a • P) = a * dec u s A P :=
  ((control hu.valid.has).jet hu).smul ha hp nn h

public theorem Term.schur (hu : Term W s c u)
    {t F A B M} (hd : Disjoint s t) (hf : W.At t F B) (ha : W.Valid s A) (hm : W.k.Cross s t M)
    : len (u (s ∪ t) F (A + B + (2 : ℝ) • M.herm))
      = (diagId t).capacity F.cost B * len (u s ∅ (A - ((diagId t).tinv F.cost B).push M)) :=
  Elimination.formula ⟨_, _, _, _, _, hd, hu.valid.has, hf, ha, hm⟩ hu

public theorem Term.tendsto_dec_of_tendsto
    (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P)
    {α : Type*} {l : Filter α} {h : α → ℝ} {m : α → HMat ℕ}
    (hh : Tendsto h l (𝓝[>] 0)) (hm : Tendsto m l (𝓝 P)) (he : ∀ᶠ a in l, W.Valid s (m a))
    : Tendsto
      (fun a => (len (u s ∅ (A - h a • m a)) - len (u s ∅ A)) / h a)
      l (𝓝 (dec u s A P)) :=
  ((control hu.valid.has).jet hu).joint ha hp nn hh hm he

public theorem Term.tendsto_dec (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P)
    : Tendsto
      (fun h : ℝ => (len (u s ∅ (A - h • P)) - len (u s ∅ A)) / h)
      (𝓝[>] 0) (𝓝 (dec u s A P)) :=
  ((control hu.valid.has).jet hu).limit ha hp nn

end
end OAI.NumberTheory.BSD.RADCOM.C05.Post
