/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Eval
public import OAI.NumberTheory.RankCircuits.Virtual.Project
import OAI.NumberTheory.RankCircuits.Virtual.Multiply

/-! # Spectral support via steep fences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

/-
Following RankCircuits.Virtual.Band, Multiply. Since the free split
is always exact here, no pre-warming/substitution step is needed.
-/

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Spectrum Virtual
open scoped Pointwise

variable {u : Store S p A}

/-- A chart through the evaluation site, with chosen anchor mapping there. -/
structure Window (r : S.Site) (E : Type) [NormedAddCommGroup E] where
  c : E → S.Site
  o : E
  chart : IsChart c
  eq : c o = r

def Fence.change (f : Fence E) (b : ℝ) : Fence E := ⟨f.u, b, f.ne⟩

namespace Sat

variable {s : Sat u} {x y : s.R} {t : Gates E} {f : Fence E}

section
variable {c : E → S.Site} {o : E}

lemma keeps_empty : s.Keeps c o ∅ x := by simp [Keeps]

lemma keeps_insert : s.Keeps c o (insert f t) x ↔ s.Steep c o f x ∧ s.Keeps c o t x := by
  simp [Keeps]

lemma guards_insert : s.Guards c (insert f t) x ↔ (∃ o, s.Steep c o f x) ∧ s.Guards c t x := by
  simp [Guards]

lemma Tapped.steep_le {a b}
    (h : s.Tapped ((f.atLine o b).map c) x) (g : a ≤ b) :
    s.Tapped ((f.atLine o a).map c) x := h.weaken (.of_forall fun _ =>
      ⟨rfl, sub_le_sub_right g _⟩)

lemma Steep.add (h : s.Steep c o f x) (g : s.Steep c o f y) :
    s.Steep c o f (x+y) :=
  let ⟨_,h⟩ := h; let ⟨_,g⟩ := g
  ⟨_,(h.steep_le (min_le_left ..)).add (g.steep_le (min_le_right ..))⟩

lemma Steep.sub (h : s.Steep c o f x) (g : s.Steep c o f y) :
    s.Steep c o f (x-y) :=
  let ⟨_,h⟩ := h; let ⟨_,g⟩ := g
  ⟨_,(h.steep_le (min_le_left ..)).sub (g.steep_le (min_le_right ..))⟩

lemma steep_mul {a b} (hx : s.Steep c o (f.change a) x)
    (hy : s.Steep c o (f.change b) y) (e : a+b=f.b) :
    s.Steep c o f (x*y) := by
  obtain ⟨h,hx⟩ := hx
  obtain ⟨k,hy⟩ := hy
  have ht := Tapped.mul (sites:=fun n => c (o + (n:ℝ) • f.u))
    (a:=fun n => h - n*a) (b:=fun n => k - n*b) hx hy
  refine ⟨h+k, ht.weaken (.of_forall fun n => ⟨rfl,?_⟩)⟩
  change h+k - n*f.b ≤ (_ - _) + (_ - _)
  rw [← e]; exact le_of_eq (by ring)

lemma steep_scalar (r : Cp p) (hf : 0 ≤ f.b) :
    s.Steep c o f (algebraMap _ _ r) := by
  obtain ⟨h,g⟩ := exp_bound ‖r‖
  exact ⟨h,s.tapped_const _ _ (.of_forall fun n =>
    g.trans (Real.exp_le_exp.mpr (neg_le_neg (sub_le_self _ (by positivity)))))⟩

lemma Steep.smul (h : s.Steep c o f x) (r : Cp p) :
    s.Steep c o f (r • x) := by
  rw [Algebra.smul_def]
  exact steep_mul (a:=0) (b:=f.b) (steep_scalar r le_rfl) h (zero_add _)

lemma Keeps.sub (h : s.Keeps c o t x) (g : s.Keeps c o t y) : s.Keeps c o t (x-y) :=
  fun f hf => (h f hf).sub (g f hf)

end

variable {r : S.Site} (W : Window r E) {U : Set E}

variable (s) in
/--
Dense-algebra support in U. The definition asks for a
representative with steep taps for any finite set of halfspaces
containing U. It will suffice to have just one plan.
-/
def band (W : Window r E) (U : Set E) : Submodule (Cp p) (s.D r) where
  carrier :=
    {a | ∀ t : Gates E, (∀ f ∈ t, U ⊆ f.side) →
      ∃ x, s.Eval r x ∧ (s.yard r).value x = a ∧ s.Keeps W.c W.o t x}
  zero_mem' := fun _ _ =>
    ⟨0, (s.yard _).eval_zero, (s.yard _).val_zero, fun _ _ => ⟨0, s.tapped_zero _⟩⟩
  add_mem' := by
    intro a b ha hb t ht
    obtain ⟨x, hx, rfl, gx⟩ := ha t ht
    obtain ⟨y, hy, rfl, gy⟩ := hb t ht
    exact ⟨_, hx.add hy, hx.val_add hy, fun f hf => (gx f hf).add (gy f hf)⟩
  smul_mem' := by
    intro z a ha t ht
    obtain ⟨x, hx, rfl, gx⟩ := ha t ht
    exact ⟨_, hx.smul z, hx.val_smul z, fun f hf => (gx f hf).smul z⟩

variable {a : s.D r}

lemma band_rep {W : Window r E} (ha : a ∈ s.band W U) (plan : Plan U t) :
    ∃ x, s.Eval r x ∧ (s.yard r).value x = a ∧ s.Keeps W.c W.o t x :=
  ha t (fun f hf _ h => (plan.mem_iff _).mp h f hf)

lemma band_one (h : 0 ∈ U) : (1 : s.D r) ∈ s.band W U :=
  fun _ ht => ⟨1,(s.yard _).eval_one,(s.yard _).val_one, fun f hf =>
    by simpa using steep_scalar (s:=s) (c:=W.c) (o:=W.o) 1 (f.zero_mem.mp (ht f hf h)).le⟩

omit [InnerProductSpace ℝ E] in
lemma Eval.capture_here (h : s.Eval r x) :
    s.Captures W.c x (s.Eval r) := by
  cases W with | mk c o hc e => subst r; exact h.capture

omit [InnerProductSpace ℝ E] in
lemma Tapped.capture_here {b} (h : s.Tapped (flat r b) x) :
    s.Captures W.c x (s.Tapped (flat r b)) := by
  cases W with | mk c o hc e => subst r; exact h.capture

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma Captures.split_here {P : s.R → Prop} (f : Fence E)
    (h : s.Captures W.c x P) (hx : s.Eval r x) :
    ∃ y z, x = y + z ∧ P y ∧ P z ∧ s.Steep W.c W.o f y ∧ s.Steep W.c W.o f.flip z :=
  h.split W.chart f (by rw [W.eq]; exact hx)

lemma Guards.zero_here (h : s.Guards W.c t x) (plan : Plan ∅ t) (hx : s.Eval r x) :
    (s.yard r).value x = 0 := by
  cases W with | mk c o hc e => subst r; exact h.zero hc plan hx

lemma wrong_zero (plan : Plan U t) (hx : s.Eval r x) (h : s.Guards W.c t x)
    (sub : U ⊆ f.side) (k : s.Steep W.c W.o f.flip x) :
    (s.yard r).value x = 0 := by
  have p : Plan (U ∩ f.flip.side) (insert f.flip t) :=
    plan.cut f.flip ⟨plan.cell, f.flip.ne,
      fun e => neg_ne_zero.mpr (f.zero_mem.mp (sub e)).ne'⟩
  rw [(f.disjoint.mono_left sub).inter_eq] at p
  exact Guards.zero_here W (guards_insert.mpr ⟨⟨_,k⟩,h⟩) p hx

lemma Guards.band_mem (h : s.Guards W.c t x) (plan : Plan U t) (hx : s.Eval r x) :
    (s.yard r).value x ∈ s.band W U := by
  intro t' ht'
  suffices ∃ y, s.Eval r y ∧ (s.yard r).value y = (s.yard r).value x ∧ s.Guards W.c t y ∧
      s.Keeps W.c W.o t' y from
    let ⟨y,e,g,_,k⟩ := this; ⟨y,e,g,k⟩
  induction t' using Finset.induction_on with
  | empty => exact ⟨x,hx,rfl,h,keeps_empty⟩
  | @insert f t' _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at ht'
    obtain ⟨y,e,d,g,k⟩ := ih ht'.2
    obtain ⟨z,w,rfl,⟨ez,gz,kz⟩,⟨ew,gw,_⟩,sz,sw⟩ :=
      ((e.capture_here W).and (g.capture.and k.capture)).split_here W f e
    rw [ez.val_add ew, wrong_zero W plan ew gw ht'.1 sw, add_zero] at d
    exact ⟨z,ez,d,gz,keeps_insert.mpr ⟨sz,kz⟩⟩

lemma Keeps.band_mem (h : s.Keeps W.c W.o t x) (plan : Plan U t) (hx : s.Eval r x) :
    (s.yard r).value x ∈ s.band W U := h.guards.band_mem W plan hx

lemma band_all (a : s.D r) : a ∈ s.band W Set.univ :=
  let ⟨_,e,h⟩ := (s.yard _).exists_eval a
  h ▸ keeps_empty.band_mem W .start e

variable [Nontrivial E] {W}

lemma band_empty (ha : a ∈ s.band W ∅) : a = 0 := by
  obtain ⟨_,plan⟩ := exists_plan (E:=E) .empty
  obtain ⟨_,hx,rfl,k⟩ := band_rep ha plan
  exact k.guards.zero_here W plan hx

lemma band_split (cut : IsCut U f.u f.b) (ha : a ∈ s.band W U) :
    ∃ b ∈ s.band W (U ∩ f.side), ∃ d ∈ s.band W (U ∩ f.flip.side), b+d = a := by
  obtain ⟨t,plan⟩ := exists_plan cut.cell
  obtain ⟨x,hx,rfl,k⟩ := band_rep ha plan
  obtain ⟨y,z,rfl,⟨ey,ky⟩,⟨ez,kz⟩,sy,sz⟩ :=
    ((hx.capture_here W).and k.capture).split_here W f hx
  exact ⟨_,(keeps_insert.mpr ⟨sy,ky⟩).band_mem W (plan.cut _ cut) ey,
    _,(keeps_insert.mpr ⟨sz,kz⟩).band_mem W (plan.cut _ cut.flip) ez, (ey.val_add ez).symm⟩

lemma band_disj (cut : IsCut U f.u f.b)
    (hl : a ∈ s.band W (U ∩ f.side)) (hr : a ∈ s.band W (U ∩ f.flip.side)) :
    a = 0 := by
  obtain ⟨t,plan⟩ := exists_plan cut.cell
  obtain ⟨x,hx,rfl,kx⟩ := band_rep hl (plan.cut f cut)
  obtain ⟨y,hy,e,ky⟩ := band_rep hr (plan.cut f.flip cut.flip)
  have high : ∀ b, s.Tapped (flat r b) (x - y) :=
    (hx.sub hy).zero_iff.mp (by rw [hx.val_sub hy, e, sub_self])
  refine norm_le_zero_iff.mp (exp_test le_rfl fun b _ => ?_)
  have kd := (keeps_insert.mp kx).2.sub (keeps_insert.mp ky).2
  obtain ⟨z,w,g,⟨tz,kz⟩,_,sz,sw⟩ :=
    (((high b).capture_here W).and kd.capture).split_here W f (hx.sub hy)
  have s' : s.Steep W.c W.o f.flip (x-z) := by
    rw [show x-z=y+w by rw [← sub_add_cancel x y,g]; abel]
    exact (keeps_insert.mp ky).1.add sw
  have zero := wrong_zero W (plan.cut f cut) (hx.sub tz.eval)
    (kx.sub (keeps_insert.mpr ⟨sz,kz⟩)).guards Set.inter_subset_right s'
  rw [hx.val_sub tz.eval, sub_eq_zero] at zero
  rw [zero]; exact tz.norm_le

lemma grains (s : Sat u) (W : Window r E) : Grains (s.band W) where
  all := band_all W
  hit_empty := band_empty
  mono _ _ sub _ ha := fun t ht => ha t fun f hf => sub.trans (ht f hf)
  split {_ x b} cut _ := band_split (f:=⟨x,b,cut.dir⟩) cut
  disj {_ x b} cut _ := band_disj (f:=⟨x,b,cut.dir⟩) cut

lemma band_mul {V D : Set E} (hU : IsCell U) (hV : IsCell V) (h : U + V ⊆ D)
    {b : s.D r} (ha : a ∈ s.band W U) (hb : b ∈ s.band W V) :
    a*b ∈ s.band W D := by
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rw [band_empty ha,zero_mul]; exact Submodule.zero_mem _
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rw [band_empty hb,mul_zero]; exact Submodule.zero_mem _
  intro t ht
  choose! d hd hd' using fun f hf =>
    Virtual.split_threshold hU.isOpen hV.isOpen nu nv f.ne f.b (h.trans (ht f hf))
  obtain ⟨x,hx,rfl,kx⟩ := ha (t.image fun f => f.change (d f))
    (fun g hg => by obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg; exact hd f hf)

  obtain ⟨y,hy,rfl,ky⟩ := hb (t.image fun f => f.change (f.b - d f))
    (fun g hg => by obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg; exact hd' f hf)
  exact ⟨_,hx.mul hy,hx.val_mul hy,fun f hf =>
    steep_mul (kx _ (Finset.mem_image_of_mem _ hf))
      (ky _ (Finset.mem_image_of_mem _ hf)) (by ring)⟩

abbrev proj (s : Sat u) (W : Window r E) (U) := (s.grains W).e U

variable (W)

omit [Nontrivial E] in
private lemma execute (hx : s.Eval r x) {P : s.R → Prop} (hp : P x)
    (k : ∀ y, P y → s.Captures W.c y P) (plan : Plan U t) :
    ∃ y, s.Eval r y ∧ P y ∧ s.Keeps W.c W.o t y ∧
      ∃ l : List s.R, x = y + l.sum ∧
        ∀ z ∈ l, s.Eval r z ∧ P z ∧
          ∃ V q, Plan V q ∧ Disjoint V U ∧ s.Keeps W.c W.o q z := by
  induction plan with
  | start => exact ⟨x,hx,hp,keeps_empty,[],by simp⟩
  | cut h f cut ih =>
    obtain ⟨y,e,p,a,l,g,j⟩ := ih
    obtain ⟨z,w,rfl,⟨ez,pz,kz⟩,⟨ew,pw,kw⟩,sz,sw⟩ :=
      ((e.capture_here W).and ((k y p).and a.capture)).split_here W f e
    refine ⟨z,ez,pz,keeps_insert.mpr ⟨sz,kz⟩, w :: l, by simpa [← add_assoc], ?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨ew,pw,_,_, h.cut _ cut.flip,
      (sides_disjoint ..).symm, keeps_insert.mpr ⟨sw,kw⟩⟩, fun i hi => ?_⟩
    obtain ⟨e,p,_,_,h,d,k⟩ := j i hi
    exact ⟨e,p,_,_,h,d.mono_right Set.inter_subset_left,k⟩

omit [Nontrivial E] in
/-- Split to target cell and complementary cells, preserving taps. -/
lemma Captures.pieces {P : s.R → Prop} (hx : s.Eval r x) (cp : s.Captures W.c x P)
    (plan : Plan U t) :
    ∃ y, s.Eval r y ∧ P y ∧ s.Keeps W.c W.o t y ∧
      ∃ l : List s.R, x = y + l.sum ∧
        ∀ z ∈ l, s.Eval r z ∧ P z ∧
          ∃ V q, Plan V q ∧ Disjoint V U ∧ s.Keeps W.c W.o q z := by
  obtain ⟨L,p,f⟩ := cp
  obtain ⟨y,e,p,k,l,g,h⟩ :=
    execute W hx (P:=fun z => ∀ m ∈ L, s.Tapped (m.map W.c) z) p
      (fun z hz => ⟨_,hz,fun _ h => h⟩) plan
  exact ⟨_,e,f _ p,k,_,g, fun z hz =>
    let ⟨e,p,k⟩ := h z hz; ⟨e,f _ p,k⟩⟩

lemma proj_guards (plan : Plan U t) (hy : s.Eval r y) (ky : s.Guards W.c t y)
    (l : List s.R) (eq : x = y + l.sum)
    (h : ∀ z ∈ l, s.Eval r z ∧ ∃ V q, Plan V q ∧ Disjoint V U ∧ s.Guards W.c q z) :
    s.proj W U ((s.yard r).value x) = (s.yard r).value y := by
  subst x
  have hl : s.Eval r l.sum ∧ s.proj W U ((s.yard r).value l.sum) = 0 := by
    induction l with
    | nil => exact ⟨(s.yard _).eval_zero, by simp [Yard.val_zero]⟩
    | cons z l ih =>
      obtain ⟨⟨e,_,_,p,d,k⟩,h⟩ := List.forall_mem_cons.mp h
      obtain ⟨e',g⟩ := ih h
      rw [List.sum_cons]
      refine ⟨e.add e',?_⟩
      rw [e.val_add e', map_add,g,add_zero]
      exact (s.grains W).kills plan.cell p.cell d (k.band_mem W p e)
  rw [hy.val_add hl.1, map_add, hl.2, add_zero]
  exact (s.grains W).fixes plan.cell (ky.band_mem W plan hy)

lemma Captures.projection {P : s.R → Prop} (hx : s.Eval r x) (cp : s.Captures W.c x P)
    (plan : Plan U t) :
    ∃ y, s.Eval r y ∧ P y ∧ s.Keeps W.c W.o t y ∧
      s.proj W U ((s.yard r).value x) = (s.yard r).value y := by
  obtain ⟨y,e,p,k,l,g,h⟩ := cp.pieces W hx plan
  refine ⟨_,e,p,k,proj_guards W plan e k.guards l g fun z hz => ?_⟩
  obtain ⟨e,_,_,_,p,d,k⟩ := h z hz
  exact ⟨e,_,_,p,d,k.guards⟩

lemma norm_proj (h : IsCell U) (a : s.D r) : ‖s.proj W U a‖ ≤ ‖a‖ := by
  obtain ⟨t,plan⟩ := exists_plan h
  obtain ⟨x,hx,rfl⟩ := (s.yard _).exists_eval a
  refine exp_test (norm_nonneg _) fun b hb => ?_
  obtain ⟨y,_,ty,_,e⟩ := ((Eval.tap hx hb).capture_here W).projection W hx plan
  rw [e]; exact ty.norm_le

lemma joint {r' : S.Site} (W' : Window r' E) (eq : W'.c = W.c)
    (plan : Plan U t) (hx : s.Eval r x) (hx' : s.Eval r' x) :
    ∃ y, s.Guards W.c t y ∧
      (s.Eval r y ∧ s.proj W U ((s.yard r).value x) = (s.yard r).value y) ∧
      (s.Eval r' y ∧ s.proj W' U ((s.yard r').value x) = (s.yard r').value y) := by
  have c := hx'.capture_here W'
  rw [eq] at c
  obtain ⟨y,e,e',k,l,g,h⟩ := c.pieces W hx plan
  refine ⟨_,k.guards,⟨e,proj_guards W plan e k.guards l g fun z hz => ?_⟩,
    e',proj_guards W' plan e' (eq.symm ▸ k.guards) l g fun z hz => ?_⟩
  · obtain ⟨e,_,_,_,p,d,k⟩ := h z hz
    exact ⟨e,_,_,p,d,k.guards⟩
  · obtain ⟨_,e,_,_,p,d,k⟩ := h z hz
    exact ⟨e,_,_,p,d,eq.symm ▸ k.guards⟩

lemma tap_proj (h : IsCell U) (hx : s.Eval r x)
    {o : E} {b d : ℝ} (src : s.Tapped (flat (W.c o) b) x)
    (dom : ∀ q ∈ U, d + ⟪W.o-o,q⟫ ≤ b) :
    ‖s.proj W U ((s.yard r).value x)‖ ≤ Real.exp (-d) := by
  cases W with
  | mk c z hc e =>
    subst r
    obtain ⟨t,plan⟩ := exists_plan h
    obtain ⟨y,e,p,k,g⟩ := src.capture.projection ⟨c,z,hc,rfl⟩ hx plan
    rw [g]; exact k.guards.move hc plan p e dom
