/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Chart classes as states of a splitting tree

Also here the kernel exchange step used for reverse moves.

For separation we use an additive monoid of states: isometry
classes of frames in a single chart. The only application will
use a product over events of a spectral label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

variable {C : Sheet} {S : Shell C} {c : Chart S ℝ}

/-- Setup to ensure the state monoid has an identity. -/
structure FrameBasis (c : Chart S ℝ) where
  law : c.Law
  blank : S.F
  ok : S.Ok blank
  null : (S.η blank).full = ⊥

namespace FrameBasis

theorem exists_of_full [C.Ab] (law : c.Law) {q} (full : c.Full q)
    {A} (a : S.Ok A) : Nonempty (FrameBasis c) := by
  have i := full.incl (law.bot a)
  refine ⟨law,_,i.ok_src,?_⟩
  rw [← i.on.src]
  have m := (S.η A).mono_incl ⊥
  have e := m.comap_map le_rfl
  rw [Arr.map_full rfl, Ob.im_incl bot_le, Arr.comap_bot,m] at e
  exact e.symm

variable (g : FrameBasis c)

def isoSetoid : Setoid {A // S.Ok A} where
  r x y := ∃ f, c.Isom x y f
  iseqv := {
    refl := fun x => ⟨_,g.law.isom_id x.2⟩
    symm := fun ⟨_,h⟩ => ⟨_,h.inv g.law⟩
    trans := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,k.comp g.law h⟩
  }

def State := Quotient g.isoSetoid

open Classical in
def val (A : S.F) : g.State :=
  Quotient.mk _ (if a : S.Ok A then ⟨A,a⟩ else ⟨g.blank,g.ok⟩)

variable {A B D : S.F} {f k : C.Arr}

private theorem val_def (a : S.Ok A) :
    g.val A = Quotient.mk g.isoSetoid ⟨A,a⟩ := by
  rw [val, dite_eq_left a]

theorem val_eq (h : c.Isom A B f) : g.val A = g.val B := by
  rw [g.val_def h.ok_src,g.val_def h.ok_tgt]
  exact Quotient.sound ⟨_,h⟩

theorem isom (a : S.Ok A) (b : S.Ok B) (h : g.val A = g.val B) : ∃ f, c.Isom A B f := by
  rw [g.val_def a,g.val_def b] at h
  exact Quotient.exact h

theorem rep (x : g.State) : ∃ A, S.Ok A ∧ g.val A = x := by
  induction x using Quotient.inductionOn with
  | _ z => exact ⟨_,z.2,g.val_def z.2⟩

instance : Zero g.State := ⟨g.val g.blank⟩

instance : Add g.State where
  add := Quotient.map₂ (fun x y => ⟨_,S.ok_plus x.2 y.2⟩)
    (by rintro x x' ⟨_,h⟩ y y' ⟨_,k⟩; exact ⟨_,h.plus g.law k⟩)

theorem val_blank : g.val g.blank = 0 := rfl

theorem val_plus (a : S.Ok A) (b : S.Ok B) :
    g.val (S.plus A B) = g.val A + g.val B := by
  rw [g.val_def (S.ok_plus a b),g.val_def a,g.val_def b]
  rfl

lemma comm (x y : g.State) : x + y = y + x := by
  obtain ⟨_,a,rfl⟩ := g.rep x
  obtain ⟨_,b,rfl⟩ := g.rep y
  rw [← g.val_plus a b, ← g.val_plus b a]
  exact g.val_eq (g.law.isom_plusSwap a b)

lemma unit (x : g.State) : 0 + x = x := by
  obtain ⟨X,a,rfl⟩ := g.rep x
  rw [← g.val_blank, ← g.val_plus g.ok a]
  have e := (S.η g.blank).shortExact_inl_snd (S.η X)
  refine g.val_eq ⟨g.law.tight_snd g.ok a, ?_,e.epi⟩
  rw [Arr.Mono, ← e.eq, ← Arr.map_full (show _ = S.η g.blank from rfl),
    g.null, Arr.map_bot]

instance : AddCommMonoid g.State where
  add_comm := g.comm
  zero_add := g.unit
  add_zero x := (g.comm _ _).trans (g.unit x)
  add_assoc x y z := by
    obtain ⟨_,a,rfl⟩ := g.rep x
    obtain ⟨_,b,rfl⟩ := g.rep y
    obtain ⟨_,d,rfl⟩ := g.rep z
    rw [← g.val_plus a b, ← g.val_plus b d,
      ← g.val_plus (S.ok_plus a b) d, ← g.val_plus a (S.ok_plus b d)]
    exact g.val_eq (g.law.isom_plusAssoc a b d)
  nsmul := nsmulRec


instance : SplitRel g.State where
  Splits x y z :=
    ∃ A B D f k, c.Tight B A f ∧ c.Tight A D k ∧ ShortExact f k ∧
      g.val A = x ∧ g.val B = y ∧ g.val D = z
  trivial x y := by
    obtain ⟨_,a,rfl⟩ := g.rep x
    obtain ⟨_,b,rfl⟩ := g.rep y
    exact ⟨_,_,_,_,_, g.law.tight_inl a b, g.law.tight_snd a b,
      Ob.shortExact_inl_snd .., g.val_plus a b, rfl, rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,_,f,k,e,rfl,rfl,rfl⟩ ⟨_,_,_,_,_,f',k',e',rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_, f.plus g.law f', k.plus g.law k', e.plus e',
      g.val_plus f.ok_tgt f'.ok_tgt, g.val_plus f.ok_src f'.ok_src,
      g.val_plus k.ok_tgt k'.ok_tgt⟩

theorem splits (hf : c.Tight B A f) (hk : c.Tight A D k) (e : ShortExact f k) :
    Splits (g.val A) (g.val B) (g.val D) :=
  ⟨_,_,_,_,_,hf,hk,e,rfl,rfl,rfl⟩

/-- Realize an abstract tree of states by tight SES. -/
theorem tree {I : Type*} {F : I → S.F} (ok : ∀ i, S.Ok (F i))
    {t : Multiset I} {x} (h : GradesTo x (t.map (fun i => g.val (F i))))
    (a : S.Ok A) (e : g.val A = x) :
    c.Tree A (t.map F) := by
  refine h.induction_map (fun x t => ∀ A, S.Ok A → g.val A = x → c.Tree A (t.map F))
    ?_ ?_ ?_ A a e
  · intro A a e
    obtain ⟨_,i⟩ := g.isom a g.ok e
    rw [Multiset.map_zero]
    exact .isom i (.empty g.ok g.null)
  · intro j A a e
    obtain ⟨_,i⟩ := g.isom a (ok j) e
    rw [Multiset.map_singleton]
    exact .isom i (.single (ok j))
  · rintro _ _ _ _ _ ⟨_,_,_,_,_,f,k,s,rfl,rfl,rfl⟩ _ _ l r A a e
    obtain ⟨_,i⟩ := g.isom a f.ok_tgt e
    rw [Multiset.map_add]
    exact .isom i (.split f k s (l _ f.ok_src rfl) (r _ k.ok_tgt rfl))

end FrameBasis


/-! ### The kernel exchange step -/

structure RowSES (c : Chart S ℝ) (A B D : S.F) (i p : C.Arr) : Prop where
  first : c.Tight A B i
  last : c.Tight B D p
  exact : ShortExact i p

namespace RowSES
open Arr

variable {A B D X Y Z : S.F} {i p j r u : C.Arr}

theorem plus (h : RowSES c A B D i p) (hc : c.Law) (k : RowSES c X Y Z j r) :
    RowSES c (S.plus A X) (S.plus B Y) (S.plus D Z) (i ⊞ j) (p ⊞ r) :=
  ⟨h.first.plus hc k.first, h.last.plus hc k.last, h.exact.plus k.exact⟩

theorem splits (h : RowSES c A B D i p) (g : FrameBasis c) :
    Splits (g.val B) (g.val A) (g.val D) :=
  g.splits h.first h.last h.exact

private lemma deg (h : RowSES c A B D i p) (hc : c.Law) :
    c.d A + c.d D = c.d B := by
  rw [← h.first.deg_im_mono hc h.exact.mono, h.exact.eq,
    h.last.deg_ker_epi h.exact.epi, sub_add_cancel]

private lemma factor (hc : c.Law)
    (hi : c.Tight A B i) (m : i.Mono)
    (hj : c.Integral X B j) (le : j.im ≤ i.im) :
    ∃ v, c.Integral X A v ∧ i ⊚ v = j := by
  have e := Arr.comp_into m (hj.on.tgt.trans hi.on.tgt.symm) le
  refine ⟨_, (hi.integral_post hc m ((j.tgt_into i).trans hi.on.src)).mp ?_, e⟩
  rwa [e]

-- Verify tightness when degrees add up AND the subobject embeds tightly further.
private lemma recognize (hc : c.Law)
    (hi : c.Integral A B i) (hp : c.Integral B D p) (e : ShortExact i p)
    (d : c.d A + c.d D = c.d B)
    (hj : c.Integral B X j)
    (hr : c.Tight A X r) (m : r.Mono) (sq : j ⊚ i = r) :
    RowSES c A B D i p := by
  have mid := hi.on.tgt.trans hj.on.src.symm
  have l := hj.deg_map hc (hi.im hc)
  have disj : i.im ⊓ j.ker = ⊥ := by
    change i.map i.src.full ⊓ j.ker = ⊥
    rw [← map_inf_comap i i.src.full j.ker]
    rw [← ker_comp mid, sq, m.ker, inf_bot_eq, map_bot]
  rw [disj,
      hc.deg_bot hj.ok_src, zero_add,
      show j.map i.im = r.im by rw [← im_comp, sq], hr.deg_im_mono hc m] at l
  refine ⟨hi.tight_mono hc e.mono l, hp.tight_epi hc e.epi ?_, e⟩
  rw [← e.eq,← d]
  exact add_le_add_left l _


/-- If p and r are tight epis to the same target, and r lifts along p,
then the induced sequence
`ker r → ker p ⊕ Y → B`
is tight. Projection to Y will help certify tightness. -/
theorem exchange (h : RowSES c A B D i p) (g : FrameBasis c)
    (k : RowSES c X Y D j r)
    (lift : c.Integral Y B u) (sq : p ⊚ u = r) :
    Splits (g.val A + g.val Y) (g.val X) (g.val B) := by
  have hc := g.law
  obtain ⟨v,hv,ev⟩ := factor hc h.first h.exact.mono
    (((lift.neg hc).comp hc k.first.toIntegral)) (by
      rw [h.exact.eq]
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_im.mp hx
      refine mem_ker.mpr ⟨?_, ?_⟩
      · rw [h.last.on.src, comp_apply, Arr.neg_apply]
        apply Cut.neg_mem
        rw [← lift.on.tgt]
        exact u.apply_mem _
      · rw [comp_apply, Arr.neg_apply, map_neg, ← comp_apply, sq,
          k.exact.toExact.apply_apply, neg_zero])
  have a := h.first.ok_src
  have y := lift.ok_src
  rw [← g.val_plus a y]
  refine splits (recognize hc (hv.pair hc k.first.toIntegral)
    (h.first.toIntegral.copair hc lift) ?_ ?_
    (hc.integral_snd a y) k.first k.exact.mono ?_) g
  · have a₁ := h.first.on
    have a₂ := lift.on
    have a₃ := k.first.on
    have a₄ := hv.on
    have s := a₄.src.trans a₃.src.symm
    have t := a₁.tgt.trans a₂.tgt.symm
    have rel (x : C.El) : i (v x) = -u (j x) := congr_apply ev x
    refine ⟨Exact.of_el (by wt) ?_ ?_, ?_, ?_⟩
    · intro x _
      rw [pair_apply s, copair_zip (by wt) (by wt) t, rel, neg_add_cancel]
    · intro z hz hz'
      -- The second coordinate lies in ker r. Injectivity of i fixes the first.
      rw [src_copair] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip hz
      rw [copair_zip rfl rfl t] at hz'
      have e : i x = -u y := eq_neg_of_add_eq_zero_left hz'
      have zero : r y = 0 := by
        rw [← sq, comp_apply, ← neg_eq_iff_eq_neg.mpr e, map_neg,
          h.exact.toExact.apply_apply, neg_zero]
      obtain ⟨w, hw, rfl⟩ := k.exact.toExact.lift (by rwa [k.last.on.src, ← a₂.src]) zero
      have vx := h.exact.mono.inj (x := v w) (by wt) hx ((rel w).trans e.symm)
      exact ⟨w, by rwa [src_pair, s], by rw [pair_apply s, vx, a₄.tgt, a₃.tgt, a₁.src, a₂.src]⟩
    · have e : ((S.η A).snd (S.η Y) ⊚ v.pair j).Mono := by
        rw [snd_comp_pair a₄.tgt a₃.tgt s]
        exact k.exact.mono
      exact e.of_comp
    · apply epi_iff.mpr
      intro z hz
      rw [tgt_copair] at hz
      -- Lift p z through r first. The difference then lies in the image of i.
      obtain ⟨y, _, ey⟩ := k.exact.epi.surj (y := p z) (by
        rw [k.last.on.tgt, ← h.last.on.tgt]
        exact p.apply_mem _)
      have diff : p (z - u y) = 0 := by rw [map_sub, ← comp_apply, sq, ey, sub_self]
      obtain ⟨x, hx, ex⟩ := h.exact.toExact.lift
        (by rw [← h.exact.mid]; exact Cut.sub_mem _ hz (by wt)) diff
      refine ⟨i.src.zip u.src x y, by rw [src_copair]; exact Ob.zip_mem .., ?_⟩
      rw [copair_zip rfl rfl t, ex, sub_add_cancel]
  · rw [hc.d_plus a y]
    linarith [h.deg hc,k.deg hc]
  · exact snd_comp_pair hv.on.tgt k.first.on.tgt (hv.on.src.trans k.first.on.src.symm)


private lemma extend [C.Ab] (hc : c.Law) {q} (full : c.Full q)
    (hp : c.Tight B D p) (m : p.Epi) : ∃ A i, RowSES c A B D i p := by
  exact ⟨_, _, full.incl (hp.ker hc), hp, by
    refine ⟨⟨by rw [Ob.tgt_incl, hp.on.src], ?_⟩, Ob.mono_incl .., m⟩
    exact Ob.im_incl (by rw [← hp.on.src]; exact p.ker_le_full)⟩

private lemma ker_row (hc : c.Law)
    (h : RowSES c A B D i p) (k : RowSES c X D Y j r)
    (l : RowSES c Z B Y u (r ⊚ p)) :
    ∃ v w, RowSES c A Z X v w := by
  have ie := h.exact
  have je := k.exact
  have ue := l.exact
  have pm := h.last.on.tgt.trans k.last.on.src.symm
  obtain ⟨v, hv, ev⟩ := factor hc l.first ue.mono h.first.toIntegral (by
    rw [ie.eq, ue.eq]
    exact ker_le_ker_comp ..)
  obtain ⟨w,hw,ew⟩ := factor hc k.first je.mono
    (h.last.toIntegral.comp hc l.first.toIntegral) (by
      rw [je.eq, im_comp, ue.eq, ker_comp pm, map_comap]
      exact inf_le_right)
  refine ⟨_,_,recognize hc hv hw ?_ ?_ l.first.toIntegral h.first ie.mono ev⟩
  · have up := l.first.on.tgt.trans h.last.on.src.symm
    have wj := hw.on.tgt.trans k.first.on.src.symm
    have mid := hv.on.tgt.trans hw.on.src.symm
    have vu := hv.on.tgt.trans l.first.on.src.symm
    refine ⟨⟨mid, ?_⟩, ?_, ?_⟩
    · apply (ue.mono.map_inj (by rw [← vu]; exact v.im_le_full)
        (by rw [← vu, mid]; exact w.ker_le_full)).mp
      rw [← im_comp, ev, ie.eq, ← je.mono.ker_comp wj, ew, ker_comp up,
        map_comap, ue.eq, inf_eq_right.mpr (ker_le_ker_comp ..)]
    · exact Mono.of_comp (g := u) (by rw [ev]; exact ie.mono)
    · rw [Epi, ← je.mono.map_inj (by rw [← wj]; exact w.im_le_full) (by rw [wj]),
        ← im_comp, ew, im_comp, ue.eq,
        ker_comp pm, map_comap, ie.epi.im, pm, inf_eq_right.mpr r.ker_le_full,
        map_full wj.symm, je.eq]
  · linarith [h.deg hc,k.deg hc,l.deg hc]

theorem compose [C.Ab] (h : RowSES c A B D i p) (g : FrameBasis c)
    {q} (full : c.Full q) (k : RowSES c X D Y j r) :
    ∃ Z u, RowSES c Z B Y u (r ⊚ p) ∧ Splits (g.val Z) (g.val A) (g.val X) := by

  obtain ⟨Z,u,l⟩ := extend g.law full
    (k.last.comp_epi g.law h.last h.exact.epi)
    (k.exact.epi.comp h.exact.epi (h.last.on.tgt.trans k.last.on.src.symm))
  obtain ⟨_,_,d⟩ := ker_row g.law h k l
  exact ⟨_,_,l,d.splits g⟩

end RowSES
end OAI.NumberTheory.BSD.RADCOM.C11
