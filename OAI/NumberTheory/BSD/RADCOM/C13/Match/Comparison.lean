/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Match.Plan
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Match

open Sheet Filter

section
variable {T : Tower} {m u : Finset ℕ} {Q D : HMat ℕ}

/-! ## Naturality with or without shift -/
namespace Plan

variable {C : Sheet} (P : Plan T m u D)

/-- Pair of arrows between comparisons, with span containment
asymptotically (eventually). -/
private structure Square (F G : Pen T C) (Q R : HMat ℕ) (a b : C.Arr) : Prop where
  left : a :ₒ F.obj Q ⟶ G.obj R
  right : b :ₒ F.obj (Q+D) ⟶ G.obj (R+D)
  map : ∀ᶠ n in atTop, (a ⊞ b).map (P.span F Q n).im ≤ (P.span G R n).im

variable {F G : Pen T C} (hf : F.MixedEx m u 0) (hg : G.MixedEx m u 0)
    (hq : Q ∈ mixedDom m u 0) {a : HMat ℕ → C.Arr}
include hf hg hq

private theorem square (ha : F.Hom G a) : P.Square F G Q Q (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) : B ∈ F.dom ∩ G.dom :=
    ⟨hf.mem hb, hg.mem hb⟩
  have hd := P.shift hq
  refine ⟨ha.on (mem hq), ha.on (mem hd), ?_⟩
  filter_upwards [P.lower hq] with n hn
  exact P.natural ha (mem hq) (mem hd) (mem hn)

private theorem square_shift {d} (hr : Q+d ∈ mixedDom m u 0)
    (ha : F.Hom (G.shift d) a) : P.Square F G Q (Q+d) (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) (hb' : B+d ∈ mixedDom m u 0) :
      B ∈ F.dom ∩ (G.shift d).dom :=
    ⟨hf.mem hb, by rw [hg.supp]; exact hb.1, hg.mem hb'⟩
  have hi := mem hq hr
  have hj := mem (P.shift hq) (by rw [add_right_comm]; exact P.shift hr)
  refine ⟨ha.on hi, by rw [add_right_comm]; exact ha.on hj, ?_⟩
  filter_upwards [P.lower hq, P.lower hr] with n hn hn'
  rw [← P.span_shift]
  exact P.natural ha hi hj (mem hn (by rw [sub_add_eq_add_sub]; exact hn'))

end Plan

/-! ## Relations specialize as relations -/
variable {W : Coh} {α I : Type}

namespace Input

variable {F : Pen T W.C} (hf : Input m u F) (P : Plan T m u D)
include hf

private theorem mixed (hq : Q ∈ F.dom) : Q ∈ mixedDom m u 0 := hf.dom.subset hq

private theorem bundle (hq : Q ∈ mixedDom m u 0) : W.Bundle (F.obj Q) :=
  hf.bun (hf.dom.symm.subset hq)

variable [W.Strict] [T.Laws] [Pen.Steps]

omit [W.Strict] in
private theorem gen : System m u F.gen (Length.loc W.G) := by
  have hm : F.gen.MixedEx m u 0 := ⟨hf.toEx.gen, hf.supp, hf.dom⟩
  have hl : F.gen.IsLocal (Length.loc W.G) := fun _ _ => trivial
  obtain ⟨c,hc⟩ := hf.rank
  exact ⟨hm, hl, c, fun _ ha => (hm.sqConcave hl).det hc (hm.mixed ha)⟩

private theorem red (v : W.Place) {h} (p : 0 ≤ h) :
    System m u (F.red v h) W.charge.loc where
  toMixedEx := ⟨hf.toEx.red v h hf.bun, hf.supp, hf.dom⟩
  loc := F.red_isLocal v p
  law := by
    obtain ⟨c,hc⟩ := hf.gen.law
    refine ⟨v.weight * h * c, fun A ha => ?_⟩
    have rank : W.r (F.obj A) = c * (A.restr m).det := hc ha
    change W.d (v.red h (F.obj A)) = _
    rw [v.d_red p (hf.bun ha), rank, ← mul_assoc]

private theorem spec (hq : Q ∈ mixedDom m u 0) (v : W.Place) {h} (p : 0 ≤ h) :
    ∀ᶠ n in atTop,
      v.spec h (F.obj Q ⊞ F.obj (Q+D)) (P.span F.gen Q n).im =
        (P.span (F.red v h) Q n).im := by
  filter_upwards [P.lower hq] with n hn
  have a := hf.bundle hn
  have b := hf.bundle hq
  have c := hf.bundle (P.shift hq)
  have eta : W.η.arr (P.span F Q n) = P.span F.gen Q n := by
    unfold Plan.span
    rwₒ [W.η.arr_pairT]
    rfl
  have rho : v.redArr h (P.span F Q n) = P.span (F.red v h) Q n := by
    unfold Plan.span
    rwₒ [v.redArr_pair]
    rfl
  rw [← eta, ← rho]
  have mono : (v.redArr h (P.span F Q n)).Mono := by
    rw [rho]
    exact P.mono (hf.red v p) hn
  have ht := P.span_on F Q n
  have e := (a.dom_full v).spec_map_of_mono p (b.plus c) ht mono
  rwₒ [v.spec_full p a, Arr.map_full, Arr.map_full] at e
  exact e

private theorem approx (hq : Q ∈ mixedDom m u 0) (v : α → W.Place) :
    W.ApproxSpecIso v (F.obj Q) (F.obj (Q+D)) (fun n => (P.span F.gen Q n).im) where
  left := hf.bundle hq
  right := hf.bundle (P.shift hq)
  rk := P.same hf.gen hq
  host := Eventually.of_forall fun n => by
    refine ⟨(hf.bundle hq).plus (hf.bundle (P.shift hq)), ?_⟩
    rw [W.η.ob_plusT]
    have le := (P.span F.gen Q n).im_le_full
    rw [(P.span_on F.gen Q n).tgt] at le
    exact le
  length := P.length hf.gen hq
  fst := P.fst hf.gen hq
  snd := P.snd hf.gen hq
  red_fst k _ p := by
    refine (P.fst (hf.red (v k) p) hq).congr' ?_
    filter_upwards [hf.spec P hq (v k) p] with n e
    rw [e]
    rfl
  red_snd k _ p := by
    refine (P.snd (hf.red (v k) p) hq).congr' ?_
    filter_upwards [hf.spec P hq (v k) p] with n e
    rw [e]
    rfl

end Input

end

/-- Saturate the approximate graphs simultaneously over all valid base points. -/
public theorem comparison [Pen.Steps] : Service where
  compare := by
    classical
    intro T _ W _ α I m u D frame v hs p F hf
    obtain ⟨P⟩ := frame.plan T
    obtain ⟨e, he⟩ := hs.realize p (I := I × mixedDom m u 0)
      (fun i => (F i.1).obj i.2) (fun i => (F i.1).obj (i.2 + D))
      (fun i n => (P.span (F i.1).gen i.2 n).im)
      (fun i => (hf i.1).approx P i.2.2 v)
    let M i Q := if h : Q ∈ mixedDom m u 0 then e (i, ⟨Q, h⟩) else (0 : W.G.Ob).id
    have eq : e = fun i => M i.1 i.2 := by funext i; simp [M, i.2.2]
    rw [eq] at he
    refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
    · intro i Q hq
      exact he.specIso (i, ⟨Q, (hf i).mixed hq⟩)
    · intro i j f Q h hom ha hb
      have hq := (hf i).mixed h
      have sq := P.square (hf i).gen.toMixedEx (hf j).gen.toMixedEx hq hom
      exact he.natural (i, ⟨Q, hq⟩) (j, ⟨Q, hq⟩) ha hb sq.left sq.right sq.map
    · intro i j k h f Q hh hqa hom ha hb
      have hq := (hf i).mixed hqa
      have sq := P.square ((hf i).red (v k) hh).toMixedEx ((hf j).red (v k) hh).toMixedEx hq hom
      refine he.shadow_natural (i, ⟨Q, hq⟩) (j, ⟨Q, hq⟩) k hh ha hb sq.left sq.right ?_
      filter_upwards [sq.map, (hf i).spec P hq (v k) hh, (hf j).spec P hq (v k) hh] with n hn ei ej
      rw [ei, ej]
      exact hn
    · intro i j d f Q hqa hra hom ha hb
      have hq := (hf i).mixed hqa
      have hr := (hf j).mixed hra
      have sq := P.square_shift (hf i).gen.toMixedEx (hf j).gen.toMixedEx hq hr hom
      exact he.natural (i, ⟨Q, hq⟩) (j, ⟨Q + d, hr⟩) ha hb sq.left sq.right sq.map
    · intro i t X Q hq sub hx hp hp'
      obtain ⟨len, map⟩ := P.cuts (hf i).gen hq sub hx
      have hd := P.shift hq
      exact he.map (i, ⟨Q, (hf i).mixed (sub hq)⟩) hp hp'
        ⟨(hf i).bun (sub hq), hx.le hq⟩ ⟨(hf i).bun (sub hd), hx.le hd⟩ len map

end OAI.NumberTheory.BSD.RADCOM.C13.Match
