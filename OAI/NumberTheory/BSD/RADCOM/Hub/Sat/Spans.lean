/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval

/-!
# Using interval presentations

If a family of *κ* bundles generates the rest by saturated prefix,
then quotient, up to isomorphism, and each has at most *κ* generic
cuts, then weight is at most *κ*.

Applied to a carpet realization, using its `Spans` property. Also
induction over bundle presentations in such realizations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Coh
variable (W : Coh)
variable {A K B : W.C.Ob} {i p : W.C.Arr}

lemma via_prefix (h : W.Bundle A)
    (hi : i :ₒ K ⟶ A) (mi : i.Mono) (si : W.Saturated A i.im) :
    ∃ x, W.Reg A x ∧ ∃ f, (f :ₒ W.pre A x ⟶ K) ∧ f.Iso := by
  let x := W.η.cut i.im
  have hx : W.Reg A x := h.reg si.le
  refine ⟨x,hx,(W.inc A x).into i, by wt,
    Arr.iso_into (by wt) mi (by wt) ?_⟩
  rw [inc, Ob.im_incl hx.sat_le]
  exact si.sat_eq rfl

lemma via_suffix (h : W.Bundle A) (b : W.Bundle B)
    (hp : p :ₒ A ⟶ B) (ep : p.Epi) :
    ∃ y, W.Reg A y ∧ ∃ f, (f :ₒ W.post A y ⟶ B) ∧ f.Iso := by
  let y := W.η.cut p.ker
  have s := b.saturated_ker hp
  have hy : W.Reg A y := h.reg s.le
  refine ⟨y,hy,p.outOf (W.proj A y), by wt,
    Arr.iso_outOf ep (by wt) (by wt) ?_⟩
  rw [proj, Ob.ker_proj hy.sat_le]
  exact (s.sat_eq rfl).symm

/-- Isomorphic to a suffix of a prefix. -/
@[expose] def IsInterval (A B : W.C.Ob) : Prop :=
  ∃ x y, W.Reg A x ∧ W.Reg (W.pre A x) y ∧
    ∃ f, (f :ₒ W.post (W.pre A x) y ⟶ B) ∧ f.Iso

lemma via_interval (h : W.Bundle A) (b : W.Bundle B)
    (hi : i :ₒ K ⟶ A) (mi : i.Mono) (si : W.Saturated A i.im)
    (hp : p :ₒ K ⟶ B) (ep : p.Epi) :
    W.IsInterval A B := by
  obtain ⟨x,hx,f,hf,h'f⟩ := W.via_prefix h hi mi si
  obtain ⟨y,hy,r⟩ := W.via_suffix hx.bundle_pre b (p := p ⊚ f) (by wt) (by wt)
  exact ⟨x,y,hx,hy,r⟩

open Cardinal hiding mk

@[expose] def cutSize (A : W.C.Ob) : Cardinal.{1} := #(Set.Iic (W.η.ob A).full)

lemma cutSize_mono (hi : i :ₒ K ⟶ A) (mi : i.Mono) :
    W.cutSize K ≤ W.cutSize A := by
  have hm := W.η.mono_arrT mi
  let f := W.η.arr i
  have hs : f.src = W.η.ob K := by simp [f,hi.src]
  have ht : f.tgt = W.η.ob A := by simp [f,hi.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.map x.val, f.map_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.map_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_epi (hp : p :ₒ A ⟶ B) (ep : p.Epi) :
    W.cutSize B ≤ W.cutSize A := by
  have hm := W.η.epi_arrT ep
  let f := W.η.arr p
  have hs : f.src = W.η.ob A := by simp [f,hp.src]
  have ht : f.tgt = W.η.ob B := by simp [f,hp.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.comap x.val, f.comap_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.comap_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_pre (A x) :
    W.cutSize (W.pre A x) ≤ W.cutSize A :=
  W.cutSize_mono (W.inc_on A x) (by wt)

lemma cutSize_reg (A) : #{x // W.Reg A x} ≤ W.cutSize A :=
  Cardinal.mk_subtype_mono (fun _ hx => hx.le)

lemma IsInterval.cutSize_le {W : Coh} {A B} (h : W.IsInterval A B) :
    W.cutSize B ≤ W.cutSize A := by
  obtain ⟨x,y,hx,hy,f,hf,h'f⟩ := h
  exact (W.cutSize_epi hf h'f.epi).trans <|
    (W.cutSize_epi (W.proj_on (W.pre A x) y) (by wt)).trans (W.cutSize_pre ..)

variable {k : Cardinal.{1}}

/-- Weight shortcut if isomorphism-class cover with bounded cut lattices. -/
lemma weight_of_iso {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (b : ∀ i, W.Bundle (g i))
    (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i f, (f :ₒ g i ⟶ B) ∧ f.Iso) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact (W.cutSize_epi hf h'f.epi).trans (cut i)
  bundle := by
    refine ⟨Set.range g, mk_range_le.trans size, Set.forall_mem_range.mpr b, ?_⟩
    intro B h
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact ⟨_,Set.mem_range_self i,f.inv, by wt,h'f.inv⟩

/-- Weight shortcut via interval cover. -/
lemma weight_of_intervals (hk : ℵ₀ ≤ k) {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i, W.IsInterval (g i) B) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,hi⟩ := cover _ h
    exact hi.cutSize_le.trans (cut i)
  bundle := by
    refine ⟨⋃ i, ⋃ x : {x // W.Reg (g i) x},
      Set.range (fun y : {y // W.Reg (W.pre (g i) x) y} => W.post (W.pre (g i) x) y),
      ?_, ?_, ?_⟩
    · have union {J : Type 1} (s : J → Set W.C.Ob) (a : #J ≤ k) (b : ∀ j, #(s j) ≤ k) :
          #(⋃ j, s j) ≤ k :=
        (mk_iUnion_le s).trans <| (mul_le_mul' a (ciSup_le' b)).trans (Cardinal.mul_eq_self hk).le
      apply union _ size
      intro i
      apply union _ ((W.cutSize_reg _).trans (cut i))
      intro x
      exact mk_range_le.trans <| (W.cutSize_reg _).trans <| (W.cutSize_pre ..).trans (cut i)
    · intro B h
      obtain ⟨i,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨x,y,rfl⟩ := Set.mem_iUnion.mp h
      exact y.property.bundle_post
    · intro B h
      obtain ⟨i,x,y,hx,hy,f,hf,h'f⟩ := cover _ h
      refine ⟨_, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,rfl⟩⟩,
        f.inv, by wt, h'f.inv⟩

end Coh

namespace Carpet.Realization

variable {S : Studio} {P : Carpet S} {W : Coh} (R : P.Realization W)

/-- Bundles at two rendering links of the same symbol are isomorphic,
compatibly with the comparison of generic fibers. -/
lemma alias_iso {a} (l m : R.Link a) :
    ∃ f, (f :ₒ R.bun l ⟶ R.bun m) ∧ f.Iso ∧ W.η.arr f = R.arr l m (S.id a) := by
  have eq (l m : R.Link a) :
      R.arr m l (S.id a) ⊚ R.arr l m (S.id a) = (R.ob l).id := by
    rw [← R.arr_comp, S.id_comp, R.arr_id]
  have hiso : (R.arr l m (S.id a)).Iso := by
    constructor
    · exact Arr.mono_of_left_inv ((eq l m).trans (by rw [(R.arr_on ..).src]))
    · exact Arr.epi_of_right_inv ((eq m l).trans (by rw [(R.arr_on ..).tgt]))
  have hid : P.Integral (S.id a) := by
    rw [← R.integral l l, R.arr_id, ← R.eta]
    exact ⟨R.bundle l, R.bundle l, by wt, _, by wt, W.η.arr_idT (R.bun l)⟩
  obtain ⟨f,hf,e⟩ := ((R.integral l m _).mpr hid).lift
  exact ⟨f,hf,(R.bundle l).iso hf (e.symm ▸ hiso) (by rw [R.d, R.d]),e⟩

variable {R}

universe u

lemma Spans.interval_of_cover (h : R.Spans)
    {I : Type u} (g : I → W.C.Ob)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, (f :ₒ R.bun l ⟶ g j) ∧ f.Iso)
    {B} (b : W.Bundle B) :
    ∃ j, W.IsInterval (g j) B := by
  obtain ⟨a,l,K,i,p,_,hi,mi,si,hp,ep⟩ := h b
  obtain ⟨m,j,f,hf,h'f⟩ := cover a
  obtain ⟨f',hf',h'f',_⟩ := R.alias_iso l m
  have hm : f ⊚ f' :ₒ R.bun l ⟶ g j := by wt
  have him : (f ⊚ f').Iso := by wt
  refine ⟨j, W.via_interval ((R.bundle l).of_iso hm him) b
    (i := (f ⊚ f') ⊚ i) (by wt) (by wt) ?_ hp ep⟩
  rw [Arr.im_comp]
  exact si.map_of_iso hm him

open Cardinal hiding mk

lemma Spans.weight (h : R.Spans) {k} (hk : ℵ₀ ≤ k)
    {I : Type 1} (g : I → W.C.Ob) (size : #I ≤ k)
    (cut : ∀ j, W.cutSize (g j) ≤ k)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, (f :ₒ R.bun l ⟶ g j) ∧ f.Iso) :
    W.Weight k :=
  W.weight_of_intervals hk g size cut (fun _ b => h.interval_of_cover g cover b)

end Carpet.Realization
end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM.Log

open Cardinal hiding mk
open Sheet

lemma card_expr {I : Type 1} {k : Cardinal.{1}} (hk : ℵ₀ ≤ k) (h : #I ≤ k) :
    #(Expr I) ≤ k := by
  -- Evaluate finitely branching trees: leaves are atoms, 0 or 1, and nodes are ⊞ or *.
  let β : I ⊕ Bool ⊕ Bool → Type :=
    Sum.elim (fun _ => Empty) (Sum.elim (fun _ => Empty) fun _ => Bool)
  have fin (a) : Finite (β a) := by rcases a with _ | _ | _ <;> (dsimp [β]; infer_instance)
  let f : (Σ a, β a → Expr I) → Expr I
    | ⟨.inl i, _⟩ => .atom i
    | ⟨.inr (.inl c), _⟩ => bif c then 1 else 0
    | ⟨.inr (.inr c), x⟩ => bif c then x false * x true else x false ⊞ x true
  have hf : Function.Surjective (WType.elim _ f) := by
    intro x
    induction x with
    | atom i => exact ⟨.mk (.inl i) Empty.elim, rfl⟩
    | zero => exact ⟨.mk (.inr (.inl false)) Empty.elim, rfl⟩
    | one => exact ⟨.mk (.inr (.inl true)) Empty.elim, rfl⟩
    | plus x y hx hy =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
      exact ⟨.mk (.inr (.inr false)) (Bool.rec a b), rfl⟩
    | mul x y hx hy =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
      exact ⟨.mk (.inr (.inr true)) (Bool.rec a b), rfl⟩
  refine (mk_le_of_surjective hf).trans
    ((WType.cardinalMk_le_max_aleph0_of_finite' (β := β)).trans ?_)
  refine max_le ?_ hk
  rw [lift_uzero, mk_sum]
  exact add_le_of_le hk (by simpa using h)
    ((lift_lt_aleph0.mpr (mk_lt_aleph0 (α := Bool ⊕ Bool))).le.trans hk)

end OAI.NumberTheory.BSD.RADCOM.Log
