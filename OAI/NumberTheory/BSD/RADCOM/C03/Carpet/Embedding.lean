/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Grid

/-!
# Embeddings

Operations respected by a carpet embedding. In the `Better` case,
`Standard` persists; combined with the conditioning theorem this gives
a convenient form ready for realization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P Q R : Carpet S} {A B C : S.Obj}

namespace Emb
variable (e : P.Emb Q)

include e in
lemma rk (A) : Q.rk A = P.rk A := by
  rw [Carpet.rk, ← e.top, e.len_cut]

lemma bot (A) : e.cut (⊥ : P.Cut A) = ⊥ := by
  rw [← len_eq_zero, len_cut, len_bot_eq]

lemma scales (A) : Scales (@e.cut A) 1 :=
  .of_sup (fun x => by rw [len_cut, mul_one]) e.sup

lemma inf (x y : P.Cut A) : e.cut (x ⊓ y) = e.cut x ⊓ e.cut y :=
  (e.scales A).inf x y

lemma dist_cut (x y : P.Cut A) : dist (e.cut x) (e.cut y) = dist x y := by
  rw [(e.scales A).dist_eq, mul_one]

lemma isometry (A) : Isometry (@e.cut A) :=
  Isometry.of_dist_eq e.dist_cut

lemma comap (f : S.Hom A B) (y) :
    e.cut (P.comap f y) = Q.comap f (e.cut y) :=
  (e.scales A).comap P (e.scales B) (e.top A) f f (e.map f) y

lemma graph (f : S.Hom A B) : e.cut (P.graph f) = Q.graph f := by
  rw [Carpet.graph, map, top]
  rfl

lemma left (A) (y : P.Cut B) :
    e.cut (P.left A y) = Q.left A (e.cut y) := by
  rw [Carpet.left, map, right]
  rfl

lemma box (x : P.Cut A) (y : P.Cut B) :
    e.cut (P.box x y) = Q.box (e.cut x) (e.cut y) := by
  rw [Carpet.box, inf, right, left]
  rfl

def refl (P : Carpet S) : P.Emb P where
  cut x := x
  top _ := rfl
  sup _ _ := rfl
  len_cut _ := rfl
  map _ _ := rfl
  right _ _ := rfl

namespace Better
variable {e} (h : e.Better)

include h

lemma integral {f : S.Hom A B} (hf : P.Integral f) : Q.Integral f where
  reg := by rw [← e.graph]; exact h.reg hf.reg
  le := by rw [← e.graph, h.total]; exact hf.le.trans (h.deg hf.reg)

lemma standard (hs : P.Standard) : Q.Standard where
  id _ := h.integral (hs.id ..)
  flip _ _ := h.integral (hs.flip ..)
  plusAssoc _ _ _ := h.integral (hs.plusAssoc ..)
  tailFlip _ _ _ := h.integral (hs.tailFlip ..)
  braid _ _ := h.integral (hs.braid ..)
  disLeft _ _ _ := h.integral (hs.disLeft ..)
  disRight _ _ _ := h.integral (hs.disRight ..)

end Better

end Emb

theorem extend_ready [Theory] {N} (h : P.Input N) (hs : P.Standard) :
    ∃ Q : Carpet S, Q.Input N ∧ Q.Ready ∧ Q.Upper ∧ ∃ e : P.Emb Q, e.Better := by
  obtain ⟨Q, hQ, hu, e, he⟩ := Theory.extend h
  exact ⟨Q, hQ, hQ.ready (he.standard hs), hu, e, he⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
