/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

private lemma unique_zero {d : ℤ} {a : E.Point F}
    (h : (0 : Line (E.X F)).HasDiv d a) : d = 0 ∧ a = 0 := by
  have eq q := (h.finrank_H q).symm.trans (zero.finrank_H q)
  by_contra hn
  have i := eq 0
  have j := eq 1
  simp [hq,h0,hn] at i j
  omega

variable {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F} (h : L.HasDiv d a)

include h

lemma unique (h' : L.HasDiv e b) : d = e ∧ a = b := by
  have hh := h.sub h'
  rw [sub_self] at hh
  obtain ⟨i, j⟩ := unique_zero hh
  exact ⟨sub_eq_zero.mp i, sub_eq_zero.mp j⟩

lemma pic_eq_iff {M : Line (E.X F)} (h' : M.HasDiv e b) :
    L.pic = M.pic ↔ d = e ∧ a = b :=
  ⟨fun p => unique (h.of_pic_eq p) h', by rintro ⟨rfl,rfl⟩; exact pic_eq h h'⟩

lemma pic_eq_zero_iff : L.pic = 0 ↔ d = 0 ∧ a = 0 := by
  simpa using pic_eq_iff h zero

lemma finite : Module.Finite F L.sects :=
  have := h.finite_H 0
  Module.Finite.equiv L.equivH0.symm

lemma finrank_sects : finrank F L.sects = h0 d a :=
  L.equivH0.finrank_eq.trans (h.finrank_H 0)

lemma finrank_pos (hd : 0 < d) : finrank F L.sects = d.toNat := by
  simp [finrank_sects h, h0, hd.ne']

lemma subsingleton_neg (hd : d < 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd.ne, Int.toNat_of_nonpos hd.le]

lemma subsingleton_ne (hd : d = 0) (ha : a ≠ 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd, ha]

end AG.Line.HasDiv
end OAI.NumberTheory.BSD.RADCOM
