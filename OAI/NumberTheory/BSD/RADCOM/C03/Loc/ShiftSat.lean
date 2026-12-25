/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineSat
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict

/-!
# Shift on rational cuts and arrows

Saturation, degree, intervals, poles.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable
  {W : Coh} [W.Strict]
  (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut} {g : W.G.Arr}

@[wt]
theorem Reg.shift (h : W.Reg A X) : W.Reg (v.shift t A) X := (v.isLine t).reg h

theorem Place.reg_shift : W.Reg (v.shift t A) X ↔ W.Reg A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

namespace Place

theorem pre_shift (x : W.Reg A X) : W.pre (v.shift t A) X = v.shift t (W.pre A X) :=
  (v.isLine t).pre_mul x

theorem post_shift (x : W.Reg A X) : W.post (v.shift t A) X = v.shift t (W.post A X) :=
  (v.isLine t).post_mul x

theorem deg_shift (x : W.Reg A X) : W.deg (v.shift t A) X = W.deg A X + v.weight * t * len X := by
  rw [shift, (v.isLine t).deg_mul x, v.d_line]

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
