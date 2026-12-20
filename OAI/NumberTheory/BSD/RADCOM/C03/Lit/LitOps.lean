/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Approx

/-! # Literal integrality, rationality, costs -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Lit
open Sheet Budget Mold Mold.Mat OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {g : Ground} (L : W.Lit g)
variable {X Y : Mold} {A : X.Mat Y} {d e : Bill}

lemma d_obj (hx : X.Good g) : W.d (L.obj X) = 0 :=
  (L.neutral hx).eq

lemma integral_zero (ha : A.Good g) (hp : Pays 0 (entries A)) :
    W.Integral (L.obj X) (L.obj Y) (L.map A) := by
  simpa using L.integral ha Bill.over_zero hp

lemma isom_zero (ha : A.Good g) (hp : Pays 0 (entries A)) (i : (L.map A).Iso) :
    W.Isom (L.obj X) (L.obj Y) (L.map A) :=
  (L.integral_zero ha hp).isom i (by rw [L.d_obj ha.src, L.d_obj ha.tgt])

variable [W.Strict]

lemma rational (ha : A.Global g) : W.Rational (L.obj X) (L.obj Y) (L.map A) := by
  obtain ⟨d,hd,-,hp⟩ := ha.bounded.exists_over g
  exact (L.integral ha.toGood hd hp).rational.change_right (L.comm_mul hd (L.bundle ha.tgt))

lemma reg_im (ha : A.Global g) : W.Reg (L.obj Y) (L.map A).im :=
  (L.rational ha).reg_im

lemma cost (ha : A.Good g) (hd : d.Over g) (hp : Pays d (entries A)) :
    -W.deg (L.obj X) (L.map A).ker - W.deg (L.obj Y) (L.map A).im ≤ d.deg * len (L.map A) := by
  have i := L.integral ha hd hp
  have h := i.rational.deg_ker_im
  rw [L.d_obj ha.src, (L.isLine hd).deg_mul (L.reg_im (ha.global hp)),
    L.d_line hd, i.pole_zero, Arr.len_im] at h
  linarith only [h]

variable {x : ℕ → KB}

lemma integral_num (hd : d.Over g) (hx : Based g (scalar x)) (hp : Pays d (scalar x)) :
    W.Integral 1 (L.line d) (L.map (num x)) := by
  simpa using L.integral (good_num.mpr hx) hd (by simpa)

lemma all_integral (L : W.Lit ⊤) (ha : A.Global ⊤) (hp : Pays d (entries A)) :
    W.Integral (L.obj X) (L.line d * L.obj Y) (L.map A) :=
  L.integral ha.toGood (by simp) hp

end OAI.NumberTheory.BSD.RADCOM.Coh.Lit
