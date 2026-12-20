/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Typed
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular

/-! # Restricting wall laws to subdomains -/

public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {D E : WallDom}

variable {T : Tower} {C : Sheet} {J : Type}
variable {P Q : HMat ℕ → Prop}

namespace WallRep

variable {W W' : WallRep C J} {f : HMat ℕ → C.Arr}

theorem Laws.restrict (L : W.Laws E) (h : D ≤ E) : W.Laws D where
  on hv hp := L.on (h.valid hv) (h.step hp)
  zero hv hp := L.zero (h.valid hv) (h.step hp)
  add hv hp hq := L.add (h.valid hv) (h.step hp) (h.step hq)
  comm hv hp hq := L.comm (h.valid hv) (h.step hp) (h.step hq)

theorem Lex.restrict (L : W.Lex E) (h : D ≤ E) : W.Lex D :=
  fun _ _ _ hv hp hq => L (h.valid hv) (h.step hp) (h.step hq)

variable {m : MarkMap T C}

theorem MarkLaws.restrict (L : W.MarkLaws (T := T) E Q m) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    W.MarkLaws (T := T) D P m where
  on hv hp := L.on (h.valid hv) (g hp)
  one hv := L.one (h.valid hv)
  add hv hp := L.add (h.valid hv) (g hp)
  mul hv hp hq := L.mul (h.valid hv) (g hp) (g hq)
  comm hv hp hu hq := L.comm (h.valid hv) (g hp) hu (h.step hq)

theorem MarkLinear.restrict [C.Linear KB] (L : W.MarkLinear (T := T) E m) (h : D ≤ E) :
    W.MarkLinear (T := T) D m :=
  fun _ hv => L (h.valid hv)

theorem MarkCover.restrict (L : W.MarkCover (T := T) E Q m) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    W.MarkCover (T := T) D P m :=
  fun _ _ _ _ hv hp => L (h.valid hv) (g hp)

end WallRep

namespace MarkMap

variable {m m' : MarkMap T C}

theorem Lex.restrict (L : Lex (T := T) m E Q) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    Lex (T := T) m D P :=
  fun _ _ _ _ hv hp => L (h.valid hv) (g hp)

end MarkMap

namespace WallRep

variable {W W' : WallRep C J} {f : HMat ℕ → C.Arr} {m : MarkMap T C}

variable {ℓ : C.LocLen} {A : HMat ℕ} {v : QRow ℕ}

variable {p : Wall J}

end WallRep

end OAI.NumberTheory.BSD.RADCOM
