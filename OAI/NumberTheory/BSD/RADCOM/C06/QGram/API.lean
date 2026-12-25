/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Rows

public section

namespace OAI.NumberTheory.BSD.RADCOM.Eul
open scoped Quaternion
open QMat (unitRow)

class GramTheory : Prop where
  /-- Read out via any fresh compatible test. -/
  gram_single {J s P}
    : Tensorial J s P → Test J
      → ∀ {W : HMat ℕ},
        W.On s
          → ∀ {e : Edge},
            Disjoint s e.supp
              → ∀ {x y : QRow ℕ},
                x.RealRay (color e.a) s → y.RealRay (color e.b) s
                  → ((bra x (unitRow e.a) * bra y (unitRow e.b)) • P {e}) W
                    = -2 * (e.q * (gram s P W).rowPair x y).re
  /-- Read the quadratic form in a single color. -/
  gram_ux {J s P}
    : Tensorial J s P → Test J
      → ∀ {W : HMat ℕ}, W.On s
        → ∀ {x : QRow ℕ} {c}, x.RealRay c s → (ux x • P ∅) W = (gram s P W).quad x.adj
  /-- Positivity. -/
  gram_nonneg {J s P} : Tensorial J s P → Test J → ∀ {W : HMat ℕ}, PositiveAt s P W → 0 ≤ gram s P W
  /--
  Linking realizes the given quaternion factor on the left.
  The formula holds at **all** old-supported base widths as long as we have
  positivity somewhere.
  -/
  gram_link {J s P}
    : Tensorial J s P → Test J
      → ∀ {U},
        PositiveAt s P U
          → ∀ {W : HMat ℕ},
            W.On s
              → ∀ {e : Edge},
                Disjoint s e.supp
                  → ∀ {x : QRow ℕ},
                    x.RealRay (color e.a) s
                      → gram (s ∪ e.supp) (P.link e x) W = (gram s P W).push (e.matrix s x)

namespace Tensorial
export GramTheory (gram_single gram_ux gram_nonneg gram_link)
end Tensorial

end OAI.NumberTheory.BSD.RADCOM.Eul
