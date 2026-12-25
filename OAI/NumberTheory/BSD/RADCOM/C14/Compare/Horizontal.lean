/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Second
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.BeamService
public import OAI.NumberTheory.BSD.RADCOM.C15.Found
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Goal

/-!
# Surrogate literal step

Last obligation for comparison. Reduces to a purely horizontal
inclusion involving paired grids and brackets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Mix Filter LitMult

section
variable {W : Coh} [W.Zonal] {T : Tower} {a : ℕ}

def LitTest
    (M : Mix T W a) (c : ℚ) (x y z : Post a) (n : ℚ)
    (q : Nat.Primes)
    (h : ℝ) (R : Pairing T.E.dyadic q) (d : Coord)
    : Prop :=
  let v := W.place q
  let X := M.wing c x n
  let Y := M.wing c y (q.val * n)
  let G := M.wing c z n
  let A := v.bred h X.obj
  let B := v.bred h Y.obj
  let k := M.cmpCut v h c x y n d q.val
  k ≤ (A * B).full
    ∧ (Pairing.plain q R.labels).test h G X ⊛ B.full ⊓ R.test h G Y ⊛ A.full
      ≤ (v.bred h G.obj).full ⊛ k

def Horizontal (M : Mix T W a) : Prop :=
  ∀ (c : ℚ) {x y z : Post a},
    x.Apart y → z.Apart x → z.Apart y
      → ∀ {n : ℚ},
        1 ≤ n
          → ∀ {ρ : ℝ},
            0 < ρ → ρ ≤ 0.0001
              → ∀ᶠ q in cofinite, ∃ R : Pairing T.E.dyadic q, R.Correct ∧
                  ∀ d, LitTest M c x y z n q (ρ * logPrime q) R d

end

end OAI.NumberTheory.BSD.RADCOM.Compare
