/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Runs
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Profile

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

/-- Measure the score on the active slot of a split. -/
def Grid.scoreAt [C.Length] (W : Grid T C) (S : ScoreTest) (L R : Slot k) : ℝ :=
  S.eval (W.after R) ((W.after R).massAt L)

namespace Couple

/-- Two markers of same grade. -/
structure Duo (T : Tower) where
  grade : HMat ℕ
  x : T.A
  y : T.A

/-- Valid pair of markers in shape. -/
structure Duo.Valid (D : Duo T) (s : Shape k) : Prop where
  allows : s.Allows D.grade
  left : D.x ∈ T.H D.grade
  right : D.y ∈ T.H D.grade

/-- A conditioning test: valid pair and prior width has positive empty capacity. -/
structure Duo.Fits (D : Duo T) (L : Slot k) : Prop extends D.Valid L.shape where
  pos : 0 < L.shape.cap ∅ (L.width - D.grade)

end Couple

namespace Grid

variable (W : Grid T C)

/-- Range cut at given target width, in empty sections. -/
def marked (s : Shape k) (A : HMat ℕ) (D : Duo T) : C.Cut :=
  ((W.sections s).mark ∅ D.grade (A - D.grade) D.x).im
    ⊔ ((W.sections s).mark ∅ D.grade (A - D.grade) D.y).im

/-- Its image in the anchor. -/
def markedCut (L : Slot k) (D : Duo T) : C.Cut := (W.evalAt L).map (W.marked L.shape L.width D)

/--
Piece of empty sections (whole system) passing the test in slot L,
after freezing a point Q of the second slot.
-/
def piece (L : Slot k) (s : Shape k) (A : HMat ℕ) (Q : Face) (D : Duo T) : C.Cut :=
  ((W.sections (L.shape + s)).res ∅ (L.anchor ∪ Q) (L.width + A)).comap
    ((W.freeze Q A).markedCut L D)

variable [C.Length]

/-- Marked length fraction in one slot, evaluated in anchor. -/
def fraction (L : Slot k) (D : Duo T) : ℝ := len (W.markedCut L D) / W.massAt L

/-- Piece length fraction, relative to total slot anchor length. -/
def portion (L R : Slot k) (D : Duo T) : ℝ :=
  len (W.piece L R.shape R.width R.anchor D) / W.massAt (L + R)

end Grid

namespace Couple

/-- Filtered mixture inequality for all split tests. -/
structure Mix [C.Length] (W W₁ W₂ : Grid T C) (L : Slot k) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a + b = 1
  response {U V} : L.Same (U + V) → W.response U V ≤ a * W₁.response U V + b * W₂.response U V
  score {U V}
    : L.Same (U + V)
      → ∀ {S : ScoreTest},
        S.Balanced U.shape → W.scoreAt S U V ≤ a * W₁.scoreAt S U V + b * W₂.scoreAt S U V

/-- Healthy family of pairs (grid, slot). -/
structure Healthy [C.Length] [C.Linear KB] (P : Grid T C → Slot k → Prop) (r : Round) (h : ℚ → ℝ)
    : Prop where
  runs {W L} : P W L → W.Runs L
  change {W L R} : P W L → L.Same R → P W R
  after {W L R} : P W (L + R) → P (W.after L) R
  atom {W} (a : AtomPair k) {t : ℚ} : 0 < t → P W (a.slot t) → W.dens (a.slot t) = h t
  piece {W L} (a : AtomPair k) {t : ℚ}
    : t ∈ r.tests → P W (L + a.slot t)
      → ∀ {D : Duo T},
        D.Fits L → |W.portion L (a.slot t) D - (W.after (a.slot t)).fraction L D * h t| ≤ r.err
  prod {W L} (a : AtomPair k) {t : ℚ}
    : t ∈ r.tests → P W (L + a.slot t)
      → |W.dens (L + a.slot t) - W.response L (a.slot t) * h t| ≤ r.err

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05
