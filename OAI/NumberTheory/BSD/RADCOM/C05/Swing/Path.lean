/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Increasing chain of stages with a family of "named" terms. -/
structure Path where
  stage : ℕ → O.Stage
  mono : Monotone stage
  Named : O.Term → Prop
  r : O.Term → ℝ
  d : O.Term → Form v
  named_bot : Named ⊥
  named_top : Named ⊤
  named_piece S : Named (O.piece S)
  named_inf {U V} : Named U → Named V → Named (U ⊓ V)
  named_sup {U V} : Named U → Named V → Named (U ⊔ V)
  realize {U}
    : Named U
      → ∀ᶠ n in atTop,
        O.Fresh (stage n) U ∧ O.r (stage n) U = r U ∧ O.d (stage n) U = d U

namespace Path

variable {O} (P : O.Path)

/-- Reflection of finite tuples of bounded-degree terms. -/
def Reflects : Prop :=
  ∀ (l : ℕ) ⦃k : ℕ⦄ (F : Fin k → O.Term),
    (∀ j, P.Named (F j))
      → ∀ (C : ℝ) ⦃ε : ℝ⦄,
        0 < ε
          → ∀ᶠ n in atTop, ∀ i, P.stage n ≤ i →
            ∀ V : Fin l → O.Term, (∀ j, O.Fresh i (V j)) → (∀ j, ‖O.d i (V j)‖ ≤ C) →
            ∃ W : Fin l → O.Term, (∀ j, P.Named (W j)) ∧
              (∀ j, |P.r (W j) - O.r i (V j)| < ε) ∧
              (∀ j, ‖P.d (W j) - O.d i (V j)‖ < ε) ∧
              (∀ j b, |P.r (W j ⊓ W b) - O.r i (V j ⊓ V b)| < ε) ∧
              (∀ j a, |P.r (W j ⊓ F a) - O.r i (V j ⊓ F a)| < ε)

/-- The endpoint strike equalizes both payoffs on intervals of positive mass. -/
def score (X : Form v) (A C U : ℝ × Form v) : ℝ :=
  X.dot (U.2 - A.2) + -(X.dot ((C.1 - A.1)⁻¹ • (C.2 - A.2))) * (U.1 - A.1)

/-- Reflection only at the endpoint strike, with rational payoff thresholds. -/
def Sees (X : Form v) : Prop :=
  ∀ ⦃A C⦄, P.Named A → P.Named C → ∀ a : ℚ,
    ∀ᶠ n in atTop, ∀ i, P.stage n ≤ i →
      ∀ U, O.Fresh i U → A ≤ U → U ≤ C →
        a < score X (O.r i A, O.d i A) (O.r i C, O.d i C) (O.r i U, O.d i U) →
        ∃ W, P.Named W ∧ A ≤ W ∧ W ≤ C ∧
          a < score X (P.r A, P.d A) (P.r C, P.d C) (P.r W, P.d W)

theorem fresh {U} (h : P.Named U) : ∀ᶠ n in atTop, O.Fresh (P.stage n) U :=
  (P.realize h).mono (fun _ => And.left)

end Path

/-- Availability of generic paths. -/
def HasPaths : Prop :=
  ∀ (i : O.Stage) (s : Set O.Term),
    s.Countable → (∀ x ∈ s, O.Fresh i x)
      → ∀ Z : Set (Form v),
        Z.Countable
          → ∃ P : O.Path, P.stage 0 = i ∧ (∀ x ∈ s, P.Named x) ∧ P.Reflects ∧ ∀ X ∈ Z, P.Sees X

end OAI.NumberTheory.BSD.RADCOM.Orchard
