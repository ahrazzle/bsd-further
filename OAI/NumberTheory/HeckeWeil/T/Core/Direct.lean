/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Words
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

variable {E K : Type} [NormedAddCommGroup E] [Field K] {C : Tariff K} {s : Finset E}
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Padded width used in the estimates at finite and infinite places. -/
def Tariff.pad (C : Tariff K) (s : Finset E) := width s + C.c + s.card * C.c

lemma Price.split (P : Price E C) (hs : s.Nonempty) : Split P.book s (width s + C.c) :=
  P.direct_book.split hs

lemma Price.fold_sharp (P : Price E C) (hs : s.Nonempty) : Fold P.book s (width s + C.c) :=
  (P.split hs).fold P.rules (add_nonneg (Width.nonneg _) C.c_nonneg)

lemma Price.fold (P : Price E C) (hs : s.Nonempty) : Fold P.book s (C.pad s) :=
  (P.fold_sharp hs).mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) C.c_nonneg))

end OAI.NumberTheory.HeckeWeil.T
