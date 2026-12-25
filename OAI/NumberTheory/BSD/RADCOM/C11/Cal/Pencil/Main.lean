/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Select
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Tests
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawTest
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Fit

/-!
# Pencil selection for Stage A

The trace is a positive test of the realified primary degree.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

variable
  {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {A : StageA C} {β : Beta} {K γ ε : ℝ}

private lemma reels (h : A.Valid β K γ ε) :
    Reels A ((A.raw.realLetter β).test (A.hTrace β)) where
  sound := by
    have law : (A.raw.realLetter β).MatrixLaw := h.raw.realLetter_law
    refine ⟨law.test (A.hTrace_nonneg β), fun f => ?_, fun a => ?_⟩
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).B f
    · refine law.integral (A.hTrace_nonneg β) fun p => ?_
      rw [Quat.realLetter_probe]
      exact (h.integral.letter _).σ a
  reg _ := Iff.rfl
  trace Y hy :=
    (((A.primary_fin β Y).mpr hy).adm_of_bot h.good.deg_bot).fd_test (A.hTrace β)
      |>.trans (h.tr_eq hy)

public theorem exists_mixed [C11EC.CodeFacts] (K γ : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ)
    : ∃ (K' : ℝ) (N : ℕ),
      1 ≤ K'
        ∧ ∀ {C : Sheet} [C.Ab] [C.Linear KB] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
            [C.Biexact] [C.ProductLength] [C.Compatible KB] {A : StageA C} {β : Beta} {ε},
          0 ≤ ε → A.Valid β K γ ε
            → ∃ m : Mixed A,
              m.Valid ∧ (N ≤ A.n → m.Bounds K' (γ / 2) (K' * (ε + 1 / Real.sqrt A.n))) := by
  obtain ⟨K', N, hK', hp⟩ := prices hK hγ
  refine ⟨K', N, hK.trans hK', ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hε hA
  exact exists_bounds hK' hp hε hA (reels hA) (cover hA)

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
