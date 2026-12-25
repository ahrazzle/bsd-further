/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Spec
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Regular
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Achieve
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Codes

/-!
# Approximate commutation service
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

public theorem comm
    {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
    [C.ProductLength] (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r)
    (rat : ℚ →+* (1 : C.Ob).End) (split : Split.EpiLift C) : ApproxComm C := by
  intro K _ _ _ left right ε he _
  let : Ready C := ⟨split, scale, ⟨rat⟩⟩
  let : Bi K := ⟨left, right⟩
  obtain ⟨g, rfl⟩ := Grid.exists_grid (K := K) he
  refine ⟨g.δ, g.hδ, ?_⟩
  intro L _ _
  obtain ⟨t⟩ : Nonempty (Tune g L) := Tune.exists_tune
  refine ⟨t.α, t.hα, ?_⟩
  intro X p k pos meas flat
  refine ⟨g.Tuple, inferInstance, g.inhabited_tuple, g.code, g.value, ?_⟩
  intro η hη
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ η = 25 * r :=
    ⟨η / 25, div_pos hη (by norm_num), (mul_div_cancel₀ _ (by norm_num)).symm⟩
  let M : Contest C t := ⟨X, pos, p, k, meas, flat⟩
  obtain ⟨I, _, G, W, S⟩ := M.input.solve hr
  obtain ⟨s⟩ := S
  obtain ⟨P⟩ := s.stock
  obtain ⟨T⟩ := Template.exists_template s
  exact ⟨
    T.spectator,
    T.H,
    T.test,
    T.rankSpectator,
    T.rankAux,
    T.reads P,
    T.low P hr.le,
    T.low_rev P hr.le
  ⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
