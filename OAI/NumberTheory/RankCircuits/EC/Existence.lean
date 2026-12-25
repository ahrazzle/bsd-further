/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.BuildEnv
public import OAI.NumberTheory.RankCircuits.EC.Standard

/-!
# Matching a short input with an environment

The rank test supplies a nonempty family on the given curve.
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Independent points on a short equation yield an environment with those
same coefficients and the given number of generators. -/
theorem exists_env_of_independent {a b : ℤ} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {r : ℕ} (hr : 0 < r) (P : Fin r → Points a b ℚ) (hP : LinearIndependent ℤ P) :
    ∃ E : Env, E.a = a ∧ E.b = b ∧ E.r = r := by
  obtain ⟨T,h⟩ := exists_fits hd
  let M := h.model
  let D := standard.curve (F:=ℚ) (smooth_char_zero hd)
  let i := algebraMap ℚ ℂ
  let s := (D.map M.curve i).comp (Steps.combine P)
  have inj : Function.Injective s :=
    (D.map_injective ..).comp (Steps.injective hP)
  have rat x : M.Rational (s x) := by
    intro g
    unfold s
    rw [AddMonoidHom.comp_apply]
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,← M.curve_x,D.x_map M.curve]
      exact map_ratCast ..
    · rw [Model.curve_y,M.auto_y,← M.curve_y,D.y_map M.curve]
      exact map_ratCast ..
  exact Model.env hr inj rat

end OAI.NumberTheory.RankCircuits.EC
