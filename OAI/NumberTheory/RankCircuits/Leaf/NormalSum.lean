/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue

/-! Two complementary Gaussian tails recover the second moment. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth

theorem htail_sum (σ a : ℝˢ) :
    htail σ a ^ 2 + htail σ (-a) ^ 2 = σ^2 + a^2 := by
  standardize; exact tail_sum ..

theorem rtail_sum {g : Scale} (σ a : g.R) :
    rtail σ a ^ 2 + rtail σ (-a) ^ 2 = σ^2 + a^2 := by
  have s : g.Mod σ.val := by rtrop
  have b : g.Mod a.val := by rtrop
  have n : g.Mod (-a.val) := by rtrop
  have h := congrArg g.res (htail_sum σ.val a.val)
  rw [Scale.res_add (by trop) (by trop), Scale.res_pow (by trop),
    Scale.res_pow (by trop),res_tail s b,res_tail s n,
    Scale.res_neg,Scale.res_add (by trop) (by trop),Scale.res_pow s,
    Scale.res_pow b] at h
  simpa using h

end OAI.NumberTheory.RankCircuits.Normal
