/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_side]
  sq_nonneg abs_nonneg add_nonneg mul_nonneg div_nonneg pow_nonneg le_max_of_le_left
  le_max_of_le_right zero_lt_one add_pos add_pos_of_pos_of_nonneg add_pos_of_nonneg_of_pos mul_pos
  div_pos pow_pos ne_of_gt le_refl
attribute [rich_side low] le_of_lt

attribute [rich_side] Nat.ofNat_pos Nat.cast_nonneg

namespace RichRules

variable {G : Scale} {a b : G.R}

attribute [rich_side] ne_of_lt le_min
