/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.LEX.Coin

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits XCfg DeskTheory DeskTheory.Proof Wind

/-- A chart bounds the cold price of every record by its price before
passing to the output. For a normal of the sector, that price was zero. -/
lemma Typed.tint {α A ι : Type} [Fintype ι] {k : Sector ι} {E : Studio ι}
    {f : E.Ω → α} {g : α → A} {c : E.lex.Chart} {d : XStation E.C α}
    (h : Typed k (g ∘ f)) (j : c.Colors f d) :
    Hue E.a d k g := by
  have hue := h.every (j.uses.map g)
  intro p hp
  apply le_antisymm _ (solo_nonneg ..)
  refine (j.cold good_record).trans ?_
  rw [pull_record]
  exact (hue p hp).le

end OAI.NumberTheory.EllipticRank.ANG
