/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frost.Ceiling
public import OAI.NumberTheory.RankCircuits.Frost.Shard
public import OAI.NumberTheory.RankCircuits.Rectangle.Capacity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
open Flow (Deck)

variable {L : Type} {k : Kit K}

abbrev Rod (K : Type) [Field K] [NumberField K] (L : Type) := L → 𝓞 K

def Fits (k : Kit K) (w : ℝ) (a : Rod K L) : Prop := ∀ i, |(k.coord L a i : ℝ)| ≤ exp w

variable {u : ℝ} [Fintype L] [Grading P]

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)

lemma trim_cap {f : α → Rod K L} (h : Trim k u f) (hu : 0 ≤ u) (x : Desk P α) :
    x.H f ≤ C * (u+2) := by
  have hs : Tin.Small (k.coord L).toAddMonoidHom (exp u) (Deck.mk x.ctx 0 f) := by
    intro a m
    obtain ⟨_,rfl⟩ := m
    apply h
  have t := hs.ent_le hu (k.coord L).injective
  rw [Deck.ent_mk] at t
  apply t.trans_eq
  simp [Arch, Embeddings.card,mul_comm]

end OAI.NumberTheory.RankCircuits.Frost
