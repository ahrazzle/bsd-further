/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Probe
public import OAI.NumberTheory.RankCircuits.Place.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

abbrev blend (x a b : ℝ) := (1-x)*a + x*b

lemma mix_final {x a b c d : ℝ} :
    Mix x (finalTape (retarget t a b) z) (finalTape (retarget t c d) z)
      (finalTape (retarget t (blend x a c) (blend x b d)) z) := by
  unfold finalTape target
  simp only
  rw [show t.center + blend x b d = (1-x)*(t.center+b) + x*(t.center+d) by unfold blend; ring]
  exact .tap

variable {p : Nat.Primes}

lemma intV (v : FinEmb K p) : Integral v := finEmb_norm_le_one v

end OAI.NumberTheory.RankCircuits.Virtual
