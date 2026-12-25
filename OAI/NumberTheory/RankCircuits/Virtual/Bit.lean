/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.InstallSensor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {K : Type} [Field K] {v : K →+* L}

lemma bit_band {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ i : Band, 2*ε ≤ i.a*d ∧ 2*d * Real.log ((2*i.a+i.b)/(i.a+i.b)) ≤ ε := by
  let a := 2*ε/d
  let b := a+2*d*a/ε
  have pa : 0 < a := by cash
  have ab : a < b := by cash
  refine ⟨⟨a,b,pa,ab⟩,show 2*ε ≤ a*d by cash, ?_⟩
  change 2*d * Real.log ((2*a+b)/(a+b)) ≤ ε
  have u := Real.log_le_sub_one_of_pos (show 0 < (2*a+b)/(a+b) by cash -zeta)
  have h : (b-a)*ε = 2*d*a := by dsimp only [b]; cash -zeta
  cash -zeta

abbrev bitWord (S : Scene) (L : Type) [NormedField L] {α : Type} (z : α → Bool) : Word S L α :=
  .leaf (fun j => if z j then 1 else 0)

def Quiet (F : Frame S) (d ε : ℝ) (T : Finset Band) {α : Type}
    (N : Word S L α → ℝ) (z : α → Bool) :=
  ∀ j ∈ T, N ((bitWord S L z).cut F (F.slab j) (F.slab_cell j)) ≤ exp (ε-d*j.a)

end OAI.NumberTheory.RankCircuits.Virtual
