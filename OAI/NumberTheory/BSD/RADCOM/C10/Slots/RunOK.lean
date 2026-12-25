/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ProgEval
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Slots

/-! Run requirement on cursor programs. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Prog.Eval

variable {s : Kit} {Ω : Samples} {g : Prog s Ω} {G : Sheet} [G.Tensor] [G.Length] {Φ : s.N.Map G}

def RunOK (E : g.Eval Φ) (S : Slots Φ) : Prop :=
  ∀ {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D] (a : D ↪ C) (y : Φ.Link),
    ∃ run : Run s (Ω.power C) (a : D → C) G.Cut,
      run.Law (S.read a y) (S.host C y).full ∧ run.Contains (g.stage a y.src) (E.atWord C y)

end OAI.NumberTheory.BSD.RADCOM.C10.Prog.Eval
