/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy Set OAI.NumberTheory.HeckeWeil.AR

/-- Scalar cell identities. `rational` guards the variance identity. -/
structure CellLaw
    {L₁ L₂ L : Type*} [RankLat L₁] [RankLat L₂] [RankLat L]
    (d₁ : Deg L₁ ℝ) (d₂ : Deg L₂ ℝ) (d : Deg L ℝ) (X₁ Y₁ : L₁) (X₂ Y₂ : L₂) (X Y : L)
    (rational : Prop)
    : Prop where
  reg_lo : d.Reg X
  reg_hi : d.Reg Y
  deg
    : d.deg Y - d.deg X
      = (len Y₂ - len X₂) * (d₁.deg Y₁ - d₁.deg X₁) + (len Y₁ - len X₁) * (d₂.deg Y₂ - d₂.deg X₂)
  variance [Fact (X₁ ≤ Y₁)] [Fact (X₂ ≤ Y₂)] [Fact (X ≤ Y)] (h : rational)
    : (d.interval X Y).variance
      = ((len Y₂ - len X₂ : ℝ) : EReal) * (d₁.interval X₁ Y₁).variance
        + ((len Y₁ - len X₁ : ℝ) : EReal) * (d₂.interval X₂ Y₂).variance

end OAI.NumberTheory.BSD.RADCOM.C11
