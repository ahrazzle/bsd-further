/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.BC
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Kunneth
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Products

@[expose] public section
noncomputable section

/- Products are projective by the product polarizations. -/
namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space

variable {A : Type} [CommRing A]

instance Space.Projective.prod (X Y : Space A) [h : X.Projective] [k : Y.Projective]
    : (X.prod Y).Projective := by
  obtain ⟨L, hl⟩ := h.exists_polar
  obtain ⟨M, hm⟩ := k.exists_polar
  exact (Line.Polar.external hl hm).projective

instance Space.Projective.pi {ι : Type} [Finite ι] (F : ι → Space A) [h : ∀ i, (F i).Projective]
    : (Space.pi F).Projective := by
  cases nonempty_fintype ι
  choose L hl using fun i => (h i).exists_polar
  exact (Line.polar_pi L hl).projective

end OAI.NumberTheory.BSD.RADCOM.AG
