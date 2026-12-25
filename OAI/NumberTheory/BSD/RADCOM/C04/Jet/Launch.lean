/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Tuner
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Charts
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Prices
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Specifications for search on a first page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Find

variable {T : First} {E : Curve} {g : ℕ}

/-- Normalization of an initial page for search. -/
structure Page.Initial (p : Page T E (Fin g)) (W R : ℝ) (k : ℕ) : Prop where
  valid : p.Valid
  span (i) : p.span i = R
  rho : p.rho = W⁻¹
  field : T.K = E.packetField k
  pos : 0 < R
  width : 0 < W

lemma Page.Initial.sub {p : Page T E (Fin g)} {W R : ℝ} {k : ℕ}
    (h : p.Initial W R k) : E.packetField k ≤ T.big :=
  h.field.symm.le.trans T.le

end OAI.NumberTheory.BSD.RADCOM.Jet
