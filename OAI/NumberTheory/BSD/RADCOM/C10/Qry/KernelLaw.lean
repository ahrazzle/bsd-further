/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

/-- Individual queries on `I`, indexed by K. -/
structure Solo (I K : Type) where
  ind : K → Ind I
  ink : K ↪ ℕ

namespace Solo

variable {I K : Type} [Fintype I] [Fintype K] (B : Solo I K)

/-- Individual-only atom. -/
@[instance_reducible]
def atom : Atom I := .ofInd B.ind B.ink 0

def asks : QMat I K := B.atom.asks

/-- Effective residual. -/
def res (a : ℕ) (X : HMat I) : HMat K := HMat.diag (fun k => (B.ind k).b / a) - X.pull B.asks

/-- Cross residual of pin list and individual queries. -/
def cross (R : Pins I) (X : HMat I) : QMat R.J K := -(R.mat.adj * X.mat * B.asks)

/-- Joint query section term. -/
def «section» (s : Kit) (P : Pins I) : Term s P (s.tray B.atom) :=
  (Term.atom s P B.atom).map _ (s.tray B.atom).id

end Solo

end OAI.NumberTheory.BSD.RADCOM.C10
