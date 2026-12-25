/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR

variable
  {C : Sheet} [C.Linear KB] [C.Length]
  {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  (g : Grid V I Λ) (A : Atlas I Λ)

structure Grid.DFacts : Prop where
  law : (g.d A).Law
  reg_full : (g.d A).Reg V.full
  deg_full : (g.d A).deg V.full = ∑ i, len (g.lane.cut {i}) • A.cost i
  reg_lane (s) : (g.d A).Reg (g.lane.cut s)
  deg_lane (s : Set Λ) [Fintype s]
    : (g.d A).deg (g.lane.cut s) = ∑ i : s, len (g.lane.cut {i.1}) • A.cost i.1
  deg_singleton (i) : (g.d A).deg (g.lane.cut {i}) = len (g.lane.cut {i}) • A.cost i
  bound
    {Y} (hY : (g.d A).Reg Y)
    {X : (1 : Beta).Form I} (hX : 0 ≤ X)
    {r} (hr : ∀ i, X.dot (A.cost i) ≤ r)
    : X.dot ((g.d A).deg Y) ≤ len Y * r
  bound'
    {Y} (hY : (g.d A).Reg Y)
    {X : (1 : Beta).Form I} (hX : 0 ≤ X)
    {r} (hr : ∀ i, r ≤ X.dot (A.cost i))
    : X.dot ((g.d A).deg Y) + (V.rk - len Y) * r ≤ X.dot ((g.d A).deg V.full)
  shift
    (A' : Atlas I Λ)
    {Y} (hY : (g.d A).Reg Y)
    {s : Set Λ} (hs : Y ≤ g.lane.cut s)
    (hz : ∀ f, (g.zone f).arr.map Y ≤ Y) (hL : ∀ i ∈ s, ∀ j ∈ s, A'.L i - A.L i = A'.L j - A.L j)
    (D : (1 : Beta).Form I) (hD : ∀ i ∈ s, A'.cost i - A.cost i = D)
    : (g.d A').Reg Y ∧ (g.d A').deg Y = (g.d A).deg Y + len Y • D

end OAI.NumberTheory.BSD.RADCOM.C11
