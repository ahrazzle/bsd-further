/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Balanced
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Foundations
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law

/-!
# Paired grid samples and kernel comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open MeasureTheory Gauss

/-- A grid together with its ambient sheet. -/
structure GridSample (T : Tower) where
  C : Sheet
  [length : C.Length]
  [complete : C.Complete]
  [honest : C.HonestMeets]
  [ab : C.Ab]
  [linear : C.Linear KB]
  grid : Grid T C

attribute [instance]
  GridSample.length GridSample.complete GridSample.honest GridSample.ab GridSample.linear

variable {k : Kinds} {T : Tower} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Kernel comparison for shifted diagrams. -/
structure GridCompare
    (s : Shape k) (μ : Measure X) (ν : Measure Y) (g : X → HMat ℕ) (h : Y → HMat ℕ)
    (L : X → GridSample T) (R : Y → GridSample T)
    : Prop where
  lane (x) : (L x).grid.IsAllGrid s true 1
  right (y) : (R y).grid.IsGrid s true 1
  int_left {τ : ResTest} {A}
    : τ.Valid s.Node → s.Valid true A → Integrable (fun x => τ.len (L x).grid (A + g x)) μ
  int_right {τ : ResTest} {A}
    : τ.Valid s.Node → s.Valid true A → Integrable (fun y => τ.len (R y).grid (A + h y)) ν
  le {τ : ResTest} {A}
    : τ.Valid s.Node → s.Valid true A
      → avg μ (fun x => τ.len (L x).grid (A + g x)) ≤ avg ν (fun y => τ.len (R y).grid (A + h y))

end OAI.NumberTheory.BSD.RADCOM.C05
