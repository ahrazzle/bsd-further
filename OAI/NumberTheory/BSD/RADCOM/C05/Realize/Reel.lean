/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Grove
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Seed
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Photo

/-!
# Realization on a fixed instance

A film consists of lane and step diagrams at a photo,
with normalized lengths and a comparison of their averages.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet Energy Law

variable {v : Dims kindBlocks}

/-- A normalized tangent of a coordinate curve. -/
structure Tangent (k : Kinds) (r : Finset ℕ) (F : Face) (c : Bool) (x : QCol ℕ) : Prop where
  curve : (k.coord r).Curve F
  pin : k.Pin r c x
  ker : F.cost.mat * x = 0
  unit : (k.coord r).I.quad x = 1

/-- Test at projected vector. -/
def sample (P : ProbeCoords v) (c : Bool) (x : QCol ℕ) : Probe v := ⟨c, P.read c x⟩

section Film

variable {O : Orchard v} {n : ℕ} {T : Tower} {C : Sheet} [C.Length] [C.Linear KB]

/-- Properties of a lane grid, normalized. -/
structure Still (k : Kinds) (r : Finset ℕ) (g : HMat ℕ) (Z : Grid T C) : Prop where
  regular : Z.Regular ((k.coord r).all true)
  cuts : Z.Cuts ((k.coord r).all true)
  rk {F A}
    : (k.coord r).IsFace F → (k.coord r).Valid true A → (Z.X F A).rk = (k.coord r).cap F (A + g)

/-- Properties of a step grid, normalized. -/
structure Motion
    (k : Kinds) (r : Finset ℕ) (P : ProbeCoords (jointDims n))
    (p : Photo O n) (e : p.step.α)
    (Z : Grid T C)
    : Prop where
  regular : Z.Regular ((k.coord r).dom true)
  cuts : Z.Cuts ((k.coord r).dom true)
  point {F A}
    : (k.coord r).Point F → (k.coord r).Valid true A
      → (Z.X F A).rk = (k.coord r).cap F (k.coord r).I
  curve {F c x A}
    : Tangent k r F c x → (k.coord r).Valid true A
      → p.step.w e * (Z.X F A).rk
        = (k.coord r).cap F (k.coord r).I * p.call e (sample P c x) (A.quad x)

/-- Two diagram families. -/
structure Film
    [C.Tensor]
    (Y : PadGrid T C) (k : Kinds) (s pad : Finset ℕ) (P : ProbeCoords (jointDims n))
    (p : Photo O n) (R : p.lane.α → PadGrid T C) (S : p.step.α → PadGrid T C)
    : Prop where
  lane {a} : a ⊆ pad → ∀ i, Still k (s ∪ a) (P.lift (p.color i)) ((R i).grid a)
  step {a} : a ⊆ pad → ∀ e, Motion k (s ∪ a) P p e ((S e).grid a)
  split (e) : (S e).Split (k.coord s) true pad Y
  compare {a} : a ⊆ pad → ∀ ⦃τ : ResTest⦄ ⦃A : HMat ℕ⦄,
    τ.Valid (k.coord (s ∪ a)).Node → (k.coord (s ∪ a)).Valid true A →
      p.lane.avg (fun i => τ.len ((R i).grid a) A) ≤
        p.step.avg (fun e => τ.len ((S e).grid a) A)

end Film

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
