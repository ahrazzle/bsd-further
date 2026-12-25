/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Coeff
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical

variable {ι κ : Type} {a : ℕ}
variable {G : QGroup}

/--
A centering family along a filter: its matrix tends to `D`, and its
forward error (including both orientations on ties in `r`) tends to zero.
-/
structure Centering
    (a : ℕ)
    {α : Type} (l : Filter α)
    [Finite ι]
    (r : ι → ℕ) (A : α → Edges ι Packet) (k : α → ι → ℝ) (D : HMat ι)
    : Prop where
  err : Tendsto (fun n => (A n).err r) l (𝓝 0)
  coeff : Tendsto (fun n => (A n).coeff a (k n)) l (𝓝 D)

namespace Sky

variable (S : Sky G a)

/-- Characterization of the centered value. -/
def IsCenter [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃r A k⦄,
    Centering a l r A k D → Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 x)

/-- Centered volume in background `B`. -/
def center [Finite ι] (B : Edges ι Packet) (D : HMat ι) : ℝ := Classical.epsilon (S.IsCenter B D)

/-- Centered probe loss. -/
def loss [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (t : ℝ) : ℝ :=
  t * S.center B D - S.center (B.aug 0) (D.aug x (t / a))

/-- Centered probe loss at infinity; later, derivative. -/
def rate [Finite ι] (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) : ℝ :=
  ⨆ t : Set.Ici (0:ℝ), S.loss B D x t

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
