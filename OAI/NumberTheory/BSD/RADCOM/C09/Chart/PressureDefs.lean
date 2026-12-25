/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

namespace Deg

variable {L : Type*} {ι : Type*} [Len L]

/--
Pressure on an interval [a,b], made relative by subtracting the
objective at a.
-/
def PBetween [Lattice L] [Fintype ι] (D : Deg L ℝ) (a b : L) (p : Pens ι L) (t : ℝ) : ℝ :=
  (D.restrict (· ∈ Icc a b)).P p t - D.pObj p t a

def PrefixDistance [Preorder L] [Dist L] [Nonempty L] (H V : Deg L ℝ) (vis out : L → Prop) (a b : L)
    : Prop :=
  ∀ (t : ℝ),
    let P := (H.restrict (· ∈ Icc a b)).lo t
    let Q := (V.restrict (· ∈ Icc a b)).lo t
    ∀ C ∈ Icc a b, out C → ∀ ε, 0 < ε → ∃ Z ∈ Icc a b, vis Z ∧ dist P Z ≤ dist P C + dist Q C + ε

end Deg

namespace Chart

variable {G : Sheet} [G.Length] {S T R : Shell G}
variable (d : Chart S ℝ)

def Weak : Prop := ∀ ⦃A⦄, S.Ok A → (d.D A).Weak

variable [G.Tensor] [G.Rectangle]
variable (e : Chart T ℝ) (f : Chart R ℝ) (P : S.Box T R)

/--
Spectator stability of calls on intervals. Normally used with
`Boxed` and the spectator (`e`) degree identically zero.
`a' b'` below are upper endpoints.
-/
def Cyl : Prop :=
  ∀ {A B a a' b b'},
    d.Reg A a → d.Reg A a' → a ≤ a' → e.Reg B b → e.Reg B b' → b ≤ b'
      → ∀ t,
        ((f.D (P.box A B)).interval (a * b' ⊔ a' * b) (a' * b')).H t
          = ((d.D A).interval a a').H t * (len b' - len b)

end Chart
end OAI.NumberTheory.BSD.RADCOM
