/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Matrix MeasureTheory Filter

structure Chamber where
  pos : Bool
  n : ℕ

namespace Chamber

variable (c : Chamber)

def pair {R : Type*} (x y : R) : Fin 2 → R := if c.pos then ![x,y] else ![y,x]

def p : Fin 2 → ℝ := c.pair 1000 0
def q : Fin 2 → ℝ := c.pair 0 999

def d : TBin := diagonal (c.pair c.n (-c.n : ℤ))

def R (t : TBin) : ℝ := -(c.d + t).det

def symmetrize (β : Beta) : GBin →ₗ[ℝ] β.Form (Fin 2) :=
  β.form.toLinearMap.comp
    ({
       toFun m := ⟨(1 / 2 : ℝ) • (m + mᵀ), by simp [Matrix.IsSymm, add_comm]⟩
       map_add' := by intros; ext; simp; ring
       map_smul' := by intros; ext; simp; ring
     }
      : GBin →ₗ[ℝ] _)

def h (t : TBin) : GBin := (c.R t)⁻¹ • realM (c.d + t).adjugate

def score (β : Beta) (x : GVal) (v : ℝ) : β.Form (Fin 2) := symmetrize β (x.g + v • c.h x.t)

def trial (β : Beta) {α : Type} [MeasurableSpace α] (μ : Measure α) (g : α → GVal) (v : α → ℝ)
    : Trial (β.dims (Fin 2)) α where
  p := β.probe c.p
  q := β.probe c.q
  η := (1001 / 999) ^ 2 - 1
  ν := μ.withDensity (fun x => ENNReal.ofReal (c.R (g x).t))
  s x := c.score β (g x) (v x)

end Chamber

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
