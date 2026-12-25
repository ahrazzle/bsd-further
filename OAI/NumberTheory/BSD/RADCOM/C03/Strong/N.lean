/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTargetLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Strong map restricted to neutral bundles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V)
variable [V.Metric]

abbrev nAux : W.N.Map V.N := (F.c.comp W.NIncl).narrowTarget fun A => F.neutral A.widen_property

/-- Restriction of the coherent functor. -/
def n : W.N.Map V.N := F.nAux

instance : F.n.Total := by unfold n; infer_instance
instance : F.n.PP := by unfold n; infer_instance
instance : F.n.Reflects := inferInstanceAs F.nAux.Reflects

instance {K : Type*} [Field K] [W.C.Linear K] [V.C.Linear K] [F.c.Linear K] : F.n.Linear K := by
  unfold n; infer_instance

section
variable [W.Metric] [W.TensorCompat] [V.TensorCompat]
instance : F.n.Sym := by unfold n; infer_instance
instance : F.n.Strict := inferInstanceAs F.nAux.Strict
end

@[simp]
theorem widen_n_ob (a) : (F.n.ob a).widen = F.c.ob a.widen := rfl

theorem νη_ob (a) : V.νη.ob (F.n.ob a) = F.g.ob (W.νη.ob a) := F.eta_ob _

theorem νη_arr (a) : V.νη.arr (F.n.arr a) = F.g.arr (W.νη.arr a) := F.eta_arr _

instance : F.n.LengthPreserving := .of_rk fun A _ => by rw [← V.r_widen, widen_n_ob, F.r, W.r_widen]

theorem NIncl_comp_n : V.NIncl.comp F.n = F.c.comp W.NIncl := by
  apply Sheet.Map.ext_total; intros; rfl

theorem νη_comp_n : V.νη.comp F.n = F.g.comp W.νη := by apply Sheet.Map.ext_total; exact F.νη_arr

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
