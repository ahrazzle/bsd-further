/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Prism

open Polynomial
variable {F : Type*} [Field F] [CharZero F]
variable {x a b : F} {f g : F → F}

lemma algDiv (h : IsAlgebraic ℚ a) (k : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a/b) := by
  rw [div_eq_mul_inv]; exact h.mul k.inv

lemma algNum (n : ℕ) [n.AtLeastTwo] : IsAlgebraic ℚ (ofNat(n) : F) := by
  simpa using (isAlgebraic_ratCast ℚ (A := F) ofNat(n))

/-- A polynomial path paired with its value at `x`. -/
def paths (x : F) : Subalgebra (algebraicClosure ℚ F) (F × (F → F)) :=
  ((aeval x).prod (aeval (id : F → F))).range

def Path (x a : F) (f : F → F) : Prop := (a, f) ∈ paths x

theorem transfer (hx : Transcendental ℚ x) (e : a = b) (h : Path x a f) (k : Path x b g)
    : ∀ t, f t = g t := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  have eq : aeval x p = aeval x q :=
    (congrArg Prod.fst hp).trans (e.trans (congrArg Prod.fst hq).symm)
  obtain rfl := (transcendental_iff_injective.mp hx.algebraicClosure) eq
  exact congrFun (congrArg Prod.snd (hp.symm.trans hq))

lemma Path.arg (x : F) : Path x x (fun t => t) :=
  ⟨X, Prod.ext (aeval_X _) (aeval_X _)⟩

lemma Path.const (x : F) (h : IsAlgebraic ℚ a) : Path x a (fun _ => a) :=
  (paths x).algebraMap_mem ⟨a,mem_algebraicClosure_iff.mpr h⟩

lemma Path.add (h : Path x a f) (k : Path x b g) :
    Path x (a+b) (fun t => f t + g t) := (paths x).add_mem h k

lemma Path.sub (h : Path x a f) (k : Path x b g) :
    Path x (a-b) (fun t => f t - g t) := (paths x).sub_mem h k

lemma Path.mul (h : Path x a f) (k : Path x b g) :
    Path x (a*b) (fun t => f t * g t) := (paths x).mul_mem h k

lemma Path.neg (h : Path x a f) : Path x (-a) (fun t => -f t) := (paths x).neg_mem h

lemma Path.pow (n : ℕ) (h : Path x a f) : Path x (a^n) (fun t => f t ^ n) :=
  (paths x).pow_mem h n

lemma Path.div (h : Path x a f) (k : IsAlgebraic ℚ b) :
    Path x (a/b) (fun t => f t / b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const x k.inv)

end Prism

open Prism

/-- Solve algebraicity by closure properties. -/
scoped macro "prism_alg" : tactic =>
  `(tactic| focus with_reducible_and_instances (repeat' first
    | assumption
    | apply IsAlgebraic.add | apply IsAlgebraic.sub | apply IsAlgebraic.mul
    | apply IsAlgebraic.neg | apply IsAlgebraic.pow | apply IsAlgebraic.inv | apply algDiv
    | apply isAlgebraic_zero | apply isAlgebraic_one | apply algNum | apply isAlgebraic_ratCast))

scoped macro "prism_path" : tactic =>
  `(tactic| focus with_reducible_and_instances (repeat' first
    | apply Path.arg
    | (apply Path.const; assumption)
    | apply Path.add | apply Path.sub | apply Path.mul | apply Path.neg | apply Path.pow
    | (apply Path.div; case k => prism_alg)
    | (apply Path.const; prism_alg)))

/-- Specialize a polynomial equality in the transcendental variable of `hx`. -/
scoped macro:max "refract% " hx:term:max ppSpace e:term:max : term =>
  `(Prism.transfer $hx $e (by prism_path) (by prism_path))

end OAI.NumberTheory.RankCircuits.XL.EC
