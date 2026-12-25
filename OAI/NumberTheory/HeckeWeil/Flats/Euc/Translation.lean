/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Cube
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Translation energies on binary groups. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open scoped BigOperators

open Finset

/-- Squared wire distance. -/
def hop {S : Type} (p : Price ℚ S) (x y : S) := p.d x y ^ 2

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma around (f : G → ℝ) (a : G) : (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma pairs (f : G → G → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 a, 𝔼 x, f x (x + a) := by
  symm
  rw [expect_comm]
  exact expect_congr rfl (fun x _ =>
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

/-- Translation energy at increment `a` (taking `d` the squared distance). -/
def shift (d : G → G → ℝ) (a : G) := 𝔼 x, d x (x + a)

/-- Averaging `d_quad` over translates makes both diagonals have the same energy. -/
lemma subadd [Laws] (p : Price ℚ G) (bit : ∀ a : G, a + a = 0)
    (a b : G) : shift (hop p) (a + b) ≤ shift (hop p) a + shift (hop p) b := by
  have s (x) :
      hop p x (x + (a + b)) + hop p (x + a) (x + a + (a + b)) ≤
      hop p x (x + a) + hop p (x + a) (x + a + b) + hop p (x + b) (x + b + a) + hop p x (x + b) := by
    unfold hop
    rw [add_assoc x a (a + b), ← add_assoc a, bit, zero_add,
      add_assoc x, add_assoc x b a, add_comm b a, d_comm p (x + a) (x + (a + b)),
      d_comm p (x + b) (x + (a + b))]
    exact d_quad p ..
  have sum := expect_le_expect (s := univ) (fun x _ => s x)
  simp only [expect_add_distrib,
    around (fun x => hop p x (x + (a + b))) a, around (fun x => hop p x (x + a)) b,
    around (fun x => hop p x (x + b)) a] at sum
  unfold shift
  linarith

/-- Mean absolute deviation. -/
def scatter {S : Type} [Fintype S] (f : S → ℝ) := 𝔼 x, |f x - (𝔼 y, f y)|

end OAI.NumberTheory.HeckeWeil.Flats.Euc
