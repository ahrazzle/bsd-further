/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Tools
public import Mathlib.InformationTheory.Hamming

/-! Alphabet boxes.

Mesh nodes: length-`n` words on `b`-bit symbols, with Hamming distance counting symbols.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

namespace Box

open Finset

variable {n b : ℕ}

/-- Alphabet of `b`-bit symbols. -/
abbrev Symbol (b : ℕ) := Fin b → ZMod 2

/-- Words of `n` symbols, also used as binary translations. -/
abbrev Word (n b : ℕ) := Fin n → Symbol b

lemma card : Fintype.card (Word n b) = 2 ^ (b * n) := by
  simp [Word, Symbol, pow_mul]

variable (x y z : Word n b)

lemma bit : x + x = 0 := by funext i j; exact CharTwo.add_self_eq_zero _

/-- Symbol support. -/
def supp (a : Word n b) : Finset (Fin n) := {i | a i ≠ 0}

/-- Symbol weight. -/
def wt (a : Word n b) := (supp a).card

/-- Unnormalized Hamming distance (symbols). -/
def H (a b : Word n b) := hammingDist a b

lemma wt_eq : wt x = H x 0 := rfl

lemma max_h : H x y ≤ n := hammingDist_le_card_fintype.trans (Fintype.card_fin _).le

lemma max_wt : wt x ≤ n := max_h x _

lemma H_offset : H (x + z) (y + z) = H x y :=
  hammingDist_comp (fun i a => a + z i) (fun _ => add_left_injective _)

lemma H_step : H x (x + y) = wt y := by
  simpa [H, wt_eq, add_comm y x, hammingDist_comm (0 : Word n b) y] using H_offset 0 y x

/-- Assign the nonzero letters to distinct slots in a `k × m` rectangle.
Each row gives one move, both for walking and for iterating the cube bound. -/
lemma partition (k m : ℕ) (h : wt x ≤ k * m) :
    ∃ a : Fin k → Word n b, (∀ i, wt (a i) ≤ m) ∧ ∑ i, a i = x := by
  obtain ⟨slot⟩ : Nonempty (supp x ↪ Fin k × Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [wt] using h)
  let a (i : Fin k) : Word n b := fun j =>
    if hj : j ∈ supp x then if (slot ⟨j, hj⟩).1 = i then x j else 0 else 0
  refine ⟨a, fun i => ?_, ?_⟩
  · let row := {j : supp x // (slot j).1 = i}
    have width : Fintype.card row ≤ m := by
      apply le_trans _ (Fintype.card_fin m).le
      exact Fintype.card_le_of_injective (fun j : row => (slot j.val).2)
        fun u v e => Subtype.ext (slot.injective (Prod.ext (u.property.trans v.property.symm) e))
    have sub : supp (a i) ⊆ univ.image (fun j : row => j.val.val) := by
      intro j hj
      have nz := (mem_filter.mp hj).2
      unfold a at nz
      split_ifs at nz with u r
      · exact mem_image.mpr ⟨⟨⟨j, u⟩, r⟩, mem_univ _, rfl⟩
      all_goals contradiction
    exact (card_le_card sub).trans (card_image_le.trans (by simpa using width))
  · funext j
    rw [Finset.sum_apply]
    by_cases u : j ∈ supp x
    · simp [a, u]
    · simp [a, u, show x j = 0 by simpa [supp] using u]

/-- Possible steps, parameterized by translations of limited symbol weight. -/
abbrev Ports (n b m : ℕ) := {a : Word n b // wt a ≤ m}

lemma degree (m : ℕ) :
    Fintype.card (Ports n b m) ≤ 2 ^ (n + b * m) := by
  -- Encode a move by its mask and the letters on that mask.
  let Mask := {s : Finset (Fin n) // s.card ≤ m}
  let code (a : Ports n b m) : Σ s : Mask, s.val → Symbol b :=
    ⟨⟨supp a.val, a.property⟩, fun i => a.val i⟩
  let read (z : Σ s : Mask, s.val → Symbol b) : Word n b :=
    fun i => if h : i ∈ z.1.val then z.2 ⟨i, h⟩ else 0
  have spec (a) : read (code a) = a.val := by
    funext i
    by_cases h : a.val i = 0 <;> simp [read, code, supp, h]
  apply (Fintype.card_le_of_injective code (fun x y e =>
    Subtype.ext ((spec x).symm.trans ((congrArg read e).trans (spec y))))).trans
  have bound (s : Mask) : Fintype.card (s.val → Symbol b) ≤ 2 ^ (b * m) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Symbol, ZMod.card, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_right (by positivity) s.property
  rw [Fintype.card_sigma, pow_add]
  apply (sum_le_card_nsmul univ _ _ (fun s _ => bound s)).trans
  rw [card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
