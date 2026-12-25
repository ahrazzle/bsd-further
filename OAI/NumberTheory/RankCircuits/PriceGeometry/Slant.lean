/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Cut
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Real OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

public lemma vol_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α:=X))

private lemma levelVol (Q b : ℕ) [Nonempty (Level Q b)] :
    vol (Level Q b) ≤ Q := by
  have h : (Nat.card (Level Q b) : ℝ) ≤ 2 ^ Q := by
    rw [Nat.card_eq_fintype_card, card_level]
    exact_mod_cast Nat.choose_le_two_pow Q b
  apply (log_le_log (by exact_mod_cast Nat.card_pos) h).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

variable {K X : Type} [Field K] {Q b : ℕ} (v : AbsoluteValue K ℝ) (e : X ≃ Fin Q)

variable {Y : Type}

/-- Integral sparsity of four-terminal tensors. -/
public structure Sparse (V : Quad X Y → K) : Prop where
  sign : ∀ z, V z = 0 ∨ V z = 1 ∨ V z = -1
  unique (x : X × X) (r t u : Y) : V (x, r, t) ≠ 0 → V (x, r, u) ≠ 0 → t = u

private lemma sparseZero : Sparse (0 : Quad X Y → K) :=
  ⟨fun _ => Or.inl rfl, fun _ _ _ _ h => (h rfl).elim⟩

private lemma sparseWire : Sparse (tmul (wire X K) (wire Unit K)) := by
  refine ⟨?_, fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  rintro ⟨⟨i,j⟩,⟨⟩,⟨⟩⟩
  by_cases h : i = j <;> simp [wire,h]

private lemma v_create (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

private lemma v_contract (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

private def plus : Cut v X (Level Q (b + 1)) (Level Q (b + 2)) := ⟨
  fun i r k => create K (e i) k r,
  fun j t k => contract K (e j) t k,
  fun _ _ _ => v_create ..,
  fun _ _ _ => v_contract ..
⟩

private def minus : Cut v X (Level Q (b + 1)) (Level Q b) := ⟨
  fun i t k => create K (e i) t k,
  fun j r k => contract K (e j) k r,
  fun _ _ _ => v_create ..,
  fun _ _ _ => v_contract ..
⟩

private lemma plus_entry (i j : X) (r t : Level Q (b+1)) :
    (plus v e).eval ((i,j),r,t) =
      (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t r := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma minus_entry (i j : X) (r t : Level Q (b+1)) :
    ((minus v e).eval ∘ flipY) ((i,j),r,t) =
      (create (b:=b) K (e i) * contract (b:=b) K (e j)) t r := rfl

private lemma cut_sum :
    (plus (b:=b) v e).eval + (minus v e).eval ∘ flipY = tmul (wire X K) (wire _ K) := by
  funext ⟨⟨i,j⟩,r,t⟩
  rw [Pi.add_apply, plus_entry, minus_entry, ← Matrix.add_apply, anticommutator]
  by_cases h : i = j
  · simp [h, Matrix.one_apply, wire, eq_comm]
  · simp [h, wire]

private lemma sparse_cuts :
    Sparse ((plus (b:=b) v e).eval) ∧ Sparse ((minus (b:=b) v e).eval ∘ flipY) := by
  constructor
  all_goals
    constructor
    · rintro ⟨⟨i,j⟩,r,t⟩
      first | rw [plus_entry, contract_create_entry] | rw [minus_entry, create_contract_entry]
      split
      · right; rw [← sq_eq_one_iff, mul_pow]; simp [sq]
      · exact Or.inl rfl
    · rintro ⟨i,j⟩ r t u
      first | simp only [plus_entry, contract_create_entry]
            | simp only [minus_entry, create_contract_entry]
      intro ht hu
      split at ht
      · rename_i h
        split at hu
        · rename_i h'
          exact Subtype.ext (h.2.2.trans h'.2.2.symm)
        · contradiction
      · contradiction

end OAI.NumberTheory.RankCircuits.Geo
