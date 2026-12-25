/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Exact.Anchor
import OAI.NumberTheory.HeckeWeil.T.Core.Words
public import OAI.NumberTheory.HeckeWeil.T.Exact.Convert
public import OAI.NumberTheory.HeckeWeil.T.Exact.Laws
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Close

/-!
# Existence of an anchor
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
open scoped Classical

variable
  {E K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Schanuel
open TensorHeight.PlaceGrid

open TensorPrice (Raw Obj)

attribute [local instance] TensorPrice.Laws.hwAssembled

variable (K) in
theorem anchor_exists [Nontrivial E] (seed : ∃ p : TensorPrice.Price ℚ E, p.d = dist)
    : ∃ (p : TensorPrice.Price K E) (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p),
        Anchor (Convert.exactPrice p hd hp) := by
  obtain ⟨p, hd, hp, fence⟩ := exists_fence K seed
  let H := Convert.exactPrice p hd hp
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨p, hd, hp, ?_⟩
  constructor
  intro t ht X _ L T ne hi s hs b bids
  let := Fintype.ofFinite X
  let : Ports K := ⟨s, hs⟩
  by_contra! lo
  let a (w : Till K) := b (listed w) / (t * Real.log 2)
  have ha : tax a < 0 := by
    change ∑ v ∈ ports K, _ < 0 at lo
    rw [← Finset.sum_attach, Finset.attach_eq_univ, ← listed.sum_comp] at lo
    rw [tax_neg_iff]
    simpa only [a, ← mul_div_assoc, ← Finset.sum_div, toll] using!
      div_neg_of_neg_of_pos lo (mul_pos ht l)
  -- Pay the twenty-bit discount and the loss of one bit from rounding.
  obtain ⟨n, hn⟩ := exists_nat_gt ((20 / t + 2) / -tax a)
  let u (w : Till K) := n * a w + (20 / t + 1)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [(div_lt_iff₀ (neg_pos.mpr ha)).mp hn]
  let tile := (Raw.of (L.pow n) (tpow T n)).obj
  have block : tile = (Raw.of L T).obj ^ n := (Raw.of L T).power_obj n
  have live : tile ≠ 0 := block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp ne)
  have cannot : IsEmpty (Discount p) := fence
  apply cannot.false
  apply Classical.choice
  refine discount_columns live (TensorHeight.IntegralEntries.pow hi n) hu ht ?_
  intro w
  obtain ⟨B, nonempty, supp, I, tI, U, eq, cost⟩ := bids _ (listed w).property
  have : Nonempty I := by
    by_contra! empty
    exact ne (eq.symm.trans (by simp))
  let J := Fin n → I
  let V : J → (Fin n → X) → K := word U
  let C := placeTariff (listed w).val ht
  let q := p tile - 20 - p.width (Subtype.val : B → E) * bits J
  let P i := p (Raw.of (L.pow n) (V i)).obj
  let j (i : J) := ⌊(q - P i) / t⌋
  refine ⟨B, nonempty, (L.supp_pow n).trans supp, J, inferInstance, inferInstance,
    V, j, ?_, fun i => ?_⟩
  · rw [← eq]
    exact sum_word U n
  have upper := (le_div_iff₀ ht).mp (Int.floor_le ((q - P i) / t))
  refine ⟨?_, fun _ => show P i ≤ q - t * j i by unfold j; linarith only [upper]⟩
  by_cases nz : V i = 0
  · simp [ColumnBound, nz]
  have bill : H.val (L.pow n) (V i) + C.mass (V i) ≤
      ↑((q + 20 + t * (n * a w) - (C.c + C.c) * bits J) * Real.log 2) := by
    have val : H.val (L.pow n) (V i) = ∑ k, H.val L (U (i k)) :=
      H.rules.val_tpi (fun _ => L) _
    rw [val, show V i = tpi (fun k => U (i k)) from rfl, C.mass_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun k _ => cost (i k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← WithBot.coe_nsmul, nsmul_eq_mul]
    congr 1
    have fee : (if (listed w).val.IsInf then t else 0) = C.c + C.c := by
      simp only [C, placeTariff, Tariff.c]
      split <;> ring
    change (n : ℝ) * (H.real L T + b (listed w) - (width B + if (listed w).val.IsInf then t else 0) *
      Real.log (Nat.card I)) = _
    unfold q H
    rw [Convert.real, Convert.flat p hd hp nonempty, block, p.pow, fee, bits_fun, Nat.card_fin]
    unfold a bits
    simp only [Real.logb]
    field_simp
    ring
  change Convert.v p (L.pow n) (V i) + C.mass (V i) ≤ _ at bill
  rw [Convert.v_eq p nz] at bill
  unfold ColumnBound
  apply (WithBot.add_le_add_iff_left (WithBot.coe_ne_bot (a := P i * Real.log 2))).mp
  refine bill.trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ l.le
  have low := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((q - P i) / t))
  unfold j u
  linarith only [low, div_mul_cancel₀ (20 : ℝ) ht.ne']

end OAI.NumberTheory.HeckeWeil.T
