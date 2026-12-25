/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Cash
public import OAI.NumberTheory.HeckeWeil.T.Core.Times
import OAI.NumberTheory.HeckeWeil.T.Norm.Scalar

/-!
# Tile expansion

Group products of columns by their histograms. Within each fiber, the
column weights agree, so a single summation bound suffices. Only the
infinite places pay for summing in the size estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

open OAI.NumberTheory.HeckeWeil.T (Tariff placeTariff)

def ColumnBound [NumberField K] [Ports K] {r : ℝ} (hr : 0 < r) (t : Till K)
    (v : X → K) (a : ℝ) (J : Type) : Prop :=
  let C := placeTariff (listed t).val hr
  C.mass v ≤ ↑((r * a - (C.c + C.c) * bits J) * Real.log 2)

private lemma fits [NumberField K] [Ports K]
    {t : ℝ} (ht : 0 < t) (w : Till K) (D : X → K) (b : ℝ)
    (h : (placeTariff (listed w).val ht).mass D ≤ ↑(t * b * Real.log 2)) :
    Fits w D b := by
  let C := placeTariff (listed w).val ht
  rw [Tariff.mass, C.charge_le (C.F_nonneg _)] at h
  change C.F D ≤ Real.exp (t⁻¹ * (t * b * Real.log 2)) at h
  rw [← mul_assoc, inv_mul_cancel_left₀ ht.ne', mul_comm b, ← Real.rpow_def_of_pos (by norm_num)] at h
  rcases w with v | σ
  · intro x
    exact (C.le_F D x).trans h
  · rw [Tariff.F, Tariff.magnitude, ite_eq_left (show C.arch from rfl),
      finsum_eq_sum_of_fintype] at h
    change Real.sqrt (∑ x, σ (D x) ^ 2) ≤ _ at h
    rw [Fits]
    simp_rw [σ.norm_embedding_eq]
    exact (Real.sqrt_le_iff.mp h).2

/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop := x ≠ 0 → p x ≤ b

variable {p : Price K S} {x : Obj K S} {b : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}

lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))

lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h

variable [Laws]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e

omit [Laws] in
private lemma tally {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property

/-- Families of columns at each place give a bond. Their alphabets need not agree. -/
theorem Bond.columns [NumberField K] [Ports K]
    {D : Type*} {P : Policy K S D} {v : X → K} {u : Till K → ℝ}
    {a r₀ : ℝ} {b : D → ℝ} {J : Till K → Type} [∀ t, Fintype (J t)]
    (hr : 0 < r₀) (hv : IntegralEntries v) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (I : Type) (_ : Finite I) (g : I → S), L.supp ⊆ Set.range g ∧
      ∃ (w : J t → X → K) (j : J t → ℤ),
      v = ∑ i, w i ∧
      ∀ i, ColumnBound hr t (w i) (u t + j i) (J t) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g * bits (J t) - P.slope k * j i)) :
    Bond P (Raw.of L v).obj a b := by
  intro _
  let d := Finset.univ.sup fun t => Fintype.card (J t)
  refine ⟨X, inferInstance, L, v, .refl _, d, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨I, fI, g, hg, w, j, eq, e⟩ := split t
  let T := J t → Fin (n + 1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → J t) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, ?_,
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · rw [two_charge, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      (Finset.le_sup (f := fun t => Fintype.card (J t)) (Finset.mem_univ t))
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ n * bits (J t) := by
    have eq := bits_fun (Fin n) (J t)
    rw [Nat.card_fin] at eq
    rw [← eq]
    cases isEmpty_or_nonempty F with
    | inl => rw [bits_subsingleton]; exact bits_nonneg _
    | inr =>
      rw [bits_le_iff]
      exact (Nat.cast_le.mpr (Fintype.card_le_of_injective
        (Subtype.val : F → Fin n → J t) Subtype.val_injective)).trans (card_le_rpow_bits _)
  constructor
  · let C := placeTariff (listed t).val hr
    let rate := ((n : ℝ) * (r₀ * u t - (C.c + C.c) * bits (J t)) + r₀ * wt r) * Real.log 2
    have each (f : F) : C.mass (word f.val) ≤ ↑rate := by
      unfold word
      rw [C.mass_pi]
      have h i := (e (f.val i)).1
      unfold ColumnBound at h
      refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
      rw [← WithBot.coe_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_add_distrib, wt_eq f]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold rate C
      congr 1
      ring
    apply fits hr t
    refine (C.mass_sum _).trans ((OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card
      (add_nonneg C.c_nonneg C.c_nonneg) (x := ↑rate) each).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    have l := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [show Real.log (Fintype.card F) = bits F * Real.log 2 by
      rw [bits_eq, Real.logb, div_mul_cancel₀ _ l.ne']]
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left low (add_nonneg C.c_nonneg C.c_nonneg)) l.le]
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g * bits (J t)) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub, mul_left_comm ((P.price k).width g) (n : ℝ)] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
