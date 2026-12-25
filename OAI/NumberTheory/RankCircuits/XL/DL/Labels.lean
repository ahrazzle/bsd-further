/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.DL.Strings
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Two torus labels per characteristic polynomial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset

variable {q : Primes}

abbrev Key (q : Primes) := k q × (k q)ˣ

def key (X : G q) : Key q := (X.a + X.d, det X)

/-- Raising a matrix over the prime field to the q-th power preserves its trace and determinant. -/
theorem key_pow_card (X : G q) : key (X ^ q.val) = key X := by
  apply Prod.ext
  · have h := ZMod.trace_pow_card (mat X)
    rw [ZMod.pow_card, ← map_pow, Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact h
  · change det (X ^ q.val) = det X
    rw [map_pow]
    exact Units.ext (ZMod.pow_card (det X : k q))

/-- Action relation equivalent to the characteristic polynomial vanishing on X. -/
def Root (l : Key q) (X : G q) : Prop := ∀ v, act X (act X v) + act (scalar l.2) v = l.1 • act X v

theorem root_key (X : G q) : Root (key X) X := by intro v; ext <;> simp [act, key, val_det] <;> ring

theorem scalar_root {X : G q} (z : X.c = 0) (s : (k q)ˣ) (e : X.d = s)
    : Root (key X) (scalar s) := by
  intro v
  ext <;> simp [act, key, val_det, z, e] <;> ring

namespace Strings

variable (S : Strings q)

/-- Two different commuting roots in the centralizer multiply to det. -/
theorem root_pair
    {l : Key q} {X Y : G q} (hx : Commute S.B X) (hy : Commute S.B Y) (c : Commute X Y)
    (x : Root l X) (y : Root l Y) (h : X ≠ Y)
    : X * Y = scalar l.2 := by
  have sum v : act X v + act Y v = l.1 • v := by
    by_contra ne
    apply h
    apply S.central_eq hx hy (sub_ne_zero.mpr ne)
    simp only [map_sub, map_add, map_smul]
    rw [← x v, ← y v, ← act_mul X Y, c.eq, act_mul]
    abel
  refine S.central_eq (hx.mul_right hy) (scalar_commute ..).symm (v := (1, 0)) (by simp) ?_
  rw [act_mul]
  generalize ((1, 0) : k q × k q) = v
  have k := congrArg (act X) (sum v)
  rw [map_add, map_smul, ← x v] at k
  exact add_left_cancel k

/-- The two roots B and B^q give the scalar norm of the nonsplit generator. -/
theorem B_pow : S.B ^ m q = scalar (det S.B) := by
  have ne : S.B ≠ S.B ^ q.val := by
    intro e
    have lt : n q < orderOf S.B := by
      rw [S.nonsplit]
      exact lt_mul_of_one_lt_right (NeZero.pos _) (Nat.lt_succ_of_le q.property.pos)
    apply pow_ne_one_of_lt_orderOf (NeZero.ne _) lt
    apply mul_right_cancel (b := S.B)
    rw [← pow_succ, n_add, one_mul]
    exact e.symm
  have root : Root (key S.B) (S.B ^ q.val) := by
    rw [← key_pow_card S.B]
    exact root_key _
  rw [m, pow_succ']
  have c := (Commute.refl S.B).pow_right q.val
  exact S.root_pair (.refl _) c c (root_key _) root ne

/-- The determinant generates the multiplicative group of the prime field. -/
theorem orderOf_det_B : orderOf (det S.B) = n q := by
  have inj : Function.Injective (scalar (R := k q)) :=
    fun _ _ e => Units.ext (congrArg GL2.a e)
  have d : m q ∣ orderOf S.B := S.nonsplit.symm ▸ dvd_mul_left _ _
  rw [← orderOf_injective scalar inj, ← S.B_pow, orderOf_pow_of_dvd (NeZero.ne _) d,
    S.nonsplit, Nat.mul_div_cancel _ (NeZero.pos _)]

end Strings

abbrev Tag (q : Primes) := (Fin (n q) ⊕ Fin (m q)) × (k q)ˣ

namespace Strings

variable (S : Strings q)

def label : Tag q → Key q
  | (.inl i, s) => key (S.D ^ i.val * scalar s)
  | (.inr i, s) => key (S.twist i.val s)

/-- Assigned eigen-root. -/
def seed : Tag q → G q
  | (.inl _, s) => scalar s
  | (.inr i, s) => S.twist i.val s

theorem seed_root (x) : Root (S.label x) (S.seed x) := by
  rcases x with (⟨i | i, s⟩)
  · apply scalar_root <;> simp [D, ← map_pow]
  · exact root_key _

theorem seed_comm (x) : Commute S.B (S.seed x) := by
  rcases x with (⟨i | i, s⟩)
  · exact (scalar_commute ..).symm
  · exact S.twist_comm ..

theorem seed_both (x y) : Commute (S.seed x) (S.seed y) := by
  rcases x with (⟨i | i, s⟩)
  · exact scalar_commute ..
  · exact ((S.seed_comm y).pow_left _).mul_left (scalar_commute ..)

theorem det_split (i s) : (S.label (.inl i, s)).2 = S.a ^ i.val * s ^ 2 := by simp [label, key, D]

theorem seed_inj
    {x y} (side : x.1.isLeft = y.1.isLeft) (det_e : (S.label x).2 = (S.label y).2)
    (e : S.seed x = S.seed y)
    : x = y := by
  rcases x with (⟨i | i, s⟩) <;> rcases y with (⟨j | j, t⟩)
  · have : s = t := Units.ext (congrArg GL2.a e)
    subst t
    rw [det_split, det_split] at det_e
    have : i = j := S.a_bij.1 (mul_right_cancel det_e)
    cases this
    rfl
  · cases side
  · cases side
  · obtain ⟨u, rfl⟩ := S.twist_index i.isLt j.isLt e
    cases Fin.ext u
    rfl

theorem seed_pair {x y} (h : S.label x = S.label y) (ne : x ≠ y)
    : S.seed x * S.seed y = scalar (S.label x).2 := by
  by_cases e : S.seed x = S.seed y
  · have k : x.1.isLeft ≠ y.1.isLeft := fun g => ne (S.seed_inj g (congrArg Prod.snd h) e)
    rcases x with (⟨i | i, s⟩) <;> rcases y with (⟨j | j, t⟩)
    · exact False.elim (k rfl)
    · rw [h]
      change _ = scalar (det (S.seed (.inr j, t)))
      rw [← e]
      simp [seed, pow_two]
    · change _ = scalar (det (S.seed (.inr i, s)))
      rw [e]
      simp [seed, pow_two]
    · exact False.elim (k rfl)
  · exact S.root_pair (S.seed_comm x) (S.seed_comm y) (S.seed_both x y) (S.seed_root _)
      (h ▸ S.seed_root _) e

theorem labels_count (l : Key q) : # {x | S.label x = l} = 2 := by
  have bound l : # {x | S.label x = l} ≤ 2 := by
    have diff
        {x y z} (ex : S.label x = l) (ey : S.label y = l) (ez : S.label z = l) (a : x ≠ y)
        (b : x ≠ z) (c : y ≠ z)
        : y.1.isLeft ≠ z.1.isLeft := by
      intro side
      apply c
      apply S.seed_inj side (by rw [ey, ez])
      exact mul_left_cancel ((S.seed_pair (ex.trans ey.symm) a).trans
        (S.seed_pair (ex.trans ez.symm) b).symm)
    by_contra! h
    rw [two_lt_card_iff] at h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨x, y, z, hx, hy, hz, a, b, c⟩ := h
    have k := diff hx hy hz a b c
    have i := diff hy hx hz a.symm c b
    have j := diff hz hx hy b.symm c.symm a
    revert k i j
    generalize x.1.isLeft = u, y.1.isLeft = v, z.1.isLeft = w
    cases u <;> cases v <;> cases w <;> simp
  refine (sum_eq_sum_iff_of_le (s := univ) (fun l _ => bound l)).mp ?_ l (mem_univ _)
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ, filter_true, card_univ, Tag, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, card_units, sum_const, smul_eq_mul, Key, card_k]
  rw [← n_add_two, ← n_add]
  ring

theorem has_label (l) : ∃ x, S.label x = l := by
  have h := card_pos.mp (show 0 < # {x | S.label x = l} by rw [S.labels_count]; decide)
  obtain ⟨x, h⟩ := h
  exact ⟨x, (mem_filter.mp h).2⟩

theorem sum_label {R : Type} [CommSemiring R] (f : Key q → R)
    : ∑ x, f (S.label x) = 2 * ∑ l, f l := by
  rw [← sum_fiberwise _ S.label, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  calc
    _ = ∑ _x ∈ {x | S.label x = l}, f l := sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
    _ = _ := by rw [sum_const, S.labels_count, nsmul_eq_mul, Nat.cast_ofNat]

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
