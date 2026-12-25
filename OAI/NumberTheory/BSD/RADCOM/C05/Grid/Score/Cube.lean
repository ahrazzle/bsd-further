/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Midpoint

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Block
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Maximum principle and model equality

A separately midpoint convex function bounded above on an intervals
product attains an upper bound at corners (`Cube.maximum`). Apply on
the diagonal cube, then two rounds of propagation; `FullProfile.k_eq`
gives the vanishing of the score K−model.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/--
Both blocks varying over the same rectangular box with endpoints in
a subfield.
-/
structure Cube (S : Subfield ℝ) where
  lo : Block
  hi : Block
  lo_in : lo.In S
  hi_in : hi.In S
  le : lo ≤ hi

namespace Cube

variable {S : Subfield ℝ} (c : Cube S)

structure Has (u : Duo) : Prop where
  mem : u.In S
  lo (b) : c.lo ≤ u b
  hi (b) : u b ≤ c.hi

abbrev Ends := Bool → Fin 3 → Bool

def corner (e : Ends) : Duo := fun b i => cond (e b i) (c.hi i) (c.lo i)

theorem has_corner (e : Ends) : c.Has (c.corner e) where
  mem b i := by
    unfold corner
    cases e b i
    · exact c.lo_in i
    · exact c.hi_in i
  lo b i := by
    unfold corner
    cases e b i
    · exact le_rfl
    · exact c.le i
  hi b i := by
    unfold corner
    cases e b i
    · exact c.le i
    · exact le_rfl

/-- Coordinates outside `I` are pinned to one of the endpoints. -/
def Pins (u : Duo) (I : Finset (Bool × Fin 3)) : Prop :=
  ∀ b i, (b, i) ∉ I → u b i = c.lo i ∨ u b i = c.hi i

def Mid (f : Duo → ℝ) : Prop :=
  ∀ u v,
    Duo.Cost S v → c.Has u → c.Has (u + v) → c.Has (u + v + v) → 2 * f (u + v) ≤ f u + f (u + v + v)

variable {c} {u : Duo}

/--
Move both ways until one endpoint pins the chosen coordinate.
Midpoint convexity then doubles any excess over the bound on the smaller faces.
-/
private theorem reflect
    {f : Duo → ℝ} (mid : c.Mid f)
    {I : Finset (Bool × Fin 3)} {k : ℝ} {b i} (bound : ∀ {v}, c.Has v → c.Pins v I → f v ≤ k)
    (hu : c.Has u) (hp : c.Pins u (insert (b, i) I))
    : ∃ v, c.Has v ∧ c.Pins v (insert (b, i) I) ∧ 2 * f u ≤ f v + k := by
  let t := min (u b i - c.lo i) (c.hi i - u b i)
  let d := Duo.cost b (.axis i) t
  have ht : t ∈ S :=
    min_rec'
      (fun z => z ∈ S)
      (S.sub_mem (hu.mem b i) (c.lo_in i)) (S.sub_mem (c.hi_in i) (hu.mem b i))
  have tn : 0 ≤ t := le_min (sub_nonneg.mpr (hu.lo b i)) (sub_nonneg.mpr (hu.hi b i))
  have cost : Duo.Cost S d := .step _ _ ht tn
  have axis : d b i = t := by simp [d, Duo.cost, Ray.vec]
  have off (a j) (h : (a, j) ≠ (b, i)) : d a j = 0 := by
    by_cases e : a = b
    · have ne : j ≠ i := fun e' => h (Prod.ext e e')
      simp [d, Duo.cost, Ray.vec, e, ne]
    · simp [d, Duo.cost, e]
  have side
      (v : Duo) (hv : v.In S) (same : ∀ a j, (a, j) ≠ (b, i) → v a j = u a j) (lo : c.lo i ≤ v b i)
      (hi : v b i ≤ c.hi i)
      : c.Has v ∧ c.Pins v (insert (b, i) I) ∧ (v b i = c.lo i ∨ v b i = c.hi i → f v ≤ k) := by
    have box (a j) : c.lo j ≤ v a j ∧ v a j ≤ c.hi j := by
      by_cases e : (a, j) = (b, i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨lo, hi⟩
      rw [same _ _ e]
      exact ⟨hu.lo a j, hu.hi a j⟩
    have h : c.Has v := ⟨hv, fun a j => (box a j).1, fun a j => (box a j).2⟩
    have p : c.Pins v (insert (b, i) I) := by
      intro a j ha
      rw [same _ _ (fun e => ha (by simp [e]))]
      exact hp _ _ ha
    refine ⟨h, p, fun e => bound h (fun a j ha => ?_)⟩
    by_cases eq : (a, j) = (b, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact e
    exact p a j (by simp [eq, ha])
  have l : t ≤ u b i - c.lo i := min_le_left ..
  have r : t ≤ c.hi i - u b i := min_le_right ..
  obtain ⟨hl, pl, fl⟩ :=
    side (u - d)
      (fun a j => S.sub_mem (hu.mem a j) (cost.mem a j))
      (fun a j h => by simp [off a j h])
      (by simp [axis]; linarith) (by simp [axis]; linarith)
  obtain ⟨hr, pr, fr⟩ :=
    side (u + d) (hu.mem.add cost.mem)
      (fun a j h => by simp [off a j h])
      (by simp [axis]; linarith) (by simp [axis]; linarith)
  have h := mid (u - d) d cost hl
  rw [sub_add_cancel] at h
  rcases le_total (u b i - c.lo i) (c.hi i - u b i) with e | e
  · have le := fl (.inl (by simp [axis, t, min_eq_left e]))
    exact ⟨_, hr, pr, by linarith only [h hu hr, le]⟩
  · have le := fr (.inr (by simp [axis, t, min_eq_right e]))
    exact ⟨_, hl, pl, by linarith only [h hu hr, le]⟩

private theorem Pins.corner' (h : c.Pins u ∅) : ∃ e, u = c.corner e := by
  classical
  use fun b i => decide (u b i ≠ c.lo i)
  funext b i
  by_cases k : u b i = c.lo i
  · simp [corner, k]
  · simpa [corner, k] using (h b i (by simp)).resolve_left k

variable {f : Duo → ℝ} {k : ℝ}

theorem maximum
    (mid : c.Mid f) (bounded : ∃ M, ∀ u, c.Has u → f u ≤ M) (corners : ∀ e, f (c.corner e) ≤ k)
    (hu : c.Has u)
    : f u ≤ k := by
  obtain ⟨M, hM⟩ := bounded
  suffices ∀ I, c.Pins u I → f u ≤ k from
    this Finset.univ (fun b i n => False.elim (n (Finset.mem_univ _)))
  intro I
  induction I using Finset.induction_on generalizing u with
  | empty =>
    intro h
    obtain ⟨e, rfl⟩ := h.corner'
    exact corners e
  | @insert p I _ ih =>
    intro h
    refine le_of_double (P := fun v => c.Has v ∧ c.Pins v (insert p I))
      (fun x hx => hM x hx.1) ?_ ⟨hu, h⟩
    intro x hx
    obtain ⟨v, hv, pv, l⟩ := reflect mid ih hx.1 hx.2
    exact ⟨v, ⟨hv, pv⟩, l⟩

theorem Mid.sub
    (mid : c.Mid f) {g : Duo → ℝ} (aff : ∀ u d, Duo.Cost S d → g u + g (u + d + d) = 2 * g (u + d))
    : c.Mid (fun u => f u - g u) := by
  intro u v cost a b e
  linarith only [aff u _ cost, mid u v cost a b e]

end Cube

/-! ## Diagonal cube -/

namespace Duo

variable (u : Duo)

theorem cap_A : u.cap .A = (u false).a := mul_one _
theorem cap_B : u.cap .B = (u false).b := mul_one _
theorem cap_C : u.cap .C = (u true).a := one_mul _
theorem cap_H : u.cap .H = (u true).b := one_mul _
theorem cap_X : u.cap .X = (u false).b * (u true).b := rfl
theorem cap_Y : u.cap .Y = (u false).det * (u true).a := rfl
theorem cap_Z : u.cap .Z = (u false).a * (u true).det := rfl
theorem cap_D : u.cap .D = (u false).det * (u true).det := rfl

end Duo

namespace FullProfile

def diag (S : Subfield ℝ) : Cube S where
  lo := 0
  hi := ![1, 1, 0]
  lo_in _ := S.zero_mem
  hi_in i := by fin_cases i <;> simp
  le i := by fin_cases i <;> simp

variable {S : Subfield ℝ} {u : Duo}

theorem diag_has (hu : u.Box S) (d : u.Diagonal) : (diag S).Has u where
  mem := hu.1
  lo b i := by
    change 0 ≤ _
    fin_cases i
    · change 0 ≤ u b 0; rw [(u b).coord₀, d b, sub_zero]; exact (hu.2 b).a
    · change 0 ≤ u b 1; rw [(u b).coord₁, d b, sub_zero]; exact (hu.2 b).b
    · exact (d b).ge
  hi b i := by
    fin_cases i
    · change u b 0 ≤ 1; rw [(u b).coord₀, d b, sub_zero]; exact (hu.2 b).le_a
    · change u b 1 ≤ 1; rw [(u b).coord₁, d b, sub_zero]; exact (hu.2 b).le_b
    · exact (d b).le

theorem diag_flat (hu : (diag S).Has u) : u.Diagonal := fun b => le_antisymm (hu.hi b 2) (hu.lo b 2)

theorem diag_box (hu : (diag S).Has u) : u.Box S := by
  refine ⟨hu.mem, fun b => ?_⟩
  have x := diag_flat hu b
  have a : (u b).a = u b 0 := by rw [(u b).coord₀, x, sub_zero]
  have q : (u b).b = u b 1 := by rw [(u b).coord₁, x, sub_zero]
  have p : 0 ≤ u b 0 := hu.lo b 0
  have r : 0 ≤ u b 1 := hu.lo b 1
  refine ⟨⟨a.symm ▸ p, q.symm ▸ r, ?_⟩, ?_, ?_⟩
  · simpa [Block.det, x, a, q] using mul_nonneg p r
  · simpa [x, a] using (show u b 0 ≤ 1 from hu.hi b 0)
  · simpa [x, q] using (show u b 1 ≤ 1 from hu.hi b 1)

private def bit (e : Bool) : ℝ := cond e 1 0

private theorem bit_upper (a b c d : Bool)
    : 2 * min (min (bit b * bit d) (bit a * bit b * bit c)) (bit a * (bit c * bit d)) +
        min (bit b + bit d)
          (min (min (bit a + bit b) (bit a + bit d)) (min (bit c + bit b) (bit c + bit d)))
      ≤ (bit a * bit b) * (bit c * bit d) +
        (bit b * bit d + bit a * bit b * bit c + bit a * (bit c * bit d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit]

variable {v : Duo → Values} (h : FullProfile S v)
include h

theorem corners (e : Cube.Ends)
    : let r := (diag S).corner e
      2 * (v r).t + (v r).k ≤ r.cap .D + (r.cap .X + r.cap .Y + r.cap .Z) := by
  intro r
  have hr : (diag S).Has r := (diag S).has_corner e
  have x (b) := diag_flat hr b
  have a (b) : (r b).a = bit (e b 0) := by
    rw [show bit (e b 0) = r b 0 from rfl, (r b).coord₀, x, sub_zero]
  have q (b) : (r b).b = bit (e b 1) := by
    rw [show bit (e b 1) = r b 1 from rfl, (r b).coord₁, x, sub_zero]
  have g := h.good (diag_box hr)
  refine (add_le_add (mul_le_mul_of_nonneg_left g.upper_t (by norm_num : (0 : ℝ) ≤ 2))
    g.upper_k).trans ?_
  simp only [h.cap (diag_box hr), Duo.cap_X, Duo.cap_Y, Duo.cap_Z, Duo.cap_D,
    Duo.cap_A, Duo.cap_B, Duo.cap_C, Duo.cap_H, Block.det, a, q, x, zero_pow (by decide : 2 ≠ 0),
    sub_zero]
  exact bit_upper ..

/-- The two lower bounds have nonnegative errors, so it suffices to bound their sum. -/
theorem diag_exact (hu : (diag S).Has u) : (v u).ExactT ∧ (v u).ExactK := by
  let err (r : Duo) :=
    2 * (v r).t + (v r).k - (r.cap .D + (r.cap .X + r.cap .Y + r.cap .Z))
  have bound : err u ≤ 0 := by
    refine Cube.maximum (f := err) ?_ ?_ (fun e => sub_nonpos.mpr (h.corners e)) hu
    · intro r d c a b e
      have step := h.step c (diag_box a) (diag_box b) (diag_box e)
      dsimp only [err]
      linarith only [step.mid_t, step.mid_k, c.cap r .D, c.cap r .X, c.cap r .Y, c.cap r .Z]
    · refine ⟨4, fun r a => ?_⟩
      have b := diag_box a
      have t := (h.good b).upper_t.trans (min_le_right ..)
      have k := (h.good b).upper_k.trans (min_le_left ..)
      rw [h.cap b] at t k
      dsimp only [err]
      linarith only [t, k, b.cap_le .Z, b.cap_le .B, b.cap_le .H, b.nonneg .D,
        b.nonneg .X, b.nonneg .Y, b.nonneg .Z]
  have b := diag_box hu
  have t := (h.good b).lower_t
  have k := (h.good b).lower_k
  rw [h.cap b] at t k
  simp only [Values.ExactT, Values.ExactK, h.cap b]
  unfold err at bound
  constructor <;> linarith only [t, k, bound]

/-! ## Propagation -/

theorem t_eq (hu : u.In S) (hs : u.Small 3) : (v u).t = u.cap .D := by
  rw [← h.cap (hs.box hu (by norm_num))]
  symm
  change (v u).ExactT
  rw [show (3 : ℝ) = 1 + 2 by norm_num] at hs
  refine Duo.propagate le_rfl
    (P := fun u => (v u).ExactT)
    (fun _ b d => (h.diag_exact (diag_has b d)).1)
    ?_ hu hs
  intro r d c a x y z
  have b := a.add c.mem
  exact (h.step c ⟨a, x⟩ ⟨b, y⟩ ⟨b.add c.mem, z⟩).down_t

theorem exact_k (hu : u.In S) (hs : u.Small 5) : (v u).ExactK := by
  have le : (1 : ℝ) ≤ 3 := by norm_num
  rw [show (5 : ℝ) = 3 + 2 by norm_num] at hs
  refine
    Duo.propagate le (P := fun u => (v u).ExactK)
      (fun _ b d => (h.diag_exact (diag_has b d)).2) ?_ hu hs
  intro r d c a x y z mid
  have b := a.add c.mem
  have f := b.add c.mem
  apply (h.step c (x.box a le) (y.box b le) (z.box f le)).down_k mid
  rw [h.t_eq a x, h.t_eq f z, h.t_eq b y, c.cap]

theorem k_eq (hu : u.In S) (hs : u.Small 5) : (v u).k = u.model := by
  have a := h.exact_k hu hs
  rw [Values.ExactK, h.cap (hs.box hu (by norm_num))] at a
  unfold Duo.model
  linarith only [a, h.t_eq hu (hs.mono (by norm_num))]

end FullProfile

end OAI.NumberTheory.BSD.RADCOM.C05.Four
