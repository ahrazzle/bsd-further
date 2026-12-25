/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Grid

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Geo

variable
  {S M K X : Type} [DecidableEq S] [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
public theorem real_between
    (L : Layout M X)
    (T : X → K)
    (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i, z i} = t * W {a i, b i} ∧ W {z i, b i} = (1 - t) * W {a i, b i})
    : p.real (L.map z) T ≤ (1 - t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  let q := QPrice.ofUnitPrice p
  have hd (x y : S) : q.dist x y = W {x,y} := by
    rw [q.dist_eq]
    exact QPrice.ofPrice_width _ _ _ (by simp)
  change q.real (L.map z) T ≤ (1 - t) * q.real (L.map a) T + t * q.real (L.map b) T
  have same (u : M → S) (he : ∀ i ∈ L.supp, q.dist (u i) (z i) = 0)
      : q.real (L.map u) T = q.real (L.map z) T := by
    simpa only [zero_mul, abs_nonpos_iff, sub_eq_zero] using
      q.move_le L T u z (d := 0) (fun i hi => (he i hi).le)
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp [same a (fun i hi => by rw [hd, (h i hi).1, zero_mul])]
  rcases ht.2.eq_or_lt with rfl | ht₁
  · simp [same b (fun i hi => by rw [q.dist_comm, hd, (h i hi).2, sub_self, zero_mul])]
  by_cases hs : L.supp.Nonempty
  swap
  · rw [same a (fun i hi => (hs ⟨i, hi⟩).elim), same b (fun i hi => (hs ⟨i, hi⟩).elim)]
    linarith
  by_cases hT : T = 0
  · simp [hT]
  -- Restrict the grid to the active legs.
  let := L.finite_supp.fintype
  let r (i : M) : L.supp := if hi : i ∈ L.supp then ⟨i, hi⟩ else ⟨hs.choose, hs.choose_spec⟩
  let N := L.map r
  have hm (f : M → S) : N.map (fun j => f j.val) = L.map f := by
    unfold N
    rw [← Layout.map_comp]
    exact L.map_congr (fun i hi => by simp [r, hi])
  rw [← hm a, ← hm b, ← hm z]
  let site (j : L.supp) : Knot → S
    | .L => a j
    | .R => b j
    | .M => z j
  let len (j : L.supp) := q.dist (a j) (b j)
  have self (x : S) : q.dist x x = 0 := by simp [hd, p.width_singleton]
  have grid (j : L.supp) (i k : Knot)
      : q.dist (site j i) (site j k) = |coord t i - coord t k| * len j := by
    have hz : q.dist (a j) (z j) = t * len j ∧ q.dist (z j) (b j) = (1 - t) * len j := by
      simp only [len, hd]
      exact h _ j.property
    cases i <;> cases k
    all_goals
      simp only [site, len, coord, sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero,
        zero_mul, one_mul, self, abs_of_pos ht₀, abs_of_pos (sub_pos.mpr ht₁)]
    · exact hz.1
    · exact q.dist_comm ..
    · rw [q.dist_comm, hz.2]
    · rw [q.dist_comm, hz.1]
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁), hz.2]
  -- The grid is exact, so interpolation needs no drift term.
  let o := a hs.choose
  obtain ⟨c, hc⟩ :=
    (Set.finite_range (fun jk : L.supp × Knot =>
      max (vol (N.Leg jk.1)) (q.dist o (site jk.1 jk.2)))).bddAbove
  have hb (j : L.supp) (k : Knot) : vol (N.Leg j) ≤ max 0 c ∧ q.dist o (site j k) ≤ max 0 c :=
    max_le_iff.mp ((hc ⟨(j, k), rfl⟩).trans (le_max_right 0 c))
  let f (w : Grid L.supp) := q.real (N.map (place site w)) T
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, interp⟩ :=
    landscape (f := f) (show t ∈ Set.Ioo 0 1 from ⟨ht₀, ht₁⟩) (length := len)
      (lt_add_of_pos_right _ hε) (le_max_left 0 c)
  have hi :=
    interp q site o (by rw [self]; exact le_max_left ..)
      (fun j k => (hb j k).2)
      (fun j i k => by simpa [grid] using hη.le)
      N T
      (fun j => (hb j .L).1)
      (fun w => q.val_le_real (N.map (place site w)) T)
  simpa only [q.val_eq_real _ hT, WithBot.coe_le_coe] using! hi

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
