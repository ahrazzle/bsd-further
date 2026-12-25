/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Fill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Filter

variable {k : ℕ}

/-- Centered unit cube corner with positive coordinates on `s`. -/
def corner (s : Finset (Fin k)) : Space k :=
  WithLp.toLp 2 fun i => if i ∈ s then 1 / 2 else -(1 / 2)

lemma corner_neg (s : Finset (Fin k)) : corner sᶜ = - corner s := by
  ext i
  by_cases a : i ∈ s <;> simp [corner, a]

lemma corner_sq (s t : Finset (Fin k)) :
    dist (corner s) (corner t) ^ 2 = (symmDiff s t).card := by
  rw [EuclideanSpace.dist_sq_eq]
  have e : symmDiff s t = Finset.univ.filter (fun i => i ∈ symmDiff s t) := by simp
  rw [e, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;>
    norm_num [corner, Real.dist_eq, Finset.mem_symmDiff, a, b]

/-- One k-cube forces a k-flat. Grow the test set and the cube in the same limit.
The distance between any two test points on a diameter is already forced by the
triangle inequality between the two opposite corners. -/
lemma cube [Laws] (p : Price ℚ (Finset (Fin k)))
    (e : ∀ s t, p.d s t = dist (corner s) (corner t)) :
    Flat k := by
  classical
  let I := ℕ × Finset (Space k)
  have step (i : I) : ∃ q : Price ℚ (Space k), ∀ x ∈ i.2, ∀ y ∈ i.2,
      q.d x y ≤ dist x y ∧ ∀ s : Finset (Fin k),
        2 * i.1 * ‖corner s‖ ≤ dist (-(i.1 : ℝ) • corner s) x + q.d x y +
          dist ((i.1 : ℝ) • corner s) y := by
    let f : Finset (Fin k) ⊕ i.2 → Space k :=
      Sum.elim (fun s => (i.1 : ℝ) • corner s) Subtype.val
    obtain ⟨q, d, cap⟩ := kirsz (p.scale i.1 (by positivity)) f Sum.inl Sum.inl_injective
      (fun s t => by simp [f, e, dist_smul₀])
    let r (x : Space k) : Finset (Fin k) ⊕ i.2 := if h : x ∈ i.2 then .inr ⟨x, h⟩ else .inl ∅
    refine ⟨q.pull r, fun x hx y hy => ?_⟩
    simp only [Price.d_pull, r, dite_eq_left hx, dite_eq_left hy]
    refine ⟨cap .., fun s => ?_⟩
    have path := (d_rect q (.inl sᶜ) (.inr ⟨x, hx⟩) (.inr ⟨y, hy⟩) (.inl s)).trans
      (add_le_add (add_le_add (cap ..) le_rfl) (cap ..))
    rw [d, Price.d_scale, e, corner_neg, dist_comm (-_), dist_eq_norm, sub_neg_eq_add,
      ← two_smul ℝ, norm_smul] at path
    simpa [f, corner_neg, neg_smul, dist_comm y, mul_assoc, mul_left_comm, mul_comm] using path
  choose P ok using step
  let U := Ultrafilter.of (atTop (α := I))
  have large (n : ℕ) (x y : Space k) : ∀ᶠ i : I in U, n ≤ i.1 ∧ x ∈ i.2 ∧ y ∈ i.2 := by
    apply Ultrafilter.of_le _
    filter_upwards [eventually_ge_atTop ((n, {x, y}) : I)] with i hi
    exact ⟨hi.1, hi.2 (by simp), hi.2 (by simp)⟩
  have cap x y : ∀ᶠ i in U, (P i).d x y ≤ dist x y :=
    (large 0 x y).mono fun i h => (ok i x h.2.1 y h.2.2).1
  obtain ⟨q, lim⟩ := ultralimit U P (fun x y => ⟨_, cap x y⟩)
  have c : Contract q := fun x y => le_of_tendsto (lim ..) (cap x y)
  have a s : Exact q (corner s) := by
    refine c.exact fun t _ => ge_of_tendsto (lim ..) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge t
    filter_upwards [large n ((-t) • corner s) (t • corner s)] with i h
    have ht := hn.trans (Nat.cast_le.mpr h.1)
    have path := (ok i _ h.2.1 _ h.2.2).2 s
    rw [neg_smul, neg_smul, dist_neg_neg, dist_eq_norm, ← sub_smul,
      norm_smul_of_nonneg (sub_nonneg.mpr ht)] at path
    rw [neg_smul]
    linarith only [path]
  refine ⟨q, c.fill (fun i => ?_)⟩
  have b : unit i = corner {i} + corner Finset.univ := by
    ext j
    by_cases e : j = i <;> norm_num [unit, corner, e]
  rw [b]
  exact c.add (a _) (a _)

end OAI.NumberTheory.HeckeWeil.Flats.Euc
