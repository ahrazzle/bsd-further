/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
Small telescoping sums in a residue. For the OAI.NumberTheory.RankCircuits project.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth HMeasure

variable {G : Scale} {f : ℕˢ → G.R}

lemma Legal.sum_step (hf : Legal f) (n : ℕˢ) [G.Small (HFin n)] :
    Scale.sum (fun i : HFin n => f (hval i + 1) - f (hval i)) = f n - f 0 := by
  obtain ⟨s,mem,card⟩ : ∃ s : HFinset ℕˢ, (∀ i, i ∈ s ↔ i ≤ n) ∧
      (HFinset.card s : ℝˢ) = hcard (HFin n) + (1 : ℝˢ) := by
    standardize
    exact ⟨Finset.range (n+1), by simp, by simp⟩
  have : G.Light s := ⟨by rw [card]; trop only [G.small_mod (HFin n)]⟩
  obtain ⟨g,h⟩ := hf.approxRes_on (count s)
  simp only [supp_count,mem] at h
  have e := Scale.sum_approx (f := fun i : HFin n => f (hval i + 1) - f (hval i))
    (g := fun i => g (hval i + 1) - g (hval i)) (by legal)
    (fun i => by
      rtrop only [h (hval i) (by standardize; exact i.isLt.le),
        h (hval i + 1) (by standardize; exact i.isLt)])
  have t : hsum (fun i : HFin n => g (hval i + 1) - g (hval i)) = g n - g 0 := by
    standardize
    rw [FMeasure.eval_count, ← Finset.sum_range_sub]
    convert! Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i) n
  rtrop only [e,t,h n le_rfl,h 0 (by standardize; omega)]

/-- A uniform bound on the increments bounds the total increase. -/
theorem Legal.pay_steps (hf : Legal f) {n : ℕˢ} (hn : G.Mod n) (p : G.R)
    (h : ∀ i < n, f (i + 1) ≤ f i + p) :
    f n ≤ f 0 + G.res n * p := by
  have := Scale.small_hFin hn
  rw [← sub_le_iff_le_add', ← hf.sum_step,
    show G.res n * p = Scale.sum (fun _ : HFin n => p) by rw [Scale.sum_const, hcard_hFin]]
  exact Scale.sum_mono (by legal) (by legal)
    (fun i => sub_le_iff_le_add'.mpr (h _ (by standardize; exact i.isLt)))

lemma Legal.descend (hf : Legal f) {n : ℕˢ} (hn : G.Mod n)
    (h : ∀ i < n, f (i + 1) ≤ f i) : f n ≤ f 0 := by
  simpa using hf.pay_steps hn 0 (fun i hi => (h i hi).trans_eq (add_zero _).symm)

lemma Legal.ascend (hf : Legal f) {n : ℕˢ} (hn : G.Mod n)
    (h : ∀ i < n, f i ≤ f (i + 1)) : f 0 ≤ f n :=
  neg_le_neg_iff.mp (Legal.descend (f := fun i => -f i) (by legal) hn
    (fun i hi => neg_le_neg (h i hi)))

/-- The smallest increment is at most the average increment. -/
theorem Legal.nat_step {F : ℕˢ → G.R} (hf : Legal F) {n : ℕˢ} (p : 0 < n) (m : G.Mod n) :
    ∃ i < n, G.res n * (F (i + 1) - F i) ≤ F n - F 0 := by
  have := Scale.small_hFin m
  have : Nonempty (HFin n) := by standardize with p; exact ⟨⟨0, p⟩⟩
  obtain ⟨i, h⟩ := Legal.exists_min (f := fun i : HFin n => F (hval i + 1) - F (hval i)) (by legal)
  refine ⟨hval i, by standardize; exact i.isLt, ?_⟩
  have eq := Scale.sum_const (I := HFin n) (F (hval i + 1) - F (hval i))
  rw [hcard_hFin] at eq
  rw [← eq, ← hf.sum_step]
  exact Scale.sum_mono (by legal) (by legal) h

end OAI.NumberTheory.RankCircuits.NSA
