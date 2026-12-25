/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Translation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Finset Filter Topology
open scoped BigOperators

variable {k : ℕ}

/-- Squared-distance tolerance for cube exclusion. -/
lemma exclusion [Laws] (fail : ¬Flat k) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : Price ℚ (Finset (Fin k)),
      ¬ (∀ s t, |hop q s t - (symmDiff s t).card| ≤ η) := by
  by_contra! bad
  choose p near using fun n : ℕ => bad (1 / (n + 1)) (by positivity)
  -- The limit is already prescribed, so closedness of the distance matrices suffices.
  have lim : Tendsto (fun n => (p n).d) atTop (𝓝 fun s t => dist (corner s) (corner t)) := by
    refine tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun t => ?_
    have sq : Tendsto (fun n => hop (p n) s t) atTop (𝓝 (dist (corner s) (corner t) ^ 2)) := by
      rw [corner_sq, tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => near n s t)
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [hop, Real.sqrt_sq (d_nn ..), Real.sqrt_sq dist_nonneg] using sq.sqrt
  let := geometry (Rat.castHom ℂ)
  obtain ⟨q, eq⟩ := (proper (K := ℚ)).isClosed_range.mem_of_tendsto lim
    (.of_forall fun n => ⟨p n, rfl⟩)
  exact fail (cube q (congrFun₂ eq))

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Small scatter in squared distance for each translation. -/
def Concentrated (p : Price ℚ G) (e : ℝ) := ∀ a, scatter (fun x => hop p x (x + a)) ≤ e

/-- Sampling subset sums at a common translate, nearly realizing expected squared distances. -/
lemma sample_cube (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    {e : ℝ} (h : Concentrated p e) (a : Fin k → G) :
    ∃ q : Price ℚ (Finset (Fin k)), ∀ s t,
      |hop q s t - shift (hop p) (∑ i ∈ symmDiff s t, a i)| ≤
        Fintype.card (Finset (Fin k) × Finset (Fin k)) * e := by
  let err d y := |hop p y (y + d) - shift (hop p) d|
  let I := Finset (Fin k) × Finset (Fin k)
  let loss (st : I) x := err (∑ i ∈ symmDiff st.1 st.2, a i) (x + ∑ i ∈ st.1, a i)
  have total : (𝔼 x, ∑ st, loss st x) ≤ Fintype.card I * e := by
    rw [expect_sum_comm]
    have cost st : (𝔼 x, loss st x) ≤ e := (around (err _) _).trans_le (h _)
    simpa using sum_le_card_nsmul univ _ _ (fun st _ => cost st)
  obtain ⟨x, _, l⟩ := exists_le_of_expect_le univ_nonempty total
  refine ⟨p.pull (fun s => x + ∑ i ∈ s, a i), fun s t => ?_⟩
  have id : x + (∑ i ∈ t, a i) = x + (∑ i ∈ s, a i) + ∑ i ∈ symmDiff s t, a i := by
    rw [add_assoc, add_right_inj]
    have as_filter (s : Finset (Fin k)) :
        (∑ i ∈ s, a i) = ∑ i, if i ∈ s then a i else 0 := by
      rw [← sum_filter]
      simp
    rw [as_filter t, as_filter s, as_filter (symmDiff s t), ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases u : i ∈ s <;> by_cases v : i ∈ t <;> simp [u, v, bit, mem_symmDiff]
  rw [hop, Price.d_pull, id]
  exact (single_le_sum (f := fun st => loss st x) (fun _ _ => abs_nonneg _)
    (mem_univ (s, t))).trans l

/-- Near saturation in subadditivity (with uniform budget on component energies) forces near
saturation on each subsum. -/
lemma near_max [Laws] (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    (a : Fin k → G) {w δ : ℝ}
    (edge : ∀ i, shift (hop p) (a i) ≤ w)
    (diag : k * w - δ ≤ shift (hop p) (∑ i, a i)) (s : Finset (Fin k)) :
    |shift (hop p) (∑ i ∈ s, a i) - s.card * w| ≤ δ := by
  -- Adding any list of increments cannot decrease the deficit.
  have more (x : G) (t : Finset (Fin k)) :
      shift (hop p) (x + ∑ i ∈ t, a i) ≤ shift (hop p) x + t.card * w := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [card_insert_of_notMem hi, sum_insert hi, add_comm (a i), ← add_assoc, Nat.cast_succ]
      linarith [subadd p bit (x + ∑ j ∈ t, a j) (a i), edge i]
  have lo := more (∑ i ∈ s, a i) sᶜ
  rw [sum_add_sum_compl] at lo
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by simpa [shift, hop, d_self] using more 0 s))]
  have count : (s.card : ℝ) + sᶜ.card = k := by exact_mod_cast (by simp : s.card + sᶜ.card = k)
  linarith [congrArg (· * w) count]

/--
Energy of any sum of `k` increments is bounded by `ρ * (k * w)` if increments have energy at
most `w` and there's concentration on that scale (`τ * w`).
-/
def Gain (k : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (p : Price ℚ G),
    (∀ x : G, x + x = 0)
      → ∀ (w : ℝ),
        0 < w → Concentrated p (τ * w)
          → ∀ (a : Fin k → G),
            (∀ i, shift (hop p) (a i) ≤ w) → shift (hop p) (∑ i, a i) ≤ ρ * (k * w)

lemma gain [Laws] (fail : ¬Flat k) (k0 : 0 < k) :
    ∃ ρ τ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < τ ∧ Gain k ρ τ := by
  obtain ⟨η, pos, gap⟩ := exclusion fail
  obtain ⟨t, t0, t1⟩ := exists_between (lt_min pos (show 0 < (k : ℝ) by positivity))
  let N := Fintype.card (Finset (Fin k) × Finset (Fin k))
  refine ⟨1 - t / 2 / k, t / 2 / N, ⟨?_, ?_⟩, by unfold N; positivity, ?_⟩
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [(lt_min_iff.mp t1).2]))
  · exact sub_lt_self _ (by positivity)
  intro H _ _ p bit w w0 conc a edge
  by_contra! diag
  rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at diag
  obtain ⟨q, near⟩ := sample_cube p bit conc a
  apply gap (q.scale (Real.sqrt w)⁻¹ (by positivity))
  intro s r
  rw [hop, Price.d_scale, mul_pow, inv_pow, Real.sq_sqrt w0.le]
  apply le_of_mul_le_mul_right _ w0
  rw [show ∀ x, |x| * w = |x * w| by simp [abs_mul, abs_of_pos w0], sub_mul,
    mul_right_comm, inv_mul_cancel₀ w0.ne', one_mul]
  apply (abs_sub_le _ (shift (hop p) (∑ i ∈ symmDiff s r, a i)) _).trans
  apply (add_le_add (near s r) (near_max p bit a edge diag.le _)).trans
  change (N : ℝ) * _ + _ ≤ _
  rw [← mul_assoc, mul_div_cancel₀ _ (by unfold N; positivity)]
  nlinarith [(lt_min_iff.mp t1).1]

end OAI.NumberTheory.HeckeWeil.Flats.Euc
