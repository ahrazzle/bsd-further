/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Cut
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Generation by specialized levels

For a nonnegative bounded flag, its image is the join of its cuts
specialized up to their respective levels. Just use monotonicity
for one direction. Conversely, this join has to realize at least
the layer integral giving length of the flag: compare the increments
of length below a moving anchor with those on a single specialized
cut (`generation_len`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

/--
Elementary monotone integration bound by a potential whose increments dominate
the right-endpoint sums.
-/
theorem right_bound
    (f g : ℝ → ℝ) (hf : Antitone f)
    {T : ℝ} (hT : 0 ≤ T) (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → (b - a) * f b ≤ g b - g a)
    : (∫ t in (0 : ℝ)..T, f t) ≤ g T - g 0 := by
  -- With `n` equal steps, the left and right endpoint sums differ by `f 0 - f T` times the step.
  have key (n : ℕ) (hn : 0 < n)
      : (∫ t in (0 : ℝ)..T, f t) ≤ g T - g 0 + T / n * (f 0 - f T) := by
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = T / n := ⟨_, rfl⟩
    have pos : 0 ≤ δ := by rw [hδ]; positivity
    have e : δ * n = T := by rw [hδ]; field_simp
    have h := ((hf.comp_monotone (monotone_mul_left_of_nonneg pos)).antitoneOn _).integral_le_sum
      (x₀ := 0) (a := n)
    calc
      _ = δ * ∫ t in (0 : ℝ)..n, f (δ * t) := by
        rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, e]
      _ ≤ ∑ i ∈ Finset.range n, δ * f (δ * i) := by
        simpa [Finset.mul_sum] using mul_le_mul_of_nonneg_left h pos
      _ ≤ ∑ i ∈ Finset.range n, ((g (δ * ↑(i + 1)) - g (δ * i)) +
          δ * (f (δ * i) - f (δ * ↑(i + 1)))) := Finset.sum_le_sum fun i hi => by
        have := inc (δ * i) (δ * ↑(i + 1)) (by positivity) (by gcongr; simp)
          (e ▸ by gcongr; exact Finset.mem_range.mp hi)
        push_cast at this ⊢
        linarith
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub (fun i : ℕ => g (δ * i)),
          Finset.sum_range_sub' (fun i : ℕ => f (δ * i)), e, ← hδ, Nat.cast_zero, mul_zero]
  refine ge_of_tendsto ?_ ((Filter.eventually_gt_atTop 0).mono key)
  simpa using
    ((tendsto_const_div_atTop_nhds_zero_nat T).mul_const (f 0 - f T)).const_add (g T - g 0)

variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} {x : X} {T : ℝ}

theorem len_capped (hT : 0 ≤ T) (hx : InCap 0 T x) : len x = ∫ t in (0 : ℝ)..T, len (cut x t) := by
  rw [len_eq_cut, intervalIntegral.integral_of_le hT,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 T)]
  · exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [tailLen, ht.1.not_ge])
  · intro t ht
    rcases le_or_gt t 0 with h | h
    · simp [tailLen, h, hx.cut_top h]
    · simp [tailLen, h.not_ge, hx.cut_bot (lt_of_not_ge fun le => ht ⟨h, le⟩)]

theorem generation_len
    {S : Obj X → ℝ → Y} (h : IsSpec S)
    (hT : 0 ≤ T) (hx : InCap 0 T x)
    {y : Y} (hub : ∀ t, 0 ≤ t → t ≤ T → S (cut x t) t ≤ y)
    : len x ≤ len y := by
  have hy : 0 ≤ y := (h.nonneg _ _).trans (hub 0 le_rfl hT)
  rw [len_capped hT hx]
  refine (right_bound _
    (fun t => len (y ⊓ anchor t))
    (fun _ _ le => len_mono (antitone_cut x le))
    hT ?_).trans ?_
  · intro a b ha ab hb
    have h0 := ha.trans ab
    have step := gap_mono_left (le_inf (hub b h0 hb) (h.cap _ h0).2) (anchor a)
    rw [gap_eq, gap_eq, h.inf_anchor _ ha ab, h.len _ h0, h.len _ ha, ← sub_mul, inf_assoc,
        inf_eq_right.mpr (anchor_mono ab)]
      at step
    exact step
  · simpa [inf_eq_right.mpr hy] using len_mono (show y ⊓ anchor T ≤ y from inf_le_left)

theorem specialize_anchor (s : IsSpec (specialize R)) (hT : 0 ≤ T) : R (anchor T) = anchor T := by
  have := s.top hT
  rwa [specialize, ind_top, dil_anchor hT, mul_one] at this

theorem specialize_cap (m : Monotone R) (s : IsSpec (specialize R)) (hT : 0 ≤ T) (hx : InCap 0 T x)
    : InCap 0 T (R x) :=
  ⟨(specialize_anchor s le_rfl).ge.trans (m hx.1), (m hx.2).trans_eq (specialize_anchor s hT)⟩

theorem generation
    (m : Monotone R) (s : IsSpec (specialize R)) (hT : 0 ≤ T) (hx : InCap 0 T x)
    (l : len (R x) ≤ len x)
    : IsLUB ((fun t => specialize R (cut x t) t) '' Set.Icc 0 T) (R x) := by
  have hx0 : 0 ≤ x := by simpa using hx.1
  have hub (t : ℝ) : specialize R (cut x t) t ≤ R x := by
    refine m ?_
    rcases le_or_gt t 0 with h | h
    · rw [dil_nonpos h]; exact hx0
    · exact (dil_ind_le h hx0).mpr le_rfl
  have hR := specialize_cap m s hT hx
  constructor
  · rintro _ ⟨t, _, rfl⟩; exact hub t
  intro z hz
  have H (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) : specialize R (cut x t) t ≤ R x ⊓ z :=
    le_inf (hub t) (hz (Set.mem_image_of_mem _ ⟨ht, ht'⟩))
  have hi : InCap 0 T (R x ⊓ z) :=
    ⟨(s.cap _ le_rfl).1.trans (H _ le_rfl hT), inf_le_left.trans hR.2⟩
  exact inf_eq_left.mp (hi.capped.tight.eq_of_len hR.capped.tight inf_le_left
    (l.trans (generation_len s hT hx H)))

end OAI.NumberTheory.HeckeWeil.AR
