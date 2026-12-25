/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Exchange
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Finset
namespace Integral

variable {z K X : ℝ} {H L : ℝ → Set Pair}

/-- At each step `i < N`, the low increment `2 ^ i` cells to the right
bounds the high increment. The extra low cells cover every shift.
If low increments are nonnegative and each low column gains at most `Y`,
some high column gains at most `(1 + z) * Y`. The factor `1 + z` is
the ratio of the two column counts. -/
lemma average_increment {N q m : ℕ} {Y : ℝ} (high low : ℕ → ℕ → ℝ)
    (hq : 0 < q) (room : q + 2 ^ N ≤ m) (count : (m : ℝ) = (1 + z) * q)
    (step : ∀ i < N, ∀ j < q,
      high (i + 1) j - high i j ≤ low (i + 1) (j + 2 ^ i) - low i (j + 2 ^ i))
    (mono : ∀ i < N, ∀ j < m, low i j ≤ low (i + 1) j)
    (bound : ∀ j < m, low N j - low 0 j ≤ Y) :
    ∃ j < q, high N j - high 0 j ≤ (1 + z) * Y := by
  have increments :
      ∑ i ∈ range N, ∑ j ∈ range q, (high (i + 1) j - high i j) ≤
      ∑ i ∈ range N, ∑ j ∈ range m, (low (i + 1) j - low i j) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    apply sum_le_sum_of_injOn (· + 2 ^ i) (fun _ _ _ _ => add_right_cancel)
    · apply image_subset_iff.mpr
      intro j hj
      have shift : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hi'.le
      exact mem_range.mpr ((Nat.add_lt_add_of_lt_of_le (mem_range.mp hj) shift).trans_le room)
    · exact fun j hj => step i hi' j (mem_range.mp hj)
    · exact fun j hj _ => sub_nonneg.mpr (mono i hi' j (mem_range.mp hj))
  -- Sum over scales first to telescope each column.
  have telescope (f : ℕ → ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ range N, ∑ j ∈ range k, (f (i + 1) j - f i j) =
        ∑ j ∈ range k, (f N j - f 0 j) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_range_sub (fun i => f i j) N
  rw [telescope, telescope] at increments
  simp only [← mem_range]
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hq.ne')
  refine increments.trans ?_
  refine (sum_le_card_nsmul _ _ Y (fun j hj => bound j (mem_range.mp hj))).trans ?_
  rw [sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul, count]
  exact le_of_eq (by ring)

/-- At scale `δ * 2 ^ i`, the exchange gap is exactly `2 ^ i` cells
of width `z * δ`. Compare the margin at scale `δ` with that at `z ^ 2`. -/
lemma margin_gain (a : AtWidth H L X K) (hk : 1 ≤ K)
    (hz : 0 < z) (small : z ≤ 1 / 2) {n N : ℕ} (hn : z * n = 1)
    {δ : ℝ} (hδ : 0 < δ) (last : δ * 2 ^ N = z ^ 2) :
    ∃ u ∈ Set.Icc 0 1, margin K z (H u) (z ^ 2) - margin K z (H u) δ ≤
      (1 + z) * (X + 2 * z * K) := by
  let s (i : ℕ) := δ * 2 ^ i
  let u (j : ℕ) := z * δ * j
  let q := n * 2 ^ N
  let m := q + 2 ^ N
  have hz' : z < 1 := by linarith
  have last_scale : s N = z ^ 2 := last
  have double (i) : s (i + 1) = 2 * s i := by
    unfold s
    ring
  have hs (i) : 0 < s i := mul_pos hδ (by positivity)
  have size {i} (hi : i ≤ N) : s i ≤ 1 := by
    calc
      s i ≤ s N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hδ.le
      _ = z ^ 2 := last_scale
      _ ≤ 1 := pow_le_one₀ hz.le hz'.le
  have ratio : z * q = 2 ^ N := by
    simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, hn, one_mul]
  have count : (m : ℝ) = (1 + z) * q := by
    unfold m
    push_cast
    linear_combination -ratio
  have mem {j} (hj : j < m) : u j ∈ Set.Icc 0 1 := by
    refine ⟨mul_nonneg (by positivity) (Nat.cast_nonneg _), ?_⟩
    calc
      u j ≤ z * δ * m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.le) (by positivity)
      _ = (1 + z) * (δ * (z * q)) := by
        rw [count]
        ring
      _ = (1 + z) * z ^ 2 := by rw [ratio, last]
      _ ≤ (1 + 1 / 2) * (1 / 2) ^ 2 := by gcongr
      _ ≤ 1 := by norm_num
  have high_mem {j} (hj : j < q) := mem (hj.trans_le (Nat.le_add_right q (2 ^ N)))
  have low_mem {j} (hj : j < m) : u j ∈ Set.Icc 0 2 :=
    ⟨(mem hj).1, (mem hj).2.trans (by norm_num)⟩
  have qpos : 0 < q := by
    have hn' : 0 < n := Nat.pos_of_ne_zero fun eq => by simp [eq] at hn
    exact Nat.mul_pos hn' (by positivity)
  let high (i j : ℕ) := margin K z (H (u j)) (s i)
  let low (i j : ℕ) := B (L (u j)) ((1 - z) * s i)
  suffices ∃ j < q, high N j - high 0 j ≤ (1 + z) * (X + 2 * z * K) by
    obtain ⟨j, hj, gain⟩ := this
    refine ⟨_, high_mem hj, ?_⟩
    simpa only [high, last_scale, show s 0 = δ by simp [s]] using gain
  apply average_increment high low qpos (m := m) le_rfl count
  · intro i hi j hj
    have shift : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hi.le
    have hl := low_mem (Nat.add_lt_add_of_lt_of_le hj shift)
    have gap : u (j + 2 ^ i) - u j = z * s i := by
      unfold u s
      push_cast
      ring
    have lt : u j < u (j + 2 ^ i) := by
      rw [← sub_pos, gap]
      exact mul_pos hz (hs i)
    have e := a.exchange _ (high_mem hj) _ ⟨lt, hl.2⟩
    rw [gap] at e
    unfold high low
    rw [double]
    exact exchange (okay_of (a.high.choose_spec _ (high_mem hj))) (okay_of (a.low _ hl))
      hz hz' (hs i) (size hi.le) hk e
  · intro i _ j hj
    unfold low
    rw [double]
    have h := hs i
    apply (okay_of (a.low _ (low_mem hj))).mono (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hz'.le)
  · intro j hj
    have h := a.low _ (low_mem hj)
    have ok := okay_of h
    have h₀ := hs 0
    unfold low
    rw [last_scale]
    calc
      _ ≤ B (L (u j)) ((1 - z) * z ^ 2) :=
        sub_le_self _ (ok.nonneg (by positivity))
      _ ≤ X + (1 - z) * z ^ 2 * (K + 1) := ok.le (by positivity) h.2
      _ ≤ X + 1 * z * (2 * K) := by
        gcongr
        all_goals nlinarith
      _ = _ := by ring

lemma width (a : AtWidth H L X K)
    (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) (hz : z = 1/n) :
    ∃ u ∈ Set.Icc 0 1, ∃ h ∈ H u,
      h.x ≤ X + 100*z*(X+K) ∧ h.d ≤ (X + 100*z*(X+K)) / z^2 := by
  have np : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have zp : 0 < z := by rw [hz]; positivity
  have small : z ≤ 1 / 2 := by
    rw [hz]
    gcongr
  have hz' : z < 1 := by linarith
  have ratio : z * n = 1 := by
    rw [hz]
    field_simp
  -- Start far enough down that the uniform deficit bound costs at most z.
  obtain ⟨D, high⟩ := a.high
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (z * (D + 1)) (by norm_num : (1 : ℝ) < 2)
  let δ := z ^ 2 / 2 ^ N
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have last : δ * 2 ^ N = z ^ 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u, hu, gain⟩ := margin_gain a hk zp small ratio hδ last
  have ok := okay_of (high u hu)
  have initial : B (H u) δ ≤ z := by
    refine (ok.le hδ.le (high u hu).2).trans ?_
    unfold δ
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination z * hN.le
  have size : δ ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 2 ^ N)).mpr
    ((pow_le_one₀ zp.le hz'.le).trans (one_le_pow₀ (by norm_num)))
  have bound : margin K z (H u) (z ^ 2) ≤ z + (1 + z) * (X + 2 * z * K) := by
    have hw := w_nonneg zp hz'.le hδ size hk
    unfold margin at gain ⊢
    linear_combination gain + (1 - z) * (initial + hw) + sq_nonneg z
  have cheap : B (H u) (z ^ 2) < X + 100 * z * (X + K) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz'.le)
    unfold margin at bound
    calc
      _ ≤ z * K + (1 + z) * X + 4 * z * K + (1 - z) * (30 * K * z) := by
        linear_combination bound + (1 - z) * w_small zp hz'.le hk +
          z * hk + 2 * z * K * hz'.le
      _ < _ := by
        -- The remaining surplus is (98-100z)zX + (65-70z)zK.
        have hp : 0 < 48 * z * X + 30 * z * K := by positivity
        linear_combination hp + (100 * z * X + 70 * z * K) * small
  obtain ⟨_, ⟨h, hh, rfl⟩, cost⟩ := exists_lt_of_csInf_lt (ok.ne.image _) cheap
  obtain ⟨hx', hd⟩ := ok.pos h hh
  unfold value at cost
  refine ⟨u, hu, h, hh, ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination cost.le + z ^ 2 * hd
  · linarith only [hx', cost, sq_nonneg z]

end Integral

open Filter
variable {K X p : ℝ} {R : Region}

lemma Seed.integrate (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) :
    let z : ℝ := 1/n
    Reach R (X + 100*z*(X+K)) ((X + 100*z*(X+K)) / z^2) := by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩ := hw
  exact Integral.width a hk hx n hn rfl

lemma Seed.precise (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (hp : 0 < p) : ∃ d, Reach R (X+p) d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩ := max_le_iff.mp hn.le
  refine ⟨_, (seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K) = 100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)
