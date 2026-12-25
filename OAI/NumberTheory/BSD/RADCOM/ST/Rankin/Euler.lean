/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import Mathlib.Analysis.PSeries

noncomputable section

open Filter Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST.Rankin

open Real Finset
open Nat (Primes)

@[expose]
public def Band (v : Primes → ℝ) (S : Set Primes) : Prop :=
  ∃ r : ℝ,
    1 < r
      ∧ ∃ C : ℝ, ∀ x : ℝ,
        0 < x
          → ∀ W : Finset (Finset Primes),
            (∀ s ∈ W, (∀ p ∈ s, p ∈ S) ∧ ∏ p ∈ s, (p.val : ℝ) ∈ Set.Ico x (r * x))
              → ∑ s ∈ W, ∏ p ∈ s, v p ≤ C

private lemma geo {α : Type*} (f X : α → ℝ) (V : Finset α)
    (fp : ∀ a, 0 ≤ f a) (hX : ∀ a ∈ V, 1 ≤ X a) {c C : ℝ} (hc : 1 < c)
    (b : ∀ x, 0 < x → ∀ W ⊆ V, (∀ a ∈ W, X a ∈ Set.Ico x (c * x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) : (∑ a ∈ V, f a * X a ^ s) * (1 - c ^ s) ≤ C := by
  classical
  have c0 : 0 < c := by linarith
  have cs : 0 ≤ c ^ s := rpow_nonneg c0.le s
  have C0 : 0 ≤ C := by simpa using b 1 one_pos ∅ (by simp) (by simp)
  choose! n lo hi using fun a ha => exists_nat_pow_near (hX a ha) hc
  have band (i : ℕ) : ∑ a ∈ V with n a = i, f a * X a ^ s ≤ C * (c ^ s) ^ i := by
    have hW : ∀ a ∈ V.filter (n · = i), X a ∈ Set.Ico (c ^ i) (c * c ^ i) := by
      simp only [mem_filter]
      rintro a ⟨ha, rfl⟩
      exact ⟨lo a ha, (hi a ha).trans_eq (pow_succ' c _)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (b _ (pow_pos c0 i) _ (filter_subset _ V) hW) (pow_nonneg cs i))
    rw [sum_mul, ← rpow_natCast, ← rpow_mul c0.le, mul_comm s, rpow_mul c0.le, rpow_natCast]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (pow_pos c0 i) (hW a ha).1 hs.le) (fp a)
  have h1 : 0 ≤ 1 - c ^ s := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hc.le hs.le)
  rw [← sum_fiberwise_of_maps_to (t := range (V.sup n + 1)) (g := n)
    fun a ha => mem_range_succ_iff.mpr (le_sup ha)]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => band i) h1).trans ?_
  rw [← mul_sum, mul_assoc, geom_sum_mul_neg]
  exact mul_le_of_le_one_right C0 (sub_le_self _ (pow_nonneg cs _))

variable {v : Primes → ℝ} {S : Set Primes}

private def factor (v : Primes → ℝ) (ε : ℝ) (p : Primes) := 1 + v p * (p.val : ℝ) ^ (-ε)

private lemma Q (p : Primes) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos

private lemma factor_nonneg (hv : 0 ≤ v) (ε : ℝ) (p : Primes) :
    0 ≤ factor v ε p :=
  add_nonneg zero_le_one (mul_nonneg (hv p) (rpow_nonneg (Q p).le _))

private lemma euler (hv : 0 ≤ v) (hb : Band v S) :
    ∃ r : ℝ, 1 < r ∧ ∃ C, ∀ ε > 0, ∀ V : Finset Primes, (∀ p ∈ V, p ∈ S) →
      (∏ p ∈ V, factor v ε p) * (1 - exp (-(ε * log r))) ≤ C := by
  obtain ⟨r,hr,C,b⟩ := hb
  refine ⟨r,hr,C,fun ε hε V hV => ?_⟩
  have h := geo (fun s => ∏ p ∈ s, v p) (fun s => ∏ p ∈ s, (p.val : ℝ)) V.powerset
    (fun _ => prod_nonneg fun p _ => hv p)
    (fun _ _ => one_le_prod₀ fun p _ => by exact_mod_cast p.property.one_lt.le)
    hr (fun y yp W sub w => b y yp W fun s hs =>
      ⟨fun p hp => hV p (mem_powerset.mp (sub hs) hp), w s hs⟩) (neg_lt_zero.mpr hε)
  unfold factor
  rw [prod_one_add]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hr), mul_neg,
    mul_comm (log r)] at h
  convert h using 2
  apply sum_congr rfl
  intro s _
  rw [← Real.finsetProd_rpow _ _ (fun p _ => (Q p).le), prod_mul_distrib]

private lemma singleton_terms {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h₁ := sum_nonneg (s := s) fun i _ => h i
    nlinarith [h i]

private lemma block (hv : 0 ≤ v) {ε δ c : ℝ} (hε : 0 < ε)
    {n : ℕ} (hδ : ((n : ℝ)+1) * ε ≤ δ)
    (s : Finset Primes) (hs : ∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n+1))
    (h : c ≤ ∑ p ∈ s, logPrime p * v p) :
    1 + c * exp (-δ) / ((n : ℝ)+1) ≤ ∏ p ∈ s, factor v ε p := by
  refine le_trans ?_ (singleton_terms s _ (fun p => mul_nonneg (hv p) (rpow_nonneg (Q p).le _)))
  gcongr
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hlog := (hs p hp).2.le
  rw [rpow_def_of_pos (Q p), mul_comm (v p * _), ← mul_assoc]
  have : 0 ≤ v p := hv p
  gcongr
  · unfold logPrime at hlog
    nlinarith

private lemma growth {b : ℝ} (hb : 1 < b) (N k : ℕ) :
    (k + (N : ℝ) + 1) / (N + 1) * (1 + (b - 1) / (N + 2) * ∑ i ∈ range k, 1 / ((i : ℝ) + 1)) ≤
      ∏ i ∈ range k, (1 + b / (i + (N : ℝ) + 1)) := by
  induction k with
  | zero => simp [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have h : 0 ≤ ∑ i ∈ range k, 1 / ((i : ℝ) + 1) := sum_nonneg fun i _ => by positivity
    have hb' := sub_pos.mpr hb
    generalize ∑ i ∈ range k, 1 / ((i : ℝ) + 1) = H at h
    push_cast
    field_simp
    nlinarith [show 0 ≤ (b - 1) * (k * ((N : ℝ) + 1)) by positivity,
      show 0 ≤ (b - 1) * (b - 1) * H * ((k : ℝ) + 1) by positivity]

private lemma product_lower (hv : 0 ≤ v) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : ∀ n ≥ N, ∃ s : Finset Primes, (∀ p ∈ s, p ∈ S) ∧
      (∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n+1)) ∧
      c ≤ ∑ p ∈ s, logPrime p * v p)
    (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hd : (k + (N : ℝ) + 1) * ε = δ) :
    ∃ V : Finset Primes, (∀ p ∈ V, p ∈ S) ∧
      ∏ i ∈ range k, (1 + c * exp (-δ) / (i + (N : ℝ) + 1)) ≤ ∏ p ∈ V, factor v ε p := by
  classical
  choose s hS hs hlo using (fun i => h (i+N) (by omega))
  refine ⟨(range k).biUnion s, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact hS i p hi
  rw [prod_biUnion]
  · refine prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => ?_)
    rw [← Nat.cast_add]
    apply block hv hε _ _ (hs i) (hlo i)
    rw [← hd]
    push_cast
    gcongr
    exact (mem_range.mp hi).le
  · refine fun i _ j _ hij => disjoint_left.mpr fun p hi hj => hij ?_
    have h₁ := (hs i p hi).1.trans (hs j p hj).2
    have h₂ := (hs j p hj).1.trans (hs i p hi).2
    norm_cast at h₁ h₂
    omega

private lemma exp_loss {ε δ : ℝ} (h : 0 < ε) (h' : ε ≤ δ) :
    ε * exp (-δ) ≤ 1 - exp (-ε) := by
  calc
    _ ≤ ε * exp (-ε) := by gcongr
    _ ≤ (exp ε - 1) * exp (-ε) := by
      gcongr
      linarith [add_one_le_exp ε]
    _ = _ := by rw [sub_mul, ← exp_add]; simp

/-- A geometric band bound precludes an eventual excess in every unit log window. -/
public theorem no_excess (hv : 0 ≤ v) (hb : Band v S) (c : ℝ) (hc : 1 < c)
    : ¬ ∀ᶠ n : ℕ in atTop, ∃ s : Finset Primes, (∀ p ∈ s, p ∈ S) ∧
        (∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n+1)) ∧
        c ≤ ∑ p ∈ s, logPrime p * v p := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨r, hr, C, upper⟩ := euler hv hb
  have hl := log_pos hr
  obtain ⟨δ, hδ, hd⟩ := exists_between (log_pos hc)
  have hc₀ : 0 < c := by linarith
  let b := c * exp (-δ)
  have hb₁ : 1 < b := by
    rw [show b = c / exp δ by simp [b, exp_neg, div_eq_mul_inv], one_lt_div (exp_pos δ)]
    exact (exp_lt_exp.mpr hd).trans_eq (exp_log hc₀)
  let scale := δ * log r * exp (-(δ * log r)) / (N + 1)
  have hq : 0 < (b - 1) / (N + 2) := div_pos (sub_pos.mpr hb₁) (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_atTop_add_const_left _ 1
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hq)).eventually_gt_atTop
      (C / scale)).exists
  let ε := δ / (k + (N : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := div_le_self hδ.le (le_add_of_nonneg_left (by positivity))
  obtain ⟨V, hS, hV⟩ := product_lower hv hc₀ hN k hε (δ := δ) (by unfold ε; field_simp)
  apply (upper ε hε V hS).not_gt
  calc
    C < (1 + (b - 1) / (N + 2) * ∑ i ∈ range k, 1 / ((i : ℝ) + 1)) * scale :=
      (div_lt_iff₀ (by unfold scale; positivity)).mp hk
    _ = (k + (N : ℝ) + 1) / (N + 1) * (1 + (b - 1) / (N + 2) * ∑ i ∈ range k, 1 / ((i : ℝ) + 1)) *
        (ε * log r * exp (-(δ * log r))) := by
      unfold scale ε
      field_simp
    _ ≤ _ :=
      mul_le_mul ((growth hb₁ N k).trans hV)
        (exp_loss (mul_pos hε hl) (mul_le_mul_of_nonneg_right hεδ hl.le))
        (by positivity) (prod_nonneg fun p _ => factor_nonneg hv ε p)

public theorem rankinBound_of_band
    (a : Primes → ℤ) (hb : Band (fun p => ((a p : ℝ) / p.val) ^ 2) Set.univ)
    : RankinBound a := by
  intro c hc h
  apply no_excess (fun _ => sq_nonneg _) hb c hc
  exact h.mono fun _ ⟨s, hs⟩ => ⟨s, fun _ _ => trivial, hs⟩

public lemma rankinBound_congr {a b : Primes → ℤ} (h : RankinBound a)
    (he : ∀ᶠ p in cofinite, b p = a p) : RankinBound b := by
  intro c hc bad
  apply h c hc
  have hf : {p | b p = a p}ᶜ.Finite := he
  obtain ⟨M,hM⟩ := (hf.image logPrime).bddAbove
  filter_upwards [bad, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
    with n hn hMn
  obtain ⟨s,hs,hlo⟩ := hn
  refine ⟨s,hs,hlo.trans_eq (sum_congr rfl fun p hp => ?_)⟩
  rw [show b p = a p from by_contra fun ne =>
    (hs p hp).1.not_ge ((hM ⟨p,ne,rfl⟩).trans hMn)]

end OAI.NumberTheory.BSD.RADCOM.ST.Rankin
