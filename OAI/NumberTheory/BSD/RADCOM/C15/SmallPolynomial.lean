/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Algebra.Polynomial.OfFn

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C15

open Polynomial Finset Filter

/--
Required properties: nonzero integral polynomial with bounded degree/coefficients,
satisfying homogeneous ideal conditions up to given multiplicities. Our homogeneous
variables are ordered **affine variable first**, homogenizing variable second.
-/
public structure SmallPolynomial (S : Finset Nat.Primes) (L h : ℕ) (f : ℤ[X]) : Prop where
  h_pos : 0 < h
  dvd : ∀ q ∈ S, q.val * L ∣ h
  ne_zero : f ≠ 0
  degree : f.natDegree ≤ h
  coeff : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (8 * h)
  congruence
    : ∀ q ∈ S, ∃ A B,
      f.homogenize h
        = (MvPolynomial.X 1 * MvPolynomial.X 0 ^ q.val
                - MvPolynomial.X 0 * MvPolynomial.X 1 ^ q.val)
              ^ (h / (q.val * L))
            * A
          + (q.val : MvPolynomial _ ℤ) ^ (h / (q.val * L)) * B

namespace SmallPolynomial

private lemma mass {P : Nat.Primes → Prop} (hP : ∀ᶠ q in cofinite, P q) (L : ℕ) :
    ∃ S : Finset Nat.Primes, (∀ q ∈ S, P q) ∧
      (∑ q ∈ S, Real.log q.val / q.val) ∈ Set.Icc ((L:ℝ) ^ 2) (L ^ 2 + 1/2 : ℝ) := by
  classical
  let w (q : Nat.Primes) := Real.log q.val / q.val
  have large : ∃ S : Finset Nat.Primes, (L:ℝ) ^ 2 < ∑ q ∈ S with P q, w q := by
    by_contra! bd
    have ht : Summable fun q => if P q then w q else 0 := by
      refine summable_of_sum_le (c := (L:ℝ) ^ 2) ?_ (fun S => by simpa only [sum_filter] using bd S)
      exact fun q => ite_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity)) le_rfl
    have hw : Summable w := ht.congr_cofinite (hP.mono fun _ h => ite_eq_left h)
    apply Nat.Primes.not_summable_one_div
    refine (hw.div_const (Real.log 2)).of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    have hq : (2:ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hq) (by positivity)
  -- Removing any prime from a minimal witness leaves at most L².
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT _ large
  refine ⟨S.filter P, fun _ h => (mem_filter.mp h).2, hS.prop.le, ?_⟩
  obtain ⟨q, hq⟩ := nonempty_of_sum_ne_zero (ne_of_gt (lt_of_le_of_lt (sq_nonneg _) hS.prop))
  have hrest := le_of_not_gt (hS.not_prop_of_lt (erase_ssubset (mem_filter.mp hq).1))
  rw [← sum_erase_add _ _ hq, ← filter_erase]
  refine add_le_add hrest ?_
  have hpos := q.property.pos
  rw [div_le_iff₀ (by positivity)]
  have h := Real.log_le_sub_one_of_pos (show 0 < (q.val:ℝ)/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- The first `q*r` coefficients of the remainder, recorded modulo `q^r`. -/
private def transcript (q r : ℕ) (g : ℤ[X]) (i : Fin (q * r)) : ZMod (q ^ r) :=
  (((g %ₘ ((X ^ q - X) ^ r)).coeff i : ℤ) : ZMod (q ^ r))

private lemma homogenize_pow (g : ℤ[X]) (d : ℕ) (hd : g.natDegree ≤ d) (r : ℕ) :
    (g ^ r).homogenize (d*r) = g.homogenize d ^ r := by
  simpa [mul_comm] using homogenize_finsetProd (s := range r) (p := fun _ => g)
    (n := fun _ => d) (fun _ _ => hd)

private lemma congruence_of_transcript_eq {q r h : ℕ} (hq₃ : 3 ≤ q)
    {g g' : ℤ[X]} (hdeg : (g-g').natDegree ≤ 3*h/4)
    (hte : transcript q r g = transcript q r g') :
    ∃ A B, (g-g').homogenize h =
      (MvPolynomial.X 1 * MvPolynomial.X 0 ^ q -
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ q) ^ r * A +
      (q : MvPolynomial _ ℤ) ^ r * B := by
  have hq : 1 < q := by omega
  let f := g-g'
  let P : ℤ[X] := X ^ q - X
  let M : ℤ[X] := P ^ r
  have hm : M.Monic := (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)).pow _
  have hd : P.natDegree = q := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow]
  have hdm : M.natDegree = q*r := by
    unfold M
    rw [natDegree_pow, hd, Nat.mul_comm]
  have hrm : (C (((q^r : ℕ) : ℤ))) ∣ (f %ₘ M) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i < q*r
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold f
      rw [sub_modByMonic, coeff_sub, Int.cast_sub]
      exact sub_eq_zero.mpr (congrFun hte ⟨i,hi⟩)
    · rw [coeff_eq_zero_of_degree_lt]
      · exact dvd_zero _
      · exact (degree_modByMonic_lt _ hm).trans_le
          (degree_le_of_natDegree_le (hdm.le.trans (not_lt.mp hi)))
  obtain ⟨b,hb⟩ := hrm
  -- A short polynomial is already its remainder, so only the scalar term survives.
  by_cases short : f.natDegree < q*r
  · rw [(modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero, hdm]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast short))] at hb
    refine ⟨0, b.homogenize h, ?_⟩
    change f.homogenize h = _
    rw [hb, homogenize_C_mul]
    simp
  -- Division frees q*r degrees. Only the extra r homogenizing factors need padding.
  have hpad : 3*r ≤ q*r := Nat.mul_le_mul_right r hq₃
  change f.natDegree ≤ 3*h/4 at hdeg
  have hr : (q+1)*r ≤ h := by rw [Nat.add_mul, one_mul]; omega
  let a := f /ₘ M
  let d := h-(q+1)*r
  have ha : a.natDegree ≤ d := by
    unfold a d
    rw [natDegree_divByMonic _ hm, hdm, Nat.add_mul, one_mul]
    omega
  refine ⟨a.homogenize d, b.homogenize h, ?_⟩
  change f.homogenize h = _
  rw [← modByMonic_add_div f M, hb, add_comm, homogenize_add, homogenize_C_mul]
  congr 1
  · conv_lhs => arg 2; rw [show h = (q+1)*r + d by unfold d; omega]
    rw [homogenize_mul _ _ (hdm.le.trans (Nat.mul_le_mul_right _ (by omega))) ha]
    unfold M
    rw [homogenize_pow _ _ (by omega)]
    simp [P, mul_comm]
  · simp

private lemma fewer_codes {S : Finset Nat.Primes} {h L N : ℕ} (hh : 0 < h) (hL : 1 ≤ L)
    {r : Nat.Primes → ℕ} (hr : ∀ q ∈ S, q.val * L * r q = h)
    (hN : Real.exp (2 * h) < N)
    (hmass : ∑ q ∈ S, Real.log q.val / q.val ≤ (L:ℝ) ^ 2 + 1/2) :
    ∏ q ∈ S, (q.val ^ r q) ^ (q.val * r q) < N ^ (3*h/4 + 1) := by
  have hh' : 0 < (h:ℝ) := by positivity
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hN' : 0 < (N:ℝ) := (Real.exp_pos _).trans hN
  have hq (q : Nat.Primes) : 0 < (q.val:ℝ) := by exact_mod_cast q.property.pos
  rw [← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_prod, Nat.cast_pow]
  have pos (q : Nat.Primes) : 0 < ((q.val : ℝ) ^ r q) ^ (q.val * r q) := by
    have := hq q
    positivity
  rw [← Real.log_lt_log_iff (prod_pos fun q _ => pos q) (by positivity),
    Real.log_prod (fun q _ => (pos q).ne'), Real.log_pow]
  calc
    _ = ((h:ℝ) / L) ^ 2 * ∑ q ∈ S, Real.log q.val / q.val := by
      rw [mul_sum]
      refine sum_congr rfl fun q hqs => ?_
      rw [Real.log_pow, Real.log_pow, ← hr q hqs]
      push_cast
      have := hq q
      field_simp
    _ ≤ ((h:ℝ) / L) ^ 2 * ((L:ℝ) ^ 2 * (3/2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact hmass.trans (by linarith only [one_le_pow₀ hL' (n := 2)])
    _ = (3*(h:ℝ)/4) * (2*h) := by field_simp; ring
    _ < _ := by
      have hl : 2 * (h:ℝ) < Real.log N :=
        (Real.lt_log_iff_exp_lt hN').mpr hN
      have hd : 3*(h:ℝ)/4 ≤ ↑(3*h/4+1 : ℕ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : 3*h ≤ (3*h/4+1)*4)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hl (by positivity))
        (mul_le_mul_of_nonneg_right hd ((show 0 < 2 * (h:ℝ) by positivity).trans hl).le)

private lemma build {S : Finset Nat.Primes} {h L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hlarge : ∀ q ∈ S, 3 ≤ q.val)
    (hdvd : ∀ q ∈ S, q.val * L ∣ h)
    (hmass : ∑ q ∈ S, Real.log q.val / q.val ≤ (L:ℝ) ^ 2 + 1/2) :
    ∃ f, SmallPolynomial S L h f ∧ ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (2 * h) := by
  let r (q : Nat.Primes) := h / (q.val * L)
  have hr (q) (hq : q ∈ S) : q.val * L * r q = h := Nat.mul_div_cancel' (hdvd q hq)
  let N := ⌊Real.exp (2 * h)⌋₊ + 1
  have hN : Real.exp (2 * h) < N := by
    unfold N; push_cast; exact Nat.lt_floor_add_one _
  let poly (a : Fin (3*h/4+1) → Fin N) : ℤ[X] :=
    ofFn _ fun i => (a i).val
  have (q : Nat.Primes) : NeZero (q.val ^ r q) := ⟨pow_ne_zero _ q.property.ne_zero⟩
  let code (a : Fin (3*h/4+1) → Fin N) (q : S) : Fin (q.val.val * r q) → ZMod (q.val.val ^ r q) :=
    transcript q.val.val (r q) (poly a)
  obtain ⟨a,b,hab,hte⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have ht := fewer_codes hh hL hr hN hmass
    rw [← prod_attach] at ht
    exact ht)
  have deg (z) : (poly z).natDegree ≤ 3*h/4 :=
    Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos _) _)
  have de : (poly a - poly b).natDegree ≤ 3*h/4 :=
    (natDegree_sub_le ..).trans (max_le (deg _) (deg _))
  have tight (i : ℕ) : |((poly a - poly b).coeff i : ℝ)| ≤ Real.exp (2 * h) := by
    by_cases hi : i < 3*h/4+1
    · simp only [coeff_sub, poly, ofFn_coeff_eq_val_of_lt _ hi, Int.cast_sub, Int.cast_natCast]
      have le (n : Fin N) : (n.val : ℝ) ≤ Real.exp (2 * h) :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by positivity))
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ (by positivity)).trans (le _),
        (sub_le_self _ (by positivity)).trans (le _)⟩
    · rw [coeff_eq_zero_of_natDegree_lt (de.trans_lt (by omega))]
      simp [Real.exp_nonneg]
  refine ⟨poly a - poly b, ⟨hh, hdvd, sub_ne_zero.mpr ?_, de.trans (by omega),
    fun i => (tight i).trans (Real.exp_le_exp.mpr (by gcongr; norm_num)), ?_⟩, tight⟩
  · intro he
    apply hab
    ext i
    exact_mod_cast congrFun (injective_ofFn _ he) i
  · intro q hq
    exact congruence_of_transcript_eq (hlarge q hq) de (congrFun hte ⟨q,hq⟩)

/-- At every positive scale the auxiliary polynomial can have coefficients at most exp(2h). -/
public theorem exists_many_tight {P : Nat.Primes → Prop} (hP : ∀ᶠ q in cofinite, P q) {L : ℕ} (hL : 0 < L)
    : ∃ S : Finset Nat.Primes,
      (∀ q ∈ S, P q) ∧ (L : ℝ) ^ 2 ≤ ∑ q ∈ S, Real.log q.val / q.val
        ∧ ∃ h f, SmallPolynomial S L h f ∧ ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (2 * h) := by
  have hlarge : ∀ᶠ q : Nat.Primes in cofinite, 3 ≤ q.val := by
    have h : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite
    exact h.eventually (eventually_ge_atTop 3)
  obtain ⟨S, hS, hlo, hhi⟩ := mass (hP.and hlarge) L
  exact ⟨
    S,
    fun q hq => (hS q hq).1,
    hlo,
    ∏ q ∈ S, q.val * L,
    build (prod_pos fun q _ => Nat.mul_pos q.property.pos hL) hL
      (fun q hq => (hS q hq).2)
      (fun q hq => dvd_prod_of_mem _ hq)
      hhi
  ⟩

/-- The coefficient estimate required by the multiplier construction. -/
public theorem exists_many {P : Nat.Primes → Prop} (hP : ∀ᶠ q in cofinite, P q) {L : ℕ} (hL : 4 ≤ L)
    : ∃ S : Finset Nat.Primes,
      (∀ q ∈ S, P q) ∧ (L : ℝ) ^ 2 ≤ ∑ q ∈ S, Real.log q.val / q.val
        ∧ ∃ h f, SmallPolynomial S L h f := by
  obtain ⟨S, hS, hm, h, f, hf, _⟩ := exists_many_tight (L := L) hP (by omega)
  exact ⟨S, hS, hm, h, f, hf⟩

end SmallPolynomial

end OAI.NumberTheory.BSD.RADCOM.C15
