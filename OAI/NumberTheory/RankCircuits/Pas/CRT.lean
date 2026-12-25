/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.RankCircuits.Place.Complete
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real Square Filter

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
lemma fin_same_below {q : Nat.Primes} (v : FinEmb K p) (w : FinEmb K q)
    (h : ∀ a, ‖v a‖ = ‖w a‖) : p = q := by
  have e := h p.val
  rw [map_natCast,map_natCast,cp_norm_p] at e
  have lt : ‖(p.val : Cp q)‖ < 1 := by
    rw [← e]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have d := cp_norm_nat_lt.mp lt
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp d).symm)

/-- Approximate prescribed targets above a single prime and a common center at the other finite places. -/
lemma approx_prime (d : ℕ) (hd : d ≠ 0) (x : FinEmb K p → K) (z : K)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y : K, (∀ σ : Arch K, ‖σ y‖ ≤ exp (adelicCost K + log d)) ∧
      (∀ v : FinEmb K p, ‖v (y - x v)‖ ≤ ‖(d : Cp p)‖) ∧
      (∀ q ≠ p, ∀ v : FinEmb K q, ‖v (y - z)‖ ≤ ‖(d : Cp q)‖) := by
  let targets : Place K → K
    | .arch _ => -z
    | .fin ⟨q,v⟩ => if h : q = p then x (h ▸ v) - z else 0
  have support : ∀ᶠ v in cofinite, targets v = 0 := by
    filter_upwards [(Set.finite_range (Place.arch (K:=K))).compl_mem_cofinite,
      (Set.finite_range (fun v : FinEmb K p => Place.fin ⟨p,v⟩)).compl_mem_cofinite]
    rintro (σ|⟨q,v⟩) h k
    · exact (h ⟨_,rfl⟩).elim
    by_cases he : q = p
    · subst q; exact (k ⟨_,rfl⟩).elim
    simp [targets,he]
  have good : ∀ {v w : Place K}, v.abs = w.abs → targets v = targets w := by
    rintro (σ|⟨j,v⟩) (τ|⟨r,w⟩) e
    · rfl
    · exact (Divisor.arch_fin_ne _ _ e).elim
    · exact (Divisor.arch_fin_ne _ _ e.symm).elim
    have he : ∀ a, ‖v a‖ = ‖w a‖ := DFunLike.congr_fun e
    obtain rfl := fin_same_below v w he
    by_cases eq : j=p
    · subst j; simp [targets,hx v w he]
    simp [targets,eq]
  have dne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let a : Divisor K := Divisor.arch (adelicCost K) + Divisor.prin (d : K)
  obtain ⟨b, _, h⟩ := AdFrame.approx a (by simp [a]) targets support good
  have fin {p} (v : FinEmb K p) :
      ‖v (b - targets (.fin ⟨p,v⟩))‖ ≤ ‖(d : Cp p)‖ := by
    specialize h (.fin ⟨p,v⟩)
    simp only [a,Divisor.add_apply,Divisor.arch_fin,zero_add,Divisor.prin_apply] at h
    change ‖v _‖ ≤ exp (log ‖v _‖) at h
    rwa [exp_log (norm_pos_iff.mpr ((map_ne_zero v).mpr dne)), map_natCast] at h
  refine ⟨b + z,fun σ => ?_,fun v => ?_,fun q ne v => ?_⟩
  · have u := h (.arch σ)
    simp only [targets,sub_neg_eq_add,a,Divisor.add_apply,Divisor.arch_arch,
      Divisor.prin_apply] at u
    change ‖σ _‖ ≤ exp (_ + log ‖σ _‖) at u
    simpa only [map_natCast,Complex.norm_natCast] using u
  · rw [show b + z - x v = b - targets (.fin ⟨p,v⟩) by simp only [targets,dite_eq_left]; ring]
    exact fin v
  · simpa [targets,ne] using fin v

lemma small_lift (d : ℕ) (x : FinEmb K p → K)
    (h : ∀ v : FinEmb K p, ‖v (x v)‖ ≤ 1)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y : K, IsIntegral ℤ y ∧
      (∀ σ : Arch K, ‖σ y‖ ≤ exp (adelicCost K + d * log p.val)) ∧
      (∀ v : FinEmb K p, ‖v (y - x v)‖ ≤ (p.val : ℝ)⁻¹ ^ d) := by
  obtain ⟨y,arch,aim,away⟩ := approx_prime (p.val ^ d) (pow_ne_zero _ p.prop.ne_zero) x 0 hx
  have nn (q : Nat.Primes) : ‖((p.val ^ d : ℕ) : Cp q)‖ ≤ 1 := by
    rw [cp_norm_nat]
    simpa using Padic.norm_int_le_one (p:=q.val) (p.val ^ d)
  refine ⟨y,integral_of_fin ?_,?_,fun v => ?_⟩
  · intro q v
    by_cases e : q = p
    · subst q
      rw [← sub_add_cancel y (x v),map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((aim v).trans (nn p)) (h v))
    · simpa only [sub_zero] using (away q e v).trans (nn q)
  · simpa only [Nat.cast_pow,log_pow] using arch
  · simpa only [Nat.cast_pow,norm_pow,cp_norm_p] using aim v

lemma small_lift_matrix {I J : Type*} [Finite I] [Finite J] [Nonempty J]
    (d : ℕ) (X : FinEmb K p → Matrix I J K)
    (h : ∀ (v : FinEmb K p) i j, ‖v (X v i j)‖ ≤ 1)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → X v = X w) :
    ∃ Y : Matrix I J K, Integral Y ∧
      rowHt Y ≤ adelicCost K + d * log p.val + log (Nat.card J) ∧
      (∀ (v : FinEmb K p) i j,
        ‖v (Y i j - X v i j)‖ ≤ (p.val : ℝ)⁻¹ ^ d) := by
  choose y ok arch fin using fun i j =>
    small_lift d (fun v => X v i j) (fun v => h v i j) (fun v w e => by rw [hx v w e])
  refine ⟨Matrix.of y,ok,?_,fun v i j => fin i j v⟩
  let := Fintype.ofFinite J
  rw [rowHt_le,Nat.card_eq_fintype_card]
  refine ⟨?_,fun σ i => ?_⟩
  · have a : 0 ≤ log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    have b : 0 ≤ log (Fintype.card J) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have := rdLog_nonneg K
    unfold adelicCost; positivity
  · rw [exp_add,exp_log (by positivity),mul_comm]
    exact (Finset.sum_le_sum (fun j _ => arch i j σ)).trans_eq (by simp)

end OAI.NumberTheory.RankCircuits.Pas
