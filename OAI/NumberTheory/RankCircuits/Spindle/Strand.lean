/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spindle.Surface
import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface IsLocalRing

variable {p : Nat.Primes} {f : ℕ+}
local notation "R" => Surface p f

structure Strand (ζ : R →+* Cp p) (ξ : R) : Prop where
  zero : ζ ξ = 0
  bound (x) : ‖ζ x‖ ≤ 1
  lt : ‖ζ u‖ < 1
  pos : 0 < ‖ζ u‖
  mass : ∃ i, ‖Base.age i (con ξ)‖ = ‖(p.val : Cp p)‖

namespace Strand

variable {ζ : Surface p f →+* Cp p} {ξ : Surface p f} (H : Strand ζ ξ)
include H

omit H in
lemma p_lt : ‖(p.val : Cp p)‖ < 1 := by
  rw [cp_norm_p]; exact inv_lt_one_of_one_lt₀ (W.q_gt p)

lemma pivot : ∃ a, IsUnit a ∧ con ξ = (p.val : Base p f) * a := by
  obtain ⟨i,hi⟩ := H.mass
  obtain ⟨a,e⟩ := (Base.p_dvd (con ξ)).mpr
    (mt (Base.unit _ i).mp (hi.trans_lt p_lt).ne)


  rw [e,map_mul,map_natCast,norm_mul] at hi
  exact ⟨a,(Base.unit _ i).mpr ((mul_eq_left₀ (norm_ne_zero_iff.mpr
    (W.p_unit p).ne_zero)).mp hi),e⟩

lemma regular : IsRegular ξ := by
  rw [isRegular_iff_ne_zero]
  rintro rfl
  obtain ⟨a,u,e⟩ := H.pivot
  exact mul_ne_zero Base.p_prime.ne_zero u.ne_zero (by rw [← e,map_zero])

lemma peel (x : R) (hx : ¬ IsUnit x) : ∃ a b, x = u * a + ξ * b := by
  obtain ⟨y,hy,e⟩ := H.pivot
  obtain ⟨c,h⟩ : con ξ ∣ con x := by
    rw [e, ← hy.dvd_mul_right]
    apply mul_dvd_mul_right
    exact (Base.p_dvd _).mpr (mt (unit x).mpr hx)
  obtain ⟨a,ha⟩ := (u_dvd (x - ξ * inB c)).mpr (by simp [h])
  exact ⟨a,inB c,sub_eq_iff_eq_add.mp ha⟩

omit H in
/-- Removing a factor of `u` modulo `ξ` strictly enlarges the ideal
when the remaining factor is nonzero modulo `ξ`. -/
private lemma peel_lt {a : R} (ha : ¬ ξ ∣ a) :
    Ideal.span {u * a, ξ} < Ideal.span {a, ξ} := by
  refine lt_of_le_not_ge ?_ (fun h => ?_)
  · rw [Ideal.span_insert, Ideal.span_insert a]
    exact sup_le_sup (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)) le_rfl
  have mem : a ∈ Ideal.span {a, ξ} := Ideal.subset_span (by simp)
  obtain ⟨c, d, e⟩ := Ideal.mem_span_pair.mp (h mem)
  have hu : IsUnit (1 - c * u) :=
    isUnit_one_sub_self_of_mem_nonunits _ (fun h =>
      u_prime.not_isUnit (isUnit_of_mul_isUnit_right h))
  apply ha
  apply hu.dvd_mul_left.mp
  rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add'.mpr e.symm]
  exact dvd_mul_left _ _

lemma form (x : R) (hx : ¬ ξ ∣ x) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ξ ∣ x - u^n * a := by
  induction e : Ideal.span {x, ξ} using IsNoetherian.induction generalizing x with
  | hgt I ih =>
    by_cases h : IsUnit x
    · exact ⟨0, x, h, by simp⟩
    obtain ⟨a, b, rfl⟩ := H.peel x h
    have ha : ¬ ξ ∣ a := fun d =>
      hx (dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _))
    rw [Ideal.span_pair_add_right_mul] at e
    obtain ⟨n, c, hc, hd⟩ := ih _ (e ▸ peel_lt ha) a ha rfl
    refine ⟨n + 1, c, hc, ?_⟩
    rw [pow_succ', mul_assoc, add_sub_right_comm, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

lemma kills {x} (h : ξ ∣ x) : ζ x = 0 := by
  obtain ⟨_,rfl⟩ := h
  rw [map_mul,H.zero,zero_mul]

lemma dvd (x : R) : ξ ∣ x ↔ ζ x = 0 := by
  refine ⟨H.kills,fun h => ?_⟩
  by_contra hn
  obtain ⟨n,a,ha,e⟩ := H.form x hn
  have e' := H.kills e
  rw [map_sub,sub_eq_zero,h,map_mul,map_pow] at e'
  exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp H.pos)) (ha.map _).ne_zero e'.symm

lemma unit_norm (x : R) : IsUnit x ↔ ‖ζ x‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := h.exists_right_inv
    refine (H.bound x).antisymm ?_
    rw [← norm_one (α := Cp p),← map_one ζ, ← e,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H.bound _)
  · intro h
    by_contra hn
    obtain ⟨a,b,rfl⟩ := H.peel x hn
    rw [map_add,map_mul,map_mul,H.zero,zero_mul,add_zero,norm_mul] at h
    exact ((mul_le_of_le_one_right H.pos.le (H.bound a)).trans_lt H.lt).ne h

lemma normalized (x : R) (hx : ζ x ≠ 0) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ζ x = ζ u ^ n * ζ a := by
  obtain ⟨n,a,ha,e⟩ := H.form x (mt H.kills hx)
  rw [H.dvd,map_sub,map_mul,map_pow,sub_eq_zero] at e
  exact ⟨n,a,ha,e⟩

lemma equation (e : ℕ) (he : e ≠ 0) (hv : ‖ζ u‖^e = ‖(p.val:Cp p)‖) :
    ∃ a b : R, IsUnit a ∧ IsUnit b ∧ ξ = (p.val:R) * a - u^e * b := by
  have hp : ζ (p.val : R) ≠ 0 := by simpa using (W.p_unit p).ne_zero
  obtain ⟨n, c, hc, hd⟩ := H.form (p.val : R) (mt H.kills hp)
  have h := H.kills hd
  rw [map_sub, sub_eq_zero, map_mul, map_pow] at h
  have en := congrArg norm h
  rw [norm_mul, norm_pow, (H.unit_norm _).mp hc, mul_one, map_natCast, ← hv] at en
  obtain rfl := (pow_right_strictAnti₀ H.pos H.lt).injective en.symm

  -- Taking constant terms gives p = p * (y * con d).
  obtain ⟨d, hd⟩ := hd
  have g := congrArg con hd
  obtain ⟨y, -, hy⟩ := H.pivot
  rw [map_sub, map_natCast, map_mul, map_pow, con_u, zero_pow he, zero_mul,
    sub_zero, map_mul, hy, mul_assoc] at g
  have hinv : y * con d = 1 := by
    apply mul_left_cancel₀ Base.p_prime.ne_zero
    rw [mul_one, ← g]
  have du := (unit d).mpr (IsUnit.of_mul_eq_one_right y hinv)
  obtain ⟨a, ea⟩ := du.exists_right_inv
  have ha := IsUnit.of_mul_eq_one_right d ea
  exact ⟨a, c * a, ha, hc.mul ha, by rw [← mul_assoc, ← sub_mul, hd, mul_assoc, ea, mul_one]⟩

/-- A norm inequality gives an integral multiplier, even when both values vanish. -/
lemma mul_of_norm_le (x y : R) (h : ‖ζ x‖ ≤ ‖ζ y‖) : ∃ c, ζ x = ζ c * ζ y := by
  by_cases hx : ζ x = 0
  · exact ⟨0, by simp [hx]⟩
  have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  obtain ⟨m, a, ha, ea⟩ := H.normalized x hx
  obtain ⟨n, b, hb, eb⟩ := H.normalized y hy
  rw [ea, eb, norm_mul, norm_mul, norm_pow, norm_pow,
    (H.unit_norm _).mp ha, (H.unit_norm _).mp hb, mul_one, mul_one] at h
  have hnm : n ≤ m := (pow_right_strictAnti₀ H.pos H.lt).le_iff_ge.mp h
  obtain ⟨c, hc⟩ := mul_dvd_mul (pow_dvd_pow (u : R) hnm) (hb.dvd : b ∣ a)
  refine ⟨c, ?_⟩
  rw [ea, eb, mul_comm (ζ c), ← map_pow, ← map_mul, hc, map_mul, map_mul, map_pow]

lemma quotient (x y : R) (h : ‖ζ x‖ ≤ ‖ζ y‖) : ζ x / ζ y ∈ ζ.range := by
  by_cases hy : ζ y = 0
  · simp [hy]
  obtain ⟨c, hc⟩ := H.mul_of_norm_le x y h
  exact ⟨c, (eq_div_iff hy).mpr hc.symm⟩

open IntermediateField

lemma lifts {K : Type} [Field K] [NumberField K] (v : FinEmb K p)
    (t : K) (ht : ℚ⟮t⟯ = ⊤) (h : v t ∈ ζ.range)
    (x : K) (hx : ‖v x‖ ≤ 1) : v x ∈ ζ.range := by
  let L := Subfield.closure (ζ.range : Set (Cp p))
  let I : IntermediateField ℚ K :=
    (L.comap v).toIntermediateField (by intro q; simp)
  have h' : v x ∈ L := by
    change x ∈ I
    exact (ht ▸ adjoin_simple_le_iff.mpr (show t ∈ I from Subfield.subset_closure h) :
      (⊤ : IntermediateField ℚ K) ≤ I) (mem_top)
  rw [show L = Subfield.closure ↑ζ.range from rfl,
    Subfield.mem_closure_iff,Subring.closure_eq] at h'
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩ := h'
  rw [← e] at hx ⊢
  by_cases hb : ζ b = 0
  · simp [hb]
  rw [norm_div,div_le_one (norm_pos_iff.mpr hb)] at hx
  exact H.quotient _ _ hx

end Strand

end OAI.NumberTheory.RankCircuits.Spindle
