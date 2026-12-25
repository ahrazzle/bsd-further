/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.GK.Num
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open PowerSeries

/-- Integral series over R. -/
def ink (R : Subring ℂ) : Subring ℂ⟦X⟧ :=
  (PowerSeries.map R.subtype).range

variable {R : Subring ℂ} {A B : ℂ⟦X⟧} {c : ℂ}

lemma mem_ink : A ∈ ink R ↔ ∀ i, coeff i A ∈ R := by
  constructor
  · rintro ⟨B,rfl⟩ i
    rw [coeff_map]
    exact (coeff i B).property
  · intro h
    refine ⟨mk (fun i => ⟨_, h i⟩), ?_⟩
    ext i
    rw [coeff_map, coeff_mk]
    rfl

lemma ink_C (h : c ∈ R) : C c ∈ ink R := by
  rw [mem_ink]
  intro i
  rw [coeff_C]
  split
  · exact h
  · exact zero_mem _

lemma ink_mono {S : Subring ℂ} (h : R ≤ S) : ink R ≤ ink S :=
  fun _ hA => mem_ink.mpr fun _ => h (mem_ink.mp hA _)

lemma ink_rescale (hc : c ∈ R) (h : A ∈ ink R) : rescale c A ∈ ink R := by
  rw [mem_ink] at h ⊢
  intro i
  rw [coeff_rescale]
  exact mul_mem (pow_mem hc _) (h _)

lemma ink_expand (h : A ∈ ink R) (k : ℕ) (hk : k ≠ 0) :
    expand k hk A ∈ ink R := by
  rw [mem_ink] at h ⊢
  intro i
  rw [coeff_expand]

  split
  · exact h _
  · exact zero_mem _

lemma ink_map {S : Subring ℂ} (σ : ℂ →+* ℂ) (hσ : ∀ c ∈ R, σ c ∈ S)
    (h : A ∈ ink R) : PowerSeries.map σ A ∈ ink S :=
  mem_ink.mpr fun i => by rw [coeff_map]; exact hσ _ (mem_ink.mp h _)

open Finset in
lemma jet_step (S : AddSubgroup ℂ) {i : ℕ} (hi : 0 < i)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (h : ∀ a b, 0 < a → 0 < b → a+b = i → coeff a A * coeff b B ∈ S) :
    coeff i (A*B) - (coeff i A + coeff i B) ∈ S := by
  rw [coeff_mul, ← sub_sub]
  have e₁ : (i,0) ∈ antidiagonal i := mem_antidiagonal.mpr (add_zero _)
  have e₂ : (0,i) ∈ ((antidiagonal i).erase (i,0)) :=
    mem_erase.mpr ⟨by simp [hi.ne], mem_antidiagonal.mpr (zero_add _)⟩
  rw [← sum_erase_add _ _ e₁]
  simp only [coeff_zero_eq_constantCoeff, hb, mul_one, add_sub_cancel_right]
  rw [← sum_erase_add _ _ e₂]
  simp only [coeff_zero_eq_constantCoeff, ha, one_mul, add_sub_cancel_right]
  apply sum_mem
  rintro ⟨a,b⟩ hm
  simp only [mem_erase, mem_antidiagonal, ne_eq, Prod.mk.injEq] at hm
  exact h a b (by omega) (by omega) hm.2.2

structure Jet (n : ℕ) (A : ℂ⟦X⟧) : Prop where
  unit : constantCoeff A = 1
  van i : 0 < i → i < n → coeff i A = 0

lemma rescale_C (c d : ℂ) : rescale c (C d) = C d := by
  ext (_|n) <;> simp [coeff_rescale, coeff_C]

namespace Jet

variable {n i : ℕ}

lemma shrink (h : Jet n A) (hi : i ≤ n) : Jet i A :=
  ⟨h.unit, fun j hj hj' => h.van j hj (hj'.trans_le hi)⟩

lemma push (h : Jet n A) (hz : coeff n A = 0) : Jet (n+1) A := by
  refine ⟨h.unit, fun j hj hj' => ?_⟩
  rcases eq_or_ne j n with rfl|hne
  · exact hz
  · exact h.van j hj (by omega)

lemma one (n) : Jet n 1 :=
  ⟨map_one _, fun i hi _ => by simp [coeff_one, hi.ne']⟩

lemma step (h : Jet n A) (hb : constantCoeff B = 1) (hi : 0 < i) (hin : i ≤ n) :
    coeff i (A*B) = coeff i A + coeff i B :=
  sub_eq_zero.mp (jet_step ⊥ hi h.unit hb (fun a b ha hb e => by
    rw [h.van a ha (by omega), zero_mul]
    exact zero_mem _))

lemma mul (ha : Jet n A) (hb : Jet n B) : Jet n (A*B) := by
  refine ⟨by rw [map_mul,ha.unit,hb.unit,one_mul], fun i hi hin => ?_⟩
  rw [ha.step hb.unit hi hin.le, ha.van _ hi hin, hb.van _ hi hin, add_zero]

lemma pow (h : Jet n A) (k : ℕ) : Jet n (A^k) := by
  induction k with
  | zero => rw [_root_.pow_zero]; exact one n
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma coeff_pow (h : Jet n A) (hn : 0 < n) (k : ℕ) :
    coeff n (A^k) = k * coeff n A := by
  induction k with
  | zero => simp [coeff_one, hn.ne']
  | succ k ih =>
    rw [pow_succ, (h.pow k).step h.unit hn le_rfl, ih]
    rw [Nat.cast_succ, add_mul, one_mul]

lemma root {k : ℕ} (hk : k ≠ 0) (h : Jet n (A^k)) (ha : constantCoeff A = 1) :
    Jet n A := by
  refine ⟨ha, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hin
    have hv : Jet i A := ⟨ha, fun j hj hji => ih j hji hj (hji.trans hin)⟩
    have e := h.van i hi hin
    rw [hv.coeff_pow hi] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hk)

lemma rescale (h : Jet n A) (c : ℂ) : Jet n (rescale c A) := by
  refine ⟨?_, fun i hi hin => by rw [coeff_rescale,h.van i hi hin,mul_zero]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp [h.unit]

lemma expand (h : Jet n A) (k) (hk) : Jet (n*k) (expand k hk A) := by
  refine ⟨?_, fun i hi hin => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_expand]
    simp [h.unit]
  rw [coeff_expand]
  split
  · next hd =>
    exact h.van _ (Nat.div_pos (Nat.le_of_dvd hi hd) (by omega))
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hin)
  · rfl

lemma map (h : Jet n A) (σ : ℂ →+* ℂ) : Jet n (PowerSeries.map σ A) := by
  refine ⟨?_, fun i hi hin => by rw [coeff_map, h.van i hi hin,map_zero]⟩
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h.unit,map_one]

lemma adjust (hn : 0 < n) (hc : c ∈ R) :
    ∃ D ∈ ink R, Jet n D ∧ coeff n D = c ∧ ∃ E ∈ ink R, D * E = 1 := by
  let F : R⟦X⟧ := 1 + monomial n ⟨c,hc⟩
  have hf : coeff 0 F = 1 := by
    rw [show F = _ from rfl, map_add,coeff_monomial, ite_eq_right hn.ne, add_zero]
    simp
  have hu : IsUnit F := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,hf]
    exact isUnit_one
  obtain ⟨G,e⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨_,⟨F,rfl⟩,⟨?_,?_⟩,?_,_,⟨G,rfl⟩,by rw [← map_mul,e,map_one]⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,hf,map_one]
  · intro i hi hin
    simp [coeff_map, F, coeff_one, hi.ne', coeff_monomial, hin.ne]
  · simp [coeff_map, F, coeff_one, hn.ne']

end Jet


/-- Nonconstant coefficients of Dᵖ divisible by p² implies D integral. -/
lemma ink_root {p : ℕ} (hp : p ≠ 0) (ha : constantCoeff A = 1)
    (h : ∀ i, 0 < i → coeff i (A^p) / p^2 ∈ R) : A ∈ ink R := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let S := R.toAddSubgroup.comap
    (AddMonoidHom.mk' (fun x : ℂ => x / p^2) (fun _ _ => add_div ..))
  have all (i : ℕ) : 0 < i → ∀ k : ℕ, coeff i (A^k) / p ∈ R := by
    refine Nat.strongRecOn i fun i ih hi => ?_
    have rem (k : ℕ) : (coeff i (A^k) - k * coeff i A) / p^2 ∈ R := by
      induction k with
      | zero => simp [coeff_one, hi.ne']
      | succ k hk =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul,
          ← sub_add_sub_cancel _ (coeff i (A^k) + coeff i A) _,
          add_sub_add_right_eq_sub, add_div]
        refine add_mem (jet_step S hi (by rw [map_pow, ha, one_pow]) ha ?_) hk
        rintro a b ha hb rfl
        change _ / _ ∈ R
        rw [sq, ← div_mul_div_comm]
        exact mul_mem (ih a (Nat.lt_add_of_pos_right hb) ha k)
          (by simpa only [pow_one] using ih b (Nat.lt_add_of_pos_left ha) hb 1)
    have e := sub_mem (h i hi) (rem p)
    rw [← sub_div, sub_sub_cancel, sq, mul_div_mul_left _ _ hp'] at e
    intro k
    simpa only [sq, ← div_div, div_mul_cancel₀ _ hp',
      ← mul_div_assoc, ← add_div, sub_add_cancel] using
      add_mem (mul_mem (rem k) (natCast_mem R p)) (mul_mem (natCast_mem R k) e)
  apply mem_ink.mpr
  rintro (_|i)
  · simp [ha]
  · simpa only [pow_one, div_mul_cancel₀ _ hp'] using
      mul_mem (all (i+1) (Nat.succ_pos _) 1) (natCast_mem R p)

/-- An integral portrait at filter index n, recording *exact* coefficient there. -/
def Fleck (R : Subring ℂ) (p n : ℕ) (F : ℂ⟦X⟧) (b : ℂ) : Prop :=
  ∃ c ∈ R, ∃ H ∈ ink R, ∃ A ∈ ink R,
    Jet n A ∧ coeff n A = b ∧ F = C c * H^p * A


namespace Fleck

variable {p n m : ℕ} {F F' : ℂ⟦X⟧} {b b' : ℂ}

lemma ink_mem (h : Fleck R p n F b) : F ∈ ink R := by
  obtain ⟨_,hc,_,hh,_,ha,_,_,rfl⟩ := h
  exact mul_mem (mul_mem (ink_C hc) (pow_mem hh _)) ha

lemma value (h : Fleck R p n F b) : b ∈ R := by
  obtain ⟨_,_,_,_,_,ha,_,rfl,_⟩ := h
  exact mem_ink.mp ha _

lemma shrink (h : Fleck R p n F b) (hm : 0 < m) (hmn : m < n) :
    Fleck R p m F 0 := by
  obtain ⟨_,hc,_,hh,_,ha,hj,_,rfl⟩ := h
  exact ⟨_,hc,_,hh,_,ha,hj.shrink hmn.le,hj.van _ hm hmn,rfl⟩

lemma widen {S : Subring ℂ} (h : Fleck R p n F b) (le : R ≤ S) :
    Fleck S p n F b := by
  obtain ⟨_,hc,_,hh,_,ha,hj,hb,rfl⟩ := h
  exact ⟨_,le hc,_,ink_mono le hh,_, ink_mono le ha,hj,hb,rfl⟩

lemma one (hn : 0 < n) : Fleck R p n 1 0 :=
  ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, .one _, by simp [coeff_one, hn.ne'], by simp⟩

lemma mul (h : Fleck R p n F b) (h' : Fleck R p n F' b') (hn : 0 < n) :
    Fleck R p n (F*F') (b+b') := by
  obtain ⟨_,hc,_,hh,_,ha,hj,rfl,rfl⟩ := h
  obtain ⟨_,hc',_,hh',_,ha',hj',rfl,rfl⟩ := h'
  refine ⟨_, mul_mem hc hc', _,mul_mem hh hh', _, mul_mem ha ha', hj.mul hj',
    hj.step hj'.unit hn le_rfl, ?_⟩
  rw [map_mul, mul_pow]
  ring

lemma rescale (h : Fleck R p n F b) (hc : c ∈ R) :
    Fleck R p n (rescale c F) (c^n*b) := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hd,_,ink_rescale hc hh,_,ink_rescale hc ha,hj.rescale c,
    coeff_rescale ..,by rw [map_mul,map_mul,map_pow,rescale_C]⟩

lemma expand (h : Fleck R p n F b) (k) (hk) :
    Fleck R p (n*k) (expand k hk F) b := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hd,_,ink_expand hh k hk,_,ink_expand ha k hk,hj.expand k hk,
    by simp [coeff_expand,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)],
    by rw [map_mul,map_mul,map_pow, expand_C]⟩


lemma map {S : Subring ℂ} (h : Fleck R p n F b) (σ : ℂ →+* ℂ)
    (hs : ∀ x ∈ R, σ x ∈ S) : Fleck S p n (PowerSeries.map σ F) (σ b) := by
  obtain ⟨_,hd,_,hh,_,ha,hj,rfl,rfl⟩ := h
  exact ⟨_,hs _ hd,_,ink_map σ hs hh,_,ink_map σ hs ha,hj.map σ,
    coeff_map .., by rw [map_mul,map_mul,map_pow,map_C]⟩

lemma push (h : Fleck R p n F b) (hn : 0 < n) (hp : p ≠ 0) (hb : b/p ∈ R) :
    ∃ z, Fleck R p (n+1) F z := by
  obtain ⟨D,hd,jd,ed,E,he,e⟩ := Jet.adjust hn (neg_mem hb)
  obtain ⟨c,hc,H,hh,A,ha,ja,eb,rfl⟩ := h
  refine ⟨_,_,hc,_,mul_mem hh he,_, mul_mem ha (pow_mem hd p), ?_,rfl,?_⟩
  · apply (ja.mul (jd.pow p)).push
    rw [ja.step (jd.pow p).unit hn le_rfl, jd.coeff_pow hn, ed, eb, mul_neg,
      mul_div_cancel₀ _ (by exact_mod_cast hp), add_neg_cancel]
  · calc C c*H^p*A = C c*H^p*A*(D*E)^p := by rw [e, one_pow,mul_one]
         _ = _ := by rw [mul_pow,mul_pow]; ring

lemma scaled_root {q : Primes} (h : Fleck (atP q) p n (F^p) b) (hp : p ≠ 0)
    (hc : c ∈ atP q) (hn : c^n / p^2 ∈ atP q) :
    PowerSeries.rescale c F ∈ ink (atP q) := by
  by_cases hf : F = 0
  · simp [hf]
  have factor {X Y Z : ℂ⟦X⟧} (hx : X ≠ 0) (e : X^p = Y^p * Z) :
      ∃ T, X = Y * T ∧ T^p = Z := by
    obtain ⟨T, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hp).mp ⟨Z, e⟩
    rw [mul_pow] at e
    exact ⟨T, rfl, mul_left_cancel₀ (pow_ne_zero p (left_ne_zero_of_mul hx)) e⟩
  obtain ⟨d, hd, H, hh, A, ha, j, _, e⟩ := h
  rw [mul_comm (C d), mul_assoc] at e
  obtain ⟨G, rfl, eg⟩ := factor hf e
  let z := constantCoeff G
  have ez : z^p = d := by simpa [j.unit] using congrArg constantCoeff eg
  rw [← ez, map_pow] at eg
  obtain ⟨D, eq, rfl⟩ := factor (right_ne_zero_of_mul hf) eg
  have hz : z ≠ 0 := fun h0 => right_ne_zero_of_mul hf (by simpa [h0] using eq)
  have hu : constantCoeff D = 1 :=
    mul_left_cancel₀ hz (by simpa using congrArg constantCoeff eq.symm)
  rw [eq, map_mul, map_mul, rescale_C]
  refine mul_mem (ink_rescale hc hh) (mul_mem (ink_C (atP_pow hp (ez.symm ▸ hd))) ?_)
  refine ink_root hp ((j.root hp hu).rescale c).unit ?_
  intro i hi
  rw [← map_pow, coeff_rescale]
  rcases lt_or_ge i n with hil | hin
  · simp [j.van i hi hil]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [pow_add, mul_assoc, mul_div_right_comm]
  exact mul_mem hn (mul_mem (pow_mem hc _) (mem_ink.mp ha _))

end Fleck
end OAI.NumberTheory.RankCircuits.XL.GK
