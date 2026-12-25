/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Two-jet interpolation with integral coefficients

For comparing coarse and fine Bose webs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open Polynomial

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

def Tight (v : AbsoluteValue K ℝ) (p : K[X]) := ∀ n, v (p.coeff n) ≤ 1

lemma small_sum (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

namespace Tight

variable {p q : K[X]}

lemma one : Tight v 1 := fun n => by simp [coeff_one]; split <;> simp

lemma var : Tight v X := fun n => by rw [coeff_X]; split <;> simp

lemma neg (hp : Tight v p) : Tight v (-p) := fun n => by simpa using hp n

lemma add (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p+q) := fun n => by
  rw [coeff_add]; exact (hv ..).trans (max_le (hp _) (hq _))

lemma mul (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p*q) := fun n => by
  rw [coeff_mul]
  exact small_sum hv _ _ (fun _ _ => by
    rw [map_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hp _) (v.nonneg _) (hq _))

lemma pow (hp : Tight v p) (hv : IsNonarchimedean v) (n : ℕ) :
    Tight v (p^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hp hv

end Tight

namespace Jet

/--
Two centers 0 and −1. Second expansion reflected, so X(X+1)
has the same jet at both centers.
-/
def atPair : K[X] →ₐ[K] (Bool → K[X]) := AlgHom.pi (fun b => aeval (if b then -(X + 1) else X))

lemma atPair_X (b : Bool) :
    atPair (X : K[X]) b = if b then -(X+1) else X := by
  simp [atPair]

lemma atPair_X_tight (hv : IsNonarchimedean v) (b : Bool) :
    Tight v (atPair X b) := by
  rw [atPair_X]
  split
  · exact (Tight.var.add .one hv).neg
  · exact Tight.var

abbrev Slot := ℕ × Bool

def read (a : Slot) : (Bool → K[X]) →ₗ[K] K :=
  (lcoeff K a.1).comp
    (show (Bool → K[X]) →ₗ[K] K[X] from {
      toFun := fun f => f a.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    })

lemma read_apply (a : Slot) (f : Bool → K[X]) :
    read a f = (f a.2).coeff a.1 := rfl

def quad : K[X] := (X + 1) * X

@[simp] lemma atPair_quad (b : Bool) : atPair (quad : K[X]) b = quad := by
  cases b <;> simp [quad,atPair_X]
  ring

lemma quad_tight (hv : IsNonarchimedean v) : Tight v quad :=
  (Tight.var.add .one hv).mul .var hv

lemma quad_monic : Monic (quad : K[X]) := (monic_X_add_C 1).mul monic_X

@[simp] lemma quad_deg : (quad : K[X]).natDegree = 2 := by
  have h : Monic (X+1 : K[X]) := monic_X_add_C 1
  have e : (X+1 : K[X]).natDegree = 1 := natDegree_X_add_C 1
  rw [quad,h.natDegree_mul monic_X,e,natDegree_X]

lemma coeff_mul_quad_pow (p : K[X]) (n e : ℕ) (h : e ≤ n) :
    (p * quad^n).coeff e = if e = n then p.coeff 0 else 0 := by
  rw [quad,mul_pow,← mul_assoc,coeff_mul_X_pow']
  rcases h.eq_or_lt with rfl | h
  · have c : ((X + 1 : K[X]) ^ e).coeff 0 = 1 := by
      change constantCoeff ((X + 1 : K[X]) ^ e) = _
      rw [map_pow]
      simp
    simp [c]
  · simp [h.not_ge,h.ne]

def color (b : Bool) : K[X] := if b then -X else X + 1

def encode (a : Slot) : K[X] := color a.2 * quad ^ a.1

lemma encode_tight (hv : IsNonarchimedean v) (a) : Tight v (encode a) := by
  refine Tight.mul ?_ ((quad_tight hv).pow hv _) hv
  rw [color]
  split
  · exact Tight.var.neg
  · exact Tight.var.add .one hv

lemma encode_degree (a) : (encode a : K[X]).natDegree ≤ 2*a.1 + 1 := by
  have d : (color a.2 : K[X]).natDegree = 1 := by
    rw [color]
    split
    · simp
    · exact natDegree_X_add_C 1
  rw [encode]
  exact (natDegree_mul_le).trans (by rw [d,natDegree_pow,quad_deg]; omega)

lemma color_value (b c : Bool) :
    (atPair (color b : K[X]) c).coeff 0 = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [color,atPair_X]

lemma prod_encode {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot)
    (h : r.1 ≤ ∑ i, (a i).1) :
    read r (atPair (∏ i, encode (a i))) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  simp only [encode,read_apply,map_prod,map_mul,map_pow,
    Finset.prod_apply, Pi.mul_apply,Pi.pow_apply,atPair_quad]

  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coeff_mul_quad_pow _ _ _ h,
    coeff_zero_prod]
  simp only [color_value]

/-- Monic basis by degree. -/
def radix (n : ℕ) : K[X] := X ^ (n % 2) * quad ^ (n / 2)

lemma radix_monic (n) : Monic (radix n : K[X]) :=
  (monic_X_pow _).mul (quad_monic.pow _)

lemma radix_degree (n) : (radix n : K[X]).natDegree = n := by
  rw [radix,(monic_X_pow _).natDegree_mul (quad_monic.pow _),natDegree_X_pow,
    natDegree_pow,quad_deg]
  omega

lemma radix_tight (hv : IsNonarchimedean v) (n) : Tight v (radix n) :=
  (Tight.var.pow hv _).mul ((quad_tight hv).pow hv _) hv

lemma pair_radix_tight (hv : IsNonarchimedean v) (n b) :
    Tight v (atPair (radix n) b) := by
  simp only [radix,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,atPair_quad]
  exact ((atPair_X_tight hv _).pow hv _).mul ((quad_tight hv).pow hv _) hv

lemma read_radix (r : Slot) (n) (h : r.1 < n/2) :
    read r (atPair (radix n : K[X])) = 0 := by
  rw [read_apply,radix,map_mul,map_pow _ quad,Pi.mul_apply,Pi.pow_apply,atPair_quad,
    coeff_mul_quad_pow _ _ _ h.le,ite_eq_right h.ne]

def spot (i : ℕ) : Slot := (i / 2, decide (i % 2 = 1))

private def sign (i : ℕ) : K := if i % 2 = 1 then -1 else 1

private lemma pivotal {i n : ℕ} (h : i ≤ n) :
    read (spot i) (atPair (radix n : K[X])) = if i = n then sign n else 0 := by
  rw [read_apply,radix,map_mul,map_pow,map_pow,Pi.mul_apply,Pi.pow_apply,
    Pi.pow_apply,atPair_quad,coeff_mul_quad_pow _ _ (spot i).1 (Nat.div_le_div_right h)]
  simp only [atPair_X,sign,spot]
  rcases h.eq_or_lt with rfl | h
  · rcases (show i%2=1 ∨ i%2=0 by omega) with h|h <;> simp [h]
  · rw [ite_eq_right h.ne]
    by_cases e : i/2 = n/2
    · simp [e,show i%2=0 by omega,show n%2=1 by omega]
    · simp [e]

def reconstruct (d : ℕ) (w : ℕ → K) : (Bool → K[X]) →ₗ[K] K :=
  ∑ i ∈ Finset.range (d+1), w i • read (spot i)

/-- The jet reads are triangular on the monic basis with signs on the diagonal,
so they interpolate any functional bounded by one on that basis. -/
private theorem fit (hv : IsNonarchimedean v) (n : ℕ) (L : K[X] →ₗ[K] K)
    (hL : ∀ m, v (L (radix m)) ≤ 1) :
    ∃ w : ℕ → K, (∀ i, v (w i) ≤ 1) ∧ ∀ m < n,
      ∑ i ∈ Finset.range n, w i * read (spot i) (atPair (radix m)) = L (radix m) := by
  induction n generalizing L with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    let b := L (radix n) * sign n
    have hb : v b ≤ 1 := by unfold b sign; split <;> simpa using hL n
    obtain ⟨w, hw, e⟩ := ih (L - b • read (spot n) ∘ₗ atPair.toLinearMap) fun m => by
      refine (sub_eq_add_neg (L (radix m)) _ ▸ hv ..).trans (max_le (hL m) ?_)
      rw [v.map_neg, LinearMap.smul_apply, smul_eq_mul, map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hb (v.nonneg _)
        (pair_radix_tight hv _ _ _)
    refine ⟨Function.update w n b, fun i => ?_, fun m hm => ?_⟩
    · rcases eq_or_ne i n with rfl | h <;> simp [*]
    rw [Finset.sum_range_succ, Function.update_self]
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl | hm
    · rw [Finset.sum_eq_zero fun i hi => by
        have hi := Finset.mem_range.mp hi
        rw [pivotal hi.le, ite_eq_right hi.ne, mul_zero], pivotal le_rfl]
      simp only [b, sign, ite_true, zero_add]
      split <;> simp
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_range.mp hi).ne], e m hm]
      simp

theorem reconstruction (hv : IsNonarchimedean v) (d : ℕ)
    : ∃ w : ℕ → K,
      (∀ i, v (w i) ≤ 1)
        ∧ ∀ p : K[X], p.natDegree ≤ d → reconstruct d w (atPair p) = p.coeff d := by
  obtain ⟨w, hw, e⟩ := fit hv (d + 1) (lcoeff K d) fun m => radix_tight hv m d
  refine ⟨w, hw, fun p hp => ?_⟩
  let S : Sequence K := ⟨radix, fun n => by
    rw [degree_eq_natDegree (radix_monic n).ne_zero, radix_degree]⟩
  have span := S.span_degreeLE (m := d) fun n _ => by
    simp [show (S n).leadingCoeff = 1 from radix_monic n]
  refine LinearMap.eqOn_span (f := reconstruct d w ∘ₗ atPair.toLinearMap) (g := lcoeff K d) ?_
    (span ▸ mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp))
  rintro _ ⟨m, hm, rfl⟩
  simpa [reconstruct] using e m (Nat.lt_succ_of_le hm)

def pulse (a : Slot) : Bool → K[X] := fun b => if a.2 = b then X ^ a.1 else 0

lemma prod_pulse {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot) :
    read r (∏ i, pulse (a i)) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  rw [read_apply, Finset.prod_apply]
  by_cases e : ∀ i, (a i).2 = r.2
  · simp [pulse,e,Finset.prod_pow_eq_pow_sum,coeff_X_pow]
  push Not at e
  obtain ⟨i,hi⟩ := e
  have hz : pulse (a i) r.2 = (0:K[X]) := by simp [pulse,hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,coeff_zero,
    Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp

theorem decompose (f : Bool → K[X]) : ∃ s : Finset Slot, f = ∑ a ∈ s, read a f • pulse a := by
  obtain ⟨n, hn⟩ := (Set.finite_range fun b => (f b).natDegree).bddAbove
  refine ⟨(Finset.range (n + 1)) ×ˢ Finset.univ, ?_⟩
  funext b
  rw [Finset.sum_apply, Finset.sum_product]
  simp [Pi.smul_apply, pulse, read_apply]

  simpa only [smul_eq_C_mul] using (f b).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn ⟨b, rfl⟩))

lemma prod_radix_degree {ι : Type} [Fintype ι] (n : ι → ℕ) :
    (∏ i, radix (n i) : K[X]).natDegree = ∑ i, n i := by
  rw [natDegree_prod _ _ (fun _ _ => (radix_monic _).ne_zero)]
  simp [radix_degree]

lemma prod_radix_coeff {ι : Type} [Fintype ι] (n : ι → ℕ) {d} (h : ∑ i, n i ≤ d) :
    (∏ i, radix (n i) : K[X]).coeff d = if d = ∑ i, n i then 1 else 0 := by
  rw [← prod_radix_degree (K:=K)] at h ⊢
  rcases h.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl]
    exact (monic_prod_of_monic _ _ (fun _ _ => radix_monic _)).coeff_natDegree
  · rw [ite_eq_right h.ne',coeff_eq_zero_of_natDegree_lt h]
