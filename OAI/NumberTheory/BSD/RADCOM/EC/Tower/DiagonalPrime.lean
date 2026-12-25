/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Diagonalize
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-!
# Integral diagonalization safe at one odd prime

Diagonalize a graded integral width by an integral change of coordinates
with an integral two-sided inverse up to scaling prime to a given odd prime.

Over the ring of p-local coefficients we find good pivots: choose among
possible diagonal values one of minimum valuation, then use that 4 is
invertible. Apply general graded diagonalization; clear denominators.
-/

noncomputable section
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

/-- Right multiples of `x` by elements of `R`. -/
private def multiples (R : QSubring) (x : ℍ) : AddSubgroup ℍ :=
  (AddSubgroup.ofClass R).map (AddMonoidHom.mulLeft x)

variable {R : QSubring} {x y z : ℍ}

private lemma mul_mem_multiples (h : y ∈ multiples R x) (hz : z ∈ R) :
    y * z ∈ multiples R x := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u * z, mul_mem (S := QSubring) hu hz, (mul_assoc ..).symm⟩

variable {p : ℕ}

private def den (hp : p.Prime) : Submonoid ℕ where
  carrier := {n | ¬p ∣ n}
  one_mem' := hp.not_dvd_one
  mul_mem' ha hb := by simpa [hp.dvd_mul] using And.intro ha hb

variable (hp : p.Prime) (g : Prop) (c : Color)

local notation "L" => QSubring.denom (Color.intCoeff g c) (den hp)

private lemma inv_mem_local {u : ℤ} (hu : ¬(p : ℤ) ∣ u) : (u : ℍ)⁻¹ ∈ L := by
  have u0 : (u : ℍ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hu (h ▸ dvd_zero _)
  refine ⟨u.natAbs, mt Int.natCast_dvd.mpr hu, ?_⟩
  rw [nsmul_eq_mul, Nat.cast_natAbs]
  rcases abs_choice u with h | h
  · rw [h, mul_inv_cancel₀ u0]; exact one_mem _
  · rw [h, Int.cast_neg, neg_mul, mul_inv_cancel₀ u0]; exact neg_mem (one_mem _)

private lemma exists_fraction {a : ℝ} (ha : (a : ℍ) ∈ L) :
    ∃ n : ℤ, ¬(p : ℤ) ∣ n ∧ ∃ m : ℤ, a * n = m := by
  obtain ⟨n, hn, hm⟩ := ha
  rw [nsmul_eq_mul, ← Quaternion.coe_natCast, ← Quaternion.coe_mul,
    Color.ofReal_mem_intCoeff] at hm
  obtain ⟨m, hm⟩ := hm
  exact ⟨n, mt Int.natCast_dvd_natCast.mp hn, m, by rw [mul_comm, hm, Int.cast_natCast]⟩

/-- A numerator with the fewest factors `p` divides every other one, up to a unit. -/
private lemma least_divisor (D : Set ℝ) (hD : D.Nonempty) (hm : ∀ a ∈ D, (a : ℍ) ∈ L) :
    ∃ d ∈ D, ∀ a ∈ D, (a : ℍ) ∈ multiples L d := by
  choose! n hn m hm using fun a ha => exists_fraction hp g c (hm a ha)
  have n0 {a} (ha : a ∈ D) : (n a : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => hn a ha (h ▸ dvd_zero _)
  obtain ⟨d, hd, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (· ∈ D) (fun a => emultiplicity (p : ℤ) (m a)) hD
  refine ⟨d, hd, fun a ha => ?_⟩
  have hle : emultiplicity (p : ℤ) (m d) ≤ emultiplicity (p : ℤ) (m a) :=
    (le_total _ _).elim id (hmin ha)
  have hda := hm d hd
  have haa := hm a ha
  by_cases hf : FiniteMultiplicity (p : ℤ) (m d)
  · obtain ⟨u, hu, hpu⟩ := hf.exists_eq_pow_mul_and_not_dvd
    obtain ⟨w, hw⟩ := pow_dvd_of_le_emultiplicity (hf.emultiplicity_eq_multiplicity ▸ hle)
    have u0 : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hpu (h ▸ dvd_zero _)
    refine ⟨((w * n d * (u : ℝ)⁻¹ * (n a : ℝ)⁻¹ : ℝ) : ℍ), ?_, ?_⟩
    · change _ ∈ L
      push_cast
      exact mul_mem (mul_mem (mul_mem (intCast_mem _ w) (intCast_mem _ _))
        (inv_mem_local hp g c hpu)) (inv_mem_local hp g c (hn a ha))
    · refine (Quaternion.coe_mul ..).symm.trans (congrArg _ ?_)
      rw [hu, Int.cast_mul] at hda
      rw [hw, Int.cast_mul] at haa
      field_simp [n0 hd, n0 ha]
      linear_combination (w : ℝ) * hda - u * haa
  · have hz : m a = 0 := by
      rw [emultiplicity_eq_top.mpr hf, top_le_iff, emultiplicity_eq_top,
        Int.finiteMultiplicity_iff, Int.natAbs_natCast] at hle
      exact of_not_not fun h => hle ⟨hp.ne_one, h⟩
    rw [hz, Int.cast_zero, mul_eq_zero, or_iff_left (n0 ha)] at haa
    rw [haa, Quaternion.coe_zero]
    exact zero_mem _

private lemma split (hx : x ∈ L) :
    x = (x.re:ℍ) ∨ (qi ∈ L ∧ x = x.re + x.imI * qi) := by
  obtain ⟨n,hn,hm⟩ := hx
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hn (h.symm ▸ dvd_zero _)
  rw [nsmul_eq_mul, Color.mem_intCoeff, mem_qIntI_iff] at hm
  obtain ⟨⟨_,_,hj,hk⟩,hi⟩ := hm
  simp [nz] at hj hk hi
  by_cases hz : x.imI = 0
  · exact Or.inl (by ext <;> simp [hj,hk,hz])
  · right
    refine ⟨QSubring.le_denom _ _ ?_, by ext <;> simp [hj,hk]⟩
    obtain ⟨hc,hg⟩ := hi hz
    rw [hc,Color.intCoeff_M hg]
    exact qi_mem_qIntI

private lemma hasPivots_local (h2 : p ≠ 2) : HasPivots L := by
  intro D hD hm
  obtain ⟨d,hd,h⟩ := least_divisor hp g c D hD hm
  refine ⟨d,hd,fun x hx _ hpair => ?_⟩
  have h2' : 2 ∈ den hp := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  have h4 : 4 ∈ den hp := mul_mem h2' h2'
  have pair (y) (hy : y ∈ L) : ((x * y).re : ℍ) ∈ multiples L d := by
    obtain ⟨a,ha,b,hb,e⟩ := hpair y hy
    have := mul_mem_multiples (sub_mem (h a ha) (h b hb))
      (inv_mem_local hp g c (mt Int.natCast_dvd_natCast.mp h4))
    rwa [← Quaternion.coe_sub, e, mul_comm (4 : ℝ), Quaternion.coe_mul, mul_assoc,
      show ((4 : ℝ) : ℍ) = ((4 : ℕ) : ℤ) from rfl, mul_inv_cancel₀ (by norm_num), mul_one] at this
  have real : (x.re : ℍ) ∈ multiples L d := by simpa only [mul_one] using pair 1 (one_mem _)
  change x ∈ multiples L d
  rcases split hp g c hx with he | ⟨hq,he⟩
  · rwa [he]
  · have imag : (x.imI : ℍ) ∈ multiples L d := by simpa using pair (-qi) (neg_mem hq)
    rw [he]
    exact add_mem real (mul_mem_multiples imag hq)

variable {ι : Type} {g : Prop} {col : ι → Color} {A : HMat ι}

/-- Integral diagonalization on given axes, with inverse up to a positive
integer coprime to an odd prime of choice. -/
public lemma Integral.exists_diag_p_on (hA : A.Integral g col) (s : Finset ι)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧ B.On s ∧ C.On s ∧
      B * C = n • QMat.diagId s ∧ C * B = n • QMat.diagId s ∧
      (A.pull B).Diagonal := by
  have hg : A.Graded (fun k => (Color.intCoeff g k).denom (den hp)) col :=
    hA.mono fun _ => QSubring.le_denom _ _
  obtain ⟨P,hP,hd⟩ := hg.exists_diag_of_hasPivots s (fun k => hasPivots_local hp g k h2)
  obtain ⟨R,hR,hPR,hRP⟩ := hP.symm
  obtain ⟨i,hi,gi⟩ := hP.graded.clear_denom
  obtain ⟨j,hj,gj⟩ := hR.graded.clear_denom
  have h : ¬p ∣ i*j := (mul_mem hi hj : i*j ∈ den hp)
  refine ⟨_,_,i*j, Nat.pos_of_ne_zero (fun e => h (by rw [e]; exact dvd_zero _)),
    h, gi, gj, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ i, ← Nat.cast_smul_eq_nsmul ℝ j,
    ← Nat.cast_smul_eq_nsmul ℝ (i*j), Nat.cast_mul]
  refine ⟨hP.on.smul _, hR.on.smul _, ?_, ?_, ?_⟩
  · rw [QMat.smul_mul, QMat.mul_smul, hPR, mul_smul]
  · rw [QMat.mul_smul, QMat.smul_mul, hRP, mul_smul]
  · have e : A.pull ((i:ℝ) • P) = (i:ℝ) • (i:ℝ) • A.pull P := by
      apply mat_injective
      rw [mat_pull,QMat.adj_smul,QMat.mul_smul,QMat.smul_mul,QMat.smul_mul,
        mat_smul,mat_smul,mat_pull]
    rw [e]; exact (hd.smul _).smul _

/-- Integral diagonalization with inverse up to a positive integer coprime
to an odd prime of choice. -/
public lemma Integral.exists_diag_p [Finite ι] (hA : A.Integral g col)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧
      B * C = n • (1 : QMat ι ι) ∧ C * B = n • (1 : QMat ι ι) ∧
      (A.pull B).Diagonal := by
  let := Fintype.ofFinite ι
  simpa only [QMat.on_univ,QMat.diagId_univ,true_and] using
    hA.exists_diag_p_on Finset.univ hp h2

end OAI.NumberTheory.BSD.RADCOM.HMat
