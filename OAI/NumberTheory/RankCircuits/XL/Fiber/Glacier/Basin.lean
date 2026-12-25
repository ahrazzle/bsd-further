/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Canyons
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Rifts
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Backwash
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

/-! Special (new exponent one): quadratic relation and Mazur kernel. -/

lemma detect_iw (hx : Stable q (flag q 1) x) (hj : x ∈ a.J) (e : a.d x = 0) : x = 0 := by
  apply a.d_detect x hj
  intro k
  rw [← hereG_kin]
  exact (a.arc hj).iw (sample_flag _ hx) (by rw [sample_one, e]) k

variable [SMulCommClass GA GQ M]

lemma special (h : New q 1 x) (hj : x ∈ a.J) :
    loc q (frob q) • x - q.val • Up q x = 0 := by
  rw [h.up_one, smul_neg, sub_neg_eq_add]
  apply a.detect_iw ((h.stable.smul _).add (h.W.stable.smul _))
    (a.J.add_mem (a.j_loc hj _) (a.J.nsmul_mem (a.j_shift hj _) _))
  rw [map_add, map_nsmul, a.d_f h.stable hj, neg_add_cancel]

lemma special_of_missing (m : ℕ)
    (hx : x ∈ Alt q M) (h : New q 1 x) (e : m • a.r x = 0) :
    (q.val * m) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  have hj : (q.val * m) • x ∈ a.J := by
    rw [mul_smul]
    exact a.modal (a.C.nsmul_mem (a.differences hx) _)
      (sample_iw_vanish (h.smul _) (by rw [map_nsmul, e]) (a.r_fixed _))
  rw [smul_sub, ← smul_comm (loc q _), smul_comm (q.val * _) q.val, ← Up_smul]
  exact a.special (h.smul _) hj

lemma mazur (hx : x ∈ Alt q M) (h : New q 1 x) (z : a.lower x = 0) :
    (q.val * a.b) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  apply a.special_of_missing a.b hx h
  rw [← a.match_lower _ ⟨hx, h.stable⟩, z, map_zero]

include a in
/-- The Frobenius difference has zero residue. Taking m = 1 in
`special_of_missing` yields the quadratic relation with factor q. -/
lemma quadratic (hx : x ∈ Alt q M) (h : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    q.val • (loc q (frob q) • y - q.val • Up q y) = 0 := by
  intro y
  have hy : y ∈ Alt q M ∧ New q 1 y := by
    dsimp only [y]
    rw [h.up_one, sub_neg_eq_add]
    exact ⟨(Alt q M).add_mem (Alt.localGal hx _) (Alt.shift hx _), (h.smul _).add h.W⟩
  have hr : 1 • a.r y = 0 := by
    dsimp only [y]
    rw [one_smul, map_sub, a.r_up h.stable, sub_self]
  simpa only [mul_one] using a.special_of_missing 1 hy.1 hy.2 hr

include a in
/-- All local tests, with combined tolerance. -/
theorem limits : ∃ b, Case q M b := by
  let b := (q.val * a.b) * (slip q ^ 2 * crack q)
  have qm : q.val * a.b ∣ b := dvd_mul_right _ _
  have prime : q.val ∣ b := (dvd_mul_right _ _).trans qm
  have m : a.b ∣ b := (dvd_mul_left _ _).trans qm
  have deep : slip q ^ 2 ∣ b := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have tame : crack q ∣ b := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨b, {
    pos := Nat.mul_pos (Nat.mul_pos q.property.pos a.pos)
      (Nat.mul_pos (pow_pos (slip_pos q) _) (crack_pos q))
    unram _ ht _ hx := annihilate m (a.unram ht hx)
    es _ hx := annihilate m (a.es hx)
    high _ hn _ hx h := annihilate deep (a.high hn hx h)
    quadratic _ hx h := annihilate prime (a.quadratic hx h)
    mazur := ⟨a.lower, a.runoff, fun _ hx h e => annihilate qm (a.mazur hx h e)⟩
    wild _ ht _ hx := a.wild_bound ht hx
    dl := ⟨a.band, a.band_order, fun _ hx h => annihilate tame (a.dl hx h)⟩
  }⟩

end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
