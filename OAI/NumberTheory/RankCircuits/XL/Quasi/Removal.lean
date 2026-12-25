/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Access
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Reduction

/-!
# Remove the anomaly by Hecke and oddness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

namespace Vertical

variable {δ : Derivation ℤ QField QField} {p : Pack} {f : ZSer}

def across (δ : Derivation ℤ QField QField) (s : PowerSeries ℂ) (u : Aff) : QField :=
  (u.m : QField) * δ (incl (u.sub s))

lemma across_e2 (hv : Vertical δ) (u : Aff) : across δ e2 u = 1 := by
  have z := hv.vanish u.pos (u.defect e2_moderate)
  rw [Nat.cast_smul_eq_nsmul,map_sub,map_sub,hv.rise,map_nsmul,map_nsmul,nsmul_eq_mul] at z
  exact sub_eq_zero.mp z

lemma across_eq (hv : Vertical δ) (hp : p.eval f = 0) (u : Aff) :
    incl (u.sub (castS (anomaly * p.marked Quad.l f))) * across δ (castS f) u =
      incl (u.sub (castS (-(f * p.marked Quad.i f)))) := by
  let j := incl.comp (u.sub.comp castS)
  have e := Pack.vertical_identity hp j (hv.vanish u.pos u.tower_sub)
    (hv.vanish u.pos u.disc_sub)
  have a : ↑u.m * δ (j anomaly) = 1 := by
    unfold j; rw [RingHom.comp_apply,RingHom.comp_apply,cast_anomaly]
    exact hv.across_e2 u
  change j _ * (_ * δ (j f)) = j _
  rw [mul_left_comm, e, mul_left_comm, a, mul_one]

variable {B : ℕ} {a : ℕ → ℤ}

lemma across_trace (δ : Derivation ℤ QField QField) (h : RoughHecke B a)
    {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l * across δ (intSeries a) (Aff.dil l hl.ne_zero) =
      across δ (intSeries a) (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)) +
        ∑ j ∈ Finset.range l, across δ (intSeries a) (Aff.twist l hl.ne_zero j) := by
  have e := congrArg (fun s => δ (incl s)) (h.trace hl hb)
  simp only [map_zsmul,map_nsmul,map_add,map_sum] at e
  simp only [zsmul_eq_mul,nsmul_eq_mul] at e
  simpa only [across,Aff.dil,Aff.twist,Nat.cast_one,one_mul] using e

/-- The cross product of numerator and reflected denominator is odd, but
its first nonzero coefficient is in twice their common order. -/
private lemma no_odd (n d : ZSer) (dn : d ≠ 0) (ord : order n = order d)
    (z : QField) (h : incl (castS d) * z = incl (castS n))
    (hm : incl (rescale (-1) (castS d)) * -z = incl (rescale (-1) (castS n))) : False := by
  let r := (order d).toNat
  have hd : order d = ↑r := (coe_toNat_order dn).symm
  have same (x : ZSer) (hx : order x = ↑r) (c : ℂ) (hc : c ≠ 0) :
      order (rescale c (castS x)) = ↑r := by
    obtain ⟨nz,lo⟩ := order_eq_nat.mp hx
    exact order_eq_nat.mpr ⟨by simp [coeff_rescale, coeff_castS, hc, nz],
      fun i hi => by simp [coeff_rescale, coeff_castS, lo i hi]⟩
  let q := castS n * rescale (-1) (castS d)
  have oq : order q = ↑(r+r) := by
    have hn := same n (ord.trans hd) 1 one_ne_zero
    rw [rescale_one, RingHom.id_apply] at hn
    unfold q
    rw [order_mul, hn, same d hd _ (neg_ne_zero.mpr one_ne_zero), Nat.cast_add]
  have odd : rescale (-1) q + q = 0 := by
    unfold q
    rw [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply]
    apply incl_injective
    rw [map_add, map_mul, map_mul, ← hm, ← h, map_zero]
    ring
  have hc := congrArg (coeff (r+r)) odd
  rw [map_add, map_zero, coeff_rescale, pow_add, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul, ← two_mul] at hc
  exact mul_ne_zero two_ne_zero (order_eq_nat.mp oq).1 hc

theorem removal (h : RoughHecke B a) {w : ℕ} (hp : p.Homog 2 w) (hi : p.Irred (PowerSeries.mk a))
    : ∃ k, ∀ x ∈ p.s, x.i = k := by
  obtain ⟨δ, hv⟩ := exists_vertical
  apply hi.fixed
  by_contra hn
  let f := PowerSeries.mk a
  let n := -(f * p.marked Quad.i f)
  let d := anomaly * p.marked Quad.l f
  have nn : n ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.series_ne hn)
  have dn : d ≠ 0 := mul_ne_zero anomaly_ne (hi.marked_l_ne hp h.series_ne)
  have eq (u : Aff)
      : incl (u.sub (castS d)) * across δ (intSeries a) u = incl (u.sub (castS n)) := by
    rw [← castS_mk]
    exact hv.across_eq hi.1 u
  have ord := Reduction.orders B n d _ nn dn eq (fun l hl hb => ⟨a l, across_trace δ h hl hb⟩)
  refine no_odd n d dn ord (δ (incl (intSeries a))) ?_ ?_
  · have e := eq (Aff.dil 1 one_ne_zero)
    rw [across, Aff.sub_dil, Aff.sub_dil, Aff.sub_dil] at e
    simpa [Aff.dil] using e
  · have e := eq (Aff.twist 2 (by decide) 1)
    rw [across, h.series_odd, map_neg, map_neg, Aff.sub_twist, Aff.sub_twist] at e
    simpa [Aff.twist, root_two] using e

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
