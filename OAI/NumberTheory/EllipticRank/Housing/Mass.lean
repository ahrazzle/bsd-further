/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.Cell
public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind MeasureTheory Set

@[simp] theorem axis_card (d : ℕ) : Fintype.card (Axis d) = d+6 := by
  simp [Axis, Tag]

@[simp] theorem axis_dim (d : ℕ) : dim (Axis d) = d+7 := by
  simp [dim, Nat.add_assoc]

variable {e : Env} {x : Cell e.d} {p : Momentum e.d} {z : ℝ}

/-- Radius bound for momentum coarsely centered at a nominal ballast height. -/
theorem radius_abs (v : e.Valid) (hz : e.s ^ 50 * e.zmin ≤ z)
    (hb : ∀ i, |p (some (.inl i)) - z| ≤ e.s⁻¹ ^ 10)
    (ht : ∀ i, |p (some (.inr i))| ≤ e.s⁻¹ ^ 10)
    (hn : |p none| ≤ e.s⁻¹ ^ 10) :
    |radius p - Real.sqrt e.d * z| ≤ e.s ^ 500 * (Real.sqrt e.d * z) := by
  let c : Momentum e.d
    | none => 0
    | some (.inl _) => z
    | some (.inr _) => 0
  have hz0 : 0 < z := by housing v [hz]
  have he : radius c = Real.sqrt e.d * z := by
    have hs : radius c ^ 2 = e.d * z ^ 2 := by
      simp [radius_sq, Fintype.sum_option, Axis, Fintype.sum_sum_type, c]
    cash only [hs, radius_nonneg c, hz0]
  rw [←he]
  have h : |radius p - radius c| ≤ radius (p - c) :=
    abs_norm_sub_norm_le (WithLp.toLp 2 p) (WithLp.toLp 2 c)
  apply h.trans
  rw [he]
  have hsq : radius (p - c) ^ 2 ≤ (e.d+7) * (e.s⁻¹ ^ 10)^2 := by
    rw [radius_sq]
    calc
      _ ≤ ∑ _ : Option (Axis e.d), (e.s⁻¹ ^ 10)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        cases i with
        | none => simpa [c] using hn
        | some i =>
          cases i with
          | inl i => exact hb i
          | inr i => simpa [c] using ht i
      _ = _ := by simp [add_assoc]
  housing v [hz,hsq]

theorem GoodCell.radius (hx : GoodCell e x) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ cellSector e x) :
    |Wind.radius (dir q) - Real.sqrt e.d * x.z| ≤ e.s ^ 500 * (Real.sqrt e.d * x.z) := by
  apply radius_abs v
  · housing v [hx.z_lo]
  · intro i; rw [dir_some]; housing v [hx.slope_ball v hq i]
  · intro i; rw [dir_some]; housing v [hx.slope_tag v hq i]
  · rw [dir_none]; housing v

/-- Common mass normalization. -/
def Env.factor (e : Env) : ℝ := dens (Axis e.d) (Real.sqrt e.d) * e.eps^6

theorem Env.Valid.factor_pos (v : e.Valid) : 0 < e.factor :=
  mul_pos (dens_pos _ (Real.sqrt_pos.mpr v.d_real_pos)) (pow_pos v.eps_pos _)
theorem factor_eq (e : Env) (z V : ℝ) :
    e.factor * (V / z ^ (e.d+8)) =
      dens (Axis e.d) (Real.sqrt e.d * z) * (V * e.eps^6) := by
  unfold Env.factor dens
  rw [axis_dim, mul_pow]
  simp only [Nat.add_assoc, div_eq_mul_inv, mul_inv_rev]
  ring

theorem dens_close (v : e.Valid) {r R : ℝ} (h : |r-R| ≤ e.s^500 * R) :
    Close (e.s^498) (dens (Axis e.d) r) (dens (Axis e.d) R) := by
  have hc : Close (e.s^499) r R := by
    apply Close.of_abs <;> housing v [h]
  unfold dens
  rw [axis_dim, div_eq_mul_inv, div_eq_mul_inv]
  exact ((hc.pow _).inv.mul_left (normalizer_nonneg _)).widen (by housing v)

private theorem mass_of_close {ι : Type} [Fintype ι] (K : Sector ι) {a M : ℝ}
    (h : ∀ q ∈ K,
      Close a (dens ι (radius (dir q)) * volume.real (K : Set (Slope ι))) M) :
    Close a K.mass M := by
  have hr : ContinuousOn (fun q => radius (dir q)) (K : Set (Slope ι)) :=
    (continuous_radius.comp continuous_dir).continuousOn
  have hp (q : Slope ι) := zero_lt_one.trans_le (one_le_radius_dir q)
  constructor
  · obtain ⟨q,hq,l⟩ := K.compact.exists_isMinOn K.nonempty hr
    exact (h q hq).up.of_left K.mass_pos.le (angular_upper K.compact.measurableSet
      K.compact.measure_lt_top.ne _ (hp q) (fun _ g => l g))
  · obtain ⟨q,hq,u⟩ := K.compact.exists_isMaxOn K.nonempty hr
    exact (h q hq).down.trans_le (angular_lower K.compact.measurableSet
      _ (hp q) (fun _ g => u g))

/-- The logarithmic errors from the density, the d ballast widths and the six
tag widths add. Each trim fraction must lie between zero and one half. -/
theorem trimmed_mass (v : e.Valid) {r R V s t : ℝ}
    (hd : Close (e.s ^ 498) r R) (hV : 0 ≤ V)
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Close (e.s ^ 498 + (e.d * (2 * s) + 6 * (2 * t)))
      (r * ((1 - s) ^ e.d * V * ((1 - t) * e.eps) ^ 6)) (R * (V * e.eps ^ 6)) := by
  have trim {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : Close (2 * u) (1 - u) 1 := by
    apply Close.of_unit (by linarith only [hu.2])
    rw [abs_le]
    constructor <;> linarith only [hu.1]
  have ballast := ((trim hs).pow e.d).mul_right hV
  have tags := ((trim ht).mul_right v.eps_pos.le).pow 6
  simpa only [one_pow, one_mul, Nat.cast_ofNat] using hd.mul (ballast.mul tags)

namespace GoodCell

variable (hx : GoodCell e x) (v : e.Valid)
include hx v

private theorem core_mass_close {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Close (e.s ^ 498 + (e.d * (2 * s) + 6 * (2 * t)))
      (cellSector e (x.core s) t).mass (e.factor * x.payload) := by
  have hs' := hs.2.trans_lt one_half_lt_one
  have ht' := ht.2.trans_lt one_half_lt_one
  have sub := (hx.solid v).core_le v ⟨hs.1, hs'⟩ ⟨ht.1, ht'⟩
  apply mass_of_close
  intro q hq
  rw [Cell.payload, factor_eq, ((hx.solid v).core hs').volume v ht']
  change Close _ (_ * ((x.box.core s).vol * _)) _
  rw [Rect.core_vol]
  exact trimmed_mass v (dens_close v (hx.radius v (sub hq))) (hx.vol_pos v).le hs ht

/-- Tight model mass approximation. -/
theorem mass_close : Close (e.s ^ 498) (cellSector e x).mass (e.factor * x.payload) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  simpa [Cell.core, Rect.core] using hx.core_mass_close v h0 h0

theorem mass :
    |(cellSector e x).mass - e.factor * x.payload| ≤ e.s^490 * (e.factor * x.payload) :=
  (hx.mass_close v).abs (pow_pos v.s_pos _).le (by housing v) (by housing v)

theorem core_mass {s t : ℝ} (hs : s ∈ Icc (0:ℝ) e.guard) (ht : t ∈ Icc (0:ℝ) e.guard) :
    (1 - e.s^3) * (cellSector e x).mass ≤ (cellSector e (x.core s) t).mass := by
  have small : e.guard ≤ 1 / 2 := by housing v
  have core := hx.core_mass_close v ⟨hs.1, hs.2.trans small⟩ ⟨ht.1, ht.2.trans small⟩
  have bound := (hx.mass_close v).up.trans core.down
  exact (bound.widen (by housing v [hs.1, hs.2, ht.1, ht.2])).lower

theorem mass_lower (h : e.M ^ (100000 * e.d) ≤ e.eps⁻¹) :
    e.eps^100 ≤ (cellSector e x).mass := by
  -- Each reciprocal power in the model contributes at least one factor of ε.
  have reciprocal {a : ℝ} {n : ℕ} (ha : 0 < a) (ham : a ≤ e.M) (hn : n ≤ e.d + 8) :
      e.eps ≤ (a ^ n)⁻¹ := by
    have limit : e.d + 8 ≤ 100000 * e.d := by
      have := v.d_pos
      omega
    rw [le_inv_comm₀ v.eps_pos (pow_pos ha n)]
    exact (pow_le_pow_left₀ ha.le ham n).trans
      ((pow_le_pow_right₀ (by housing v) (hn.trans limit)).trans h)
  have hw : e.eps ≤ x.box.vol := by
    apply (reciprocal v.M_pos le_rfl (Nat.le_add_right e.d 8)).trans
    rw [← inv_pow, ← one_div]
    simpa [Rect.vol] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (one_div_pos.mpr v.M_pos).le)
        (fun i _ => hx.lo i)
  have hn : e.eps ≤ normalizer (e.d + 7) := by
    apply le_trans _ (normalizer_lower _)
    rw [one_div, inv_pow]
    exact reciprocal (by norm_num) (by housing v) le_rfl
  have ratio {a b : ℝ} (ha : e.eps ≤ a) (hb : e.eps ≤ b⁻¹) : e.eps ^ 2 ≤ a / b := by
    rw [sq, div_eq_mul_inv]
    exact mul_le_mul ha hb v.eps_pos.le (v.eps_pos.le.trans ha)
  have hp : e.eps ^ 2 ≤ x.payload :=
    ratio hw (reciprocal (hx.z_pos v) hx.z_hi le_rfl)
  have hf : e.eps^8 ≤ e.factor := by
    have hr := reciprocal (Real.sqrt_pos.mpr v.d_real_pos) (by housing v) le_rfl
    rw [Env.factor, dens, axis_dim]
    calc
      e.eps ^ 8 = e.eps ^ 2 * e.eps ^ 6 := pow_add e.eps 2 6
      _ ≤ _ := mul_le_mul_of_nonneg_right (ratio hn hr) (pow_nonneg v.eps_pos.le 6)
  apply le_trans _ (hx.mass_close v).down.lower
  housing v [hf,hp]

end GoodCell
end OAI.NumberTheory.EllipticRank.Housing
