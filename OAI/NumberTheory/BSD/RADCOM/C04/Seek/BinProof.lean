/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Gaussian
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds

/-!
# Pricing bins of spikes

A packing gives a lower bound. The common regression signal (average of the two
extreme scores) gives price ratio via a Gaussian tilt.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M Gauss Real MeasureTheory Set

variable {E : Curve} {g : ℕ} {s : Play E g}

private abbrev Slots (s : Play E g) := Fin (grids g s.n)

private def posn (s : Play E g) (i : Slots s) := off g s.n 0 i

private structure Scan (s : Play E g) where
  M : s.Model
  Y : Slots s → s.Var
  c (i j) : M.c (Y i) (Y j) = 1 - |posn s i - posn s j|

private def Scan.quote (D : Scan s) (z : ℝ) : ℝ :=
  D.M.P.real (scan D.Y (tz g s.n z))

namespace Ready
variable (h : s.Ready)
include h

private lemma by_scan {c} (hc : s.Legal c) (b : Fin s.n) :
    ∃ D : Scan s, ∀ z, len (⨆ i : Slots s, s.hit z (s.card c b i)) = D.quote z := by
  obtain ⟨M,r⟩ := h.read_cluster hc
  have o (i : Slots s) := Ioo_subset_Ioc_self (h.off_unit b i)
  have rd (i : Slots s) : s.Readable M (s.card c b i) :=
    r _ (Ioc_subset_Icc_self (o i))
  refine ⟨⟨M, fun i => s.std (s.card c b i), ?_⟩, fun z => ?_⟩
  · intro i j
    rw [card, card, h.std_cov hc (o i) (o j) (rd i) (rd j)]
    simp only [posn, off_sub]
  · exact M.mass (.iSup fun i => h.reads_hit (rd i) z)

private lemma priced : ∃ D : Scan s, ∀ z, s.price z = D.quote z :=
  h.by_scan (c := ⟨0,0⟩) (fun _ => s.rational.zero_mem) ⟨0,h.pos⟩

private lemma price_eq (D : Scan s) (z : ℝ) : s.price z = D.quote z := by
  obtain ⟨D',e⟩ := h.priced
  rw [e]
  exact Gauss.Model.scan_agree (fun i j => (D'.c i j).trans (D.c i j).symm) _

end Ready

private lemma Scan.unit (D : Scan s) (i) : D.M.c (D.Y i) (D.Y i) = 1 := by
  simp [D.c]

namespace Ready
variable (h : s.Ready)
include h

private lemma coarse :
    ∃ (m : ℕ) (e : Fin m → Slots s),
      (m:ℝ) ∈ Icc (T g s.n ^ 2 / s.n ^ 7) (T g s.n ^ 2) ∧
      ∀ i j, i ≠ j → (s.n:ℝ)^2 / T g s.n ^ 2 ≤ |posn s (e i) - posn s (e j)| := by
  let m := ⌊T g s.n ^ 2 / s.n ^ 6⌋₊
  have mb : (m:ℝ) ∈ Icc (T g s.n ^ 2 / s.n ^ 7) (T g s.n ^ 2 / s.n ^ 6) := by
    unfold m
    constructor
    · apply le_trans _ (Nat.sub_one_lt_floor _).le
      rw [le_sub_iff_add_le]
      apply add_le_halves <;> lcash only [h.T_lo, h.n_pow, h.huge]
    · exact Nat.floor_le (by positivity)
  refine ⟨m,fun i => ⟨i.val * s.n ^ 12, ?_⟩, ?_, ?_⟩
  · lcash only [h.huge, h.g_le, h.grids_hi, h.T_lo, h.T_hi, h.N_lo, mb, i.isLt, cast_grids g s.n]
  · exact ⟨mb.1, mb.2.trans (by lcash only [h.huge, h.g_le, h.T_lo, h.T_hi, h.N_lo])⟩
  · intro i j ne
    wlog le : j < i generalizing i j
    · rw [abs_sub_comm]
      exact this _ _ ne.symm ((not_lt.mp le).lt_of_ne ne)
    apply le_trans _ (le_abs_self _)
    simp only [posn, off_sub, Nat.cast_mul, Nat.cast_pow, ← sub_mul, cast_grids]
    have d : 1 ≤ (i.val:ℝ) - j.val := by
      rw [le_sub_iff_add_le']
      exact_mod_cast (show j.val + 1 ≤ i.val from le)
    have a : (s.n:ℝ)⁻¹ / 2 ≤ binWidth s.n := by
      have b : (1:ℝ)/2 ≤ 1 - 2 / s.n := by lcash only [h.huge]
      rw [binWidth,show (s.n:ℝ)⁻¹ / 2 = (1/2)/(s.n:ℝ) by ring]
      exact div_le_div_of_nonneg_right b h.np.le
    lcash only [a, d, h.huge, h.Tp]

private lemma packed : s.q * T g s.n ^ 2 / s.n ^ 10 ≤ s.price 0 := by
  obtain ⟨D,d⟩ := h.priced
  obtain ⟨m,e,mb,sep⟩ := h.coarse
  rw [d, Scan.quote, tz, zero_div, add_zero]
  have cov (i j : Fin m) (ne : i ≠ j) :
      D.M.c (D.Y (e i)) (D.Y (e j)) ≤ 1 - (s.n:ℝ)^2 / T g s.n ^ 2 := by
    rw [D.c]
    gcongr
    exact sep i j ne
  have mono : scan (D.Y ∘ e) (T g s.n) ⊆ scan D.Y (T g s.n) :=
    iUnion_subset fun i => spike_scan D.Y (e i) _
  apply le_trans _ (measureReal_mono mono)
  apply le_trans _ (Gauss.Model.pack h.Tp.le (fun i => D.unit (e i)) cov)
  have lo : s.q / 2 ≤ tail (T g s.n) := by
    apply le_trans _ (tail_lower _)
    unfold Play.q q0
    lcash only [h.T_huge, dens_pos (T g s.n)]
  rw [Fintype.card_fin, div_mul_cancel₀ _ (pow_ne_zero _ h.Tp.ne')]
  rw [exp_sub]
  have a : (m:ℝ) * (exp (-T g s.n ^ 2 / 2) / exp ((s.n:ℝ)^2 / 4)) ≤ s.q/4 := by
    lcash only [mb.2, h.exp_half_le, h.gaussian_margin, h.T_huge, h.qp]
  have b : s.q/4 ≤ tail (T g s.n) - m * (exp (-T g s.n ^ 2 / 2) / exp ((s.n:ℝ)^2 / 4)) := by
    linarith only [lo,a]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  lcash only [mb.1, h.huge, h.qp, h.Tp]

private lemma qt : s.q ≤ s.price 0 :=
  le_trans (by lcash only [h.huge, h.g_le, h.qp, h.q_hi, h.T_lo, h.T_hi, h.N_lo]) h.packed

private lemma price_p : 0 < s.price 0 := h.qp.trans_le h.qt

private lemma signal (D : Scan s) :
    ∃ (Z : s.Var) (v : ℝ), v ∈ Icc (1/2:ℝ) 1 ∧
      D.M.c Z Z = v ∧ ∀ i, D.M.c Z (D.Y i) = v := by
  have : Nonempty (Slots s) := ⟨⟨0,grids_pos g h.pos⟩⟩
  obtain ⟨a,ha⟩ := Finite.exists_min (posn s)
  obtain ⟨b,hb⟩ := Finite.exists_max (posn s)
  let v := 1 - (posn s b - posn s a) / 2
  let Z := (1/2:ℝ) • (D.Y a + D.Y b)
  have k (i) : D.M.c Z (D.Y i) = v := by
    rw [Gauss.Model.c_smul_left, Gauss.Model.c_add_left, D.c, D.c,
      abs_of_nonpos (sub_nonpos.mpr (ha i)), abs_of_nonneg (sub_nonneg.mpr (hb i))]
    unfold v
    ring
  refine ⟨Z,v,?_,?_,k⟩
  · have o (i) : posn s i ∈ Ioo (0:ℝ) 1 := h.off_unit ⟨0,h.pos⟩ i
    unfold v
    constructor <;> linarith only [(o a).1,(o b).2,ha b]
  · rw [Gauss.Model.c_smul_right, Gauss.Model.c_add_right, k, k]
    ring

private lemma tilted {z w : ℝ} (hz : Window s.n z) (hw : Window s.n w) :
    s.price z ≤ exp (w - z + 1 / N s.n ^ 2) * s.price w + s.price 0 / N s.n ^ 2 := by
  obtain ⟨D,d⟩ := h.priced
  obtain ⟨Z,v,hv,r,k⟩ := h.signal D
  let a := (w - z) / (T g s.n * v)
  have vp : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have tp := h.Tp
  have shift : tz g s.n z + a * v = tz g s.n w := by
    unfold tz a
    field_simp
    ring
  have l := Gauss.Model.scan_shift (h.tz_pos hz).le (fun i => (D.unit i).le) r hv.2 k h.np.le a
  rw [shift, ← Scan.quote, ← Scan.quote, ← d, ← d,
    show Fintype.card (Slots s) = _ from Fintype.card_fin _,
    ← le_inv_mul_iff₀ (exp_pos _), ← exp_neg, sub_le_iff_le_add] at l
  apply l.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (len_nonneg _)
    rw [exp_le_exp]
    have eq : a * (tz g s.n z * v) = (w - z) + a * (z / T g s.n * v) := by
      unfold tz a
      field_simp
    rw [eq]
    have ab : |a| ≤ s.n / T g s.n := by
      unfold a
      have c : |w-z| ≤ (s.n:ℝ)/2 := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,(abs_le.mp hw).1,(abs_le.mp hw).2]
      rw [abs_div,abs_of_pos (mul_pos tp vp)]
      lcash only [c, hv.1, tp]
    have b : |z| ≤ s.n := by lcash only [hz] unfold [Window]
    have e : a^2*v/2 ≤ (1/N s.n^2)/4 := by lcash only [ab, hv.2, h.T_lo, h.n_pow, h.huge]
    have f : |a*(z/T g s.n*v)| ≤ (1/N s.n^2)/4 := by
      rw [abs_mul,abs_mul,abs_div z,abs_of_pos tp,abs_of_pos vp]
      lcash only [ab, b, hv.2, h.T_lo, h.n_pow, h.huge]
    have j : |a| * s.n ≤ (1/N s.n^2)/2 := by lcash only [ab, h.T_lo, h.n_pow, h.huge]
    linarith only [e,(abs_le.mp f).2,j]
  · have a : T g s.n ^ 100 ≤ exp ((s.n:ℝ)^2/2) :=
      h.gaussian_margin.trans (exp_le_exp.mpr (by linarith [sq_nonneg (s.n:ℝ)]))
    rw [neg_div,exp_neg]
    lcash only [h.exp_tz hz, h.qt, h.grids_hi, a, h.T_lo, h.N_huge, h.qp]

private lemma quote_ratio {z} (hz : Window s.n z) :
    |s.price z / s.price 0 - exp (-z)| ≤ 1 / N s.n := by
  have h0 : Window s.n 0 := by lcash only [h.huge, h.g_le] unfold [Window]
  have u := h.tilted hz h0
  rw [zero_sub, exp_add] at u
  have l := h.tilted h0 hz
  rw [sub_zero, ← sub_le_iff_le_add, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, neg_add, exp_add] at l
  rw [abs_le, sub_le_iff_le_add, div_le_iff₀ h.price_p,
    le_sub_iff_add_le, le_div_iff₀ h.price_p]
  have err : exp (-z) * (2 / N s.n ^ 2) + 1 / N s.n ^ 2 ≤ 1 / N s.n := by
    apply add_le_halves <;> lcash only [(h.window_exp hz).2, h.N_huge]
  have p := h.price_p
  have Np := h.Np
  refine ⟨le_trans ?_ l, u.trans ?_⟩
  · have nn : 0 ≤ s.price 0 - s.price 0 / N s.n ^ 2 := by lcash only [h.huge, h.g_le, h.N_lo, h.price_p]
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_one_le_exp _) (exp_pos _).le) nn)
    have a : 0 ≤ exp (-z) * (1 / N s.n ^ 2) ^ 2 + 1 / N s.n ^ 2 := by positivity
    linear_combination s.price 0 * err + s.price 0 * a
  · have a : exp (1 / N s.n ^ 2) ≤ 1 + 2 / N s.n ^ 2 := by
      have e := (abs_le.mp (abs_exp_sub_one_le
        (show |1 / N s.n ^ 2| ≤ 1 by lcash only [h.huge, h.g_le, h.N_lo]))).2
      rw [abs_of_pos (by positivity)] at e
      linear_combination e
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a (exp_pos _).le) h.price_p.le) le_rfl)
    linear_combination s.price 0 * err

public theorem bins : s.BinPrices where
  bin hc b z := by
    obtain ⟨D,d⟩ := h.by_scan hc b
    rw [d,h.price_eq D]
  price_pos := h.price_p
  price_low := h.packed
  ratio := h.quote_ratio
  lower {z} hz := by
    have l := (abs_le.mp (h.quote_ratio hz)).1
    rw [le_sub_iff_add_le, le_div_iff₀ h.price_p] at l
    apply le_trans _ l
    have a : N s.n ^ (-0.01:ℝ) ≤ -(1 / N s.n) + exp (-z) := by
      rw [neg_add_eq_sub, le_sub_iff_add_le]
      apply add_le_halves <;> lcash only [(h.window_exp hz).1, h.N_huge]
    lcash only [a, h.qt, h.exp_half_le, h.qp, h.T_lo, h.N_huge]

end Ready

end OAI.NumberTheory.BSD.RADCOM.Find.Play
