/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Stock
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Recovery
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.MonotoneLift

/-!
# Recovering terms from the limit degree

We verify the recovery property from the best-degree theorem. For a simultaneous
recovery, we use cumulative joins to enforce nesting. When the limiting cuts
are already ordered, taking such joins of recovering terms preserves degree.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull.Best
open Energy OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path} {H : P.Hull}
variable (g : H.Best) {x y : H.L}

abbrev Rec (x : H.L) (U : ℕ → O.Term) := H.Approaches U x (H.degree x)

include g

lemma join {U V : ℕ → O.Term} (hu : Rec x U) (hv : Rec y V) (hxy : x ≤ y) :
    Rec y (fun n => U n ⊔ V n) where
  named n := P.named_sup (hu.named n) (hv.named n)
  cut := by simpa only [sup_eq_right.mpr hxy] using hu.sup hv
  deg := by
    rw [tendsto_iff_ultrafilter]
    intro u h
    obtain ⟨a, b, ha, hb, hab, ht⟩ := hu.extract_sort g.toBasic hv h
    rw [inf_eq_left.mpr hxy] at ha
    rw [sup_eq_right.mpr hxy] at hb
    have e : b = H.degree y := le_antisymm (g.greatest hb)
      ((add_le_add_iff_left (H.degree x)).mp ((ge_of_eq hab).trans
        (add_le_add (g.greatest ha) le_rfl)))
    exact e ▸ ht

/--
Single-cut certificate. In addition to rank and degree, gives the uniform
upper-semicontinuity control at scale of the approximation.
-/
structure Cert (ε : ℝ) (x : H.L) (U : O.Term) : Prop where
  reg : H.Regular x
  named : P.Named U
  dist_lt : dist (H.cut U) x < ε
  rank : |P.r U - len x| < ε
  deg : ‖P.d U - H.degree x‖ < ε
  close {z : H.L}
    : H.Regular z → dist z x ≤ dist (H.cut U) x → H.degree z ≤ H.degree x + (ε / 2) • (1 : Form v)

variable {ε : ℝ}

lemma cert {U : ℕ → O.Term} (hx : H.Regular x) (hu : Rec x U) (he : 0 < ε) :
    ∀ᶠ n in atTop, Cert ε x (U n) := by
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp (g.near hx (half_pos he))
  filter_upwards [Metric.tendsto_nhds.mp hu.cut _ he,
    Metric.tendsto_nhds.mp hu.cut _ hr,
    Metric.tendsto_nhds.mp hu.cut.len _ he,
    Metric.tendsto_nhds.mp hu.deg _ he] with n h1 h2 h3 h4
  rw [Real.dist_eq, H.len_cut (hu.named _)] at h3
  rw [dist_eq_norm_sub] at h4
  exact ⟨hx, hu.named n, h1, h3, h4, fun hz hd =>
    hnear (hd.trans_lt h2) _ (g.limits hz)⟩

lemma clip {U W : O.Term} (hu : Cert ε x U) (hw : Cert ε y W)
    (hxy : x ≤ y) {V} (hv : P.Named V) (huv : U ≤ V) (hvw : V ≤ W) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ H.Regular z ∧ |P.r V - len z| < ε ∧
      P.d V ≤ H.degree z + ε • (1 : Form v) := by
  let a := H.cut V
  let b := x ⊔ a
  have ha : H.Regular a := H.regular_cut hv
  have hb := hu.reg.sup g.toBasic ha
  have ga : gap x a ≤ dist (H.cut U) x := by
    rw [dist_comm, dist_eq_d1]
    exact (gap_anti_right x (H.cut_mono hu.named hv huv)).trans (gap_le_d1 ..)
  have gb : gap b y ≤ dist (H.cut W) y := by
    rw [dist_eq_d1]
    apply (gap_add_source x a y).trans
    rw [gap_of_le hxy, zero_add]
    exact (gap_mono_left (H.cut_mono hv hw.named hvw) y).trans (gap_le_d1 ..)
  refine ⟨b ⊓ y, le_inf le_sup_left hxy, inf_le_right, hb.inf g.toBasic hw.reg, ?_, ?_⟩
  · rw [← H.len_cut hv]
    have ea : gap x a = len b - len a := gap_eq_sup ..
    have eb := gap_eq b y
    change |len a - len (b ⊓ y)| < ε
    rw [abs_lt]
    constructor
    · linarith only [ga, hu.dist_lt, ea, eb, gap_nonneg b y]
    · linarith only [gb, hw.dist_lt, ea, eb, gap_nonneg x a]
  · apply (g.named_le hv).trans
    have hi := hu.close (hu.reg.inf g.toBasic ha)
      (by rw [dist_eq_d1, d1_of_le inf_le_left, ← gap_eq]; exact ga)
    have hs := hw.close (hb.sup g.toBasic hw.reg)
      (by rw [dist_eq_d1, d1_of_ge le_sup_right, ← gap_eq_sup]; exact gb)
    let err := (ε/2) • (1 : Form v)
    have p : H.degree a ≤ H.degree b + err := by
      rw [← add_le_add_iff_left (H.degree x)]
      apply (g.super hu.reg ha).trans
      rw [add_comm (H.degree b) err, ← add_assoc]
      exact add_le_add hi le_rfl
    have q : H.degree b ≤ H.degree (b ⊓ y) + err := by
      rw [← add_le_add_iff_right (H.degree y)]
      apply (g.super hb hw.reg).trans
      rw [add_assoc, add_comm err]
      exact add_le_add le_rfl hs
    refine p.trans ((add_le_add q le_rfl).trans_eq ?_)
    rw [add_assoc, show err + err = ε • (1 : Form v) by
      unfold err; rw [← add_smul, add_halves]]

/-- Simultaneous recovery with intermediate control. -/
public theorem recovery : (H.band g.toBasic).Recovery P := by
  intro s hs hr ε he
  have : Nontrivial H.L := ⟨⊥, ⊤, H.bot_ne_top g.toBasic⟩
  have hb : Rec (⊥ : H.L) (fun _ => ⊥) := by
    refine ⟨fun _ => P.named_bot, ?_, ?_⟩
    · rw [H.bot]; exact tendsto_const_nhds
    · rw [g.bot, g.path_d_bot]; exact tendsto_const_nhds
  have ht : Rec (⊤ : H.L) (fun _ => ⊤) := by
    refine ⟨fun _ => P.named_top, ?_, ?_⟩
    · rw [H.top]; exact tendsto_const_nhds
    · rw [g.top, g.path_d_top]; exact tendsto_const_nhds
  obtain ⟨f, fm, fb, ft, fr⟩ :=
    exists_monotone_lift_bounded (fun U x => Rec x U) hs
      (fun x hx => (g.limits (hr x hx)).approaches)
      (fun {_ _ _ _} hu hv hxy => g.join hu hv hxy) hb ht
  have h : ∀ᶠ n in atTop, ∀ x ∈ s, Cert ε x (f x n) :=
    (eventually_all_finite hs).mpr fun x hx => g.cert (hr x hx) (fr x hx) he
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨
    fun x => f x n,
    fun _ _ hxy => fm hxy n,
    congrFun fb n,
    congrFun ft n,
    fun hx => (hn _ hx).named,
    fun hx => (hn _ hx).rank,
    fun hx => (hn _ hx).deg,
    fun hx hy hxy _ hv huv hvw => g.clip (hn _ hx) (hn _ hy) hxy hv huv hvw
  ⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull.Best
