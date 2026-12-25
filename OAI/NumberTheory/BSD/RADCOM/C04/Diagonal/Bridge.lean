/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Wing
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Quota
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Forcing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Subdivide
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Bridges with slope laws and horizontal jets

We prove the light estimate on horizontal packets, comparing the
excess for the kernel of an integral arrow with calls on the target.
Together with the vertical hypotheses this gives the diagonal
criterion.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

section Core
variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y : W.G.Cut}

private theorem ker_semi {t : ℝ} (ha : W.Bundle A) (hb : W.Semi B t) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (he : (W.η.arr f).Epi) (u : ℝ) :
    excess A u (W.η.arr f).ker ≤ max (t-u) 0 * W.r A := by
  refine (excess_ker_le ha hb.bundle hf u).trans ?_
  have hr : W.r B ≤ W.r A := by
    have h := (W.η.arr f).len_le_src
    change len (W.η.arr f).im ≤ _ at h
    rwa [he.im, (W.η.arr_on hf).src, (W.η.arr_on hf).tgt] at h
  rw [hb.bundle.slope_call, hb.bundle.fullOn.H_le_iff]
  intro X hx
  change W.Reg B X at hx
  have h := mul_le_mul (le_max_left (t-u) 0) ((len_mono hx.le).trans hr)
    X.len_nonneg (le_max_right ..)
  change W.deg B X - u*len X ≤ _
  linear_combination hb.le hx + h

end Core

section Jet
variable [JetLaw] (W : Coh) [W.Coords] (E : Curve) (c : ℝ)

private def wings : Wing W E where
  amb := W.unary 0 c
  pkt := W.jet E 0 c

private theorem light (m : Move E) {e : ℝ} (he : 0 < e) (he' : e < c) :
    Light (W.unary 0 c) c m (fun n => W.jet E 0 c (m.point n) e) := by
  let t n := E.jetCost c (m.point n) e
  have ht : Tendsto (fun n => t n / m.height n) highFilter (𝓝 c) := by
    simp only [t, Curve.jetCost, add_div, mul_div_assoc c]
    have h := m.height_limit.const_mul c
    rw [mul_one] at h
    rw [show (𝓝 c) = 𝓝 (c + 0) by rw [add_zero]]
    exact h.add (tendsto_const_nhds.div_atTop m.high)
  have hg := ((ht.sub_const c).max (tendsto_const_nhds (x := 0))).mul_const (W.r (W.unary 0 c))
  rw [sub_self,max_self,zero_mul] at hg
  have hp := m.high.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (hp.mono (fun n hn => div_nonneg (excess_nonneg (W.reg_jet ..) _) hn.le)) ?_
  filter_upwards [hp] with n hn
  obtain ⟨hb,f,hf,he,hker⟩ := W.arrow_jet E 0 (m.point n) he he'.le
  rw [← hker]
  refine (div_le_div_of_nonneg_right (ker_semi (W.bundle_unary ..) hb hf he _) hn.le).trans_eq ?_
  rw [mul_div_right_comm, ← max_div_div_right hn.le, sub_div,
    mul_div_cancel_right₀ _ hn.ne', zero_div]

private theorem wing_laws (hc : 0 < c) : (wings W E c).Laws c where
  pos := hc
  bundle := W.bundle_unary ..
  rank := (W.r_unary 0 c).trans (max_eq_left hc.le)
  reg _ _ := W.reg_jet ..
  anti _ := W.jet_antitone ..
  size P z := by
    change W.r (W.unary 0 c) - len (W.jet E 0 c P z) ≤ max z 0
    rw [W.r_unary,max_eq_left hc.le,W.len_jet]
    exact sub_le_comm.mp (le_max_left ..)
  light := light W E c
  contact := by
    intro p hp F s P Q l δ e D hp' hq' _ he hd _ hD
    rw [hD, ← he]
    exact W.contact_jet E 0 c hp s hp' hq' _ hd.le
  interpolate := by
    intro p hp F s k R P l z d e D X hr hP hl hcloud hz hz' hd _ hD
    rw [hD]
    exact W.interpolation_jet E 0 c hp s hP hr hl hcloud.others hcloud.one hz hz' hd

end Jet

/-- Diagonal criterion. -/
public theorem Series.packetDB [JetLaw] {W : Coh} [W.Coords] {E : Curve} {F : W.C.RF}
    {σ : ExtendedPacket W E} {w a Ps} (h : Series (kites F σ w) Ps a)
    {B} (hu : (kites F σ w B).Uniform B) {c} (hc : 0 < c) :
    F.PacketDB a (fun T u g => σ T u g.val) B w c := by
  intro u t s d htest tests ht
  let D : Duo W E := {
    Ps := Ps
    B := B
    a := a
    c := c
    V := kites F σ w B
    H := wings W E c
    v := h.laws B
    light := h.light B
    h := wing_laws W E c hc
  }
  have heq : D.gen = F.dbAmbient B w c := W.η.ob_mulT ..
  rw [← heq]
  exact D.result hu htest.h_pos htest ht

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
