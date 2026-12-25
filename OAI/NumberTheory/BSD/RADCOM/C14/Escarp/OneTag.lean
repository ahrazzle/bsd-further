/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Pitch
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Panel
import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Cell
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Thicken

/-!
# Active comparison

We have a placement on a ridge. Add the active tag scores to the ridge and
price by tape comparison. Use the same scores for slot comparison and
apply lifting with the placement cut. The key error term is a billing
difference. We apply the two-mask estimate in each age bin.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh Drum OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

set_option linter.unusedSectionVars false

section SizeBounds
open OAI.NumberTheory.ShaFiniteness

/-! ### Size bounds

`L = 100 log X`, `T = X ^ 30` and `P = X ^ 100`, where `X = 2 ^ t` with `t ≥ 10 ^ 100`. -/

/-- `L = 100 t log 2 ≥ 120`, using `t ≥ 10 ^ 100` and `log 2 ≥ 1 - 1 / 2`. -/
private theorem hundred_twenty_le_L (p : Param) : 120 ≤ p.L := by
  have hL : p.L = 100 * (p.t * Real.log 2) := by
    unfold Param.L Param.h
    rw [p.X_eq, Real.log_pow]
    ring
  have ht : (10 : ℝ) ^ 100 ≤ p.t := by exact_mod_cast p.t_ge
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  rw [hL]
  calc (120 : ℝ) ≤ 100 * (10 ^ 100 * (1 / 2)) := by norm_num
    _ ≤ 100 * (p.t * Real.log 2) := by gcongr

/-- `L = 100 log X ≤ 100 (X - 1) ≤ 100 X`. -/
private theorem L_le_hundred_mul_X_of_log (p : Param) : p.L ≤ 100 * p.X := by
  have := Real.log_le_sub_one_of_pos p.X_pos
  unfold Param.L Param.h
  linarith

/-- `X = 2 ^ t ≥ 2 ^ 20`. -/
private theorem two_pow_twenty_le_X (p : Param) : (2 : ℝ) ^ 20 ≤ p.X := by
  rw [p.X_eq]
  exact pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) p.t_ge)

/-- Each of the five terms is at most `1 / (5 L)`. With `120 ≤ L ≤ 100 X` and `X ≥ 2 ^ 20`,
`10 L ^ 2 ≤ 10 ^ 5 X ^ 2 ≤ X ^ 30 = T`, `120 L ≤ L ^ 2`, `40 L ≤ T`, `20 L ≤ T ≤ T P ^ 2`
and `100 L ≤ X ^ 30 ≤ P`. -/
private theorem tail_le_inv_L (p : Param) :
    2 * p.L / p.T + 24 / p.L ^ 2 + 8 / p.T + 4 / (p.T * p.P ^ 2) + 20 / p.P ≤ 1 / p.L := by
  have hL := hundred_twenty_le_L p
  have hLX := L_le_hundred_mul_X_of_log p
  have hX := two_pow_twenty_le_X p
  have h1X : 1 ≤ p.X := le_trans (by norm_num) hX
  have hT : p.T = p.X ^ 30 := rfl
  have hP : p.P = p.X ^ 100 := rfl
  have h30 : 10 ^ 5 * p.X ^ 2 ≤ p.X ^ 30 :=
    calc 10 ^ 5 * p.X ^ 2 ≤ p.X * p.X ^ 2 := by gcongr; exact le_trans (by norm_num) hX
      _ = p.X ^ 3 := by ring
      _ ≤ p.X ^ 30 := pow_le_pow_right₀ h1X (by norm_num)
  have hXP : p.X ^ 30 ≤ p.P := by rw [hP]; exact pow_le_pow_right₀ h1X (by norm_num)
  have hXX : p.X ≤ p.X ^ 2 := by nlinarith
  have hsq : p.L ^ 2 ≤ (100 * p.X) ^ 2 := pow_le_pow_left₀ (by linarith) hLX 2
  have hT0 : 0 < p.T := p.T_pos
  have hP0 : 0 < p.P := p.P_pos
  have h1P : 1 ≤ p.P ^ 2 := one_le_pow₀ (by nlinarith)
  have hL0 : 0 < 5 * p.L := by linarith
  have t1 : 2 * p.L / p.T ≤ 1 / (5 * p.L) := by
    rw [div_le_div_iff₀ hT0 hL0, hT]; nlinarith
  have t2 : 24 / p.L ^ 2 ≤ 1 / (5 * p.L) := by
    rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
  have t3 : 8 / p.T ≤ 1 / (5 * p.L) := by
    rw [div_le_div_iff₀ hT0 hL0, hT]; nlinarith
  have t4 : 4 / (p.T * p.P ^ 2) ≤ 1 / (5 * p.L) := by
    rw [div_le_div_iff₀ (by positivity) hL0]
    have : p.T ≤ p.T * p.P ^ 2 := le_mul_of_one_le_right hT0.le h1P
    rw [hT] at this ⊢; nlinarith
  have t5 : 20 / p.P ≤ 1 / (5 * p.L) := by
    rw [div_le_div_iff₀ hP0 hL0]; nlinarith
  have h5 : 5 * (1 / (5 * p.L)) = 1 / p.L := by field_simp
  linarith

end SizeBounds

namespace Note

variable {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R]
variable (n : Note W R)

/-- The drum extended over full horizontal register. -/
def Dall := n.D.extend n.L.U

/-- Active box. -/
def box := active n.p n.c

def e := 2 * n.c * n.p.T

def error := 6 * n.A * (1 / n.p.L ^ 5) + n.e * n.ρ

namespace Good
variable {n} (h : n.Good)
include h

theorem A_pos : 0 < n.A :=
  mul_pos (mul_pos h.c n.p.T_pos) (pow_pos n.p.L_pos _)

theorem e_pos : 0 < n.e :=
  mul_pos (mul_pos (by norm_num) h.c) n.p.T_pos

theorem budget_pos : 0 < n.budget := by
  linarith only [h.budget, h.A_pos, h.ridge.nonneg]

theorem error_nonneg : 0 ≤ n.error :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.A_pos.le)
    (one_div_nonneg.mpr (pow_nonneg n.p.L_pos.le _))) (mul_nonneg h.e_pos.le h.ρ)

theorem deep : 4 * n.A ≤ n.c * n.p.T * n.p.L ^ 5 := by
  rw [mul_comm 4, pow_add n.p.L 3 2, ← mul_assoc]
  -- `4 ≤ 120 ^ 2 ≤ L ^ 2`
  have hL : 4 ≤ n.p.L ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (hundred_twenty_le_L n.p) 2)
  exact mul_le_mul_of_nonneg_left hL h.A_pos.le

theorem reg : W.Register n.L.U := h.lodge.register_U

variable [BackAPI]

theorem k (i) : n.L.theta ≤ n.P.k i := by
  have l := len_mono (h.placement.contains 0 i)
  rw [h.lodge.len_I, h.placement.len] at l
  exact le_of_mul_le_mul_left l h.reg.pos

theorem k_nn (i) : 0 ≤ n.P.k i := h.lodge.theta_nonneg.trans (h.k i)

theorem dall [DrumAPI] : n.Dall.Good := h.drum.extend h.reg

theorem scores [BackLocal] [DrumAPI] : n.Z.Scores n.D n.L.rel :=
  Ridge.Wind.scores h.ridge h.drum

end Good

variable [BackAPI] [DrumAPI]

theorem dall_full (n : Note W R) (B w) :
    n.Dall.full B w = n.D.full B w * (W.H n.L.U).full :=
  (congrFun (congrFun (rect_full n.D n.L.U) B) w).symm

theorem dall_rank (n : Note W R) (B w) :
    W.r (n.Dall.S B w) = W.r (n.D.S B w) * W.r n.L.U :=
  W.r_mul ..

end Note

variable [BackAPI] [BackLocal] [DrumAPI]
variable [Reception] [FiniteSurvival] [Reel.Entropy] [TapeComparison]

namespace Note
variable {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R] (n : Note W R)

/-- Ridge with active tag, scores raised. -/
def input : ℝ → Thread W := bump (n.Z.score n.y) n.budget

def scoresAll := n.L.over n.input

/-- Untagged input. -/
def plain := bump n.Z.crown n.budget

/-- Slot comparison. -/
def Λ := n.Dall.prism n.scoresAll n.d n.box.mass

def omission := n.D.prism n.plain n.d n.box.mass

def posting := n.L.posted n.D n.input n.e

/-- Horizontal score. -/
def horizon (r : R) := bump (n.L.bonus 1 (n.y r) n.e).cut (-n.e)

namespace Good
variable {n} (h : n.Good)
include h

lemma alpha : 0 < n.c * n.p.alpha := mul_pos h.c n.p.alpha_pos

lemma e_le : n.e ≤ n.A := by
  have hp : 2 ≤ n.p.L ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (hundred_twenty_le_L n.p) 3)
  rw [e,mul_assoc,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg h.c.le n.p.T_pos.le)

lemma d_le : n.d ≤ n.A := by
  apply h.small.trans
  rw [div_eq_mul_one_div, A, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    -- `1 / P ^ 2 ≤ 1 ≤ T * L ^ 3`, since `P, T ≥ 1` and `L ≥ 120`
    have h1X : 1 ≤ n.p.X := le_trans (by norm_num) (two_pow_twenty_le_X n.p)
    have hT : 1 ≤ n.p.T := one_le_pow₀ h1X
    have hL : 1 ≤ n.p.L ^ 3 := one_le_pow₀ (by linarith [hundred_twenty_le_L n.p])
    calc 1 / n.p.P ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (one_le_pow₀ h1X)) (sq_nonneg _)
      _ ≤ n.p.T * n.p.L ^ 3 := one_le_mul_of_one_le_of_one_le hT hL) h.c.le

lemma pkt : (n.D.extend n.L.pkt).Good := h.drum.extend h.lodge.pkt

lemma offer : Offer n.L.rel n.L.pkt n.y where
  register := h.lodge.pkt
  test r := (h.tags.test r).smul _
  invariant p := congrArg (fun x => (n.c * n.p.alpha) • x) (h.tags.invariant p)

lemma center (r) : (n.y r).mean = 0 := by
  rw [y,NFlag.mean_smul h.alpha.le,h.tags.mean,mul_zero]

lemma cap (r) : (n.y r).InCap (-n.A) n.A := by
  have c : n.c * n.p.alpha * n.p.L ^ 2 = n.A := by
    rw [OAI.NumberTheory.ShaFiniteness.Param.alpha,A]
    ring
  rw [y]
  simpa only [mul_neg, c] using (h.tags.cap r).smul h.alpha.le

lemma y_floor (r) {u} (low : u ≤ -n.A) :
    (n.y r).cut u = (W.H n.L.pkt).full := by
  rw [(h.cap r).cut_top low,(h.offer.test r).host]


lemma y_fixed (r s u) :
    (n.L.shift s).map ((n.y r).cut u * (W.H n.L.sep).full) =
      (n.y r).cut u * (W.H n.L.sep).full := by
  have hr := (h.tags.test r).host
  have o := h.lodge.shift_on s
  rwₒ [y,NFlag.cut_smul _ h.alpha,← NFlag.cut_rr,
    ← (h.lodge.shift_iso s).cut_act,h.tags.fixed]

lemma song : (n.D.extend n.L.pkt).Song n.input :=
  (h.scores.score h.offer).bumped _

lemma plain_low {u} (low : u ≤ 3*n.A) :
    n.plain u = n.D.full :=
  h.scores.crown.floor h.ridge.crown_floor (show u-n.budget ≤ _ by linarith only [low,h.budget])

lemma plain_bright : n.D.Bright n.plain :=
  ⟨h.scores.crown.bumped _, h.plain_low (by linarith only [h.A_pos])⟩

lemma high :
    n.input ≤ bump (cyl n.plain n.L.pkt) n.A := by
  intro s B w
  rw [input,bump,h.ridge.score_le,bump,cyl_apply,plain,bump,Ridge.crown_apply]
  intro r t
  rcases le_or_gt (s-n.budget-t) n.A with l|l
  · refine mul_le_mul' ?_ ((h.offer.test r).regular _).le
    exact le_trans (h.ridge.anti r (by linarith) B w)
      (Finset.le_sup (f := fun r => n.Z.tier r (s-n.A-n.budget) B w) (Finset.mem_univ r))
  · rw [(h.cap r).cut_bot l,Cut.mul_bot_cut]
    exact bot_le

lemma low :
    cyl n.plain n.L.pkt ≤ bump n.input n.A := by
  intro s B w
  rw [cyl_apply,plain,bump,Ridge.crown_apply,Cut.finset_sup_mul,bump,input,bump]
  refine Finset.sup_le fun r _ => ?_
  rw [← h.y_floor r (show s-n.A-n.budget-(s-n.budget) ≤ -n.A by linarith)]
  exact h.ridge.le_score ..

lemma floor {u} (low : u ≤ n.A) :
    n.input u = (n.D.extend n.L.pkt).full := by
  refine le_antisymm (h.song.le u) ?_
  have l := h.low (u + n.A)
  rwa [bump,add_sub_cancel_right,cyl_full
    (h.plain_low (by linarith only [low,h.A_pos]))] at l

lemma ceiling : Ceil n.input (2 * n.budget) := by
  intro u hi
  apply bot_unique
  refine (h.high u).trans ?_
  rw [bump,cyl,plain,bump,h.ridge.crown_ceil,rect_bot]
  · linarith only [hi,h.budget,h.A_pos]

lemma pitched : n.L.Pitched n.D n.input where
  lodge := h.lodge
  drum := h.drum
  bright := ⟨h.song,h.floor h.A_pos.le⟩
  fixed u B w := by
    refine ⟨h.song.le u B w,fun s => ?_⟩
    rw [input,bump,Ridge.score_apply]
    simp only [Ridge.branch_apply,Cut.finset_sup_mul,Arr.map_finset_sup]
    refine Finset.sup_mono_fun fun r _ => Finset.sup_mono_fun fun t _ => ?_
    have := ((h.ridge.stitched r t).stable B).regular w |>.le
    have := ((h.offer.test r).regular (u-n.budget-t)).le
    have := h.lodge.shift_on s
    rwₒ [Lodge.atShift,mul_assoc,Arr.map_mul_cut,h.y_fixed,Ob.map_id]
    exact mul_le_mul' inf_le_left le_rfl

lemma full_input : n.Dall.Bright n.scoresAll := h.pitched.flag

lemma fullLow : n.scoresAll n.d = n.Dall.full :=
  n.L.over_full _ _ (h.floor h.d_le)

lemma mean :
    n.Dall.mean n.scoresAll = n.D.mean n.Z.crown + n.budget := by
  refine h.pitched.mean.trans ?_
  rw [input,h.pkt.mean_bump (h.scores.score h.offer).toLadder, h.scores.mean h.offer]
  simp [h.center]

lemma highAll :
    n.scoresAll ≤ bump (cyl n.plain n.L.U) n.A := by
  intro s B w
  simpa only [scoresAll,Lodge.over_apply,bump_apply,cyl_apply,Lodge.pad,Lodge.U,H_mul,
    Ob.full_mul,mul_assoc] using n.L.pad_mono (h.high s B w)

lemma lowAll :
    cyl n.plain n.L.U ≤ bump n.scoresAll n.A := by
  intro s B w
  simpa only [scoresAll,Lodge.over_apply,bump_apply,cyl_apply,Lodge.pad,Lodge.U,H_mul,
    Ob.full_mul,mul_assoc] using n.L.pad_mono (h.low s B w)

lemma bonus (r) : n.L.Bonus n.D.v 1 (n.y r) n.e where
  lodge := h.lodge
  base := W.register_one
  test := by rw [one_mul]; exact h.offer.test r
  fixed t := by
    refine ⟨?_,fun s => ?_⟩
    · rw [one_mul]; exact ((h.offer.test r).regular t).le
    · rw [Lodge.atShift_one,h.y_fixed]
  pos := h.e_pos

lemma horizon_eq (r u) :
    n.horizon r u =
      n.L.pad ((n.y r).cut (n.e+u)) ⊔ n.L.pad ((n.y r).cut u) ⊓ n.L.I 0 := by
  rw [horizon,bump,sub_neg_eq_add, (h.bonus r).cut, add_sub_cancel_right,
    Lodge.mask_one,add_comm]

lemma horizon_ladder (r) : Ladder (W.H n.L.U).full (n.horizon r) := by
  have g := (h.bonus r).step
  rw [one_mul] at g
  exact (g.simple.ladder g.host).bump_ok _

lemma horizon_floor (r) : n.horizon r (-(2*n.A)) = (W.H n.L.U).full := by
  refine le_antisymm ((h.horizon_ladder r).le _) ?_
  rw [h.horizon_eq,h.y_floor _ (by linarith only [h.e_le])]
  refine le_sup_of_le_left ?_
  simp only [Lodge.U,H_mul,Ob.full_mul,Lodge.pad, le_refl]

lemma horizon_ceil (r) : Ceil (n.horizon r) (2*n.A) := by
  intro u hi
  rw [h.horizon_eq,(h.cap r).cut_bot (by linarith only [hi,h.e_pos,h.A_pos]),
    (h.cap r).cut_bot (by linarith only [hi,h.A_pos])]
  simp [Lodge.pad]

lemma safe (r) :
    -(W.r n.L.U * (n.e*n.ρ)) ≤ reward (n.horizon r) (n.L.I r) := by
  rw [horizon,← Lodge.mask_one,← one_mul n.L.U]
  apply (h.bonus r).safe (h.center r)
  let x := ((n.p.L/2) • n.H r) * n.L.flag
  have f : n.y r * n.e • n.L.flag = n.e • x := by
    dsimp only [x]
    rw [NFlag.smul_mul,NFlag.smul_smul h.e_pos.le (half_pos n.p.L_pos).le,
      show n.e * (n.p.L / 2) = n.c * n.p.alpha by
        rw [e, OAI.NumberTheory.ShaFiniteness.Param.alpha]; ring, y]
  have hx := (((h.tags.test r).toStepF.smul (n.p.L/2)).mul h.lodge.step_flag).host
  change x.host = _ at hx
  have o := h.lodge.shift_on r
  have i := h.lodge.shift_iso r
  rwₒ [f,Lodge.atShift_one,i.push.smul, NFlag.d₁_smul _ h.e_pos.le]
  exact mul_le_mul_of_nonneg_left (h.tags.motion r) h.e_pos.le

lemma tier (r s u B) :
    n.Z.tier r s B 0 * n.L.pad ((n.y r).cut u) ≤ n.scoresAll (s+n.budget+u) B 0 := by
  rw [scoresAll,Lodge.over_apply,input,bump,Lodge.pad,← mul_assoc,← mul_assoc]
  apply n.L.pad_mono
  conv_lhs => rw [show u = s+n.budget+u-n.budget-s by abel]
  exact h.ridge.le_score ..

lemma rectangle (r s u B) :
    n.Z.tier r s B 0 * n.horizon r u ≤ n.posting (s+n.budget+u) B 0 := by
  rw [h.horizon_eq,Cut.mul_sup_cut,posting,Lodge.posted_apply,
    show n.e + (s + n.budget + u) = s+n.budget+(n.e+u) by abel]
  refine sup_le_sup (h.tier ..) (le_inf
    ((mul_le_mul' le_rfl inf_le_left).trans (h.tier ..)) ?_)
  exact mul_le_mul' (((h.ridge.stitched ..).stable B).regular 0).le inf_le_right

private lemma upperChord : n.Dall.Chord n.Λ :=
  h.full_input.prism_chord h.dall h.d _

private lemma omittedChord : n.D.Chord n.omission :=
  h.plain_bright.prism_chord h.drum h.d _

private lemma lowerChord : n.Dall.Chord n.posting :=
  h.pitched.postedChord h.e_pos.le

variable {B : Box}

private theorem age_rect (B) (i : Fin n.P.n) (r s u) :
    n.Z.inAge n.D B n.P.n (i.val + 1) r s * n.horizon r u ≤
      n.posting (s + n.budget + u) B 0 :=
  (mul_le_mul' (h.ridge.inAge_tier h.drum
    (age_le B h.placement.pos i.isLt) r s) le_rfl).trans (h.rectangle ..)

private theorem basic (B) (i : Fin n.P.n) (r s) {t}
    (ht : t ≤ s + n.budget - 2 * n.A) :
    n.Z.inAge n.D B n.P.n (i.val + 1) r s * (W.H n.L.U).full ≤ n.posting t B 0 := by
  rw [← h.horizon_floor r]
  exact (h.age_rect ..).trans (h.lowerChord.anti ht B 0)

private theorem omitted_mask {I} (i : I ≤ (W.H n.L.U).full)
    {r} (hr : len I = W.r n.L.U * r) :
    UniformMask (W.H (n.D.S B 0)) (W.H n.L.U) (atZero (cyl n.omission n.L.U) B) I r :=
  .cylinder i (fun t => ⟨_, h.omittedChord.le t B 0, rfl⟩) (by rw [W.rk_H, hr])

variable (test : n.P.Tests n.L n.p n.D n.Z n.c n.budget B)
include test

private theorem good_cell (i : Fin n.P.n) (r : R)
    {s} (hs : s ∈ jumps n.Z.crown) {C}
    (cx : C ≤ n.D.full B 0)
    (above : ∀ t > s, n.Z.inAge n.D B n.P.n (i.val + 1) r t ≤ C) :
    CellMatch (W.H (n.D.S B 0)) (W.H n.L.U)
      (atZero n.Λ B) (atZero (cyl n.omission n.L.U) B) (atZero n.posting B) (n.horizon r)
      (n.P.V B 0) (n.L.I r) (n.P.B r i)
      (n.Z.inAge n.D B n.P.n (i.val + 1) r s) C
      (s + n.budget) (2 * n.A) n.L.theta (n.P.k i) (n.e * n.ρ) where
  upper := n.dall_full B 0 ▸ h.upperChord.at_zero B
  omitted := n.dall_full B 0 ▸ (h.omittedChord.cylinder h.drum h.reg).at_zero B
  interlace := by
    rw [omission, ← h.plain_bright.prism_cyl h.drum h.reg]
    exact fun t => h.full_input.prism_le h.dall h.d (b := 2 * n.A)
      (h.plain_bright.cylinder h.drum h.reg)
      h.A_pos.le h.highAll (by linarith only [h.d_le]) n.box.mass t B 0
  interlace' := by
    rw [omission, ← h.plain_bright.prism_cyl h.drum h.reg]
    exact fun t => (h.plain_bright.cylinder h.drum h.reg).prism_le h.dall h.d (b := 2 * n.A)
      h.full_input h.A_pos.le h.lowAll (by linarith only [h.d_le]) n.box.mass t B 0
  lower := n.dall_full B 0 ▸ h.lowerChord.at_zero B
  nn := (congrFun (congrFun (h.pitched.posted_nn (h.floor h.e_le)) B) 0).trans (n.dall_full B 0)
  horizon := h.horizon_ladder _
  floor := h.horizon_floor _
  ceil := h.horizon_ceil _
  safe := by rw [W.rk_H]; exact h.safe _
  tx := h.ridge.inAge_le h.drum ..
  cx := cx
  hs := by
    linarith only [h.scores.crown.jump_lower (h.ridge.crown_floor) hs, h.budget, h.A_pos]
  nested := h.placement.contains ..
  bind := h.placement.le ..
  len_i := by rw [W.rk_H, h.lodge.len_I]
  len_b := by rw [W.rk_H, h.placement.len]
  le := h.k _
  fi := UniformMask.of_blind (h.lodge.regular_I r).le
    (n.L.Blind (n.D.S B 0))
    (fun _ x => h.lodge.blind_cyl x)
    (fun _ => h.pitched.prism_blind h.d ..) (fun _ _ => Lodge.Blind.sup)
    (fun _ _ => Lodge.Blind.inf)
    (fun _ x => (x.independent h.lodge r).trans (mul_comm ..))
  gi := h.omitted_mask (h.lodge.regular_I _).le (h.lodge.len_I _)
  gb := h.omitted_mask (h.placement.le ..) (h.placement.len ..)
  rectangle := fun _ => h.age_rect ..
  shallow := by
    obtain ⟨t, st, l⟩ := test.shallow r i s
    exact ⟨_, mul_le_mul' (above t st) le_rfl, l, h.basic _ _ _ _ (by linarith only [st])⟩
  deep := by
    exact ⟨_, mul_le_mul' (above _ (by linarith only [h.A_pos, h.deep])) le_rfl,
      test.deep .., h.basic _ _ _ _ (by linarith only [h.deep])⟩

variable {M : ℝ} (high : 2 * n.budget ≤ M)
include high

private theorem step (i : Fin n.P.n) (r : R) {s}
    (hs : s ∈ jumps n.Z.crown) {C}
    (cx : C ≤ n.D.full B 0)
    (above : ∀ t > s, n.Z.inAge n.D B n.P.n (i.val + 1) r t ≤ C) :
    let C' := C ⊔ n.Z.inAge n.D B n.P.n (i.val + 1) r s
    let k := n.P.k i
    let p := fun X => capital (atZero n.Λ B) (atZero n.posting B) (n.P.V B 0) M k
      (X * (W.H n.L.U).full)
    p C' - p C ≤ (W.r n.L.U * (n.error - k * (M + n.budget)) - W.r n.L.U * k * s) *
      (len C' - len C) := by
  refine ((h.good_cell test i r hs cx above).bound
    (Chord.zero_ceil ((h.full_input.prism_ceil h.dall h.d (by linarith only [h.budget_pos])
      (n.L.over_ceil _ h.ceiling) n.box.mass).mono high) _)).trans ?_
  rw [W.rk_H, mul_assoc _ _ s, ← mul_sub]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.reg.pos.le)
    (sub_nonneg.mpr (len_mono le_sup_left))
  unfold error
  linarith only [mul_le_mul_of_nonneg_left (h.placement.bound i) h.A_pos.le]

private theorem bin (i : Fin n.P.n) :
    let p := fun X => margin (atZero n.Λ B) (atZero n.posting B) M
      ((X * (W.H n.L.U).full) ⊓ n.P.V B 0)
    let g := n.D.page B n.P.n
    p (g (i.val + 1)) - p (g i.val) ≤
      W.r n.L.U * (n.error - n.P.k i * M) * (len (g (i.val + 1)) - len (g i.val)) := by
  have avg (j) (hj : j ≤ n.P.n) :
      reward (atZero n.Λ B) (n.D.page B n.P.n j * (W.H n.L.U).full) =
        len (n.D.page B n.P.n j) * W.r n.L.U * n.Dall.mean n.Λ := by
    rw [← W.rk_H n.L.U, Ob.rk, page, ← Cut.len_mul (h.drum.panel_le ..) le_rfl,
      ← h.drum.panel_extend]
    exact h.dall.panel_reward h.upperChord (h.full_input.prism_tight h.dall n.d n.box.mass)
      (age_le B h.placement.pos hj)
  have tel := h.ridge.telescope h.drum h.scores.crown.toChord h.placement.pos i
    (fun X => capital (atZero n.Λ B) (atZero n.posting B) (n.P.V B 0) M (n.P.k i)
      (X * (W.H n.L.U).full)) _ _ (fun r s hs C cx above => h.step test high i r hs cx above)
  unfold capital at tel
  rw [avg _ i.isLt, avg _ i.isLt.le] at tel
  have w : 0 ≤ len (n.D.page B n.P.n (i.val + 1)) - len (n.D.page B n.P.n i.val) := by
    rw [h.drum.page_width h.placement.pos]
    exact div_nonneg (W.r_nonneg _) (Nat.cast_nonneg _)
  dsimp only
  have hm : n.Dall.mean n.Λ ≤ n.D.mean n.Z.crown + n.budget :=
    (h.full_input.prism_mean h.dall h.d h.fullLow _).trans_eq h.mean
  linarith only [tel, mul_le_mul_of_nonneg_left hm
    (mul_nonneg (mul_nonneg (h.k_nn i) h.reg.pos.le) w)]

private theorem total_reward (v : n.Dall.Stable B (n.P.V B)) :
    reward (atZero n.Λ B) (n.P.V B 0) - reward (atZero n.posting B) (n.P.V B 0) ≤
      n.error * W.r (n.Dall.S B 0) +
      M * (len (n.P.V B 0) - W.r (n.Dall.S B 0) * (𝔼 i, n.P.k i)) := by
  have t := h.drum.telescope_pages h.placement.pos
    (fun X => margin (atZero n.Λ B) (atZero n.posting B) M
      ((X * (W.H n.L.U).full) ⊓ n.P.V B 0))
    (fun i => W.r n.L.U * (n.error - n.P.k i * M)) (h.bin test high)
  let : Nonempty (Fin n.P.n) := ⟨⟨0, h.placement.pos⟩⟩
  rw [← n.dall_full, inf_eq_right.mpr (v.le_full _), Cut.bot_mul_cut, bot_inf_eq,
    ← Finset.mul_expect, Finset.expect_sub_distrib, ← Finset.expect_mul,
    Finset.expect_const Finset.univ_nonempty] at t
  simp only [margin, reward_bot, Cut.len_bot] at t
  rw [n.dall_rank]
  linarith only [t]

omit high

private theorem local_rank (v : n.Dall.Stable B (n.P.V B)) :
    W.r (n.Dall.S B 0) * n.L.theta ≤ len (n.P.V B 0) := by
  have : Nonempty (Fin n.P.n) := ⟨⟨0, h.placement.pos⟩⟩
  have low : n.L.theta ≤ 𝔼 i, n.P.k i :=
    (Finset.expect_const Finset.univ_nonempty _).symm.trans_le
      (Finset.expect_le_expect fun i _ => h.k i)
  refine (mul_le_mul_of_nonneg_left low (W.r_nonneg _)).trans ?_
  by_contra! bad
  let k := W.r (n.Dall.S B 0) * (𝔼 i, n.P.k i) - len (n.P.V B 0)
  let q := n.error * W.r (n.Dall.S B 0) -
    (reward (atZero n.Λ B) (n.P.V B 0) - reward (atZero n.posting B) (n.P.V B 0))
  obtain ⟨M, lt⟩ := exists_gt (max (2 * n.budget) (q / k))
  obtain ⟨lo, hi⟩ := max_lt_iff.mp lt
  have e := (div_lt_iff₀ (show 0 < k from sub_pos.mpr bad)).mp hi
  unfold q k at e
  linarith only [e, h.total_reward test lo.le v]

theorem ordinary (v : n.Dall.Stable B (n.P.V B)) :
    reward (atZero n.Λ B) (n.P.V B 0) - reward (atZero n.posting B) (n.P.V B 0) ≤
      (n.error + 2 * n.c) * W.r (n.Dall.S B 0) := by
  have rank : len (n.P.V B 0) - W.r (n.Dall.S B 0) * (𝔼 i, n.P.k i) ≤
      W.r (n.Dall.S B 0) * (n.c / n.budget) := by
    rw [sub_le_iff_le_add', ← mul_add]; exact test.rank
  refine (h.total_reward test le_rfl v).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left rank
    (mul_nonneg (by norm_num) h.budget_pos.le)) _).trans_eq ?_
  field_simp [h.budget_pos.ne']

omit test

theorem rank :
    W.r (n.Dall.S n.box 0) * n.L.theta ≤ len (n.P.V n.box 0) := by
  apply h.local_rank _ h.placement.splits.self
  simpa using h.placement.tests le_rfl

theorem bill_le :
    n.Dall.bill n.box (atBox n.Λ n.box) (n.P.V n.box) -
      n.Dall.bill n.box (atBox n.posting n.box) (n.P.V n.box) ≤
      n.box.nuHi * (n.error + 2 * n.c) * W.r (n.Dall.S n.box 0) :=
  h.upperChord.bill_compare h.dall h.lowerChord (h.full_input.prism_nn h.dall h.d h.fullLow _)
    (h.pitched.posted_nn (h.floor h.e_le)) h.placement.splits
    (add_nonneg h.error_nonneg (by linarith only [h.c]))
    (fun _ hi => h.ordinary (h.placement.tests hi) (h.placement.splits.stable hi))

lemma mass : 0 < n.box.mass := by
  rw [box, active_mass _ h.c.le]
  exact div_pos (mul_pos (by norm_num) h.c) n.p.P_pos

lemma depth : n.p.T ≤ n.box.lowDepth n.D.p n.e := by
  refine le_trans ?_ (n.box.sub_le_lowDepth _)
  rw [box, active_h _ h.c.le, active_nuLo _ h.c, ← div_eq_mul_one_div, le_div_iff₀ h.c]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h.log_le
    (div_nonneg h.c.le n.p.P_pos.le)) _)
  unfold e
  exact le_of_eq (by field_simp [n.p.P_pos.ne']; ring)

lemma nu : n.box.nuHi ≤ 2 / n.c := by
  refine n.box.nuHi_lt.le.trans ?_
  rw [box, active_nuLo _ h.c, active_ell]
  field_simp [h.c]
  norm_num

lemma sizes :
    2 / n.p.T * (n.p.L + n.box.nuHi * (n.error + 2*n.c + n.d)) + 2*n.d/n.box.mass ≤
      10*n.ρ + 1/n.p.L := by
  have pos := h.c
  have t := n.p.T_pos
  have p := n.p.P_pos
  have d := h.d
  have m := h.mass
  have := h.error_nonneg
  calc
    _ ≤ 2 / n.p.T * (n.p.L + (2/n.c) * (n.error + 2*n.c + n.c / n.p.P^2))
        + 2*(n.c/n.p.P^2)/n.box.mass := by
          gcongr
          · exact h.nu
          · exact h.small
          · exact h.small
    _ = 8*n.ρ + (2*n.p.L/n.p.T + 24/n.p.L^2 + 8/n.p.T +
        4/(n.p.T*n.p.P^2) + 20/n.p.P) := by
          have l := n.p.L_pos
          rw [error,A,e,box,active_mass _ pos.le]
          field_simp
          ring
    _ ≤ _ := add_le_add (by linarith only [h.ρ]) (tail_le_inv_L n.p)

local notation "V" => n.P.V n.box
local notation "K" => n.Dall.ρ * n.box.mass

lemma stable : n.Dall.Stable n.box V := h.placement.splits.self

lemma rate : n.Dall.rate n.box V ≤ n.box.nuHi * (K) :=
  (h.stable.rate_le_nuHi h.dall 0).trans (mul_le_mul_of_nonneg_left
    ((len_mono (h.stable.le_full _)).trans_eq (h.dall.len_full ..)) n.box.nuHi_pos.le)

lemma cost :
    n.Dall.cost n.box V n.box.mass ≤ K * n.p.L := by
  rw [← h.dall.rank_S n.box n.box.mass]
  exact h.placement.cost

lemma total :
    2 / n.p.T * (n.Dall.cost n.box V n.box.mass +
      n.Dall.bill n.box (atBox n.Λ n.box) V -
      n.Dall.bill n.box (atBox n.posting n.box) V + n.d * n.Dall.rate n.box V) +
      n.Dall.ρ * (n.box.mass * n.L.theta + 2*n.d) - len (V 0) ≤
        K * (10*n.ρ + 1/n.p.L) := by
  have rank := h.rank
  have bill := h.bill_le
  rw [h.dall.rank_S] at rank bill
  rw [add_sub_assoc (n.Dall.cost ..)]
  refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add h.cost bill) (mul_le_mul_of_nonneg_left h.rate h.d.le))
    (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) n.p.T_pos.le)) le_rfl) rank).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sizes (mul_nonneg h.dall.pos.le h.mass.le))
  rw [mul_add (K),mul_assoc _ _ (_ / n.box.mass),mul_div_cancel₀ _ h.mass.ne']
  exact le_of_eq (by ring)

/-- The price given by tape comparison in presence of a placement. -/
public theorem bound (k) :
    n.L.due n.D.v n.p.T (n.D.T n.d)
        ((n.p.P / (0.1*n.c)) • n.raw.shift k)
      ≤ W.fee n.p.T n.L.sep n.L.X + 10*n.ρ + 1/n.p.L := by
  have wave_eq : (n.D.extend n.L.pkt).wave n.input n.d = n.raw.shift n.budget :=
    (h.pkt.optic h.d).shift (h.scores.score h.offer) n.budget
  have b := h.pitched.bound h.d h.mass n.p.T_pos h.e_pos.le h.depth (h.floor h.e_le)
    (h.floor h.d_le) h.stable (k - n.budget)
  rw [wave_eq,NFlag.shift_shift,add_sub_cancel,← mul_assoc,
    show n.box.mass⁻¹ = n.p.P / (0.1*n.c) by rw [box,active_mass _ h.c.le,inv_div]] at b
  rw [add_assoc, ← sub_le_iff_le_add']
  exact le_of_mul_le_mul_left (b.trans h.total) (mul_pos h.dall.pos h.mass)

end Good
end Note

end OAI.NumberTheory.BSD.RADCOM.C14
