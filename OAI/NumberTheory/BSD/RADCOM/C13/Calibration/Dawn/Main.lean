/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Theory
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Density
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Form
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Pixel
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.CutGram
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh

/-!
# Calibration by pair density and unary comparison
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Sheet MeasureTheory
open scoped Quaternion RealInnerProductSpace

namespace Bank

variable (b : Bank)

abbrev m := b.v.intensity.μ
abbrev region := b.g.hypo \ b.f.hypo

variable {E : Type} [NormedAddCommGroup E] {d : b.Space → E}

lemma integrable_large (hd : Continuous d) :
    IntegrableOn d b.g.hypo b.m :=
  (hd.continuousOn.integrableOn_compact b.g.isCompact_closure_hypo).mono_set subset_closure

lemma integrable (hd : Continuous d) :
    IntegrableOn d b.region b.m :=
  (b.integrable_large hd).mono_set Set.sdiff_subset

lemma diff [NormedSpace ℝ E] (hd : Continuous d) :
    (∫ z in b.g.hypo, d z ∂b.m) - (∫ z in b.f.hypo, d z ∂b.m) =
      ∫ z in b.region, d z ∂b.m :=
  (setIntegral_sdiff b.f.measurableSet_hypo (b.integrable_large hd)
    (Profile.hypo_mono b.le)).symm

lemma region_lt {z : b.Space} (hz : z ∈ b.region) :
    b.f z.1 < b.g z.1 :=
  lt_of_le_of_lt (not_lt.mp fun h => hz.2 ⟨hz.1.1,h⟩) hz.1.2

end Bank

namespace Target
variable {b : Bank} (x : Target b) {a : HMat ℕ} {i j : ℕ}

abbrev Q := b.v.preQ x.z b.B b.w x.p x.ev

variable [PhaseV.ProfileTheory]

namespace Spot

variable {x} (ha : x.Spot a)
include ha

lemma rank_eq :
    x.rank a = ((x.Q b.g).obj a).rk - ((x.Q b.f).obj a).rk := by

  have h : x.X a ⊔ x.r a ≤ (x.F.obj a).full := (x.event b.le_top).flat_sup.le ha.mem
  have k : x.X a ⊔ x.l a ≤ (x.F.obj a).full := (x.event b.below).flat_sup.le ha.mem
  change rk x.X x.l x.r a =
    ((x.F.obj a).quot (x.X a ⊔ x.r a)).rk - ((x.F.obj a).quot (x.X a ⊔ x.l a)).rk
  unfold rk
  rw [Ob.rk_quot h, Ob.rk_quot k, inf_comm _ (x.X a), inf_comm (x.r a)]
  linarith only [OAI.NumberTheory.HeckeWeil.AR.len_val (x.X a) (x.l a), OAI.NumberTheory.HeckeWeil.AR.len_val (x.X a) (x.r a)]

lemma moments (p : x.Pair i j) :
    x.rank a =
      a.diagonal i * (∫ z in b.region, x.dens i j a z * z.1.R ∂b.m) +
      a.diagonal j * (∫ z in b.region, x.dens i j a z ∂b.m) := by
  let f z := a.diagonal i * (x.dens i j a z * z.1.R)
  let g z := a.diagonal j * x.dens i j a z
  have cf : Continuous f := continuous_const.mul ((ha.continuous_dens i j).mul (by fun_prop))
  have cg : Continuous g := continuous_const.mul (ha.continuous_dens i j)
  have eq {h} (hh : h ≤ b.B.profile) :
      ((x.Q h).obj a).rk = ∫ z in h.hypo, f z + g z ∂b.m := by
    rw [(x.event hh).rank ha.dp ha.legal, one_mul, ← integral_const_mul]
    exact setIntegral_congr_fun h.measurableSet_hypo
      (fun _ hz => ha.density p (Profile.hypo_mono hh hz))

  rw [ha.rank_eq, eq b.le_top, eq b.below, b.diff (d := fun z => f z + g z) (cf.add cg),
    integral_add (b.integrable cf) (b.integrable cg)]
  dsimp only [f,g]
  rw [integral_const_mul, integral_const_mul]

end Spot

variable [Pen.Laws] [Eul.GramTheory] [VMark.JointTheory] [VMark.PECTheory]

omit [Eul.GramTheory] in
lemma gram_eq :
    x.H a = (x.Q b.g).gram b.Y.g Ob.rk a - (x.Q b.f).gram b.Y.g Ob.rk a :=
  x.form.pixel.gram_quot b.tests.good_g x.form.fine a

namespace Spot

variable {x} (ha : x.Spot a)
include ha

lemma diag (hi : i ∈ x.axes) :
    (x.H a).diagonal i = x.rank (a + HMat.diagId {i}) - x.rank a := by
  -- Take the rank increment on the same two quotients as in the cross term.
  have hi' : i ∈ x.F.supp := x.form.supp.symm ▸ hi
  have diagQ {h} (hh : h ≤ b.B.profile) :
      ((x.Q h).gram b.Y.g Ob.rk a).diagonal i =
        ((x.Q h).obj (a + HMat.diagId {i})).rk - ((x.Q h).obj a).rk :=
    b.tests.good_g.diagonal_gram (x.form.fine.fine_quot (x.event hh).flat_sup) ha.mem hi'
  rw [x.gram_eq, HMat.diagonal_sub, diagQ b.le_top, diagQ b.below,
    (ha.step hi).rank_eq, ha.rank_eq, sub_sub_sub_comm]

lemma left (p : x.Pair i j) :
    (x.H a).diagonal i = ∫ z in b.region, x.dens i j a z * z.1.R ∂b.m := by
  rw [ha.diag p.i_mem, ha.moments p, (ha.step p.i_mem).moments p,
    p.dens_step (Or.inl rfl)]
  simp [HMat.diagonal_diagId,p.ne.symm,add_mul]

lemma right (p : x.Pair i j) :
    (x.H a).diagonal j = ∫ z in b.region, x.dens i j a z ∂b.m := by
  rw [ha.diag p.j_mem, ha.moments p, (ha.step p.j_mem).moments p,
    p.dens_step (Or.inr rfl)]
  simp [HMat.diagonal_diagId,p.ne,add_mul]

variable (p : x.Pair i j) (hz : x.z = {j}) (hp : x.p = .one i j) (hm : j % 8 = 0)
include p hz hp hm

omit [Eul.GramTheory] in
lemma cross :
    x.H a i j = ∫ z in b.region, x.dens i j a z • z.1.s ∂b.m := by
  have cal : PhaseV.CalPair b.y b.B i j b.e b.L a := {
    mem := p.y
    fresh := p.not_y
    mod := hm
    nonneg := b.nonneg
    slope := b.slope
    dp := by rw [← hz]; exact ha.dp
    small := by rw [← p.mate]; exact fun _ ht => ha.small p.mem ht
  }
  have eq {h} (hh : h ≤ b.B.profile) :
      (x.Q h).gram b.Y.g Ob.rk a i j =
        ∫ z in h.hypo, x.dens i j a z • z.1.s ∂b.m := by
    have eQ : x.Q h = b.v.preQ {j} b.B b.w (.one i j) (.coneConst {i} b.e b.L) h := by
      unfold Q ev
      rw [hp,hz]
      rfl

    rw [eQ, b.profile.cross b.tests b.cal cal hh, one_mul, ← integral_smul]
    apply setIntegral_congr_fun h.measurableSet_hypo
    intro z _
    dsimp only
    rw [p.dens_one hz (by rw [hp]; rfl), mul_smul]
  rw [x.gram_eq, HMat.mat_sub,QMat.sub_apply, eq b.le_top, eq b.below]
  exact b.diff ((ha.continuous_dens i j).smul (by fun_prop))

lemma unary {q ε} (h : b.Close q ε) :
    Conservation.deficit (x.H a) i j q ≤ ε ^ 2 * (x.H a).diagonal j := by
  unfold Conservation.deficit
  have hc := ha.continuous_dens i j
  have hc' : Continuous (fun z => x.dens i j a z • z.1.s) :=
    hc.smul (by fun_prop)
  rw [ha.left p, ha.right p, ha.cross p hz hp hm, ← integral_inner (b.integrable hc'),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add, ← integral_sub]
  · apply setIntegral_mono_on (b.integrable (by fun_prop)) (b.integrable (by fun_prop))
      (b.g.measurableSet_hypo.diff b.f.measurableSet_hypo)
    intro z hz
    rw [real_inner_smul_right, real_inner_comm]
    have le := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h z.1 (b.region_lt hz)) 2)
      (ha.dens_nonneg (i := i) (j := j) z)
    rw [norm_sub_sq_real, Z.norm_s_sq] at le
    linarith only [le]
  all_goals exact b.integrable (by fun_prop)

end Spot

public theorem cell [Coh.MarkerAPI] [Coh.HJetAPI] {r s : ℚ} {q ε}
    (ha : x.Spot a) (p : x.Pair i j) (hr : a.diagonal i = r) (hs : a.diagonal j = s)
    (hm : j % 8 = 0) (off : ∃ t, ∀ g, x.p.tag i g = g + t) (close : b.Close q ε) :
    Conservation.CellCal i j ε q r s (x.rank a) (x.H a) (x.layer a) := by
  constructor
  · rw [← hr, ← hs, ha.left p, ha.right p]
    exact ha.moments p
  obtain ⟨u, hz, hp, S, c, D, e, w, comp, hw, rfl, hw'⟩ := exists_comparesTo p ha off
  have pu : u.Pair i j := ⟨by simp [hp], by simp [hp]⟩
  have hsupp := u.form.supp
  exact u.form.pixel.compare_deficit b.tests.good_g u.form.fine comp x.form.fine x.form.pixel hw
    (hsupp.symm ▸ pu.i_mem) (hsupp.symm ▸ pu.j_mem) (hw'.unary pu hz hp hm close)

end Target

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
