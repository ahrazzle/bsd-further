/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

variable [Pages z]

theorem getLensPage : LensPage o.out where
  lo_surj := by
    intro s t p k h1
    refine Sends.atHigh F.tune (@LensPage.lo_surj false z _ s t p k h1) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  hi_surj := by
    intro s t p k h1
    refine Sends.atHigh F.tune (@LensPage.hi_surj false z _ s t p k h1) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  dim_Lens_mass := by
    intro s t p k h1
    exact ((F.Lens s t p).dim.eq
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))))
      (@LensPage.dim_Lens_mass false z _ s t p k h1)
  lo_ey := by
    intro s t p k x h1 h2
    refine Sends.atHigh F.tune (@LensPage.lo_ey false z _ s t p k x h1 h2) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ey_joint := by
    intro s t p k x h1 h2 h3
    refine Sends.atHigh F.tune (@LensPage.ey_joint false z _ s t p k x h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  le_lo_ker := by
    intro s t p k h1
    exact (((F.gentle_Y s p Mode.canon).roll (F.Y s p Mode.canon).top
      (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))).le (F.lo s t p).ker)
      (@LensPage.le_lo_ker false z _ s t p k h1)
  lo_ker_le := by
    intro s t p k h1
    exact ((F.lo s t p).ker.le
      ((F.gentle_Y s p Mode.canon).roll (F.Y s p Mode.canon).top
        (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))))
      (@LensPage.lo_ker_le false z _ s t p k h1)
  le_hi_ker := by
    intro s t p k e h1 h2
    refine Sends.atHigh F.tune (@LensPage.le_hi_ker false z _ s t p k e h1 h2) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  hi_ker_le := by
    intro s t p k e h1 h2
    refine Sends.atHigh F.tune (@LensPage.hi_ker_le false z _ s t p k e h1 h2) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  lo_ker_layer := by
    intro s t p k w h1 h2 h3
    exact (((F.lo s t p).ker.inf (F.resY s w p .canon).ker).le
      ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top
        (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has, h1.low.mono h2]))))
      (@LensPage.lo_ker_layer false z _ s t p k w h1 h2 h3)
  focus_comm := by
    intro s t p k r u h1 h2 h3 h4
    refine Sends.atHigh F.tune (@LensPage.focus_comm false z _ s t p k r u h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  beam_comm := by
    intro s t p k A B h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@LensPage.beam_comm false z _ s t p k A B h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })

theorem getDigitPage : DigitPage o.out where
  cut_vy := by
    intro p x y h1 h2 h3 h4
    refine Sends.atHigh F.tune (@DigitPage.cut_vy false z _ p x y h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  cut_comp := by
    intro p x y w h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@DigitPage.cut_comp false z _ p x y w h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  arc_on := by
    intro p x a h1 h2 h3
    refine Sends.atHigh F.tune (@DigitPage.arc_on false z _ p x a h1 h2 h3) ?_
    refine sends_on _ (fun _ => by aesop (rule_sets := [relay]) (config := { enableSimp := false })) (by legal)
  arc_step := by
    intro p x a b c h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@DigitPage.arc_step false z _ p x a b c h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  arc_shift := by
    intro p x a h1 h2 h3 b  k
    refine Sends.atHigh F.tune (@DigitPage.arc_shift false z _ p x a h1 h2 h3 b  k) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  arc_free_mass := by
    intro p x a b h1 h2 h3 h4 h5
    -- As in RC Drizzle
    have lim : 0 ≤ hlog (b/a) ∧ hlog (b/a) ≤ p.log := by
      standardize with h3 h4 h5
      have g := (one_le_div h3).mpr h4
      exact ⟨Real.log_nonneg g, Real.log_le_log (zero_lt_one.trans_le g)
        ((div_le_iff₀ h3).mpr (by rwa [mul_comm]))⟩
    exact ((F.gentle_Vy x p).free (F.arc p x a b).range F.fix_B
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@DigitPage.arc_free_mass false z _ p x a b h1 h2 h3 h4 h5)
  cut_arc := by
    intro p x y a h1 h2 h3 h4 h5 b
    refine Sends.atHigh F.tune (@DigitPage.cut_arc false z _ p x y a h1 h2 h3 h4 h5 b) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  arc_shift_vy := by
    intro p x y e a h1 h2 h3 h4 h5 b
    refine Sends.atHigh F.tune (@DigitPage.arc_shift_vy false z _ p x y e a h1 h2 h3 h4 h5 b) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  cut_shift_zero := by
    intro p x y e b h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@DigitPage.cut_shift_zero false z _ p x y e b h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ey_arc_surj := by
    intro s p x h1 h2 h3 h4
    refine Sends.atHigh F.tune (@DigitPage.ey_arc_surj false z _ s p x h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ey_prefix_eq := by
    intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8
    exact (((F.ey s p x).preimage
      ((F.fly s p .canon .canon (z.vertical p (z.powMat p e))).range.sup
        ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res h7)))).eq
      (((F.arc p b s.a s.b).comp (F.cut p x b)).preimage
        ((F.gentle_Vy b p).roll (F.Vy b p).top (F.tune.fix_res h7))))
      (@DigitPage.ey_prefix_eq false z _ s p x b e h h1 h2 h3 h4 h5 h6 (F.mod h7) h8)
