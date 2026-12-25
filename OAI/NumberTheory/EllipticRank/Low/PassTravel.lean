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

theorem getFlightPage : FlightPage o.out where
  flies_zero := by
    intro s p m n
    refine Sends.atHigh F.tune (@FlightPage.flies_zero false z _ s p m n) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_add := by
    intro s p m n A B h1 h2
    refine Sends.atHigh F.tune (@FlightPage.flies_add false z _ s p m n A B (F.flies.mpr h1) (F.flies.mpr h2)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_neg := by
    intro s p m n A h1
    refine Sends.atHigh F.tune (@FlightPage.flies_neg false z _ s p m n A (F.flies.mpr h1)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_mul := by
    intro s p m n o A B h1 h2
    refine Sends.atHigh F.tune (@FlightPage.flies_mul false z _ s p m n o A B (F.flies.mpr h1) (F.flies.mpr h2)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_res := by
    intro s t p m n A h1 h2 h3
    refine Sends.atHigh F.tune (@FlightPage.flies_res false z _ s t p m n A h1 h2 (F.flies.mpr h3)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_ok := by
    intro s p m n A h1
    exact @FlightPage.flies_ok false z _ s p m n A (F.flies.mpr h1)
  flies_sep := by
    intro p m n A h1 h2 h3 h4 s
    refine Sends.atHigh F.tune (@FlightPage.flies_sep false z _ p m n A h1 h2 h3 h4 s) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_coherent := by
    intro p m n A h1 h2 h3 h4 s
    refine Sends.atHigh F.tune (@FlightPage.flies_coherent false z _ p m n A h1 h2 h3 h4 s) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  flies_twist := by
    intro s p m e
    refine Sends.atHigh F.tune (@FlightPage.flies_twist false z _ s p m e) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  sub_shape := by
    intro m n h1 h2 s p
    refine Sends.atHigh F.tune (@FlightPage.sub_shape false z _ m n h1 h2 s p) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  sub_sep := by
    intro s p
    refine Sends.atHigh F.tune (@FlightPage.sub_sep false z _ s p) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  sub_ratio := by
    intro s p
    refine Sends.atHigh F.tune (@FlightPage.sub_ratio false z _ s p) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })

theorem getHotPage (crew : Crew o.out) : HotPage o.out where
  free_Y_mass := by
    intro s p m h1 h2 h3
    exact ((F.gentle_Y s p m).free (F.Y s p m).top F.fix_B
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@HotPage.free_Y_mass false z _ s p m h1 h2 h3)
  resY_self := by
    intro s p m h1 h2 h3
    refine Sends.atHigh F.tune (@HotPage.resY_self false z _ s p m h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  resY_comp := by
    intro s t p m u h1 h2 h3 h4 h5
    refine Sends.atHigh F.tune (@HotPage.resY_comp false z _ s t p m u h1 h2 h3 h4 h5) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  resY_surj_canon := by
    intro s t p h1 h2 h3
    refine Sends.atHigh F.tune (@HotPage.resY_surj_canon false z _ s t p h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  resY_surj_thick := by
    intro s t p m h1 h2 h3 h4 h5
    refine Sends.atHigh F.tune (@HotPage.resY_surj_thick false z _ s t p m h1 h2 h3 h4 h5) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  resY_ey := by
    intro s t p x h1 h2 h3 h4
    refine Sends.atHigh F.tune (@HotPage.resY_ey false z _ s t p x h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  radY_on := by
    intro s p m h1 h2 h3
    refine Sends.atHigh F.tune (@HotPage.radY_on false z _ s p m h1 h2 h3) ?_
    refine sends_on _ (fun _ => by aesop (rule_sets := [relay]) (config := { enableSimp := false })) (by legal)
  resY_radY := by
    intro s t p m h1 h2 h3 h4 a
    refine Sends.atHigh F.tune (@HotPage.resY_radY false z _ s t p m h1 h2 h3 h4 a) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  radY_rank_mass := by
    intro s p m a b h1 h2 h3 h4
    exact (((F.radY s p m b).sub (F.radY s p m a)).range.dim.eq
      (F.fix_B.times (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))))
      (@HotPage.radY_rank_mass false z _ s p m a b h1 h2 h3 h4)
  ey_surj := by
    intro s p x h1 h2 h3 h4
    refine Sends.atHigh F.tune (@HotPage.ey_surj false z _ s p x h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ey_vy := by
    intro s p x y A h1 h2 h3
    refine Sends.atHigh F.tune (@HotPage.ey_vy false z _ s p x y A h1 h2 (F.pass h3)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  fly_one := by
    intro s p m h1 h2 h3
    refine Sends.atHigh F.tune (@HotPage.fly_one false z _ s p m h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  fly_add := by
    intro s p m n A B h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@HotPage.fly_add false z _ s p m n A B h1 h2 h3 h4 (F.flies.mpr h5) (F.flies.mpr h6)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  fly_mul := by
    intro s p m n o A B h1 h2 h3 h4 h5 h6 h7
    refine Sends.atHigh F.tune (@HotPage.fly_mul false z _ s p m n o A B h1 h2 h3 h4 h5 (F.flies.mpr h6) (F.flies.mpr h7)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  resY_fly := by
    intro s t p m n A h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@HotPage.resY_fly false z _ s t p m n A h1 h2 h3 h4 h5 (F.flies.mpr h6)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  radY_fly := by
    intro s p m n A h1 h2 h3 h4 h5 a
    refine Sends.atHigh F.tune (@HotPage.radY_fly false z _ s p m n A h1 h2 h3 h4 (F.flies.mpr h5) a) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  fly_mask_le := crew.fly_mask_le
  Y_off := crew.Y_off
  powY_range_le := by
    intro s p m e h h1 h2 h3 h4 h5
    exact (((F.fly s p m m (z.vertical p (z.powMat p e))).range).le
      ((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res h4)))
      (@HotPage.powY_range_le false z _ s p m e h h1 h2 h3 (F.mod h4) h5)
  le_powY_range := by
    intro s p m e h h1 h2 h3 h4 h5
    exact (((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res h4)).le
      ((F.fly s p m m (z.vertical p (z.powMat p e))).range))
      (@HotPage.le_powY_range false z _ s p m e h h1 h2 h3 (F.mod h4) h5)
  cost_canon := by
    intro s p h1 h2
    refine Sends.atHigh F.tune (@HotPage.cost_canon false z _ s p h1 h2) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  cost_twist_mass := by
    intro s p m e h1 h2 h3 h4
    exact ((F.cost s p (m.twist e)).eq
      ((F.cost s p m).sub (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))))
      (@HotPage.cost_twist_mass false z _ s p m e h1 h2 h3 h4)
  dim_changeY_mass := by
    intro s p m n h1 h2 h3 h4 h5
    exact (((F.fly s p m n 1).range.dim).eq
      ((F.fix_B.times (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))).sub
        ((F.cost s p n).sub (F.cost s p m))))
      (@HotPage.dim_changeY_mass false z _ s p m n h1 h2 h3 h4 (F.flies.mpr h5))
