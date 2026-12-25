/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Cross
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

theorem getSectionPage (crew : Crew o.out) : SectionPage o.out where
  unit_nonneg := by rw [F.one]; exact zero_le_one
  dim_V_mass := by
    intro x h1
    exact ((F.V x).dim.eq (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@SectionPage.dim_V_mass false z _ x h1)
  dim_V_bound_mass := by
    intro x
    exact ((F.V x).dim.le (F.unit_mul F.fix_B)) (@SectionPage.dim_V_bound_mass false z _ x)
  ht_v := crew.ht_v
  ht_den := by have := o.out.g_small; exact o.out.Q.ht_isWeight.bot
  vx_desc := crew.vx_desc
  vy₂_desc := crew.vy₂_desc
  slice_vy := by
    intro p x y A h k
    change Mounts (o.out.vy₂ p x y A) (o.out.vy p x y A) (o.out.slice x p) (o.out.slice y p)
    have m : Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
      z.slice_vy h (F.pass k)
    refine Sends.atHigh F.tune (m) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  vx_radix := by
    intro x y w m h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@SectionPage.vx_radix false z _ x y w m h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })

theorem getColdPage : ColdPage o.out where
  ev_self := by
    intro s h1
    refine Sends.atHigh F.tune (@ColdPage.ev_self false z _ s h1) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ev_pi_dim_mass := by
    intro x I _ s hx ls hs apart
    have : z.G.Small I := F.tune.obs.small I
    exact (Portal.pi_rank (fun i => F.ev (s i) x)).eq
      (F.unit_mul ((F.tune.fix_res (a := x) (by trop [ρ.bigger])).min
        (F.tune.fix_sum_res (g := fun i => (s i).mu) (by legal)
          (fun i => by trop [ρ.bigger,hs i]))))
      (z.ev_pi_dim_mass hx ls hs apart)
  br_one := by
    intro s h1
    refine Sends.atHigh F.tune (@ColdPage.br_one false z _ s h1) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  br_add := by
    intro s A B h1 h2 h3
    refine Sends.atHigh F.tune (@ColdPage.br_add false z _ s A B h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  br_mul := by
    intro s A B h1 h2 h3
    refine Sends.atHigh F.tune (@ColdPage.br_mul false z _ s A B h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  br_full := by
    intro s A h1 h2 h3
    refine Sends.atHigh F.tune (@ColdPage.br_full false z _ s A h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ev_vx := by
    intro s x y A h1 h2
    refine Sends.atHigh F.tune (@ColdPage.ev_vx false z _ s x y A h1 (F.pass h2)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  res_ev := by
    intro s t x h1 h2 h3
    refine Sends.atHigh F.tune (@ColdPage.res_ev false z _ s t x h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  res_br := by
    intro s t A h1 h2 h3
    refine Sends.atHigh F.tune (@ColdPage.res_br false z _ s t A h1 h2 h3) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  rad_on := by
    intro s h1
    refine Sends.atHigh F.tune (@ColdPage.rad_on false z _ s h1) ?_
    refine sends_on _ (fun _ => by aesop (rule_sets := [relay]) (config := { enableSimp := false })) (by legal)
  rad_rank_mass := by
    intro s l r h1 h2
    exact (((F.rad s r).sub (F.rad s l)).range.dim.eq
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@ColdPage.rad_rank_mass false z _ s l r h1 h2)
  res_rad := by
    intro s t h1 h2 a
    refine Sends.atHigh F.tune (@ColdPage.res_rad false z _ s t h1 h2 a) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  rad_br := by
    intro s A h1 h2 a
    refine Sends.atHigh F.tune (@ColdPage.rad_br false z _ s A h1 h2 a) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
