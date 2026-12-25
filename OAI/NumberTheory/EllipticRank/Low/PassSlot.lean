/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

theorem zone_double {plain} (z : Plates plain) {x} (p) (U : (z.V x).Sub) :
    (z.onDouble p U).zone = z.red₂ p U.zone := by
  change _ ⊓ z.red₂ p (z.v x) ⊔ z.den₂ p = _
  rw [inf_eq_left.mpr (z.Q.red_mono p U.hi), ← z.red_den,
    sup_eq_left.mpr (z.Q.red_mono p U.lo)]

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

variable [Pages z]

theorem getTrayPage : TrayPage o.out where
  free_Y₂_mass := by
    intro s p h1 h2
    exact ((F.gentle_Y₂ s p).free (F.Y₂ s p).top (F.tune.fix2.mul F.fix_B)
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@TrayPage.free_Y₂_mass false z _ s p h1 h2)
  ey₂_wide := by
    intro s p x h k e
    have h' := z.ey₂_wide h k e
    rw [← zone_double, HX.Obj.Sub.zone_inj] at h' ⊢
    refine Sends.atHigh F.tune (h') ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  roll_le_tray := by
    intro s p q h1 h2 h3 m
    exact (((F.gentle_Y₂ s p).roll (F.Y₂ s p).top F.fix_B).le (F.tray s p q m))
      (@TrayPage.roll_le_tray false z _ s p q h1 h2 h3 m)
  pour_surj := by
    intro s p q h1 h2 h3 m
    refine Sends.atHigh F.tune (@TrayPage.pour_surj false z _ s p q h1 h2 h3 m) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  pour_ker := by
    intro s p q h1 h2 h3 m
    exact ((F.pour s p q m).ker.eq
      (((F.gentle_Y₂ s p).obj (F.tray s p q m)).roll (F.tray s p q m).obj.top F.fix_B))
      (@TrayPage.pour_ker false z _ s p q h1 h2 h3 m)
  tray_unwind := by
    intro s p q h1 h2 h3
    exact ((F.tray s p q _).eq ((F.gentle_Y₂ s p).roll (F.Y₂ s p).top F.fix_B.half))
      (@TrayPage.tray_unwind false z _ s p q h1 h2 h3)
  pour_sub := by
    intro s p q m n h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@TrayPage.pour_sub false z _ s p q m n h1 h2 h3 h4 h5 (F.flies.mpr h6)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  ey₂_vy₂ := by
    intro s p x y A h1 h2 h3
    refine Sends.atHigh F.tune (@TrayPage.ey₂_vy₂ false z _ s p x y A h1 h2 (F.pass h3)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  res₂_ey₂ := by
    intro s t p x h1 h2 h3 h4
    refine Sends.atHigh F.tune (@TrayPage.res₂_ey₂ false z _ s t p x h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  pour_res := by
    intro s t p q m h1 h2 h3 h4 h5
    refine Sends.atHigh F.tune (@TrayPage.pour_res false z _ s t p q m h1 h2 h3 h4 h5) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  pour_ver := by
    intro s p q m n A h1 h2 h3 h4 h5 h6 h7
    refine Sends.atHigh F.tune (@TrayPage.pour_ver false z _ s p q m n A h1 h2 h3 h4 h5 h6 (F.flies.mpr h7)) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  pour_ey := by
    intro s p q x h1 h2 h3 h4
    refine Sends.atHigh F.tune (@TrayPage.pour_ey false z _ s p q x h1 h2 h3 h4) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  pour_more := by
    intro s p q q' m h1 h2 h3 h4 h5 h6
    refine Sends.atHigh F.tune (@TrayPage.pour_more false z _ s p q q' m h1 h2 h3 h4 h5 h6) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })

omit [Pages z] in
theorem getMaskPage [MaskPage z] : MaskPage o.out where
  emit_MM := by
    intro s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ((((F.pour s p q m).prod (F.pour s p q n)).image
      (((F.tray s p q m).inc.prod (F.tray s p q n).inc).preimage
        (((F.ey₂ s p x).prod (F.ey₂ s p y)).image
          (F.red_pair x y p (((F.ev s x).prod (F.ev s y)).preimage (F.br s A).graph))))).le
      (F.fly s p m n (z.atPrime p A)).graph)
      (@MaskPage.emit_MM false z _ s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 (F.flies.mpr h9))
