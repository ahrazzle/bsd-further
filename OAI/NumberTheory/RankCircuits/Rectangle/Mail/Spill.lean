/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Double

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj

lemma one_paint {o} (v : z.Dye p o) :
    (1 : z.Pen p).paint v = v := Rod.id_paint ..

variable {s : Slot} {x y : ℝˢ} {A : z.branch}
variable (hp : z.Has p) (hs : z.Live s)
variable (hx : z.Width x) (hy : z.Width y) (cheap : z.CheapB A)
include hp hs hx hy cheap

lemma spill_graph₂ (cert : z.Visa s .canon .canon (z.atPrime p A)) :
    ((z.launch₂ s p x).prod (z.launch₂ s p y)).image
      (((z.stage₂ p x).obj ×ₕ (z.stage₂ p y).obj).hull (z.red₂ p (z.MM s x y A))) ≤
        (z.carry₂ s p (z.atPrime p A)).graph := by
  intro o _ m
  obtain ⟨_,m',rfl⟩ := Hom.mem_image.mp m
  rw [mem_hull,Pin.exists_pair] at m'
  obtain ⟨v,w,pair,num,rfl⟩ := m'
  have both : v ∈ₕ (z.stage₂ p x).obj.num ∧ w ∈ₕ (z.stage₂ p y).obj.num := by
    simpa [HX.Obj.prod] using num
  rw [Hom.prod_apply,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
  have l := (z.twin_poem hp hs cert).comp (z.plot_launch₂ hp hs hx.strip)
  rw [mul_one] at l
  obtain ⟨k,hk,e⟩ := (z.hull₂ s p).rep (z.launch₂ s p y ((z.stage₂ p y).view w both.2))
  have b := (z.plot_launch₂ hp hs hy.strip).paints e
  rw [one_paint] at b
  rw [e, ← Hom.comp_apply]
  have n := z.note_poem s (z.atPrime p A)
  refine (l.paints.iff l.target both.1 hk).mpr (Tint.trans ?_ b)

  have d : z.stroke (p := p) 0 = 1 := by
    apply mul_left_cancel (a := z.stroke 1)
    rw [← stroke_add,add_zero,mul_one]
  have a := z.duplex hp hs hx hy cheap pair n (e := 0)
  rw [d,Wind.pen_one,one_mul,Rod.one_pull] at a
  exact a (cert.sends n)

end Boat
end OAI.NumberTheory.RankCircuits.Square
