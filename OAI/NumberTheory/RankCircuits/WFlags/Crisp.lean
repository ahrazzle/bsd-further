/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Buffered
public import OAI.NumberTheory.RankCircuits.WFlags.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {s : Grain G}

namespace NSA.Grain

/-- Grain crisp at g: every cell has non-tiny mass. -/
structure Crisp (s : Grain G) (g : Scale) : Prop where
  le : g ≤ G
  lo : g.Mod s.lo
  hi : g.Mod s.hi
  floor : ∃ d : G.R, 0 < d ∧ ¬g.Tiny d ∧ s.MassFloor d

end NSA.Grain

/-- Fee profile controlled from above. -/
structure Ceiling (g : Scale) (f : V.Sub → G.R) : Prop where
  le : g ≤ G
  legal_f : Legal f
  top : g.Mod (f ⊤)
  bot : g.Mod (f ⊥)
  roof : ∃ c : G.R, g.Mod c ∧ ∀ u, f u ≤ c

namespace Ceiling

variable {f : V.Sub → G.R} (h : Ceiling g f)
include h

lemma mod_lift_pos {F : V.Flag} (hf : F.Fits g) :
    g.Mod (max (F.lift f) 0 : G.R) := by
  obtain ⟨c,m,b⟩ := h.roof
  have lf : Legal f := h.legal_f
  have hg := h.le
  obtain ⟨r,p,mr,w⟩ := hf.bound
  have e : -r ≤ r := by trop
  have bound : lineInt (-r) r (fun x => f (F.cut x)) ≤
      (G.res r - G.res (-r)) * c := by
    rw [←lineInt_const (ma := by trop) (mb := by trop) e]
    layer x; split
    · exact b _
    · exact le_rfl
  rw [Flag.Within.lift w e f]
  rtrop only [bound,h.top,h.bot,hg,m,mr]

end Ceiling

namespace HX.Obj.Flag.Buffered

variable {F : V.Flag} {f : V.Sub → G.R} {d : ℝˢ} {w : G.R} {p : s.Pick}
variable (b : F.Buffered f d w p)
include b

end HX.Obj.Flag.Buffered
end OAI.NumberTheory.RankCircuits
