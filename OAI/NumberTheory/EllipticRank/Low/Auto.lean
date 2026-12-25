/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Smooth

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square

namespace Tune
attribute [aesop unsafe 80% apply (rule_sets := [relay])] fix0 fix1 fix2 zero
attribute [aesop unsafe 50% apply (rule_sets := [relay])]
    Fix.add Fix.sub Fix.mul Fix.max Fix.min Fix.half Span.add Span.sub
attribute [aesop unsafe 30% apply (rule_sets := [relay])] Fix.times
attribute [aesop unsafe 10% apply (rule_sets := [relay])] fix_res
end Tune
namespace Portal
attribute [aesop unsafe 60% apply (rule_sets := [relay])] prod top bot dim id zero fst snd
attribute [aesop unsafe 60% apply (rule_sets := [relay])] Gentle.roll Gentle.obj Gentle.quo
namespace Matches
attribute [aesop unsafe 60% apply (rule_sets := [relay])] obj quo dim prod inf sup inc proj
end Matches
namespace Maps
attribute [aesop unsafe 60% apply (rule_sets := [relay])]
    comp add neg sub preimage image ker range graph pair copair prod subMap quoMap
end Maps
end Portal
namespace Render
attribute [aesop unsafe 90% apply (rule_sets := [relay])] V V₂ Vy Y₂ Y Lens
  gentle_V₂ gentle_Vy gentle_Y₂ gentle_Y gentle_Lens
  tray film cost double
  vx vy vy₂ ev br res rad ey resY radY fly ey₂
  ver₂ res₂ pour lo hi focus beam cut arc slice
end Render

namespace Rules

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem and {A B P Q} (h : Sends t A P) (k : Sends t B Q) :
    Sends t (A ∧ B) (P ∧ Q) := fun p => ⟨h p.1,k p.2⟩

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem sub_eq (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U = U') (u = u') := h.eq k
@[aesop unsafe 70% apply (rule_sets := [relay])] theorem sub_le (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U ≤ U') (u ≤ u') := h.le k

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem map_eq {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    Sends t (F = H) (f = g) := h.eq k

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem span_eq {A B m n} (h : t.Span A m) (k : t.Span B n) :
    Sends t (A = B) (m = n) := h.eq k

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem epi (h : a.Maps b F f) :
    Sends t F.Surjective f.Surjective := h.epi
@[aesop unsafe 70% apply (rule_sets := [relay])] theorem bij (h : a.Maps b F f) :
    Sends t F.Bijective f.Bijective := h.bij

@[aesop unsafe 70% apply (rule_sets := [relay])] theorem mounts {W w} {d : Portal t W w}
    {H : Z ⟶ₕ W} {g : z ⟶ₕ w}
    {P : U.obj ⟶ₕ Z} {p : u.obj ⟶ₕ z}
    {Q : V.obj ⟶ₕ W} {q : v.obj ⟶ₕ w}
    (hU : a.Matches U u) (hV : b.Matches V v)
    (h : a.Maps b F f) (k : c.Maps d H g)
    (l : hU.obj.Maps c P p) (r : hV.obj.Maps d Q q) :
    Sends t (Mounts F H P Q) (Mounts f g p q) := by
  rintro ⟨s,e⟩
  exact ⟨(h.image hU).le hV s,
    (r.comp (h.subMap hU hV s _)).eq (k.comp l) e⟩

end Rules

namespace Render

variable {z : Plates false} {r : Scope z.toParams} {b : KitParts r.drop}
variable (f : Render z r b)

@[aesop unsafe 95% apply (rule_sets := [relay])]
theorem unit_mul {A x} (h : f.tune.Fix A x) :
    f.tune.Span (z.unit * A) (b.out.unit * x) := by
  unfold Tune.Span
  rw [← f.unit, mul_comm _ A, mul_div_cancel_right₀ _ f.tune.pos.ne', f.one, one_mul]
  exact h

@[aesop unsafe 90% apply (rule_sets := [relay])]
theorem fix_B : f.tune.Fix z.B b.out.B := by
  refine f.tune.fix_res ?_
  rtrop [r.bigger]

@[aesop unsafe 90% apply (rule_sets := [relay])] theorem middle (x p) {U u} (h : (f.V x).Matches U u) :
    (f.Vy x p).Matches (z.onMiddle p U) (b.out.onMiddle p u) :=
  (f.slice x p).image ((f.film x p).inc.preimage (f.double x p h))

end Render

attribute [aesop norm unfold (rule_sets := [relay])]
  Plates.emit Plates.MM HX.Hom.rank RadialView.slice
