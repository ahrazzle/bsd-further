/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Carries
public import OAI.NumberTheory.RankCircuits.Backpost.Inflate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Tube

open NSA Dynamo Tally

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

/-- Loss transport with arbitrary ticket pricing. -/
structure Stows (t : Tube V W) (L : Loss V) (M : Loss W) : Prop where
  inflate (a) (p : 0 < a) : (t.inflate a p).Carries L M

theorem inflate_couples (t : Tube V W) {i j} (h : t.Couples i j) {a} (p : 0 < a) :
    (t.inflate a p).Couples i j := by
  intro x y c
  constructor
  · rintro ⟨_,k,e⟩
    exact ⟨_,(h ..).mp k,e⟩
  · rintro ⟨_,k,e⟩
    exact ⟨_,(h ..).mpr k,e⟩

theorem stows_owe (t : Tube V W) {i j} (h : t.Couples i j) (b) :
    t.Stows (Loss.owe i b) (Loss.owe j b) :=
  ⟨fun _ p => carries_owe _ (t.inflate_couples h p) b⟩

namespace Stows
variable {t : Tube V W} {L : Loss V} {M : Loss W} (h : t.Stows L M)
include h

theorem symm : t.symm.Stows M L :=
  ⟨fun a p => (h.inflate a p).symm⟩

theorem smul (b : g.R) : t.Stows (b • L) (b • M) :=
  ⟨fun a p => (h.inflate a p).smul b⟩

/-- Lower bounds shuttle exactly despite nonzero ticket prices.
Try the competitor at each smaller price. -/
theorem return_trip (w : Weights) {X : Pin → V.Pt} {Y : Pin → W.Pt} {c : Pin → g.R}
    (inps : ∀ i, t.Ticket (X i) (Y i) (c i))
    {b} (low : ∀ y, b ≤ M y + fid w Y y) (x) :
    b ≤ L x + fid w X x := by
  refine le_by_small (w.E c) fun a p _ => ?_
  have g := (h.inflate a p).transfer_ticket w (fun i => t.inflate_ticket p (inps i)) x
  have k : w.E (fun i => a*c i) = w.E c * a := by focus_sum; intro; ring
  rw [k] at g
  cash [low ((t.inflate a p).ship x)]

end Stows
end OAI.NumberTheory.RankCircuits.Arena.Tube
