/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Plots
public import OAI.NumberTheory.RankCircuits.Flags.Covered

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g : Scale} {A : Arena g}

class BoxStock (A : Arena g) : Prop where
  box {P : Probe} (v : P → A.Obj) (b : g.R) : Legal v → 0 ≤ b →
    Minted (fun i => {X : (v i).Pt // X.box b})

variable [A.BoxStock] {I : NSA.Obj}

/-- Minting boxes, in families. -/
theorem minted_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  obtain ⟨b,hb⟩ : ∃ b, ∀ i, a i ≤ b := by
    by_cases h : Nonempty I
    · obtain ⟨m,_,b⟩ := (Covered.internal I I h).max (fun _ i => a i) (by legal)
      exact ⟨_, b h.some⟩
    exact ⟨0,fun i => (h ⟨i⟩).elim⟩
  apply Minted.of_probe
  intro P r
  exact (BoxStock.box (fun i => v (r i)) (max b 0) (by legal)
    (le_max_right ..)).retract (fun i X => ⟨_, X.1.clip_box (p (r i))⟩)
    (fun i X => ⟨_,X.2.mono ((hb _).trans (le_max_left ..))⟩) (by rich) (by rich)
    (fun i X => Subtype.ext X.2.clip)

theorem minted_box_petit (v : I → A.Obj) (a : I → g.R)
    (hv : Petit v) (ha : Petit a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  obtain ⟨_,f,v,a,lv,la,values,rfl,rfl⟩ := hv.factor₂ (β := fun _ => g.R) ha
  refine (minted_box v a lv la fun j => ?_).pull f
  obtain ⟨i,_,e⟩ := values j
  rw [eq_of_heq e]
  exact p i

theorem stocked_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Stocked (fun i => {X : (v i).Pt // X.box (a i)}) :=
  (minted_box v a lv la p).stocked

end OAI.NumberTheory.RankCircuits.Arena
