/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality). -/
module
public import OAI.NumberTheory.RankCircuits.Hearth.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo Tally

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable {D : Instrument E V} {p : Permit} {S Y : V.Pt}

theorem Trail.barrier
    {α : Type*} {U : Space} [Law α U]
    (h : D.Trail p S Y)
    (b : V.Pt → α → topS.R) (lb : Legal b)
    (min : ∀ (I : Probe) (x : I → V.Pt), Legal x →
      ∃ t : I → α, Legal t ∧ ∀ i y, b (x i) (t i) ≤ b (x i) y)
    (step : ∀ d w X Z, D.Charged p S d w X Z → ∀ t : Pin → α,
      ∃ u, b Z u ≤ w.E (fun i => b (X i) (t i))) (s : α) :
    ∃ y, b Y y ≤ b S s := by
  have low (Z : V.Pt) : ∃ t, ∀ u, b Z t ≤ b Z u := by
    obtain ⟨t,_,ht⟩ := min Probe.solo (fun _ => Z) (by legal)
    exact ⟨_,ht (std .unit)⟩
  choose m hm using low
  let f Z := b Z (m Z)
  have lf : Legal f := by
    legal_intro I X hX
    obtain ⟨t,lt,ht⟩ := min I X (by legal)
    have e : (fun i => f (X i)) = (fun i => b (X i) (t i)) :=
      funext fun i => (hm _ _).antisymm (ht _ _)
    rw [e]; legal
  refine ⟨m Y,(h.principle (by trop) f (by legal) ?_).trans (hm _ _)⟩
  intro d w X Z hZ
  obtain ⟨u,hu⟩ := step d w X Z hZ (fun i => m (X i))
  exact (hm _ _).trans hu

theorem sq_avg {w : Weights} {y : topS.R} {x : Pin → topS.R}
    (n : 0 ≤ y) (h : y ≤ w.E x) : y^2 ≤ w.E (fun i => x i ^ 2) := by
  have b : 2*y*w.E x - y^2 ≤ w.E (fun i => x i ^ 2) := by
    focus_sum; intro i; cash [sq_nonneg (y - x i)]
  cash [mul_le_mul_of_nonneg_left h n]

/-- Transport a single weighted cost along the trail. The squared distances
give the same quadratic gap as the proximal minimization at each endpoint. -/
theorem Trail.passengers (h : D.Trail p S Y)
    (L M : Loss V)
    (stay : ∀ d, p.Allows d → ∀ w u,
      L ((D.cost d).prox w u) ≤ w.E (fun i => L (u i)) ∧
      M ((D.cost d).prox w u) ≤ w.E (fun i => M (u i)))
    (K : V.Pt → V.Pt → topS.R) (lk : Legal K)
    (pk : ∀ (I : NSA.Obj.{3}) (x z : I → V.Pt), Richly x → Richly z →
      Penalty (fun i => K (x i) (z i)))
    (step : ∀ d, p.Allows d → ∀ w x z,
      K ((D.cost d).prox w x) ((D.cost d).prox w z) ≤ w.E (fun i => K (x i) (z i)))
    (X₀ Z₀ : V.Pt) :
    ∃ X Z : V.Pt, 2*L X + X.d Y ^ 2 + (2*M Z + Z.d Y ^ 2) + K X Z ≤
      2*L X₀ + X₀.d S ^ 2 + (2*M Z₀ + Z₀.d S ^ 2) + K X₀ Z₀ := by
  obtain ⟨l,hl,bl⟩ := X₀.exists_box
  obtain ⟨m,hm,bm⟩ := Z₀.exists_box
  let α := {X : V.Pt // X.box l} × {X : V.Pt // X.box m}
  let b (U : V.Pt) (t : α) :=
    let X := t.1.val; let Z := t.2.val
    2*L X + X.d U ^ 2 + (2*M Z + Z.d U ^ 2) + K X Z
  refine (h.barrier b (by unfold b; legal) ?_ ?_ ⟨⟨_,bl⟩,_,bm⟩).elim
    (fun t ht => ⟨t.1.val,t.2.val,ht⟩)
  · intro I u lu
    refine ((stocked_box _ _ (by legal) (by legal) (fun _ => hl)).prod
      (stocked_box _ _ (by legal) (by legal) (fun _ => hm))).min _ ?_
    unfold b
    intro J r hr t ht
    exact Penalty.add (by rich) (pk J _ _ (by rich) (by rich))
  intro d w U R hR u
  let x i := (u i).1.val
  let z i := (u i).2.val
  have g := (D.cost d).stable w
  refine ⟨⟨⟨_,g.box x (fun i => (u i).1.property)⟩,
    _,g.box z (fun i => (u i).2.property)⟩,?_⟩
  rw [hR.eq]
  have dist (v : Pin → V.Pt) := sq_avg (Pt.d_nonneg ..) (g.d v U)
  dsimp [b]
  have nn : (0 : topS.R) ≤ 2 := by norm_num
  apply LE.le.trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (stay d hR.allows w x).1 nn) (dist x))
    (add_le_add (mul_le_mul_of_nonneg_left (stay d hR.allows w z).2 nn) (dist z)))
    (step d hR.allows w x z))
  unfold x z; focus_sum; intro i; exact le_rfl

end OAI.NumberTheory.RankCircuits.Harp.Instrument
