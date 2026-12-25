/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Raw
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.TestOps
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Join
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Proof

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Energy Sheet Law Sat Filter Topology

variable {v : Dims kindBlocks} {O : Orchard v} {n : ℕ} {p : Photo O n}

/--
Additivity bound by telescoping along the chain.
The inequality comparing val(⊥,⊤) to the step sum need not assume
val(⊥,⊥)=0: the first step already starts at ⊥.
-/
private theorem telescope
    (p : Photo O n) (val : O.Term → O.Term → ℝ)
    (h : ∀ ⦃a b⦄, O.Interval p.stage a b → val ⊥ b ≤ val ⊥ a + val a b)
    : val ⊥ ⊤ ≤ ∑ e : p.step.α, val (p.chain.lo e) (p.chain.hi e) := by
  classical
  let f (a : O.Term) : ℝ := if a = ⊥ then 0 else val ⊥ a
  have hne : (⊤ : O.Term) ≠ ⊥ := by
    intro hb
    exact one_ne_zero ((p.basic.r_top p.stage).symm.trans
      ((congrArg (O.r p.stage) hb).trans (p.basic.r_bot p.stage)))
  rw [show val ⊥ ⊤ = f ⊤ - f ⊥ by simp only [f, ite_eq_right hne, ite_eq_left, sub_zero],
    ← p.chain.telesc]
  apply Finset.sum_le_sum
  intro e _
  have hne : p.chain.hi e ≠ ⊥ := by
    intro hb
    have hlo : p.chain.lo e = p.chain.hi e := le_antisymm (p.chain.le e) (hb.trans_le bot_le)
    exact (sub_pos.mp (p.pos e)).ne (congrArg _ hlo)
  dsimp only [f]
  rw [ite_eq_right hne]
  by_cases he : p.chain.lo e = ⊥
  · rw [ite_eq_left he, sub_zero, he]
  · rw [ite_eq_right he]
    exact sub_le_iff_le_add'.mpr (h (p.ok e))

variable {T : Tower} {C : Sheet}

/-- On a mapped stack, the tested kernel length adds over its lanes. -/
private theorem mapped_stack
    {E : Sheet} [E.Length]
    (φ : C.Map E) [φ.Total]
    {D : GridDom} (d : D.Closed)
    {τ : ResTest} {A} (v : τ.Valid D.Node) (a : D.Valid A)
    {ι : Type} [Fintype ι] {Z : ι → Grid T C}
    (sh : C.StackShape ι) (typed : ∀ i, (Z i).Typed D)
    : τ.len ((Grid.stack sh Z).map φ) A = ∑ i, τ.len ((Z i).map φ) A :=
  v.len_sum (fun F => (Grid.stackAt sh Z F A).map φ)
    (fun _ _ _ => rfl) (fun _ _ => rfl) fun i =>
      (((Grid.stack_stacked sh typed).inc i).functor φ d (typed i) (.stack _ typed)).resHom a

variable [C.Length]

/-- Left scales divided by the weights of the deck. -/
private theorem factors
    [UPTheory]
    (h : Scales C) (U : Ultrafilter ℕ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (D : Deck) (pos : ∀ i, 0 < D.w i)
    : ∃ F : D.α → (UP U (fun _ => C)).Ob, ∀ i, D.w i * (F i).rk = μ := by
  refine ⟨fun i => (UP.diag U C).ob (scaleObj C (μ / D.w i)), fun i => ?_⟩
  rw [Map.rk_ob _ (Map.dom_all ..), h.rk_scaleObj (div_nonneg hμ (pos i).le),
    mul_div_cancel₀ _ (pos i).ne']

private theorem avg_scale
    [C.Tensor] [C.Rectangle] [C.ProductLength]
    {D : GridDom} {τ : ResTest} {A} (v : τ.Valid D.Node) (a : D.Valid A)
    (e : Deck)
    {F : e.α → C.Ob} {μ : ℝ} (f : ∀ i, e.w i * (F i).rk = μ)
    (Z : e.α → Grid T C) (typed : ∀ i, (Z i).Typed D)
    : e.avg (fun i => τ.len ((Z i).tensorLeft (F i)) A) = μ * ∑ i, τ.len (Z i) A := by
  rw [Deck.avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [v.len_tensorLeft (typed i) a, ← mul_assoc, f]

variable
  [C.Linear KB] {k : Kinds} {d : Dial k} {r : Finset ℕ} {μ : ℝ} {P : ProbeCoords (jointDims n)}

section Levels
variable {R : p.lane.α → Grid T C} {S : O.Term → O.Term → Grid T C} (raw : Raw p μ P d r R S)
include raw

private theorem Raw.nodes (i) : (R i).Regular ((k.coord r).dom true) :=
  (raw.reg i).restrict (Shape.dom_le_all ..)

variable
  [UPTheory] [T.BasicLaws] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]
  {U : Ultrafilter ℕ}
  {M : Finset ℕ → Grid T C → Grid T (UP U (fun _ => C))}

/-- Comparison before scaling. -/
private theorem Raw.compare (sat : Contract U d M)
    {τ : ResTest} {A} (v : τ.Valid (k.coord r).Node) (a : (k.coord r).Valid true A)
    : (∑ i, τ.len ((R i).map (UP.diag U C)) A)
      ≤ ∑ e : p.step.α, τ.len (M r (S (p.chain.lo e) (p.chain.hi e))) A := by
  have cl := (k.coord r).dom_closed true
  have all {a} (ha : O.Fresh p.stage a) : Ready d r (S ⊥ a) :=
    raw.ready ⟨bot_le, p.basic.fresh_bot _, ha⟩
  obtain ⟨_, sh, iso⟩ := raw.total
  have reg := Grid.Regular.stack sh cl raw.nodes
  have rd := all (p.basic.fresh_top _)
  obtain ⟨_, fixed⟩ :=
    (sat.result rd).fixed ((iso.symm cl rd.typed reg.typed).regular cl reg rd.typed)
  rw [← mapped_stack (UP.diag U C) cl v a sh (fun i => (raw.nodes i).typed),
    ← v.len_iso (iso.functor _ cl rd.typed reg.typed) a, v.len_iso fixed a]
  refine telescope p (fun b c => τ.len (M r (S b c)) A) ?_
  intro b c hab
  have l := all hab.lower
  have m := all hab.upper
  have u := raw.ready hab
  obtain ⟨_, _, f, g, lex⟩ := sat.left l m u (raw.left hab)
  exact v.len_le_add (f.resHom a) (g.resHom a) (fun _ hf => (lex hf a).1)
    (fun _ hf => (lex hf a).2)

variable [C.Compatible KB] {X : (UP U (fun _ => C)).Ob}

private theorem Raw.still (i) (scale : p.lane.w i * X.rk = μ)
    : Still k r (P.lift (p.color i)) (((R i).map (UP.diag U C)).tensorLeft X) where
  regular := ((raw.reg i).map _ (Shape.all_closed ..)).tensorLeft (Shape.all_closed ..) _
  cuts := ((raw.cuts i).map _).tensorLeft _
  rk hf ha := by
    have pos : 0 < p.lane.w i := p.basic.w_pos i
    apply mul_left_cancel₀ pos.ne'
    rw [Grid.tensorLeft_X, Ob.rk_mul, Grid.map_X, Map.rk_ob _ (Map.dom_all ..), ← mul_assoc, scale,
      raw.rk i hf ha]

private theorem Raw.motion
    [FreeUl U] (sat : Contract U d M) (e : p.step.α) (scale : p.step.w e * X.rk = μ)
    : Motion k r P p e ((M r (S (p.chain.lo e) (p.chain.hi e))).tensorLeft X) := by
  have res := sat.result (raw.ready (p.ok e))
  refine ⟨res.regular.tensorLeft (Shape.dom_closed ..) _, res.cuts.tensorLeft _, ?_, ?_⟩
  · intro F A hf ha
    have pos : 0 < p.step.w e := p.pos e
    apply mul_left_cancel₀ pos.ne'
    rw [Grid.tensorLeft_X, Ob.rk_mul, ← mul_assoc, scale, res.point hf ha]
    exact raw.point (p.ok e) hf ha
  · intro F c x A tan ha
    rw [Grid.tensorLeft_X, Ob.rk_mul, ← mul_assoc, scale]
    exact tendsto_nhds_unique ((res.curve tan.curve ha).const_mul μ)
      ((raw.curve (p.ok e) tan ha).mono_left (FreeUl.le_atTop U))

end Levels

public theorem Negative.film
    [UPTheory] [T.Laws] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]
    [C.Biexact] [C.Compatible KB]
    {s pad : Finset ℕ} {Y : PadGrid T C} {R S} (neg : Negative Y p μ P d s pad R S)
    (scales : Scales C)
    (U : Ultrafilter ℕ) [FreeUl U]
    (hd : Disjoint s pad) (tail : Y.Tail k true pad)
    : ∃ R' S', Film (Y.map (UP.diag U C)) k s pad P p R' S' := by
  obtain ⟨M, sat⟩ := exists_contract (T := T) (C := C) U d
  obtain ⟨F, f⟩ := factors scales U neg.pos.le p.lane p.basic.w_pos
  obtain ⟨G, g⟩ := factors scales U neg.pos.le p.step p.pos
  choose Z split level using fun e : p.step.α => sat.pad hd
    (fun a ha => (neg.raw ha).ready (p.ok e)) tail (neg.split (p.ok e))
  refine ⟨
    fun i => ((R i).map (UP.diag U C)).tensorLeft (F i),
    fun e => (Z e).tensorLeft (G e),
    ?_,
    ?_,
    ?_,
    ?_
  ⟩
  · intro a ha i
    exact (neg.raw ha).still i (f i)
  · intro a ha e
    rw [PadGrid.tensorLeft_grid, level e a ha]
    exact (neg.raw ha).motion sat e (g e)
  · intro e
    have tailSplit :=
      tail.split.map (UP.diag U C) (Shape.zero_apart _) tail.split
        (fun _ ha => by rw [zero_add]; exact (tail.isGrid ha).typed)
        (fun _ ha => (tail.isGrid ha).typed)
    refine (split e).tensorLeft (k.apart_coord hd) tailSplit ?_
      (fun _ ha => (tail.isGrid ha).typed.map (UP.diag U C))
      _
    intro a ha
    rw [level e a ha, ← k.coord_union (hd.mono_right ha)]
    exact (sat.result ((neg.raw ha).ready (p.ok e))).regular.typed
  · intro a ha τ A v b
    have raw := neg.raw ha
    simp only [PadGrid.tensorLeft_grid, PadGrid.map_grid, fun e => level e a ha]
    rw [avg_scale v b p.lane f _ (fun i => (raw.nodes i).typed.map (UP.diag U C)),
      avg_scale v b p.step g _ (fun e => (sat.result (raw.ready (p.ok e))).regular.typed)]
    exact mul_le_mul_of_nonneg_left (raw.compare sat v b) neg.pos.le

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
