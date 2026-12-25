/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reel
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Empty
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Service
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Assemble
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Project
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Develop
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reserve
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Entrance
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Region
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support

/-!
# Grid production from two laws and single-instance realization
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

section

open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Law

variable
  {T : Tower} {C : Sheet} [C.Tensor] [C.Length]
  {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
  {A B : HMat ℕ} {i j : G.Tree W} {F : Face} {n : ℕ}

namespace Lab
variable (L : Lab W G)

variable {R : ProbeCoords (jointDims n)} (p : Photo (G.orchard W) n)

private lemma project (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    {c x} (t : Tangent W.k L.r F c x) :
    let z := p.Z.probe (Realize.sample R c x)
    G.coords.col z.idx z.vec = L.Z * x := by
  change G.coords.col c ((p.Z.mat c).mulVec (R.read c x)) = _
  rw [hz, ← G.coords.frame_mul_col R, col_vec_sample fit t.pin.graded,
    ← QMat.mul_assoc, (G.coords.frame_cols R _).mul_diagId]

private lemma lift_color (hz : L.Z = G.coords.frame R p.Z.mat) (x : p.lane.α) :
    R.lift (p.color x) =
      (G.root.border.slope G.root.axes (G.carrier.lane x)).pull L.Z := by
  rw [hz, Photo.color, G.g_eq, ← G.coords.pull_lift, Border.slopeForm,
    L.ok.coords.lift_drop (L.ok.root.border.slope (L.ok.carrier.lane x).toSupport)]

private def plane (W : World T C) (l : Lane C) : Patch W := Patch.term W l.single (l.full W)

private lemma plane_wt (l : Lane C) :
    (plane W l).wt (.single (L.loc i F A)) = ((L.lane i l).X F A).rk := by
  rw [plane, Patch.wt_term]
  rfl

variable
  [T.Laws] [C.Ranked] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]
  [C.Compatible KB] [hW : W.Good]
include hW

private lemma lane_stage {l : Lane C} (h : l.Valid W i.axes) (hop : i ≤ j)
    (f : L.shape.IsFace F) (w : L.shape.Valid true A) :
    j.border.μ * ((L.lane j l).X F A).rk = i.border.μ * ((L.lane i l).X F A).rk := by
  have u : (plane W l).Valid i.axes := Patch.term_valid (Term.full h.single)
  have k := L.stab hop u f w.coord
  rw [plane_wt,plane_wt,scale,scale,div_mul_eq_mul_div,div_mul_eq_mul_div] at k
  exact (div_left_inj' (L.fac_pos f).ne').mp k

private lemma lane_rank (hz : L.Z = G.coords.frame R p.Z.mat)
    (x : p.lane.α) (f : L.shape.IsFace F) (w : L.shape.Valid true A) (i : G.Tree W) :
    i.border.μ * ((L.lane i (G.carrier.lane x)).X F A).rk =
      p.lane.w x * L.shape.cap F (A + R.lift (p.color x)) := by
  have h := L.ok.carrier.lane x
  rw [L.lift_color p hz, L.lane_stage (i := G.first W) h (G.first_le W i) f w,
    lane,Grid.shift_X,L.center_add,Lane.grid_X]
  have eq := Appending.append_lane L.ok.root.border (L.disj (G.first W)) L.cross
    (L.at_face f w.coord) h
  refine (congrArg (_ * ·) eq).trans ?_
  rw [← mul_assoc]
  rfl

variable [C.Ab] {d : Sat.Dial W.k}

private lemma raw (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    (hd : Transverse d) :
    let i : G.Tree W := p.stage
    Raw p i.border.μ R d L.r
      (fun x => L.lane i (G.carrier.lane x))
      (fun a b => L.canvas i (frame a b)) := by
  intro i
  refine ⟨fun x => L.lane_regular ((L.grove i).lane x),
    fun x => L.lane_cuts ((L.grove i).lane x),
    fun x _ _ f w => L.lane_rank p hz x f w i,
    fun h => L.ready hd h, fun h => L.left h,
    ?_,?_,?_⟩
  · obtain ⟨f,hf⟩ := L.total i
    exact ⟨f,G.carrier.shape,hf⟩
  · intro a b h F A f w
    have q := frame_valid (i := i) h
    rw [L.rk q f.node w,L.point f w.coord q]
    exact mul_comm ..
  · intro a b h F c x A t w
    exact L.curve_call hd h t w (L.project p hz fit t)

private lemma film [UPTheory]
    (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    {pad} (r : L.Room pad) (scales : Scales C) (U : Ultrafilter ℕ) [FreeUl U] :
    ∃ X Y, Film (W.toPadGrid.map (UP.diag U C)) W.k L.r pad R p X Y := by
  let i : G.Tree W := p.stage
  obtain ⟨d,hd⟩ := dial_exists W.k
  refine Negative.film (μ := i.border.μ) (d := d)
    (R := fun x => L.reserveLane i (G.carrier.lane x))
    (S := fun a b => L.reserveCanvas i (frame a b))
    ⟨L.positive i, ?_, fun h => r.split (frame_valid h)⟩ scales U r.disjoint
    (World.tail _ _ (fun _ hi => (r.fresh hi).1))
  intro a h
  simp only [r.lane h, r.canvas h]
  exact (r.wide h).raw p hz fit hd

end Lab

end

open Post Sheet Energy Law Filter Topology

variable {T : Tower} {C : Sheet} {k : Kinds} {p : Pairs} {pool : Set ℕ}

section Album

variable
  [C.Length] [C.Linear KB]
  {r : Finset ℕ} {l : Ultrafilter ℕ} {v : ℕ → Dims kindBlocks}
  {O : ∀ i, Orchard (v i)} {n : ℕ} {P : Album O n} {β : ℝ} {M : ℕ → ℝ} {H : Labels n P.E}

private lemma err (hp : p.Valid k pool)
    (s : P.Success l β M H)
    {Z : ∀ i, (P.E i).α → Grid T C}
    (step : ∀ i e, Motion k r (focus hp n) (P i) e (Z i e))
    {F A} (hf : (k.coord r).Node F) (ha : (k.coord r).Valid true A) :
    Tendsto (fun i => (P.E i).avg fun e =>
        |((Z i e).X F A).rk - (k.coord r).cap F (A + (focus hp n).lift (H i e))|) l (𝓝 0) := by
  rcases hf.cases.imp_right tangent_exists with h | ⟨c,x,h⟩
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [← (P.E i).avg_const 0]
    refine Deck.avg_congr _ fun e => ?_
    rw [(step i e).point h ha, h.cap_const (A + _) (k.coord r).I, sub_self, abs_zero]
  let K := (k.coord r).cap F (k.coord r).I
  have lim := (s.err (sample (focus hp n) c x) (A.quad x)).const_mul |K|
  rw [mul_zero] at lim
  refine lim.congr fun i => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rw [h.cap (A + _), HMat.add_quad, focus_quad hp h.pin.graded]
  have aux {w k r a b : ℝ} (hw : 0 ≤ w) (h : w * r = k * a) :
      |k| * |a - w * b| = w * |r - k * b| := by
    rw [← abs_mul, mul_sub, ← h, mul_left_comm k, ← mul_sub, abs_mul, abs_of_nonneg hw]
  exact aux ((P.E i).nonneg _) ((step i e).curve h ha)

private lemma runs [C.Tensor] (hp : p.Valid k pool) (hl : (l : Filter ℕ) ≤ atTop)
    (hM : ∀ j, 1 ≤ M j) (s : P.Success l β M H) {Y : PadGrid T C}
    (film : ∀ i, ∃ R S, Film Y k (p.axes n) p.pad (focus hp n) (P i) R S) :
    ∃ R S, GridRuns k p Y n β M l R S := by
  choose U V h using film
  let R : GridRun T C := ⟨P.D, U, fun i a => (focus hp n).lift (P.G i a)⟩
  let S : GridRun T C := ⟨P.E, V, fun i e => (focus hp n).lift (H i e)⟩
  exact ⟨R, S, {
    free := hl
    lane ha := {
      regular i x := ((h i).lane ha x).regular
      cuts i x := ((h i).lane ha x).cuts
      rk i x := ((h i).lane ha x).rk }
    step ha := {
      regular i x := ((h i).step ha x).regular
      cuts i x := ((h i).step ha x).cuts
      tendsto := err hp s (fun i => (h i).step ha) }
    split i x := (h i).split x
    compare ha i := (h i).compare ha
    moment := focus_input hp hM s.moments
  }⟩

end Album

/-- Realize both laws for the sequence of seeded groves along one free ultrafilter. -/
public theorem production [UPTheory]
    [MRP.RecordLaws] [MRP.RecordEstimate] [MRP.RecordSelection]
    {T : Tower} [T.Laws]
    {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]
    [C.Biexact] [C.Linear KB] [C.Compatible KB] [C.Catalytic]
    (scales : Scales C)
    {W : World T C} [W.Good]
    {p : Pairs} (hp : p.Valid W.k W.pool)
    (hperm : HasPerm C) (htri : TensorTriangles W.empty W.k W.pool)
    (U : Ultrafilter ℕ) [FreeUl U]
    : GridInput W.k p (W.toPadGrid.map (UP.diag U C)) := by
  obtain ⟨K, hK, γ, hg, h⟩ := MRP.Initial.initialSeed (W := W) hperm htri
    (p.work_subset _) hp.infinite
  choose n hn R hr G ok hw seed using h
  have axis (i c j) : p.axis c j ∈ W.pool \ (G i).work := by
    rw [hw i]
    exact ⟨hp.axis_mem c j, fun hi => hi.2.2 c j rfl⟩
  have hl := FreeUl.le_atTop U
  have large : Tendsto n U atTop := (tendsto_atTop_mono hn tendsto_id).mono_left hl
  have small : Tendsto (fun i : ℕ => (i + 1 : ℝ)⁻¹) U (𝓝 0) := by
    simp_rw [← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  obtain ⟨β, M, hb, hM, get⟩ :=
    Law.assemble U hl hr
      (fun i => (G i).orchard W)
      (fun i => (ok i).good)
      (fun i => calls (ok i) (fun c => ⟨_, axis i c 0, hp.kind_axis ..⟩))
      hK hg large small seed
  refine ⟨β, hb, M, ?_⟩
  intro d hd
  obtain ⟨P, H, s⟩ := get d hd
  refine ⟨U, runs hp hl hM s (fun i => ?_)⟩
  have hs : (p.axes d : Set ℕ) ⊆ W.pool \ (G i).work := by
    intro j hj
    obtain ⟨_, _, _, rfl⟩ := Pairs.mem_axes_iff.mp hj
    exact axis ..
  let L : Lab W (G i) :=
    ⟨ok i, p.axes d, (G i).coords.frame (focus hp d) (P i).Z.mat, hs,
      ((ok i).coords.cross (focus_fits hp) _).mono le_rfl (focus_axes hp)⟩
  refine L.film (P i) rfl (focus_fits hp) ⟨?_, hp.disjoint_axes_pad d⟩ scales U
  rw [hw i]
  exact fun _ hj => ⟨hp.pad_sub hj, fun h => h.2.1 hj⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
