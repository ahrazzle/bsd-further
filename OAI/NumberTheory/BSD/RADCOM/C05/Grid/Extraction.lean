/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Selection
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pencil
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.CloudCompare
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Coordinates
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HMat
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Extraction

The last ingredient is passage to an initial segment by freezing
the complementary standard point. The comparison on all pairs gives
comparison on fewer pairs, since the test lengths after freezing are
insensitive to shift entries outside the initial segment.

Then select using two pairs, subject to the good-grid and cost conditions
proved using the comparison on all pairs.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter MeasureTheory Gauss

variable {k : Kinds} {T : Tower} {C : Sheet}

namespace ResTest.Valid

variable
  {s : Shape k} {F : Face} {τ : ResTest} {A B : HMat ℕ} [C.Length] [C.Linear KB] {W : Grid T C}

theorem eq_of_tangent
    (v : τ.Valid s.Node) (w : W.IsGrid s true 1) (hf : s.IsFace F) (sub : ∀ i, F ⊆ τ.src i)
    (ha : s.Valid true A) (hb : s.Valid true B) (e : F.cost.TEq A B)
    : τ.len W A = τ.len W B := by
  refine Shape.TBounded.congr (f := fun D => τ.len W D) ?_ ?_ hf ha hb e
  · let := Fintype.ofFinite τ.α
    intro D _
    refine ⟨∑ i, s.cap (τ.src i) D, fun E he tle => ?_⟩
    refine (τ.len_bound ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [w.rk (v.src i) he, one_mul]
    exact (v.src i).face.cap_mono_tle (tle.mono ((v.src i).face.subset_rowLE (sub i)))
  · exact fun _ _ a p => w.toRegular.midpoint (s.dom_closed true) v a p

end ResTest.Valid

def GridSample.freeze (P : Face) (S : GridSample T) : GridSample T := {
  S with
  grid := S.grid.freeze P 0
}

namespace GridCompare

variable {i j : Finset ℕ} {A B : HMat ℕ} {τ : ResTest} (sub : j ⊆ i)

include sub

private theorem tangent (b : k.Valid i true B)
    : (k.coord (i \ j)).std.cost.TEq (B.pull (.diagId j)) B := by
  intro x hx
  rw [Shape.cost_std] at hx
  have e := congrArg HMat.mat (HMat.diagId_union (Finset.disjoint_sdiff (s := j) (t := i)))
  rw [Finset.union_sdiff_of_subset sub] at e
  change QMat.diagId i = QMat.diagId j + QMat.diagId (i \ j) at e
  change QMat.diagId (i \ j) * x = 0 at hx
  have z : B.quad x = B.quad (QMat.diagId i * x) := by rw [← HMat.pull_quad, b.on.pull_diagId]
  rw [HMat.pull_quad, z, e, QMat.add_mul, hx, add_zero]

private theorem test (v : τ.Valid (k.coord j).Node)
    : (τ.freeze (k.coord (i \ j)).std).Valid (k.coord i).Node := by
  classical
  rw [show k.coord i = (k.coord (i \ j)) + k.coord j from (GridSelection.coord_diff k sub).symm]
  exact v.freeze fun _ hg =>
    (k.apart_coord Finset.sdiff_disjoint).node_right (k.coord (i \ j)).point_std hg

private theorem cut
    {S : GridSample T} (w : S.grid.IsGrid (k.coord i) true 1)
    (v : τ.Valid (k.coord j).Node) (a : (k.coord j).Valid true A) (b : k.Valid i true B)
    : τ.len (S.freeze (k.coord (i \ j)).std).grid (A + B.pull (.diagId j))
      = (τ.freeze (k.coord (i \ j)).std).len S.grid (A + B) := by
  classical
  have pull : k.Valid i true (B.pull (.diagId j)) :=
    ⟨(HMat.on_pull_diagId ..).mono sub, HMat.Graded.pull b.width (.diagId _)⟩
  have va := a.mono (k.fits_coord sub)
  rw [GridSample.freeze, ResTest.len_freeze, zero_add]
  exact (test sub v).eq_of_tangent w
    ((k.coord (i \ j)).point_std.face.mono_fits (k.fits_coord Finset.sdiff_subset))
    (fun _ => Finset.subset_union_left)
    (va.add pull.coord) (va.add b.coord) ((HMat.TEq.refl ..).add (tangent sub b))

private theorem frozen {S : GridSample T} (w : S.grid.IsGrid (k.coord i) true 1)
    : (S.freeze (k.coord (i \ j)).std).grid.IsGrid (k.coord j) true 1 := by
  rw [← GridSelection.coord_diff k sub] at w
  have r := w.freeze (k.apart_coord Finset.sdiff_disjoint) (k.coord (i \ j)).point_std .zero
  rwa [Shape.cap_std, mul_one] at r

private theorem frozen_lane {S : GridSample T} (w : S.grid.IsAllGrid (k.coord i) true 1)
    : (S.freeze (k.coord (i \ j)).std).grid.IsAllGrid (k.coord j) true 1 := by
  rw [← GridSelection.coord_diff k sub] at w
  have r := w.freeze (k.apart_coord Finset.sdiff_disjoint) (k.coord (i \ j)).point_std.face .zero
  rwa [Shape.cap_std, mul_one] at r

variable
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → HMat ℕ} {h : Y → HMat ℕ} {L : X → GridSample T}
  {R : Y → GridSample T}

theorem restrict
    (z : GridCompare (k.coord i) μ ν g h L R) (vg : ∀ x, k.Valid i true (g x))
    (vh : ∀ y, k.Valid i true (h y))
    : GridCompare (k.coord j) μ ν
      (fun x => (g x).pull (.diagId j))
      (fun y => (h y).pull (.diagId j))
      (fun x => (L x).freeze (k.coord (i \ j)).std)
      (fun y => (R y).freeze (k.coord (i \ j)).std) where
  lane x := frozen_lane sub (z.lane x)
  right y := frozen sub (z.right y)
  int_left v a := by
    simp only [cut sub (z.lane _).isGrid v a (vg _)]
    exact z.int_left (test sub v) (a.mono (k.fits_coord sub))
  int_right v a := by
    simp only [cut sub (z.right _) v a (vh _)]
    exact z.int_right (test sub v) (a.mono (k.fits_coord sub))
  le v a := by
    simp only [cut sub (z.lane _).isGrid v a (vg _), cut sub (z.right _) v a (vh _)]
    exact z.le (test sub v) (a.mono (k.fits_coord sub))

end GridCompare

/-! ## Decode moment laws in coordinate planes -/

namespace Four

open GridLaw MeasureTheory Gauss
open QMat (unitCol)

variable {k : Kinds}

namespace Plane

variable {c : Bool} (q : Plane k c)

def col : Fin 3 → QCol ℕ := ![unitCol q.i, unitCol q.j, unitCol q.i + unitCol q.j]

theorem active (t) : Active k c (q.col t) := by
  have a {x} (h : k x = c) : Active k c (unitCol x) := by
    rw [← h]
    exact .unitCol _
  fin_cases t
  · exact a q.ki
  · exact a q.kj
  · exact (a q.ki).add (a q.kj)

theorem eval (e : Scale) (A) (t) : probe (q.dec e A) t = e.L⁻¹ * A.quad (q.col t) := by
  fin_cases t <;> simp [probe, dec, read, col, HMat.quad_add]
  simp [QMat.inner_eq_tr, QMat.tr_fintype, QMat.unitRow_mul_apply, QMat.mul_unitCol_apply]
  ring

end Plane

variable {p : Pairs} {pool : Set ℕ} {d : ℕ}

def layout (hp : p.Valid k pool) : Layout k := fun c => {
  i := p.axis c (cond c 1 0)
  j := p.axis c (cond c 0 1)
  ne := (hp.axis_injective c).ne (by cases c <;> decide)
  ki := hp.kind_axis ..
  kj := hp.kind_axis ..
}

theorem layout_axes (hp : p.Valid k pool) : (layout hp).axes = p.axes 2 := by
  simp [Layout.axes, Plane.axes, layout, Pairs.axes, Pairs.axisSet, Finset.range_add_one,
    Finset.pair_comm]

theorem layout_pair (hp : p.Valid k pool) (hd : 2 ≤ d) (i j)
    : (((layout hp false).col i).adj * p.pairing d * (layout hp true).col j).tr = cross i j := by
  have z := hp.pairing_apply_axis d (show 0 < d by omega)
  have t := hp.pairing_apply_axis d (show 1 < d by omega)
  fin_cases i <;> fin_cases j
    <;> simp [cross, Plane.col, layout, QMat.add_mul, QMat.mul_add, QMat.tr_fintype,
      QMat.mul_unitCol_apply, QMat.unitRow_mul_apply, z, t, (hp.axis_injective true).eq_iff]
  all_goals first | rfl | exact one_add_one_eq_two

def decode (hp : p.Valid k pool) (e : Scale) (A : HMat ℕ) : Duo := fun c => (layout hp c).dec e A

variable (e : Scale)
variable
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → HMat ℕ} {h : Y → HMat ℕ} {β : ℝ} {M : ℕ → ℝ}

open TestBox

theorem bounded (hp : p.Valid k pool) (s : IsShift k p d M μ g)
    : Bounded μ (fun x => decode hp e (g x)) (e.L⁻¹ ^ 3 * M 3) where
  fuel_int := by
    refine (s.hasMom.comp (show Pleasant (fun A => fuel (decode hp e A)) from ?_)).integrable
    simp only [fuel, cost3, decode, Plane.dec, Plane.read, Block.smul_a, Block.smul_b,
      Block.smul_x, Block.of_a, Block.of_b, Block.of_x, HMat.diagonal]
    fun_prop
  quad_int := by
    refine (s.hasMom.comp (show Pleasant (fun A => quad (decode hp e A)) from ?_)).integrable
    simp only [quad, Pi.add_apply, Block.add_a, Block.add_b, lin, Block.det, decode, Plane.dec,
      Plane.read, Block.smul_a, Block.smul_b, Block.smul_x, Block.of_a, Block.of_b, Block.of_x,
      HMat.diagonal]
    fun_prop
  fuel_le := by
    have entry (i j : ℕ) : avg μ (fun x => |e.L⁻¹ * (g x i j).re| ^ 3) ≤ e.L⁻¹ ^ 3 * M 3 := by
      have nn := inv_nonneg.mpr e.pos.le
      have eq (x) : |(g x i j).re| = ‖g x i j‖ := by
        obtain ⟨_, e⟩ := mem_qReal.mp ((s.valid x).real_entries i j)
        rw [← e, Quaternion.re_coe, Quaternion.norm_coe, Real.norm_eq_abs]
      simp only [abs_mul, abs_of_nonneg nn, eq, mul_pow, avg_const_mul]
      exact mul_le_mul_of_nonneg_left (s.moment ..) (pow_nonneg nn _)
    have block (c) : avg μ (fun x => cost3 (decode hp e (g x) c)) ≤ 3 * (e.L⁻¹ ^ 3 * M 3) := by
      simp only [cost3, decode, Plane.dec, Plane.read, Block.smul_a, Block.smul_b, Block.smul_x,
        Block.of_a, Block.of_b, Block.of_x, avg_add]
      exact (add_le_add (add_le_add (entry _ _) (entry _ _)) (entry _ _)).trans_eq (by ring)
    rw [show (6 : ℝ) = 3 + 3 by norm_num, add_mul]
    simp only [fuel, avg_add]
    exact add_le_add (block _) (block _)

theorem orth (hp : p.Valid k pool) (c) {n} (i : Fin n → Fin 3)
    : Orth k p d (fun _ => c) (fun a => (layout hp c).col (i a)) where
  active _ := Plane.active ..
  eq_zero _ _ f t := by cases f.symm.trans t

theorem prod_probe (hp : p.Valid k pool) (A : HMat ℕ) (b c) (i j)
    : probe (decode hp e A b) i * probe (decode hp e A c) j
      = e.L⁻¹ ^ 2 * (A.quad ((layout hp b).col i) * A.quad ((layout hp c).col j)) := by
  simp only [decode, Plane.eval, sq]
  exact mul_mul_mul_comm ..

theorem moment
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : p.Valid k pool) (hd : 2 ≤ d) (law : Law k p d β M μ ν g h)
    : delta μ ν (fun x => decode hp e (g x)) (fun y => decode hp e (h y)) quad =
      -(e.L⁻¹ ^ 2 * β / 4096) := by
  apply delta_law
  · intro b i
    have u := law.orth _ _ (orth hp b (fun _ : Fin 1 => i))
    simp only [Fin.prod_univ_one] at u
    simp only [delta, decode, Plane.eval, avg_const_mul, u, sub_self]
  · intro b i j
    have u := law.orth _ _ (orth hp b ![i, j])
    simp [Fin.prod_univ_two] at u
    simp only [delta, prod_probe, avg_const_mul, u, sub_self]
  · intro i j
    simp only [delta, prod_probe, avg_const_mul]
    rw [← mul_sub, law.mixed _ _ (Plane.active ..) (Plane.active ..), layout_pair hp hd, mul_assoc]

end Four

open Four Four.TestBox

/-- Select a balanced test with positive score and bounded deficit for arbitrarily many pairs. -/
public theorem gridExtraction [UPTheory]
    {k : Kinds} {p : Pairs} {pool} (hp : p.Valid k pool)
    {T : Tower} [T.Laws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
    [C.Linear KB] [C.Compatible KB]
    {Y : PadGrid T C} (hy : Y.Tail k true p.pad) (h : GridInput k p Y)
    : ∃ U : Ultrafilter ℕ, FreeUl U ∧ GridOutput k p (Y.map (UP.diag U C)) := by
  classical
  obtain ⟨β, pos, M, levels⟩ := h
  obtain ⟨m, hm, price, hp0, ε, ε0, margin⟩ := choose_scale pos (M 3)
  let scale : Scale := ⟨m, hm, fun S => natCast_mem S _⟩
  have enc := (layout hp).exists_chart scale
  rw [layout_axes] at enc
  obtain ⟨c, r⟩ := enc
  apply GridSelection.extract hp hy c.balanced ε0 (fun S => S.bound (k.coord (p.axes 2)) / price)
  intro n hn
  obtain ⟨l, R, S, runs⟩ := levels n hn
  let : FreeUl l := FreeUl.of_nat runs.free
  obtain ⟨cl⟩ := GridClouds.nonempty runs
  have comparison := cl.base runs
  obtain ⟨cost, integrable, avg_le, cost_ae⟩ :=
    comparison.pair_cost hp cl.law Finset.Subset.rfl (by omega)
  have good
      : ∀ᵐ y ∂cl.J.μ, ∀ a, a ⊆ p.pad →
        (cl.right a y).grid.Good (k.coord (p.axes n ∪ a)) (p.form n) 1 := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro ha
    exact (cl.compare runs ha).good_ae hp cl.law Finset.subset_union_left
  have cmp := comparison.restrict (p.axes_mono hn) cl.law.lane.valid cl.law.step.valid
  let face := (k.coord (p.axes n \ p.axes 2)).std
  let left x := (cl.left ∅ x).freeze face
  let right y := (cl.right ∅ y).freeze face
  have test := c.τ_valid
  have val := c.all_valid base
  obtain ⟨a, obsL⟩ := c.sample left (bounded scale hp cl.law.lane)
    (fun x => r (cl.law.lane.valid x)) (fun x => (cmp.lane x).isGrid)
    (cmp.int_left test val)
  obtain ⟨b, obsR⟩ := c.sample right (bounded scale hp cl.law.step)
    (fun y => r (cl.law.step.valid y)) cmp.right (cmp.int_right test val)
  obtain ⟨i, y, ⟨ok, nn, bound⟩, le⟩ :=
    positive ε0 hp0 margin (moment scale hp hn cl.law) a b
      (fun x _ hs => c.K_model (cmp.lane x).isGrid (fun _ j => (cmp.lane x).full j)
        (fun _ _ => trivial) hs)
      (by
        rw [obsL, obsR, avg_const_mul, avg_const_mul]
        exact mul_le_mul_of_nonneg_left (cmp.le test val) c.pos.le)
      integrable avg_le (cost_ae.mono fun _ hy => hy.1) (good.and cost_ae)
  have high : ε ≤ (c.score i).eval (right y).grid 1 - price * cost y := by
    rw [c.eval]
    exact le
  have cheap : cost y ≤ (c.score i).bound (k.coord (p.axes 2)) / price := by
    rw [le_div_iff₀' hp0]
    exact (sub_nonneg.mp (ε0.le.trans high)).trans
      (le_trans (le_abs_self _) ((c.balanced i).abs_eval_le (cmp.right y).rat))
  exact ⟨
    i,
    cl.J.u y,
    S.draw cl.J,
    cl.h y,
    {
      free := cl.J.free_u y
      passes := fun ha => cl.passes_right runs ha y
      split := fun _ => runs.split ..
      good := fun ha => ok _ ha
      score := le_trans high (sub_le_self _ (mul_nonneg hp0.le nn))
      deficit := fun A va => (bound A va).trans cheap
    }
  ⟩

end OAI.NumberTheory.BSD.RADCOM.C05
