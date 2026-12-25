/- Modified by the bsd-further project. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology

variable
  {ι : Type*} {U : Ultrafilter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
  {o : ∀ i, X i} {x y z : ∀ i, X i}

namespace UL

/-- Eventual boundedness of distances. -/
def Near (U : Ultrafilter ι) (x y : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ C

@[refl]
theorem Near.refl (x : ∀ i, X i) : Near U x x := ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

@[symm]
theorem Near.symm : Near U x y → Near U y x := fun ⟨C, h⟩ =>
  ⟨C, h.mono fun _ h => (dist_comm ..).le.trans h⟩

theorem Near.trans : Near U x y → Near U y z → Near U x z := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, (h.and h').mono fun i hi => (dist_triangle _ (y i) _).trans (add_le_add hi.1 hi.2)⟩

theorem Near.of_le_tendsto
    {f : ι → ℝ} {a : ℝ}
    (hf : Tendsto f U (𝓝 a)) (h : ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ f i)
    : Near U x y :=
  ⟨a + 1, (h.and (hf.eventually_lt_const (lt_add_one a))).mono fun _ hi => hi.1.trans hi.2.le⟩

theorem Near.of_tendsto {a : ℝ} (h : Tendsto (fun i => dist (x i) (y i)) U (𝓝 a)) : Near U x y :=
  .of_le_tendsto h <| Eventually.of_forall fun _ => le_rfl

theorem Near.tendsto (h : Near U x y)
    : Tendsto
      (fun i => dist (x i) (y i))
      U (𝓝 (limUnder (U : Filter ι) (fun i => dist (x i) (y i)))) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, _, ha⟩ :=
    (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (U.map fun i => dist (x i) (y i))
      (hC.mono fun _ hi => ⟨dist_nonneg, hi⟩)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

structure Pre (U : Ultrafilter ι) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : Near U val o

def preDist (x y : Pre U o) : ℝ := limUnder (U : Filter ι) (fun i => dist (x.val i) (y.val i))

lemma tendsto_preDist (x y : Pre U o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter ι) (𝓝 (preDist x y)) :=
  (x.bound.trans y.bound.symm).tendsto

instance : PseudoMetricSpace (Pre U o) where
  dist := preDist
  dist_self x := tendsto_nhds_unique (tendsto_preDist x x) (by simp)
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto (tendsto_preDist x z) ((tendsto_preDist x y).add (tendsto_preDist y z))
      (Eventually.of_forall fun i => dist_triangle (x.val i) (y.val i) (z.val i))

end UL

/-- The pointed ultralimit. -/
def UL (U : Ultrafilter ι) (o : ∀ i, X i) := SeparationQuotient (UL.Pre U o)

namespace UL

instance : MetricSpace (UL U o) := inferInstanceAs (MetricSpace (SeparationQuotient _))

def Near.pt (h : Near U x o) : UL U o := SeparationQuotient.mk (Pre.mk x h)

variable {a b : UL U o}

/-- Representation relation. -/
def Lim (x : ∀ i, X i) (a : UL U o) : Prop := ∃ h : Near U x o, h.pt = a

theorem Near.lim_pt (h : Near U x o) : Lim x h.pt := ⟨h, rfl⟩

theorem Near.lim (h : Near U x o) : ∃ a : UL U o, Lim x a := ⟨_, h.lim_pt⟩

theorem Lim.bounded : Lim x a → Near U x o := fun ⟨h, _⟩ => h

theorem Lim.unique : Lim x a → Lim x b → a = b := fun ⟨_, h⟩ ⟨_, h'⟩ => h.symm.trans h'

theorem Lim.dist : Lim x a → Lim y b → Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  rintro ⟨hx, rfl⟩ ⟨hy, rfl⟩
  exact tendsto_preDist (Pre.mk x hx) (Pre.mk y hy)

theorem exists_lim (a : UL U o) : ∃ x, Lim x a := by
  obtain ⟨z, hz⟩ := SeparationQuotient.surjective_mk a
  exact ⟨z.val, z.bound, hz⟩

def rep (a : UL U o) := (exists_lim a).choose

theorem lim_rep (a : UL U o) : Lim a.rep a := (exists_lim a).choose_spec

theorem Lim.eq_iff (hx : Lim x a) (hy : Lim y b)
    : a = b ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ hx.dist hy, tendsto_nhds_unique (hx.dist hy)⟩

theorem Lim.congr_dist (hx : Lim x a) (h : Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0))
    : Lim y a := by
  obtain ⟨c, hc⟩ := ((Near.of_tendsto h).symm.trans hx.bounded).lim
  rwa [(hx.eq_iff hc).mpr h]

theorem Lim.congr (hx : Lim x a) (h : ∀ᶠ i in (U : Filter ι), x i = y i) : Lim y a :=
  hx.congr_dist <| tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm)

def base (U : Ultrafilter ι) (o : ∀ i, X i) : UL U o := (Near.refl _).pt

theorem lim_base : Lim o (base U o) := (Near.refl _).lim_pt

/-- Countable incompleteness (not just non-principality). -/
class Free (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

lemma diagonal_filter {ι : Type*} {l : Filter ι} (hn : ∃ n : ι → ℕ, Tendsto n l atTop)
    {P : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ d : ι → ℕ, Tendsto d l atTop ∧ ∀ᶠ i in l, P (d i) i := by
  classical
  obtain ⟨n, hn⟩ := hn
  refine ⟨fun i => Nat.findGreatest (fun k => P k i) (n i), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

lemma diagonal [Free U] {P : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in (U : Filter ι), P (d i) i :=
  diagonal_filter (Free.exists_tendsto (U := U)) h

/-- Select diagonal representatives of a Cauchy sequence while retaining a row property. -/
lemma cauchy_representatives {ι : Type*} {Y : ι → Type*} {M : Type*}
    [PseudoMetricSpace M] {l : Filter ι} (hFree : ∃ n : ι → ℕ, Tendsto n l atTop)
    {x : ℕ → M} {p : ℕ → ∀ i, Y i} {ρ : ∀ i, Y i → Y i → ℝ}
    {P : ℕ → ι → Prop} (hx : CauchySeq x)
    (hdist : ∀ j k, Tendsto (fun i => ρ i (p j i) (p k i)) l (𝓝 (dist (x j) (x k))))
    (hP : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ d : ι → ℕ, Tendsto d l atTop ∧ (∀ᶠ i in l, P (d i) i) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ᶠ i in l, ρ i (p j i) (p (d i) i) < ε) := by
  obtain ⟨b, -, hb, hb'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨d, hd, hg⟩ := diagonal_filter hFree (P := fun k i =>
    P k i ∧ ∀ j ∈ Finset.Iic k, ρ i (p j i) (p k i) < dist (x j) (x k) + b k) fun k =>
      (hP k).and <| (Finset.eventually_all _).mpr fun j _ =>
        (hdist j k).eventually_lt_const (lt_add_of_pos_right _ (hb k))
  refine ⟨d, hd, hg.mono fun _ h => h.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx _ (half_pos hε)
  refine ⟨N, fun j hj => ?_⟩
  filter_upwards [hg, hd.eventually (eventually_ge_atTop j),
    (hb'.comp hd).eventually_lt_const (half_pos hε)] with i hi hji hbi
  change b (d i) < ε / 2 at hbi
  exact (hi.2 j (Finset.mem_Iic.mpr hji)).trans <|
    (add_lt_add (hN j hj (d i) (hj.trans hji)) hbi).trans_eq (add_halves ε)

lemma tendsto_of_representative_approx {ι : Type*} {M : Type*}
    [PseudoMetricSpace M] {l : Filter ι} [l.NeBot] {x : ℕ → M} {y : M} {f : ℕ → ι → ℝ}
    (hdist : ∀ j, Tendsto (f j) l (𝓝 (dist (x j) y)))
    (happrox : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ᶠ i in l, f j i < ε) :
    Tendsto x atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := happrox _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  exact (le_of_tendsto (hdist j) ((hN j hj).mono fun _ h => h.le)).trans_lt (half_lt_self hε)

lemma Free.of_nat {U : Ultrafilter ℕ} (h : (U : Filter ℕ) ≤ atTop) : Free U :=
  ⟨id, tendsto_id.mono_left h⟩

instance : Free (hyperfilter ℕ) := Free.of_nat Nat.hyperfilter_le_atTop

instance [Free U] : CompleteSpace (UL U o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro q hq
  obtain ⟨d, _, _, hd⟩ :=
    cauchy_representatives (Free.exists_tendsto (U := U)) hq
      (fun j k => (q j).lim_rep.dist (q k).lim_rep)
      (fun _ => Eventually.of_forall fun _ => trivial)
  obtain ⟨N, hN⟩ := hd 1 zero_lt_one
  let p := fun i => (q (d i)).rep i
  obtain ⟨a, ha⟩ :=
    ((show Near U (q N).rep p from ⟨1, (hN N le_rfl).mono fun _ h => h.le⟩).symm.trans
      (q N).lim_rep.bounded).lim
  exact ⟨a, tendsto_of_representative_approx (fun j => (q j).lim_rep.dist ha) hd⟩

end UL

end OAI.NumberTheory.Transcendence.Schanuel.CAT
