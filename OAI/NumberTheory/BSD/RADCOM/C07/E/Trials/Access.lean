/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Reach
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Phase

/-!
# Accessible events of a cell

The closure in measure of events given by expressions. Extend the map
from expressions to cuts, obtaining a scaled isometry and lattice
antihomomorphism on accessible events.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped symmDiff Topology

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Cell

open Sheet OAI.NumberTheory.HeckeWeil.AR Decode

variable {C : Sheet} [C.Length] (c : Cell C)

def token (e : Expr) : MeasuredSets c.μ := ⟨event e, measurableSet_event e⟩

abbrev Access (X : Set Ω) : Prop := Reach (range c.token) X

lemma access_event (e) : c.Access (event e) :=
  reach_mem (c.token e) (mem_range_self e)

lemma seeds : Seeds (range c.token) where
  bot := ⟨.bot, rfl⟩
  top := ⟨.top, rfl⟩
  union_mem := by rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩; exact ⟨.sup e f,rfl⟩
  inter_mem := by rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩; exact ⟨.inf e f,rfl⟩

variable {c} {X Y : Set Ω}

namespace Good

variable (h : c.Good)
include h

lemma finite : IsFiniteMeasure c.μ := h.laws.finite

lemma realization : c.Realization c.μ := ⟨h, h.finite, h.laws.realize⟩

lemma near_eq (hx : MeasurableSet X) : c.near X = comap c.token (𝓝 ⟨X,hx⟩) := by
  have := h.finite
  rw [← nhds_comap_dist, comap_comap]
  rfl

variable [C.Complete]

/-- The kernel map scales distances by `ρ`, so it sends expressions approximating an accessible
event to a Cauchy filter of cuts. Completeness gives the limit. -/
private lemma tendsto_near (hx : c.Access X) :
    Tendsto c.kern (c.near X) (𝓝 (c.cut X)) := by
  have := h.finite
  have t : Tendsto c.token (c.near X) (𝓝 ⟨X,hx.meas⟩) := by
    rw [h.near_eq hx.meas]
    exact tendsto_comap
  have ne : (c.near X).NeBot := by
    rw [h.near_eq hx.meas, comap_neBot_iff_frequently]
    exact mem_closure_iff_frequently.mp hx.mem
  have hc : Cauchy (map c.kern (c.near X)) := by
    refine cauchy_map_iff.mpr ⟨ne, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
    have d := ((t.comp tendsto_fst).dist (t.comp tendsto_snd)).const_mul c.ρ
    rw [dist_self, mul_zero] at d
    exact d.congr fun _ => (h.realization.dist_kern ..).symm
  obtain ⟨U, -, hu⟩ := Cut.isComplete_Iic c.host.full _ hc
    (le_principal_iff.mpr (show ∀ᶠ e in c.near X, c.kern e ≤ c.host.full from
      .of_forall h.kern_le))
  exact tendsto_nhds_limUnder ⟨U, hu⟩

variable {ι : Type*} {l : Filter ι}

lemma tendsto_kern (hx : c.Access X) {f : ι → Expr}
    (t : Tendsto (fun i => c.token (f i)) l (𝓝 ⟨X,hx.meas⟩)) :
    Tendsto (fun i => c.kern (f i)) l (𝓝 (c.cut X)) :=
  (h.tendsto_near hx).comp (by rw [h.near_eq hx.meas]; exact tendsto_comap_iff.mpr t)

private lemma approx (hx : c.Access X) :
    ∃ e : ℕ → Expr, Tendsto (fun n => c.token (e n)) atTop (𝓝 ⟨X,hx.meas⟩) ∧
      Tendsto (fun n => c.kern (e n)) atTop (𝓝 (c.cut X)) := by
  have := h.finite
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff_seq_limit.mp hx.mem
  choose e he using hq
  rw [← funext he] at hq'
  exact ⟨e, hq', h.tendsto_kern hx hq'⟩

lemma closure_cut (hx : c.Access X) : c.cut X ∈ closure (range c.kern) := by
  obtain ⟨_, -, t⟩ := h.approx hx
  exact mem_closure_of_tendsto t (.of_forall fun _ => mem_range_self _)

lemma cut_le (hx : c.Access X) : c.cut X ≤ c.host.full :=
  closure_minimal (range_subset_iff.mpr h.kern_le) isClosed_Iic (h.closure_cut hx)

lemma dist_cut (hx : c.Access X) (hy : c.Access Y) :
    dist (c.cut X) (c.cut Y) = c.ρ * c.μ.real (X ∆ Y) := by
  have := h.finite
  obtain ⟨_, e, e'⟩ := h.approx hx
  obtain ⟨_, f, f'⟩ := h.approx hy
  exact tendsto_nhds_unique_of_eventuallyEq (e'.dist f') ((e.dist f).const_mul _)
    (.of_forall fun _ => h.realization.dist_kern ..)

lemma cut_event (e) : c.cut (event e) = c.kern e :=
  tendsto_nhds_unique (l := (atTop : Filter ℕ))
    (h.tendsto_kern (c.access_event e) (f := fun _ => e) tendsto_const_nhds)
    tendsto_const_nhds

lemma cut_univ : c.cut univ = ⊥ := h.cut_event .top

lemma cut_empty : c.cut ∅ = c.host.full := h.cut_event .bot

lemma cut_eq (hx : c.Access X) (hy : c.Access Y) (e : X =ᵐ[c.μ] Y) :
    c.cut X = c.cut Y := by
  have := h.finite
  rw [← dist_eq_zero, h.dist_cut hx hy, Measure.real, measure_symmDiff_eq_zero_iff.mpr e,
    ENNReal.toReal_zero, mul_zero]

lemma tendsto_cut (hx : c.Access X) {f : ι → Set Ω} (hf : ∀ i, c.Access (f i))
    (t : Tendsto (β := MeasuredSets c.μ) (fun i => ⟨f i,(hf i).meas⟩) l (𝓝 ⟨X,hx.meas⟩)) :
    Tendsto (fun i => c.cut (f i)) l (𝓝 (c.cut X)) := by
  have := h.finite
  rw [tendsto_iff_dist_tendsto_zero]
  have u := (tendsto_iff_dist_tendsto_zero.mp t).const_mul c.ρ
  rw [mul_zero] at u
  exact u.congr (fun i => (h.dist_cut (hf i) hx).symm)

lemma tendsto_cut_ae (hx : c.Access X) [l.IsCountablyGenerated] {f : ι → Set Ω}
    (hf : ∀ i, c.Access (f i)) (t : ∀ᵐ a ∂c.μ, ∀ᶠ i in l, a ∈ f i ↔ a ∈ X) :
    Tendsto (fun i => c.cut (f i)) l (𝓝 (c.cut X)) :=
  have := h.finite
  h.tendsto_cut hx hf (tendsto_events t)

lemma cut_inter (hx : c.Access X) (hy : c.Access Y) :
    c.cut (X ∩ Y) = c.cut X ⊔ c.cut Y := by
  obtain ⟨x, e, e'⟩ := h.approx hx
  obtain ⟨y, f, f'⟩ := h.approx hy
  exact tendsto_nhds_unique
    (h.tendsto_kern (c.seeds.inter hx hy) (f := fun i => .inf (x i) (y i))
      ((cap_cont.tendsto _).comp (e.prodMk_nhds f)))
    (e'.sup_nhds f')

lemma cut_union (hx : c.Access X) (hy : c.Access Y) :
    c.cut (X ∪ Y) = c.cut X ⊓ c.cut Y := by
  obtain ⟨x, e, e'⟩ := h.approx hx
  obtain ⟨y, f, f'⟩ := h.approx hy
  exact tendsto_nhds_unique
    (h.tendsto_kern (c.seeds.union hx hy) (f := fun i => .sup (x i) (y i))
      ((cup_cont.tendsto _).comp (e.prodMk_nhds f)))
    (e'.inf_nhds f')

lemma cut_anti (hx : c.Access X) (hy : c.Access Y) (hle : X ≤ᵐ[c.μ] Y) :
    c.cut Y ≤ c.cut X := by
  rw [← sup_eq_left, ← h.cut_inter hx hy]
  exact h.cut_eq (c.seeds.inter hx hy) hx (hle.mono fun _ k => propext (and_iff_left_of_imp k))

lemma mass_cut (hx : c.Access X) : c.mass (c.cut X) = c.μ.real X := by
  have := h.finite
  obtain ⟨x, e, e'⟩ := h.approx hx
  have m : Continuous c.mass :=
    ((continuous_const.sub continuous_len).div_const _)
  exact tendsto_nhds_unique_of_eventuallyEq ((m.tendsto _).comp e')
    ((MeasuredSets.lipschitzWith_measureReal.continuous.tendsto _).comp e)
    (.of_forall fun i => (h.realization.realize (x i)).symm)

lemma le_cut_iUnion [Countable ι] {F : ι → Set Ω} (hf : ∀ i, c.Access (F i))
    {U : C.Cut} (hu : U ≤ c.host.full) (hle : ∀ i, U ≤ c.cut (F i)) :
    U ≤ c.cut (⋃ i, F i) := by
  classical
  have := h.finite
  apply ge_of_tendsto
    (h.tendsto_cut_ae (l := atTop) (c.seeds.iUnion hf) (c.seeds.iUnion_fin hf) ?_)
  · refine .of_forall fun s => ?_
    induction s using Finset.induction_on with
    | empty => simpa [h.cut_empty]
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert, h.cut_union (hf _) (c.seeds.iUnion_fin hf _)]
      exact le_inf (hle i) ih
  · exact .of_forall (mem_iUnion_fin F)

end Good
end OAI.NumberTheory.BSD.RADCOM.Trials.Cell
