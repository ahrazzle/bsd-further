/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.SplitPoint
public import OAI.NumberTheory.RankCircuits.Momentum.Absolute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

/-- DCT upper bound with small-momentum protection. -/
lemma upper_integral {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → F.M → ℝ} {g : F.M → ℝ}
    (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (upper : ∀ᶠ i in l, ∀ k, f i k ≤ C)
    (zero : ∀ᶠ p in l ×ˢ 𝓝 (0 : F.M), f p.1 p.2 ≤ 0)
    (excess : ∀ᵐ k ∂(Λ F.M), ∀ r > g k, ∀ᶠ i in l, f i k < r)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∀ᶠ i in l, (∫ k, max 0 (f i k) ∂Λ F.M) ≤ b := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp zero
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let U := {k : F.M | s/2 < ‖k‖}
  let bound := fun k => g k + U.indicator (fun _ => |C|) k
  have ib : Integrable bound (Λ F.M) :=
    hg.add ((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos hs)).ne))
  let w := fun i k => max (g k) (f i k)
  have meas (i) : AEStronglyMeasurable (w i) (Λ F.M) :=
    hg.1.sup (cf i).aestronglyMeasurable
  have bd : ∀ᶠ i in l, ∀ᵐ k ∂Λ F.M, ‖w i k‖ ≤ bound k := by
    filter_upwards [hp, upper] with i hi hu
    apply Eventually.of_forall; intro k
    unfold w bound
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]; cash [hu k,g0 k]
    · rw [indicator_of_notMem hk]
      have hk' : dist k 0 < s := by
        rw [dist_zero_right]; exact (le_of_not_gt hk).trans_lt (half_lt_self hs)
      have hz : f i k ≤ 0 := h hi (hball hk')
      cash [g0 k]
  have lim : ∀ᵐ k ∂Λ F.M, Tendsto (fun i => w i k) l (𝓝 (g k)) := excess.mono fun k hx =>
    tendsto_order.2 ⟨fun _ hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left ..),
      fun _ hr => (hx _ hr).mono fun _ hi => max_lt hr hi⟩

  have tend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall meas) bd ib lim
  filter_upwards [bd,tend.eventually (ge_mem_nhds hb)] with i hi hle
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
    (ib.mono' (meas i) hi) (Eventually.of_forall fun k => max_le_max (g0 k) le_rfl)) hle

lemma wall_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma clean (s : Gates F) :
    ∀ᵐ k ∂Λ F.M, ∀ f ∈ s, ⟪f.u,k⟫ ≠ f.b :=
  (ae_ball_iff s.countable_toSet).mpr fun f _ => wall_null f.ne f.b

lemma escapes (f : Fence F) (x a : ℝ) {k : F.M} (hk : f.b < ⟪f.u,k⟫) :
    Tendsto (fun p : ℕ × F.M => (f.line x a p.1).profile p.2) (atTop ×ˢ 𝓝 k) atTop := by
  simp only [Fence.line_profile]
  have acont : Continuous fun k : F.M => a + x*k.fst := by fun_prop
  have bcont : Continuous fun k : F.M => ⟪f.u,k⟫ - f.b := by fun_prop
  exact ((acont.tendsto k).comp tendsto_snd).add_atTop
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.mpr hk)
      ((bcont.tendsto k).comp tendsto_snd))

abbrev Limits := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

/-- Viable local budget `r` for excess at momentum k. Either justified
strictly by one fixed tap or a steep fence exploding. -/
def Witness (s : Gates F) (t : Finset (Pair F.M)) (p : Pair F.M) (k : F.M) (r : ℝ) :=
  (∃ q ∈ t, p.profile k - r < q.profile k) ∨ (∃ f ∈ s, f.b < ⟪f.u,k⟫)

def flat {X : Type} (q : Pair X) : Line X := fun _ => q

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

/-- The old books selected for strict chip calls suffice. -/
lemma Witness.eventually {k r} (w : Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k) :
    ∀ᶠ j in Limits ×ˢ 𝓝 k, p.profile j.2 - (A j.1.1 j.1.2).profile j.2 < r := by
  let l := Limits ×ˢ 𝓝 k
  have e : Tendsto (fun j => slack j.1.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp tendsto_fst)
  have g (u : Pair F.M) : Tendsto (fun j => u.profile j.2) l (𝓝 (u.profile k)) :=
    ((pair_cont u).tendsto k).comp tendsto_snd
  rcases w with ⟨q,hq,h⟩ | ⟨f,hf,h⟩
  · have ht := ((g p).sub (g q)).add (e.const_mul 2)
    exact (ht.eventually (gt_mem_nhds (a := r) (by cash))).mono fun j hj => by
      change p.profile j.2 - q.profile j.2 + 2*slack j.1.1 < r at hj
      cash [fixed q hq j.1.1 j.1.2 j.2]
  · obtain ⟨x,a,ha⟩ := steep f hf
    have inj : Tendsto (fun j => (j.1.2,j.2)) l (atTop ×ˢ 𝓝 k) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have he := (escapes f x a h).comp inj
    have ht := he.atTop_add (((g p).add e).neg)
    exact (ht.eventually (eventually_gt_atTop (-r))).mono fun j hj => by
      dsimp at hj
      cash [ha j.1.1 j.1.2 j.2]

lemma witness_limit {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k)
    (same : ∃ q ∈ t, q.site = p.site)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∃ m, ∀ᶠ n in atTop,
      p.score < (A m n).row.score ∧ tapBill F (A m n) p ≤ b := by
  let f (i : ℕ × ℕ) k := p.profile k - (A i.1 i.2).profile k
  have zero := w.eventually fixed steep
  have at_fixed (k : F.M) : Tendsto (fun i => (i,k)) Limits (Limits ×ˢ 𝓝 k) :=
    tendsto_id.prodMk tendsto_const_nhds
  have price : ∀ᶠ i in Limits, tapBill F (A i.1 i.2) p ≤ b := by
    obtain ⟨q,hq,h⟩ := same
    refine upper_integral (f := f) hg g0 (fun i => (pair_cont p).sub (book_cont _))
      (C := p.score - q.score + 2) ?_ (zero.mono fun _ h => h.le) ?_ hb

    · refine Eventually.of_forall fun i k => ?_
      have e := fixed q hq i.1 i.2 k
      simp only [f,Pair.profile,h,slack] at e ⊢
      cash
    · exact point.mono fun k hk r hr => by
        have := (at_fixed k).eventually ((hk _ hr).eventually fixed steep)
        exact this
  have low := (at_fixed 0).eventually zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := eventually_prod_iff.mp (price.and low)
  obtain ⟨m,hm⟩ := h₂.exists
  refine ⟨m, h₄.mono fun n hn => ?_⟩
  obtain ⟨pr,lo⟩ := h₅ hm hn
  refine ⟨lt_of_lt_of_le (b := (A m n).profile 0) ?_ ?_, pr⟩
  · have : p.profile 0 < (A m n).profile 0 := sub_neg.mp lo
    rwa [Pair.profile,inner_zero_right,add_zero] at this
  · unfold Book.profile
    exact Finset.sup'_le _ _ fun _ h => by rw [Pair.profile,inner_zero_right,add_zero]; exact score_le h

end OAI.NumberTheory.RankCircuits.Virtual
