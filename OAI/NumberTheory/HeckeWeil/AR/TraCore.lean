/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Ultra
public import OAI.NumberTheory.HeckeWeil.AR.Flow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology

namespace Tra

variable {X : Type*} [Cat X]

/-- A curve on a tail, continued toward D with asymptotically no error. -/
def Good (D : Tits X) (p : ℝ → X) : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ≥ s, dist (flow D (p s) (t - s)) (p t) < ε

def sky : Ultrafilter ℝ := Ultrafilter.of atTop

lemma sky_le : (sky : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

instance : UL.Free sky := ⟨_, tendsto_nat_floor_atTop.mono_left sky_le⟩

abbrev Ambient (D : Tits X) := UL sky D.path

def carrier (D : Tits X) : Set (Ambient D) := {x | ∃ p, Good D p ∧ UL.Lim p x}

lemma good_ray (D : Tits X) : Good D D := fun ε hε =>
  (eventually_ge_atTop 0).mono fun s hs t ht => by
    rw [flow_apply D hs (sub_nonneg.mpr ht), add_sub_cancel, dist_self]
    exact hε

instance (D : Tits X) : Region.Pointed (carrier D) := ⟨⟨_, good_ray D, UL.lim_zero⟩⟩

variable {D : Tits X} {p q : ℝ → X}

lemma Good.approx (h : ∀ ε > 0, ∃ q, Good D q ∧ ∀ᶠ t in atTop, dist (q t) (p t) < ε) :
    Good D p := by
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨q, hq, hp⟩ := h _ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop T, hq _ hδ] with s hs hq'
  intro t ht
  refine (dist_triangle4 _ (flow D (q s) (t - s)) (q t) _).trans_lt ?_
  have k := dist_flow_le D (p s) (q s) (t - s)
  rw [dist_comm (p s)] at k
  linarith [hT s hs, hT t (hs.trans ht), hq' t ht]

lemma Good.congr (hp : Good D p)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Good D q :=
  .approx fun _ hε => ⟨_, hp, h.eventually_lt_const hε⟩

lemma Good.rel (hp : Good D p) (hq : Good D q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ≥ s, dist (p t) (q t) ≤ dist (p s) (q s) + ε := by
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε)] with s hps hqs
  intro t ht
  refine (dist_triangle4 _ (flow D (p s) (t - s)) (flow D (q s) (t - s)) _).trans ?_
  rw [dist_comm (p t)]
  linarith [hps t ht, hqs t ht, dist_flow_le D (p s) (q s) (t - s)]

lemma Good.near (hp : Good D p) : UL.Near sky p D.path := by
  obtain ⟨s, hs⟩ := (hp.rel (good_ray D) zero_lt_one).exists
  exact ⟨_, sky_le ((eventually_ge_atTop s).mono hs)⟩

lemma tendsto_final_dist (hp : Good D p) (hq : Good D q) {c : ℝ}
    (hc : Tendsto (fun t => dist (p t) (q t)) sky (𝓝 c)) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hp.rel hq (half_pos (sub_pos.mpr hb))] with s hs
    have k := le_of_tendsto hc (show ∀ᶠ t in (sky : Filter ℝ),
      dist (p t) (q t) ≤ dist (p s) (q s) + (c - b) / 2 from
      sky_le ((eventually_ge_atTop s).mono hs))
    linarith
  · intro b hb
    obtain ⟨s, hs, hs'⟩ := (((hp.rel hq (half_pos (sub_pos.mpr hb))).filter_mono sky_le).and
      (hc.eventually_lt_const (show c < b - (b - c) / 2 by linarith))).exists
    exact (eventually_ge_atTop s).mono fun t ht => (hs t ht).trans_lt (by linarith)

/-- The carrier is complete because a diagonal of good paths is again good. -/
lemma isClosed_carrier (D : Tits X) : IsClosed (carrier D) := by
  apply IsComplete.isClosed
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro q hq
  choose p hp hlim using fun j => (q j).property
  have hq' : CauchySeq (fun j => (q j).val) :=
    Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := q)).mp hq)
  obtain ⟨d, _, _, hd⟩ := UL.cauchy_representatives ⟨_, tendsto_nat_floor_atTop (α := ℝ)⟩ hq'
    (fun j k => tendsto_final_dist (hp j) (hp k) ((hlim j).dist (hlim k)))
    (fun _ => Eventually.of_forall fun _ => trivial)
  let p' := fun i => p (d i) i
  have hP : Good D p' := Good.approx fun ε hε => by
    obtain ⟨N, hN⟩ := hd ε hε
    exact ⟨_, hp N, hN N le_rfl⟩
  obtain ⟨a, ha⟩ := hP.near.lim
  exact ⟨⟨a, p', hP, ha⟩, tendsto_subtype_rng.mpr <|
    UL.tendsto_of_representative_approx (fun j => (hlim j).dist ha)
      (fun ε hε => (hd ε hε).imp fun _ hN j hj => (hN j hj).filter_mono sky_le)⟩

open scoped unitInterval

/-- For all sufficiently large s, take all later times t ≥ s. -/
private def tail : Filter (ℝ × ℝ) :=
  atTop.bind fun s => (𝓟 (Set.Ici s)).map (Prod.mk s)

private lemma event_tail {P : ℝ × ℝ → Prop} :
    (∀ᶠ r in tail, P r) ↔ (∀ᶠ s in atTop, ∀ t ≥ s, P (s, t)) := Iff.rfl

private lemma fst_tail : Tendsto Prod.fst tail atTop := fun _ h =>
  event_tail.mpr (Eventually.mono h fun _ hs _ _ => hs)

private lemma snd_tail : Tendsto Prod.snd tail atTop :=
  tendsto_atTop_mono' _ (event_tail.mpr (.of_forall fun _ _ h => h)) fst_tail

private lemma good_iff :
    Good D p ↔ Tendsto (fun r : ℝ × ℝ => dist (flow D (p r.1) (r.2 - r.1)) (p r.2))
      tail (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, event_tail]
  rfl

/-- Closure principle: a Lipschitz binary operation whose flow compatibility
error is controlled by the distance contraction slack preserves good paths.
Indeed that slack tends to zero since the distances converge. -/
lemma Good.combo (hp : Good D p) (hq : Good D q)
    (f : X → X → X)
    (h : ∀ x y z w, dist (f x y) (f z w) ≤ dist x z + dist y w)
    (hh : ∀ x y t, dist (flow D (f x y) t) (f (flow D x t) (flow D y t)) ^ 2 ≤
      dist x y ^ 2 - dist (flow D x t) (flow D y t) ^ 2) :
    Good D (fun t => f (p t) (q t)) := by
  obtain ⟨a, ha⟩ := hp.near.lim
  obtain ⟨b, hb⟩ := hq.near.lim
  have hd := tendsto_final_dist hp hq (ha.dist hb)
  let g (r : ℝ × ℝ) x := flow D x (r.2 - r.1)
  have err := (good_iff.mp hp).add (good_iff.mp hq)
  rw [zero_add] at err
  -- Moving both endpoints by vanishing errors preserves the limiting distance.
  have moved : Tendsto (fun r => dist (g r (p r.1)) (g r (q r.1))) tail (𝓝 (dist a b)) := by
    apply (hd.comp snd_tail).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) err
    rw [dist_comm]
    exact dist_dist_dist_le ..
  have bound := ((((hd.comp fst_tail).pow 2).sub (moved.pow 2)).sqrt).add err
  rw [sub_self, Real.sqrt_zero, zero_add] at bound
  apply good_iff.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) bound
  exact (dist_triangle _ (f (g r (p r.1)) (g r (q r.1))) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le (hh ..)) (h ..))

lemma Good.chord (hp : Good D p) (hq : Good D q) (u : I) :
    Good D (fun t => chord (p t) (q t) u) :=
  hp.combo hq (fun x y => AR.chord x y u) (fun x y z w => dist_chord_le_add u x z y w)
    fun x y t => chord_map_slack (fun z => flow D z t) (fun _ _ => dist_flow_le ..) x y u

instance : Region.Geo (carrier D) where
  closed := isClosed_carrier _
  convex := by
    rintro a ⟨p, hp, hp'⟩ b ⟨q, hq, hq'⟩ u
    exact ⟨_, hp.chord hq u, hp'.chord hq' tendsto_const_nhds⟩

end Tra

/-- Transverse CAT space in direction D. -/
def Tra {X : Type*} [Cat X] (D : Tits X) := Region (Tra.carrier D)

namespace Tra

open scoped unitInterval

variable {X : Type*} [Cat X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

instance : Cat (Tra D) := inferInstanceAs (Cat (Region (carrier D)))

def ambient (a : Tra D) : Ambient D := Region.val a

lemma ambient_isometry : Isometry (ambient (D := D)) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- Path represents given point. -/
structure Lim (p : ℝ → X) (a : Tra D) : Prop where
  good : Good D p
  ultra : UL.Lim p a.ambient

lemma exists_lim (a : Tra D) : ∃ p, Lim p a := by
  obtain ⟨_, hp, hp'⟩ := Region.mem a
  exact ⟨_, hp, hp'⟩

def rep (a : Tra D) : ℝ → X := a.exists_lim.choose
lemma lim_rep (a : Tra D) : Lim a.rep a := a.exists_lim.choose_spec

lemma Good.lim (hp : Good D p) : ∃ a : Tra D, Lim p a := by
  obtain ⟨a, ha⟩ := hp.near.lim
  exact ⟨⟨a, _, hp, ha⟩, hp, ha⟩

lemma lim_zero : Lim D (0 : Tra D) := ⟨good_ray D, UL.lim_zero⟩

lemma Lim.unique (hp : Lim p a) (hq : Lim p b) : a = b :=
  ambient_isometry.injective (hp.ultra.unique hq.ultra)

lemma Lim.congr_dist (hp : Lim p a)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Lim q a :=
  ⟨hp.good.congr h, hp.ultra.congr_dist (h.mono_left sky_le)⟩

lemma Lim.congr (hp : Lim p a) (h : ∀ᶠ t in atTop, p t = q t) : Lim q a :=
  hp.congr_dist (tendsto_const_nhds.congr' (h.mono fun _ ht => (dist_eq_zero.mpr ht).symm))

lemma Lim.eq (hp : Lim p a) (hq : Lim q b) (h : ∀ t, p t = q t) : a = b :=
  (hp.congr (.of_forall h)).unique hq

lemma Lim.dist (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 (dist a b)) :=
  tendsto_final_dist hp.good hq.good (hp.ultra.dist hq.ultra)

lemma Lim.size (hp : Lim p a) :
    Tendsto (fun t => Dist.dist (p t) (D t)) atTop (𝓝 (size a)) :=
  hp.dist lim_zero

/-- Point represented by path p (if good). -/
def point (D : Tits X) (p : ℝ → X) : Tra D := by
  classical
  exact if h : Good D p then h.lim.choose else 0

lemma Good.lim_point (hp : Good D p) : Lim p (point D p) := by
  unfold point
  rw [dite_eq_left hp]
  exact hp.lim.choose_spec

lemma Lim.dist_zero (hp : Lim p a) (hq : Lim q a) :
    Tendsto (fun t => Dist.dist (p t) (q t)) atTop (𝓝 0) := by simpa using hp.dist hq

lemma Lim.chord (hp : Lim p a) (hq : Lim q b) (u : I) :
    Lim (fun t => chord (p t) (q t) u) (chord a b u) :=
  ⟨hp.good.chord hq.good u, by
    rw [ambient_isometry.map_chord]
    exact hp.ultra.chord hq.ultra tendsto_const_nhds⟩

lemma Lim.approx (h : ∀ ε > 0, ∃ q b, Lim q b ∧ Dist.dist b a < ε ∧
    ∀ᶠ t in atTop, Dist.dist (q t) (p t) < ε) : Lim p a := by
  apply a.lim_rep.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, b, hq, hb, hp⟩ := h _ (half_pos hε)
  filter_upwards [(hq.dist a.lim_rep).eventually_lt_const hb, hp] with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle_left ..).trans_lt (by simpa using add_lt_add ht ht')

end Tra

end OAI.NumberTheory.HeckeWeil.AR
