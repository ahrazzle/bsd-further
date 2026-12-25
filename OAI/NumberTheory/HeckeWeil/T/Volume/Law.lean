/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Transport
public import OAI.NumberTheory.HeckeWeil.T.Scored

/-!
# Volume at a fixed price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K R D : Type} [Field K] [Finite R] [Finite D]

open Gen

variable {C : Tariff K} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

lemma dist_cloud_lim (r : ℝ) (x : Plane) :
    Tendsto (fun J => dist (hub J) (cloud r x) - J) atTop (𝓝 0) := by
  have h : Tendsto (fun J => dist (hub J) (cloud r x) + J) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left dist_nonneg) tendsto_id
  refine ((tendsto_const_nhds (x := ‖r • x‖ ^ 2)).div_atTop h).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with J hJ
  have e : dist (hub J) (cloud r x) = Real.sqrt (J ^ 2 + ‖r • x‖ ^ 2) := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [hub, cloud]
  rw [div_eq_iff hJ.ne', mul_comm, ← sq_sub_sq, e, Real.sq_sqrt (by positivity),
    add_sub_cancel_left]

namespace Law

variable (L : Law Site C) (r : ℝ)

def net (g : Gen K R) (J : ℝ) := L.hubReal r g J - rent C R J

lemma net_ge (hg : g.Full) (J : ℝ) : L.vol r g ≤ L.net r g J :=
  L.price.net_ge r hg J

lemma net_lim (hg : g.Full) : Tendsto (L.net r g) atTop (𝓝 (L.vol r g)) :=
  L.price.net_lim r hg

lemma v_empty [IsEmpty R] (g : Gen K R) : L.vol r g = 0 := by
  simp only [vol, Price.vol, ite_eq_right (not_nonempty_iff.mpr ‹IsEmpty R›)]

lemma vol_wire (x : Plane) : L.vol r (wire K R x) = 0 := by
  refine tendsto_nhds_unique (L.net_lim r (full_wire ..)) ?_
  have h := (dist_cloud_lim r x).mul_const (Real.log (Nat.card R))
  rw [zero_mul] at h
  refine h.congr fun J => ?_
  simp only [net, hubReal, Price.hub_wire, rent]; ring

lemma vol_subsingleton [Subsingleton R] (g : Gen K R) (i : R) :
    L.vol r g = L.score (g.view.map (cloud r)) g.s (g.T i) := by
  have : Nonempty R := ⟨i⟩
  unfold vol score
  rw [Price.vol, ite_eq_left this]
  change limUnder _ (L.price.net r g) = _
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun J => ?_)
  rw [Price.net, L.price.hub_subsingleton r g i]; simp [rent]

lemma v_transfer (j : Gen K D) (e : D ≃ R)
    (he : ∀ (P : Price Site C) J, P.band r g (hub J) 0 = P.band r j (hub J) 0) :
    L.vol r g = L.vol r j := by
  unfold vol
  simp only [Price.vol, Price.hub_band, he, Nat.card_congr e, e.nonempty_congr]

lemma vol_iso {e} (he : Iso g h e) : L.vol r g = L.vol r h :=
  L.v_transfer r _ (.refl R) fun P _ => P.band_iso r he ..

lemma vol_rows (g : Gen K R) (e : D ≃ R) : L.vol r (g.rows e) = L.vol r g :=
  L.v_transfer r _ e.symm fun P _ => P.band_rows r g e _ 0

/-- Any row map costs zero for the trivial valuation. -/
private lemma band_left [Fintype R] (P : Price Site (Tariff.cold K))
    (g : Gen K R) (A : Matrix R R K) (J : ℝ) :
    P.band r (g.left A) (hub J) 0 ≤ P.band r g (hub J) 0 := by
  have turn (h : Gen K R) : P.band r h (hub J) 0 =
      P.score ((h.view.map (cloud r)).prod (View.atom (hub J) R))
        (pairScore h.s (0 : R → ℝ)) (fun i => h.T i.2 i.1) :=
    P.sc_iso (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => add_comm ..) (fun _ => rfl)
  rw [turn, turn]
  refine (P.sc_slot (sep_map g.sep (cloud r)) (g.hs.map (cloud r)) (Ctx.slotScore (hub J) (0 : R → ℝ))
    (Ctx.slotScore (hub J) (0 : R → ℝ)) (IsLocal.atom (hub J) A)
    (T := fun i => g.T i.2 i.1) (U := fun i => (g.left A).T i.2 i.1)
    (fun _ _ => (mv_apply ..).symm)).trans (add_le_of_nonpos_right ?_)
  rw [← Tariff.feeOp_eq]
  exact Tariff.cold_feeOp_nonpos _

lemma vol_left [Fintype R] [DecidableEq R] (L : Law Site (Tariff.cold K))
    (r : ℝ) (g : Gen K R) {A : Matrix R R K} (ha : A.det ≠ 0) :
    L.vol r (g.left A) = L.vol r g := by
  refine L.v_transfer r _ (.refl R) fun P J => le_antisymm (band_left r P g A J) ?_
  have e : (g.left A).left A⁻¹ = g := by
    have eq : A⁻¹ * (A * g.T) = g.T := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mul]
    exact congrArg (fun M => ({g with T := M} : Gen K R)) eq
  simpa only [e] using band_left r P (g.left A) A⁻¹ J

lemma vol_shift [Nonempty R] (hg : g.Full) (c : ℝ) :
    L.vol r (g.shift c) = L.vol r g + c := by
  refine tendsto_nhds_unique (L.net_lim r (hg.shift c))
    (((L.net_lim r hg).add_const c).congr fun J => ?_)
  simp only [net, hubReal, Price.hub_shift r _ hg.tensor_ne_zero]; ring

lemma vol_prod [Nonempty R] [Nonempty D]
    {h : Gen K D} (hg : g.Full) (hh : h.Full) :
    L.vol r (g.prod h) = L.vol r g + L.vol r h := by
  refine tendsto_nhds_unique (L.net_lim r (hg.prod hh))
    (((L.net_lim r hg).add (L.net_lim r hh)).congr fun J => ?_)
  simp only [net, hubReal, Price.hub_product r _ hg.tensor_ne_zero hh.tensor_ne_zero, rent]
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

lemma v_bound [Nonempty R] (hg : g.Full) (hh : h.Full)
    (p : ∀ (P : Price Site C) J, P.hubPrice r g J ≤ P.hubPrice r h J + ↑c) :
    L.vol r g ≤ L.vol r h + c := by
  refine le_of_tendsto_of_tendsto' (L.net_lim r hg) ((L.net_lim r hh).add_const c) fun J => ?_
  have hp := p L.price J
  rw [← L.price.hub_coe r hg.tensor_ne_zero, ← L.price.hub_coe r hh.tensor_ne_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at hp
  unfold net hubReal; linarith

lemma vol_gets {r} [Nonempty R] (p : Gets C r s c g h) (hg : g.Full) :
    L.vol r g ≤ L.vol r h + c :=
  L.v_bound r hg (p.k_full hg ⟨L.price⟩) (fun P => p.k_hub P)

lemma v_mono (hg : g.Full) (hh : h.Full)
    (p : ∀ (P : Price Site C) J, P.hubPrice r g J ≤ P.hubPrice r h J) :
    L.vol r g ≤ L.vol r h := by
  cases isEmpty_or_nonempty R
  · rw [v_empty, v_empty]
  simpa using L.v_bound r (c := 0) hg hh (fun P J => by simpa using p P J)

lemma vol_face (hg : g.Full) {U : Matrix R g.X K} (hu : (g.set U).Full)
    (a : R → ℝ) {b} (hb : g.view.Score b)
    (nn : ∀ i x, g.T i x ≠ 0 → a i ≤ b x)
    (face : ∀ i x, U i x = if a i = b x then g.T i x else 0) :
    L.vol r (g.set U) ≤ L.vol r g := by
  refine L.v_mono r hu hg fun P J => ?_
  have hw : (g.place r (hub J)).Score (fun i => b i.2 - a i.1) := by
    simp only [sub_eq_add_neg]
    exact .add ((hb.map _).comap Prod.snd (fun _ _ _ h => h.2))
      (.site (hub J) (fun _ _ e => congrArg (fun i => -a i) (e.1 rfl)))
  refine P.sc_face (Ctx.sc_place g r _) hw (T := g.tensor)
    (fun i hi => sub_nonneg.mpr (nn _ _ hi)) (U := (g.set U).tensor) ?_
  rintro ⟨i, x⟩
  simp only [tensor, Gen.set, face, sub_eq_zero, eq_comm]

end Law

end OAI.NumberTheory.HeckeWeil.T
