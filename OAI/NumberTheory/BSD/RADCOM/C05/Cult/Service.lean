/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.AppendingProof
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Dispatch
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Rig
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Terms
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Lanes
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Wheel

private theorem erase_step
    {b h r g : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hr : 0 < r) (grow : (b + h) * r ≤ b * (r * max (1 + h * g) 0))
    : r * max (1 + (-b) * g) 0 = 0 := by
  have p : 0 < max (1 + h * g) 0 :=
    pos_of_mul_pos_right (pos_of_mul_pos_right ((mul_pos (add_pos hb hh) hr).trans_le grow) hb.le)
      hr.le
  rw [max_eq_left ((lt_max_iff.mp p).resolve_right (lt_irrefl _)).le] at grow
  have : 1 + (-b) * g ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hr hh)).mp
    linarith only [grow]
  rw [max_eq_right this, mul_zero]

variable {T : Tower} {C : Sheet} {W : World T C}
variable [C.Tensor] [C.Length]
variable [C.Linear KB] [W.Good]
variable [C.Rectangle] [C.ProductLength] [C.Ranked]
variable {s : Finset ℕ} {A B : HMat ℕ} {c : Carrier C}

private theorem erase
    (w : Wheel) (he : w.e ∈ s)
    (ha : W.Valid s A) (e : B = A + w.gap) (hc : c.Valid W s)
    {b} (hb : 0 < b)
    (hp : ∀ i, 0 < ((c.lane i).X W s ∅ A).rk)
    (grow : ∀ i, (b + w.H) * ((c.lane i).X W s ∅ A).rk ≤ b * ((c.lane i).X W s ∅ B).rk)
    : c.full W s ∅ (A - b • w.axis) = ⊥ := by
  subst B
  rw [Carrier.full_apply, ← Cut.len_eq_zero, Ob.len_full, ← Carrier.stack_total, Stack.rk_total]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨g, pg⟩ := lane_profile (hc.lane i) ha (hp i) (QMat.rows_unitCol he)
  have h := grow i
  rw [pg w.H (ha.add (w.gap_valid he)) rfl] at h
  rw [Carrier.stack_part, sub_eq_add_neg, ← neg_smul,
    pg _ (ha.add ((w.axis_valid he).real_smul (-b))) rfl]
  exact erase_step hb w.H_pos (hp i) h

variable [T.Laws] [C.Biexact] [C.Compatible KB]

section
variable (w : Wheel) (he : w.e ∈ W.pool) (hne : w.e ∉ s) (ha : W.Valid s A)
include he hne ha

private theorem scale_len {u} (hu : Term W s c u) {t : ℝ} (ht : 0 < t)
    : len (u (insert w.e s) ∅ (A + t • w.axis)) = t * len (u s ∅ A) := by
  simpa [axis] using hu.spectator he hne ha Kinds.Pin.zero (show 0 < t + 0 by simpa)

private theorem scale_rk {l : Lane C} (hl : l.Valid W s) {t : ℝ} (ht : 0 < t)
    : (l.X W (insert w.e s) ∅ (A + t • w.axis)).rk = t * (l.X W s ∅ A).rk :=
  w.scale_len he hne ha hl.term ht

private theorem read_eq
    (hp : ∀ i, 0 < ((c.lane i).X W s ∅ A).rk)
    {b} (hb : 0 < b) (hd : b ≤ w.d)
    {U : Slots W c} (hu : Term W s c U.val)
    (k)
    : (w.read k U).val (insert w.e s) ∅ (A + b • w.axis)
      = U.val (insert w.e s) ∅ (A + b • w.axis) := by
  have above : W.Above s (insert w.e s) := ⟨
    by
      simpa only [World.Has, Finset.coe_insert, Set.insert_subset_iff] using
        And.intro he hu.valid.has,
    Finset.subset_insert _ _
  ⟩

  have m := Finset.mem_insert_self w.e s
  have v := (ha.mono above.sub).add ((w.axis_valid m).real_smul b)
  have e : A + (b + w.H) • w.axis = A + b • w.axis + w.gap := by rw [add_smul, gap, add_assoc]
  have e' : A + w.H • w.axis + b • w.axis = A + (b + w.H) • w.axis := by rw [e, gap, add_right_comm]
  have hu' := hu.mono above
  have pos := add_pos hb w.H_pos
  refine w.split m v e hb.le hd (w.erase m v e hu'.valid hb ?_ ?_) hu' e' ?_ k
  · intro i
    rw [w.scale_rk he hne ha (hu.valid.lane i) hb]
    exact mul_pos hb (hp i)
  · intro i
    rw [w.scale_rk he hne ha (hu.valid.lane i) hb, w.scale_rk he hne ha (hu.valid.lane i) pos,
      mul_left_comm]
  · rw [w.scale_len he hne ha hu pos, w.scale_len he hne ha hu hb, w.scale_len he hne ha hu w.H_pos,
      add_mul]

end

end Wheel

open Energy Orchard

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
variable [C.Tensor] [C.Length]
variable {F : Farm W G} {i : G.Tree W} {b : kindBlocks} {R : ℝ}

namespace Rig

variable {g : Rig F i b R} {c : Shot v b}
variable {U : G.Terms W}

/-- Synchronization statistic: mass in the send image. -/
def stat (g : Rig F i b R) (c : Shot v b) (U : G.Terms W) : ℝ :=
  (g.tgt c).mass g.s (g.w.send ⊤ ⊓ U).val

theorem lift (g : Rig F i b R) (hu : (G.orchard W).Fresh i U) : Term W g.s G.carrier U.val :=
  Term.mono hu g.above

theorem Reached.valid {X B} (h : g.Reached X B) (hx : 0 ≤ X) : W.Valid g.s B.A ∧ 0 < B.μ :=
  let v := Stage.To.valid h (F.weather_valid i hx)
  ⟨v.border.A, v.pos⟩

theorem Pair.tgt_pos (h : g.Pair c) : 0 < (g.tgt c).μ := (h.tgt.valid h.range.tgt.1).2

variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Biexact] [C.Compatible KB]

theorem fresh_send {j : G.Tree W} (ej : j.axes = g.s) (hu : (G.orchard W).Fresh i U)
    : (G.orchard W).Fresh j (g.w.send U) := by
  rw [G.fresh_iff, ej]
  exact g.w.term_send g.mem_s (g.lift hu)

theorem fresh_read {j : G.Tree W} (ej : j.axes = g.s) (hu : (G.orchard W).Fresh i U) (k)
    : (G.orchard W).Fresh j (g.w.read k U) := by
  rw [G.fresh_iff, ej]
  exact g.w.term_read g.mem_s k (g.lift hu)

variable [C.Ranked] [C.Rectangle] [C.ProductLength]

theorem Reached.w {X B} (h : g.Reached X B) (hx : 0 ≤ X) (a)
    : F.shift.w X a = B.mass g.s ((G.carrier.lane a).full W) :=
  (F.w_eq i hx a).trans <| ((F.lane i a).term.mass_stable F.ok.sub (F.weather_valid i hx) h).symm

namespace Pair

theorem zero (h : g.Pair c) :
    G.carrier.full W g.s ∅ ((g.src c).A - g.w.d • g.w.axis) = ⊥ := by
  have vs := h.src.valid h.range.src.1
  refine g.w.erase g.mem_s vs.1 h.width g.carrier g.w.d_pos ?_ ?_
  · intro a
    apply lane_pos vs.2
    rw [← h.src.w h.range.src.1]
    exact F.w_pos h.range.src a
  · intro a
    rw [show g.w.d + g.w.H = g.w.d * g.w.N by linarith only [g.w.d_mul], mul_assoc]
    apply mul_le_mul_of_nonneg_left _ g.w.d_pos.le
    apply (mul_le_mul_iff_right₀ h.tgt_pos).mp
    rw [← mul_assoc, mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc, ← lane_mass, ← lane_mass,
      ← h.src.w h.range.src.1, ← h.tgt.w h.range.tgt.1]
    exact h.range.test a

theorem send_mass (h : g.Pair c) (hu : (G.orchard W).Fresh i U)
    : (g.tgt c).mass g.s (g.w.send U).val = c.L * F.shift.r c.src i U := by
  rw [Border.mass, g.w.send_len g.mem_s (h.src.valid h.range.src.1).1 h.width g.carrier h.zero,
    ← mul_assoc, mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc]
  exact congrArg (c.L * ·)
    (Appending.mass_stable F.ok.sub (F.weather_valid i h.range.src.1) h.src hu)

theorem stat_top (h : g.Pair c) : g.stat c ⊤ = c.L * F.shift.r c.src i ⊤ := by
  rw [stat, inf_top_eq]
  exact h.send_mass (F.setup.fresh_top i)

theorem lower (h : g.Pair c) (hu : (G.orchard W).Fresh i U)
    : c.L * F.shift.r c.src i U ≤ g.stat c U := by
  rw [← h.send_mass hu, stat, Border.mass, Border.mass]
  refine mul_le_mul_of_nonneg_left (len_mono ?_) h.tgt_pos.le
  exact le_inf (g.w.mono (le_top (a := U)) _ _ _)
    (g.w.send_le g.mem_s (h.src.valid h.range.src.1).1 h.width (g.lift hu))

theorem upper (h : g.Pair c) (U : G.Terms W)
    : ∃ k, g.stat c U ≤ c.L * (g.src c).mass g.s (g.w.read k U).val := by
  obtain ⟨k, hk⟩ := g.w.read_len g.mem_s (h.src.valid h.range.src.1).1 h.width g.carrier h.zero U
  refine ⟨k, (mul_le_mul_of_nonneg_left hk h.tgt_pos.le).trans_eq ?_⟩
  rw [← mul_assoc, mul_comm _ (g.w.N : ℝ), h.ratio, mul_assoc, Border.mass]

end Pair

/-- Reading at a split center above the stage. -/
theorem read_split
    {j : G.Tree W} (le : i ≤ j) (ej : j.axes = g.s)
    {t} (hp : 0 < t) (hd : t ≤ g.w.d) (ea : j.border.A = i.border.A + t • g.w.axis)
    (hu : (G.orchard W).Fresh i U) (k)
    : (G.orchard W).r j (g.w.read k U) = (G.orchard W).r i U
      ∧ (G.orchard W).r j (U ⊓ g.w.read k U) = (G.orchard W).r i U := by
  have pos a : 0 < ((G.carrier.lane a).X W i.axes ∅ i.border.A).rk := by
    have p := F.w_pos F.zero_dom a
    rw [F.w_eq i le_rfl, F.weather_zero] at p
    exact lane_pos (F.stage i).pos p
  have e : (g.w.read k U).val j.axes ∅ j.border.A = U.val j.axes ∅ j.border.A := by
    rw [ej]
    rw [ea]
    exact g.w.read_eq g.pool g.fresh (F.stage i).border.A pos hp hd (U := U) hu k
  have stable := Appending.mass_stable F.ok.sub (F.stage i) (Grove.le_iff.mp le) hu
  let f := fun K : C.Cut => j.border.μ * len K
  exact ⟨(congrArg f e).trans stable, (congrArg f (inf_eq_left.mpr e.ge)).trans stable⟩

theorem sync (g : Rig F i b R) : F.shift.Sync R i g.stat where
  top h := (g.pair h).stat_top
  lower h := (g.pair h).lower
  target {c₀ c} a h₀ h ex eu eL := by
    obtain ⟨j, le, ej, m⟩ := g.target h₀.le h₀.lt a
    refine ⟨j, g.w.send ⊤, le, fresh_send ej (F.setup.fresh_top i), ?_⟩
    intro U _
    refine ⟨?_, (m c h.tgt.1 eu eL _).symm⟩
    rw [← F.r_zero, ← ex]
    exact (m c₀ h₀.tgt.1 (by simp [ex]) (by simp [ex]) _).symm
  source {c} a _ h pos lt eu eL {U} hu := by
    obtain ⟨j, le, ej, ⟨_, hp, hd, ea⟩, m⟩ := g.source h.src.1 pos lt eu eL
    obtain ⟨k, hk⟩ := (g.pair h).upper U
    obtain ⟨e₁, e₂⟩ := read_split le ej hp hd ea hu k
    exact ⟨j, g.w.read k U, le, fresh_read ej hu k, e₁, e₂, by rwa [m]⟩

theorem transport (F : Farm W G)
    : F.shift.Transport := by
  intro b u L _ lt i U hu
  obtain ⟨g⟩ := nonempty F i b ‖u‖
  obtain ⟨j, le, ej, m⟩ := g.target (u := u) le_rfl lt 0
  refine ⟨j, g.w.send U, le, fresh_send ej hu, ?_⟩
  intro c h eu eL
  have pair := g.pair ⟨h, by rw [eu]⟩
  simp only [m c h.tgt.1 (by simp [eu]) (by simp [eL])]
  refine ⟨by rw [pair.send_mass hu, eL], ?_⟩
  have sub := g.w.send_le g.mem_s (pair.src.valid pair.range.src.1).1 pair.width
    (U := U) (g.lift hu)
  exact congrArg (fun K => (g.tgt c).μ * len K) (inf_eq_right.mpr sub)

end Rig

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open Cult

/-- Construction of the shift and its comparison inequalities. -/
public theorem Grove.OK.good
    {T : Tower} [T.Laws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
    [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {v} {G : Grove C v} (h : G.OK W)
    : (G.orchard W).Good := by
  obtain ⟨F⟩ := Farm.nonempty h
  refine ⟨F.shift, F.setup, F.terms, F.lanes, Rig.transport F, ?_⟩
  intro R i b
  obtain ⟨g⟩ := Rig.nonempty F i b R
  exact ⟨g.stat, g.sync⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Post
