/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EndpointCone
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic

/-!
# Vector relaxation restricted from all cuts to cuts of an object
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Endpoints
open Filter Set Deg
variable {ι : Type*} [Small.{1} ι] [UPTheory] {u : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} [D.Length] [D.Complete]
variable {F : (UP u C).Map D} [F.PP] [F.LengthPreserving] {m : F.UPLink}
variable {x : ∀ i, (C i).Ob} {X : D.Ob} (h : m.Endpoints x X)
variable {V : Type*} [TopologicalSpace V] {d : ∀ i, Deg (C i).Cut V} {c : Deg D.Cut V}
include h

theorem realizable_rankCone (A)
    : realizable u h.rankCone.Rep (fun i => (d i).comap Subtype.val) A
      = realizable u m.Cut d A.val := by
  ext s
  constructor
  · rintro ⟨a, ha, ev, lim⟩
    exact ⟨_, h.rep_iff.mp ha, ev, lim⟩
  · rintro ⟨xs, hr, ev, lim⟩
    obtain ⟨a, e, ha⟩ := h.lift_rep hr
    exact ⟨
      a,
      ha,
      (ev.and e).mono fun i hi => show (d i).Reg _ from hi.2 ▸ hi.1,
      lim.congr' (e.mono fun i hi => congrArg (d i).deg hi)
    ⟩

theorem recover_iff {a A}
    : Recover u h.rankCone.Rep (fun i => (d i).comap Subtype.val) (c.comap Subtype.val) a A
      ↔ Recover u m.Cut d c (fun i => (a i).val) A.val := ⟨
  fun ha => ⟨h.rep_iff.mp ha.rep, ha.reg, ha.ev, ha.lim⟩,
  fun ha => ⟨h.rep_iff.mpr ha.rep, ha.reg, ha.ev, ha.lim⟩
⟩

variable [PartialOrder V]

theorem vRelax_rankCone (hc : VRelax u m.Cut d c)
    : VRelax u h.rankCone.Rep (fun i => (d i).comap Subtype.val) (c.comap Subtype.val) := by
  refine vRelax_iff.mpr fun A => ?_
  rw [h.realizable_rankCone]
  exact vRelax_iff.mp hc A.val

theorem vRelax_relax
    [Nonempty V] {C'} (hc : VRelax u h.rankCone.Rep (fun i => (d i).comap Subtype.val) C')
    : VRelax u m.Cut d (relax u m.Cut d) := by
  refine Deg.vRelax_relax fun y hy => ?_
  have le : y ≤ X.full := by
    obtain ⟨_, _, hr, _, _⟩ := hy
    exact h.le_full hr
  have t := vRelax_iff.mp hc ⟨y, le⟩
  rw [h.realizable_rankCone] at t
  exact ⟨_, t.2 (t.1.mpr hy)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Endpoints
