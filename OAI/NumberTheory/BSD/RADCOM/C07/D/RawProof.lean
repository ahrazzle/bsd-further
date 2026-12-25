/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Raw
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Unfreeze
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C07.D.Cal
import OAI.NumberTheory.BSD.RADCOM.C07.D.Loop
import OAI.NumberTheory.BSD.RADCOM.C07.D.Read
import OAI.NumberTheory.BSD.RADCOM.C07.D.Realize
import OAI.NumberTheory.BSD.RADCOM.C07.D.Schedule
import OAI.NumberTheory.BSD.RADCOM.C07.D.Relabel
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Raw masks: separator and assembly

Using the permanent rig, take the epoch-zero readout for the raw
quaternionic markers. The calibrated norm statement and cheap cells
supply separation. After gauge adjustment the turn variable is still
encoded by integral masks, so we retain separation then as well.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open MeasureTheory Set
open scoped Quaternion

variable
  {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {r : Rig T W P}

private theorem raw
    [SeparatorThm]
    (hb : r.Built)
    {f} (hr : r.Reads f) (hc : r.Calibrated (f 0))
    {A : HMat ℕ} (ha : A.DP (r.y 0))
    : ((r.phase 0 (f 0) .clamp).phase A).Raw := by
  let F := (r.phase 0 (f 0) .clamp).phase A
  let i := Ink.clamp
  have v : F.Valid := (hr.masks ..).phase ha
  have unit (B w) : ∀ᵐ x ∂(r.cell 0 A B w).law, (i.g x.1 : ℍ) = x.1.2 := by
    rw [← show (f 0).view B = (r.cell 0 A B w).law from hr.agrees ha B w]
    exact (hc.unit B).mono fun _ h => Ink.clamp_eq h
  constructor
  · apply SeparatorThm.separates v
    intro M hM ℓ hℓ hℓ'
    obtain ⟨K, cheap⟩ := r.furnished.cheap M hM ℓ hℓ hℓ'
    refine ⟨K, fun B he hh => ?_⟩
    have b := hb.cell ha B B.mass
    refine ⟨
      _,
      i.label,
      fun _ => 1,
      ⟨
        r.furnished.good b,
        rfl,
        rfl,
        fun _ => rfl,
        i.measurable_label,
        measurable_const,
        (unit B B.mass).mono ?_,
        fun _ => rfl,
        ?_
      ⟩,
      cheap he hh rfl rfl b
    ⟩
    · intro x hx
      exact ⟨rfl, hx.trans (one_mul _).symm, norm_one⟩
    · intro E _
      change W.Integral _ _ (F.proj B B.mass ((fun _ => 1) ⁻¹' E))
      have h := W.integral_id (v.rf.bundle_S B B.mass)
      by_cases he1 : 1 ∈ E
      · rw [show (fun _ : Z ⊤ => 1) ⁻¹' E = univ by ext; simp [he1], v.proj_univ]
        exact h
      · rw [show (fun _ : Z ⊤ => 1) ⁻¹' E = univᶜ by ext; simp [he1],
          v.proj_compl _ _ MeasurableSet.univ, v.proj_univ]
        exact h.sub h
  · intro G s ht
    apply SeparatorThm.separates (v.relabel _)
    intro M hM ℓ hℓ hℓ'
    obtain ⟨K, cheap⟩ := r.furnished.cheap M hM ℓ hℓ hℓ'
    refine ⟨K, fun B he hh => ?_⟩
    have b := hb.cell ha B B.mass
    refine ⟨
      _,
      s.map ∘ i.label,
      fun z => s.r (i.g z),
      ⟨
        r.furnished.good b,
        rfl,
        rfl,
        fun _ => rfl,
        s.measurable_map.comp i.measurable_label,
        measurable_subtype_coe.comp (s.measurable.comp i.measurable_g),
        (unit B B.mass).mono ?_,
        fun _ => rfl,
        ?_
      ⟩,
      cheap he hh rfl rfl b
    ⟩
    · intro x hx
      exact ⟨rfl, congrArg (fun q : ℍ => (s.r (i.g x.1) : ℍ) * q) hx, by simp⟩
    · intro E hE
      obtain ⟨_, hf, eq⟩ := ht _ (hE.preimage measurable_subtype_coe)
      have h := v.rf.bundle_S B B.mass
      exact W.integral h h (hf.on _) (eq B B.mass)

public theorem rawThm [BatchService] [C06.Transfer.Unfreeze] [PacketRF.VMarkSeed]
    [WallDetTheory] [PhaseV.MaskTheory] [Pen.Laws] [Eul.GramTheory]
    [SeparatorThm] : C07.RawThm where
  raw h _ hy := by
    obtain ⟨r, rfl, rfl, rfl⟩ := supply h hy
    have hb := built r
    obtain ⟨f, hr⟩ := readout hb
    have hc := Setup.calibrated hb hr
    exact ⟨
      r.phase 0 (f 0) .clamp,
      ⟨(r.armed 0).toStrong, hr.masks .., hc.calibration, fun _ ha => commutes hb hr ha _⟩,
      fun _ => raw hb hr hc
    ⟩

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
