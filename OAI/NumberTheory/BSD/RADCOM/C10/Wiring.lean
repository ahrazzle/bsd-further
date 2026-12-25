/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Spine
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Assemble
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.FinalLens
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Projection
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Proof
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Provider
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Response
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Beta
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.TraceStep
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Rich
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Joint
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RoomLinear
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
import OAI.NumberTheory.BSD.RADCOM.C11.Assembly.Catalyst
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Send
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterProof

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Filter C11 Variation

private theorem record
    [MRP.RecordLaws] [MRP.RecordEstimate] [MRP.RecordSelection]
    (C N : Sheet) [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength] [C.Linear KB] [C.Compatible KB] [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact]
    [N.Length] [N.Complete] [N.ProductLength] [N.Linear KB] [N.Compatible KB] [C.Catalytic]
    (hp : HasPerm N) (hg : GridRich N)
    (β : Beta) (G : Guard C) (h : ∀ ε > 0, StageA.Request C N β ε G)
    : ∃ A : ℕ → StageA C, StageA.ValidSeq β atTop A ∧ ∀ n, G.Holds (A n).raw := by
  obtain ⟨K, γ, hK, hγ, hget⟩ := StageA.exists_stage C N hp hg
  obtain ⟨ε, _, hε, hsmall⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A grow val gd using fun n => hget (hε n) (h _ (hε n)) n
  exact ⟨
    A,
    ⟨tendsto_atTop_mono grow tendsto_id, K, γ, ε, hK, hγ, hsmall, fun n => ⟨(hε n).le, val n⟩⟩,
    gd
  ⟩

public theorem spine
    [UPTheory] [TensorPressureTheory]
    [Coh.Limit.Theory.{0}]
    [Coh.Limit.FlattenTheory.{0, 0, 0}]
    [Coh.Limit.Theory.{1}] [Coh.Limit.FlattenTheory.{1, 0, 1}]
    (matcher : Matcher)
    [MRP.RecordLaws] [MRP.RecordEstimate] [MRP.RecordSelection]
    [GridRich.Service.{0}]
    : Spine := by
  constructor
  intro W V _ _ _ _ _ hp Uj _ J _ δ _ _ G _ a r _ _

  have := Room.limitLaw r
  have := r.limit.fullScale
  have sites := Isle.provideSites r.limit

  -- Choose one joint system for the lens and all finite programs, then close the batches.
  obtain ⟨ι, U, _, D, _, _, L, _, _, M, Φ, _, _, _, _, _, ext, hext, hall⟩ :=
    show r.limit.ProvidesSlots δ.toStrong r.Φ from by
      obtain ⟨D, hd, ld, L, sL, lL⟩ := exists_joint_exp NW.ul V KB
      obtain ⟨o⟩ := exists_outer δ.toStrong L
      obtain ⟨N⟩ := (inferInstance : Nonempty (Rig δ.toStrong L r.Φ))
      have := r.moments
      have := r.rawPress
      obtain ⟨K, ⟨ν⟩⟩ := Coh.Limit.FlattenTheory.exists_flatten fubiniOn.inj_prod
        (fun _ => W) (fun _ => J) L
      obtain ⟨lens⟩ := Exposure.lens (r := r) (o := o) N ν
      refine Close.closeBatches (N := N) (s := r.limit) lens.exterior ?_
      intro Ω g
      obtain ⟨cam⟩ := lens.camera g
      exact cam.batch
  let gd := M.worldGuard r.limit.beta

  have hreq : ∀ ε > 0, StageA.Request D.G r.limit.N r.limit.beta ε gd := by
    intro ε hε
    let b := (r.limit.a : ℝ) / 55
    have hb : 0 < b := div_pos (by exact_mod_cast r.limit.pos) (by norm_num)
    obtain ⟨d, hd, err⟩ := sites (min (ε * b ^ 2 / 2 ^ 18) ((ε * b) ^ 2)) (by positivity)
    obtain ⟨S, E, u, slots, nat, run, seat, ready⟩ := hall d.r
    let eng : Engine := {
      ι, U, W, V, D, F := δ.toStrong, L, G, N := r.limit.N,
      Φ, ext, S, r := u, external := hext, law := slots, seated := seat }
    have gate : S.Gateway r.limit.beta gd :=
      @Engine.gateway _ eng (inferInstanceAs δ.toMap.Here) (inferInstanceAs (D.Linear KB))
        (inferInstanceAs (r.limit.N.Linear KB)) (inferInstanceAs (Φ.Linear KB)) r.Φ
        (inferInstanceAs r.Φ.Optimal) M ready _
    let g : Gallery Φ := ⟨d, S, E, hd, slots, nat, run, gate.split⟩
    have low : b ≤ d.P.off := hd.off
    have off := hb.trans_le low
    refine ⟨Φ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g.backdrop, d.P, Real.sqrt (2 * d.budget), d.P.err,
      g.good, off, ?_, Real.sqrt_nonneg _, hd.laws.err_nonneg, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm _ d.P.err, ← le_div_iff₀ (by positivity)]
      rw [err]
      exact min_le_of_left_le (by gcongr)
    · rw [div_le_iff₀ off, Real.sqrt_le_iff]
      rw [err]
      exact ⟨by positivity, min_le_of_right_le (by gcongr)⟩
    · intro J Λ _ _ _ _ _ _ r _ A hA
      exact hA.response gate matcher off

  have := L.catalytic δ.toMap
  have hp' : HasPerm r.limit.N := hp.send (UP.diag NW.ul W.N).scaleLen_one one_pos
  have hg : GridRich r.limit.N :=
    GridRich.Service.rich NW.ul W.N (by
      obtain ⟨X, h⟩ := W.N.exists_rk_eq (r := 1 / 2) (by norm_num)
      exact ⟨X, by rw [h]; norm_num⟩)
  obtain ⟨A, valid, grd⟩ := record _ _ hp' hg _ _ hreq

  exact ⟨
    ι,
    U,
    inferInstance,
    D,
    inferInstance,
    inferInstance,
    L,
    inferInstance,
    inferInstance,
    M,
    r.limit.beta,
    A,
    rfl,
    valid,
    grd
  ⟩

end OAI.NumberTheory.BSD.RADCOM.C10
