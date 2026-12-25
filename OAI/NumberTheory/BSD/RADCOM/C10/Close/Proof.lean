/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Provides
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Batch
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Limit
import OAI.NumberTheory.BSD.RADCOM.C10.Close.Seal
import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Portfolio
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Tower
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Harness
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Limit
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Platen
import OAI.NumberTheory.BSD.RADCOM.C11.World.Flat
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Joint
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet Diag Filter Topology

namespace Close

section
variable
  [UPTheory]
  {κ : Type} {U : Ultrafilter κ} {I : Type 1} {A : Ultrafilter (I × ℕ)} {W V D E : Coh}
  [W.Here] [V.Here] [D.Here] [E.Here]
  {F : W.Strong V} {L : Joint U V D} {K : Joint A D E}
  {L' : Joint (fubiniOn A (fun _ => U) Prod.mk) V E} {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
  {Ψ : s.N.Map E.G} [Ψ.PP] [Ψ.Sym]
  {ext : Φ.Link → Pack F L} {ext' : Ψ.Link → Pack F L'} {t : Harness Φ K.g Ψ}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) K L'}

variable
  [Preorder I] {G : QGroup} {ρ : CoreAction W G} {N : Rig F L ρ} {Ω : Samples} {p : Portfolio s Ω I}

variable
  [FreeUl A] [FreeUl U] [FreeUl (fubiniOn A (fun _ => U) Prod.mk)]

variable [s.Law] {N' : Rig F L' ρ}

theorem exists_cover
    (a : Cursor A) (ht : Wired ext ext' t ν) (hN : Rig.Flat ν (fun _ => N) N') (hp : p.Law)
    (B : Schedule ext N p)
    : ∃ R : Cover G p ext', R.Good ∧ R.r.Ready N' := by
  have law (q) : (B.row q).Law ext N := (B.batch _).law _
  have hlim : Tendsto (fun q => (B.row q).M.rk) A (𝓝 1) := by
    rw [show (fun q => (B.row q).M.rk) = fun _ => 1 from funext fun q => (law q).rk]
    exact tendsto_const_nhds
  let m := K.g.upLink (UP.Fits.of_tendsto hlim)
  have hm : m.tgt.rk = 1 := tendsto_nhds_unique m.rk hlim
  obtain ⟨r, hv, hr⟩ :=
    Realize.exists_flat ν
      (fun q => (B.row q).r)
      m (.of_forall fun q => (law q).valid)
      fun c =>
        .of_neutral (.of_forall fun q => (law q).neutral _)
          ⟨1, .of_forall fun q => le_of_eq (by rw [Coh.r, ((law q).valid.form _).2, (law q).rk])⟩
  obtain ⟨rec', hco, htr⟩ :=
    Portfolio.intoRecord hp t m a.advance (fun q => (B.row q).eval) (fun q => (law q).natural)
  refine ⟨⟨m.tgt, r, rec'⟩, ?_, hr.ready hN hv.blank (.of_forall fun q => (law q).ready)⟩
  refine Cover.good (ν := ν) a hp ht.law _ hco hv hm ?_ ?_ (B := B) ?_
  · -- H zero
    exact ((hr.H 0).congr (.of_forall fun q => (law q).H_zero) (.refl _)).unique hr.blank
  · intro c
    let l : K.BLink := ⟨_, _, _, hr.obj c⟩
    exact l.neutral (.of_forall fun q => (law q).neutral _)
  · intro C _ _ y
    obtain ⟨w, hw⟩ := t.total y
    refine ⟨
      w,
      (Finset.univ.ten fun _ : C => m) * w.col,
      {
        nl := ht.nl _
        pass := fun c => K.passLaw.pass_mul (hr.wordObj c) (ht.flat hw).pass
        flat := fun c => (hr.wordPack c).mul (ht.flat hw)
        eval := fun i => htr i hw
      }
    ⟩

end

/-- Each finite program has a batch in the same joint system. Pass to a cofinal
portfolio, take the arithmetic ultralimit and flatten it, then apply recovery
and the spectator theorem. -/
public theorem closeBatches
    [Coh.Limit.Theory.{1}] [Coh.Limit.FlattenTheory.{1, 0, 1}]
    [UPTheory]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [V.Linear KB] [D.Linear KB]
    {κ : Type} {U : Ultrafilter κ} [FreeUl U]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L] [L.Linear KB]
    {G : QGroup} {ρ : CoreAction W G} [ρ.Optimal] {N : Rig F L ρ}
    {s : Kit} [s.N.Linear KB] [s.Law]
    {Φ : s.N.Map D.G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear KB]
    {ext : Φ.Link → Pack F L} (he : ExtLaw ext)
    (h : ∀ (Ω : Samples) (g : Prog s Ω), Nonempty (Batch ext N g)) :
    s.ProvidesSlots F ρ := by
  -- Common choices
  classical
  let I := Bank.Idx s
  obtain ⟨A, _, a⟩ := exists_cursor I
  obtain ⟨E, eHere, eLinear, K, ks, kl⟩ := exists_joint_exp A D KB
  obtain ⟨L', ⟨ν⟩⟩ :=
    Coh.Limit.FlattenTheory.exists_flatten fubiniOn.inj_prod (fun _ => V) (fun _ => L) K
  have free : FreeUl (fubiniOn A (fun _ => U) Prod.mk) := fubiniOn.free ν.inj
  let Ψ := K.g.comp ((UP.diag A D.G).comp Φ)
  let t := harness Φ K.g
  obtain ⟨ext', ht⟩ := exists_wired t ν he
  refine ⟨
    _,
    _,
    free,
    E,
    eHere,
    eLinear,
    L',
    ν.shifted_iff.mpr ks,
    (ν.linear_iff KB).mpr kl,
    Rig.flatten ν (fun _ => N),
    Ψ,
    inferInstance,
    inferInstance,
    inferInstance,
    inferInstance,
    inferInstance,
    ext',
    ht.law,
    fun g => ?_
  ⟩
  -- At this root
  obtain ⟨T, hT⟩ := Geo.Seed.towers g.prog.geo
  obtain ⟨i, hi⟩ := Bank.atRoot g.prog T hT
  obtain ⟨R, hr, hn⟩ :=
    exists_cover a ht (Rig.flat_flatten ν (fun _ => N)) (Bank.law s T)
      ⟨fun j => (h g.Ω _).some⟩
  have hr' := hr.presses.stageLaw hr.port
  obtain ⟨e, he', he''⟩ := hr'.extract hi
  exact ⟨_, e, _, hr.presses.slotsLaw hr.port, he', he'', hr.seated hr', hn⟩

end Close

end OAI.NumberTheory.BSD.RADCOM.C10
