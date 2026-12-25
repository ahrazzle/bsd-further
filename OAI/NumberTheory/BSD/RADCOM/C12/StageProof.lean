/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Service
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Proof
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Realize
import OAI.NumberTheory.BSD.RADCOM.Mix.Joint
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Promote
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Service

/-!
# Alignment, end to end

Calibration in the last limit, giving witnessed basis stage.
Promote diagrams so the base is a single system (V).
Through ovens, feed basis stage into quaternionic synthesis.
Feed synthesized vertical families into renewal.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Diag Renew Axes
open Mix (μ)

section
variable {ι : Type 1} {U : Ultrafilter ι} {G : QGroup}

private lemma spans (U : Ultrafilter ι) (hG : G.Full) :
    Span (fun z : ZSeq G ι => (z.lim U).s) where
  one := by simp [Z.s]
  sum q := by
    obtain ⟨n,_,g,rfl⟩ := hG.sum q
    exact ⟨n,fun i => ZSeq.const ⟨0,g i⟩, by simp [Z.s], by simp [Z.s]⟩

variable [UPTheory] {V D : Coh} [V.Here] [D.Here]
variable {N : Joint U V D} {Ψ : CoreAction V G}
variable {T : Tower} {a : ℕ}

/-- The vertical vectors of the chosen frame give the unary families
for renewal. Their products with the horizontal vectors give the mixed test. -/
private lemma aligned [D.Linear KB] [T.Laws] [Pen.Laws] [Eul.GramTheory]
    {desk : Desk T D} (d : desk.Realization) (o : Fin a → d.L) (ho : Ortho o)
    {R : Rig (Strong.id V) N Ψ}
    (h : ∀ j, Shows (R.vertical T) d (fun z => (z.lim U).s • o j))
    {M : Mix T D a} [M.Laws] [(horizontal T N).Laws]
    (r : M.Realizes (horizontal T N) d o)
    {P : GoodSet} {i : V.Map D}
    {old : PhaseRF V P G → Prop} {new : PhaseRF D P G → Prop}
    (ex : Extension T N i Ψ old new) :
    M.Aligned i old new := by
  intro j x hx
  obtain ⟨K, k, diag, hk, vk⟩ := h j x hx
  dsimp only at vk
  have unary (z) : Unary x (K z) := ⟨(diag z).family, hk z⟩
  have inp : VerticalInput N Ψ x K := by
    refine ⟨⟨unary, (diag 1).rk, fun hu => ?_⟩, R, k⟩
    have semi := (diag 1).semi_E (by simp [hk, hx]) ((unary 1).mem hu)
    rw [unary_gram d (diag 1) (hk 1) (by simp [vk, Z.s, ho j j]),
      ← QMat.cov_unitCol, HMat.inner_cov, HMat.quad_unitCol] at semi
    exact semi
  obtain ⟨out, valid, mix⟩ := ex inp
  refine ⟨out, valid, ?_⟩
  intro b hm l hl he t hxy
  have sub : {μ l t} ⊆ (M.pen b).supp := by
    rw [M.supp_aux hm, Finset.singleton_subset_iff, Mix.Frame.μ_mem_aux]
    exact hl
  have f := (r hm).slice sub
  have hy : μ l t ∈ ((M.pen b).slice {μ l t} 0).supp := Finset.mem_singleton_self _
  apply mix
  refine {
    ne := hxy
    color := hx.trans (f.axis _ hy).symm
    unary := ⟨f.diag.family, rfl⟩
    rank := f.diag.rk
    deg := by simpa using f.diag.neutral.eq
    cont := (Z.continuous_s.add continuous_const).norm.pow _
    mixed := ?_
    bake := f.kept }
  intro z
  have hd : Disjoint (K z).supp ((M.pen b).slice {μ l t} 0).supp := by
    change Disjoint (K z).supp ({μ l t} : Finset ℕ)
    simp [hk, hxy]
  rw [d.pair_sum ((diag z).prod f.diag hd) (by simp [hk]) (Finset.mem_union_right _ hy)
      (hx.trans (f.axis _ hy).symm),
    d.prod_left (diag z) f.diag hd (by simp [hk]),
    d.prod_right (diag z) f.diag hd hy, vk, f.value _ hy, Mix.row_μ, he,
    eval_single, ← add_smul, d.L.norm_smul, ho.norm, mul_one]

/-- Alignment given witnessed basis stage. -/
private lemma apply_synthesis
    [Eul.GramTheory] [Pen.Laws] [T.Laws] [V.Linear KB] [D.Linear KB]
    [FreeUl U] [Shifted N] [Ψ.Optimal]
    (hG : G.Full)
    {W : Coh} [W.Here] {F : W.Strong V} [F.Here] {Φ : CoreAction W G}
    (pres : F.PreserveCore Φ Ψ)
    {I : Type} [Fintype I] {M : Rig F N Φ}
    {c : BasisStage T D a I (ZSeq G ι)} (hc : c.Valid M)
    (i : N.Const) [i.Linear KB]
    {Y : Tests T V.N} (hY : Y.Good)
    {P : GoodSet} {old : PhaseRF V P G → Prop} {new : PhaseRF D P G → Prop}
    (ex : Extension T N i.toMap Ψ old new) :
    ∃ A : Mix.Lane a → Pen T D.C,
      Mix.AlignedSeed A ((Y.push V.NIncl).push i.c) i.toMap old new := by
  obtain ⟨M', hM⟩ := M.exists_promote pres
  have launch : Launch (horizontal T N) (M'.vertical T) (fun z => (z.lim U).s) c :=
    ⟨hc.good, fun j q => BakeH.promote (hc.bake_hor j q),
      fun j q => Bake.promote (hc.bake_vert j q) hM⟩
  have ovens := readyOvens i M' T
  have := ovens.hor
  have := ovens.vert
  have eq : (Y.push i.n).push D.NIncl = (Y.push V.NIncl).push i.c := rfl
  have hy := hY.pushT i.n
  have hh : Hot _ (horizontal T N) := hot hy (eq.symm ▸ ovens.heat_h Y)
  have hv : Hot _ (M'.vertical T) := hot hy (eq.symm ▸ ovens.heat_v Y)
  obtain ⟨d⟩ := (Desk.mk _ hy).exists_realization
  obtain ⟨o, ho, hor, vert⟩ := realized_frame d hh hv ovens.stable (spans U hG) launch
  obtain ⟨A, seed, shows⟩ := Mix.exists_seed hh hor
  refine ⟨A, seed, ?_⟩
  intro B _ _ lanes
  have r : B.Realizes (horizontal T N) d o :=
    Mix.realizes_of_lanes hh fun l => (lanes l).symm ▸ shows l
  have cal := r.calibrated ho
  exact ⟨r.auxEnergy cal, eq ▸ cal, aligned d o ho vert r ex⟩

end

public theorem stage [Calibration]
    [Pen.Laws] [Eul.GramTheory] [ExtensionTheory.{1}]
    : Stage := by
  constructor
  intro _ _ T _ _ _ a G hG W V D₀ D _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ Φ _ P R _ pad pres ι U _ _ L
    _ _ r I _ c hc H _ M _ _ N _ _ ν i _ _ Y hY
  have : Shifted N := ⟨(N.place none).toLines⟩
  obtain ⟨_, _, hb⟩ := Calibration.run T ν hc
  have : FreeUl (fubiniOn H (fun _ => U) Prod.mk) := fubiniOn.free fubiniOn.inj_prod
  exact apply_synthesis hG pres hb i hY (ExtensionTheory.extension N i R pad T)

end OAI.NumberTheory.BSD.RADCOM.C12
