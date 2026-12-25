/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Cover
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.AtlasLink
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# Cover transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} {L : Ultra U W V}

theorem BBind.eq_of_id {X Y} {a b : L.BBind X Y}
    (h : a.link.Arr b.link (fun i => (X i).id) Y.id) : a = b :=
  ext (Sheet.Map.UPLink.eq_of_mono rfl h.eta (BLink.Arr.id b.link).eta
    (V.η.mono_arrT (Ob.mono_id _)))

variable [V.Strict] [L.BundleLaws]

theorem BBind.move {X Y} (a : L.BBind X Y) {X' : ∀ i, (W i).C.Ob} {Y' : V.C.Ob}
    (e : ∀ᶠ i in U, X i = X' i) {j : V.C.Arr} (h : j :ₒ Y ⟶ Y') (iso : j.Iso) :
    ∃ b : L.BBind X' Y', a.link.Arr b.link (fun i => (X i).id) j := by
  let m := a.link.g.post (V.η.arr_on h) (V.η.iso_arrT iso)
  obtain ⟨Z,k⟩ := L.passLaw.exists_pass a.link.adm m (.of_forall fun _ => rfl)
  let z : L.BLink := ⟨_,_,_,k⟩
  have c : a.link.g.cmp z.g = V.η.arr j := a.link.g.cmp_post (V.η.arr_on h) (V.η.iso_arrT iso)
  have k' : L.Pass X' m Y' := by
    have i := BLink.isom_cmp (a := a.link) (b := z) (.of_forall fun _ => rfl)
    rw [c] at i
    rw [← i.tgt_unique (V.isom_eta a.link.bundle_tgt h iso)]
    exact k.congr e
  have r := m.same_replaceSrc (X := fun i => (W i).η.ob (X' i)) (e.mono fun _ x => congrArg _ x)
  refine ⟨.mk' _ rfl (k'.same r), ⟨e.mono fun _ x => ⟨rfl,x⟩, h, ?_⟩⟩
  rw [link_mk']
  refine Sheet.Map.UPLink.Arr.same ?_ (.refl _) r
  apply (a.link.g.arr_post (V.η.arr_on h) (V.η.iso_arrT iso)).congr
  exact .of_forall fun i => ((W i).η.arr_idT _).symm

variable {N : Net}

theorem Cover.move {X : ∀ i, (W i).C.Table N} {Y} (a : L.Cover X Y)
    {X' : ∀ i, (W i).C.Table N} {Y' : V.C.Table N}
    (e : ∀ᶠ i in U, X i = X' i) (val : Y'.Valid)
    {j} (h : Y.IsHom Y' j) (iso : ∀ v, (j v).Iso) :
    ∃ b : L.Cover X' Y',
      ∀ v, (a.pt v).Arr (b.pt v) (fun i => ((X i).obj v).id) (j v) := by
  choose b hb using fun v =>
    (a.bind v).move (X' := fun i => (X' i).obj v) (e.mono fun _ x => x ▸ rfl) (h.on v) (iso v)
  refine ⟨⟨b, ?_⟩,hb⟩
  intro f
  have k := (b (N.src f)).link.arr_self (b (N.tgt f)).link (f := fun i => (X' i).arr f) (by
    filter_upwards [(a.edge f).host,e] with i t x
    change (X' i).arr f :ₒ (X' i).obj _ ⟶ (X' i).obj _
    rw [← x]; exact t)
  have u := (k.comp (hb _)).eq_of ((hb _).comp (a.edge f)) (by
    filter_upwards [(a.edge f).host,e] with i t x
    rw [← x]
    exact (Sheet.Arr.comp_id t.src).trans (Sheet.Arr.id_comp t.tgt).symm)
  rw [h.comm f] at u
  rwa [← (iso _).epi.cancel ((h.on _).tgt.trans k.src.symm)
    ((h.on _).tgt.trans (val f).src.symm) u]

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
end

/-!
# Uniform lower slope bound for slots at each width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

namespace Coh.Place

variable {W : Coh} [W.Core] {A B : W.C.Ob} {t : ℝ}

theorem lower_shift (v : W.Place) (d : ℝ) (a : W.Bundle A)
    (h : (W.slope A).Lower t) :
    (W.slope (v.shift d A)).Lower (t + v.weight * d) := by
  rw [((v.bundle_shift d).mpr a).lower_iff]
  intro X hX
  rw [reg_shift] at hX
  rw [d_shift,v.deg_shift d hX,r_shift]
  linarith [a.lower_iff.mp h hX]

theorem Sharp.lower_source {v : W.Place} {f : W.C.Arr} {lo hi : ℝ}
    (s : v.Sharp A B f lo hi)
    (h : (W.slope B).Lower t) :
    (W.slope A).Lower (t - v.weight * hi) := by
  let g := (v.incoming hi B).into f
  have u := s.on
  have tg : g :ₒ v.shift (-hi) B ⟶ A := by unfold g; wt
  have e : f ⊚ g = v.incoming hi B := Arr.comp_into s.mono (by wt) s.upper
  have eg : (W.η.arr g).Epi := by
    rwₒ [← s.generic.epi_comp_iff_right,← W.η.arr_compT,e,v.eta_incoming s.hi_nonneg]
    exact Ob.epi_id _
  rw [sub_eq_add_neg,← mul_neg]
  exact (W.integral_eta ((v.bundle_shift _).mpr s.target) s.source tg).lower eg
    (v.lower_shift _ s.target h)

end Coh.Place

namespace Sheet.Table
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    {p : Nat.Primes} {B : Box} {w : ℝ}

theorem PeriodRF.lower_high (h : F.PeriodRF P)
    (hp : p ∈ P) (hw : B.h * logPrime p ≤ w) :
    (W.slope (F.S B w)).Lower 0 :=
  (W.integral_eta (h.bundle_T w) (h.bundle_S B w) (h.valid.eval ..)).lower
    ((h.localEpi_eval hp hw).generic (h.valid.eval ..).tgt (h.bundle_S ..))
    (h.tape.neutral w).lower

theorem SharpRF.lower (h : F.SharpRF P) (hp : p ∈ P) (B : Box) (w : ℝ) :
    (W.slope (F.S B w)).Lower
      (-B.highDepth p (max (B.h * logPrime p) w - w)) := by
  have l := (h.sharp B hp (le_max_right _ w)).lower_source
    (h.lower_high hp (le_max_left _ w))
  rwa [Coh.place_weight, one_mul, zero_sub] at l

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
end

/-!
# UI input from WeakRFs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

theorem of_weak
    (h : ∀ᶠ i in U, (X i).WeakRF P)
    (r : R.IsRF P) (c0 : 0 ≤ c)
    (rho : Tendsto (fun i => (X i).ρ) U (𝓝 (c * R.ρ)))
    (degree : ∀ B w, Tendsto (fun i => (W i).d ((X i).S B w)) U (𝓝 (c * V.d (R.S B w)))) :
    TestRF U P X R c where
  nonneg := c0
  refRF := r
  rank j := (rho.mul_const _).congr' (h.mono fun _ b => (b.rank j).symm)
  laws := h.mono fun _ b => b.toRFLaws
  neutral w := h.mono fun _ b => b.tape.neutral w
  bundle_S B w := h.mono fun _ b => b.bundle_S B w
  degree := degree
  ui B w ε e := by
    obtain ⟨p,hp⟩ := P.exists_mem
    exact ⟨_, h.mono fun _ b => (b.lower hp B w).put.trans_le e.le⟩
  two hp hq ne _ _ hu hv := by
    refine tendsto_const_nhds.congr' (h.mono fun i b => ?_)
    dsimp only
    rw [((W i).η.iso_arrT (b.tape.two hp hq ne hu hv)).epi.im,Ob.rk,sub_self]
  period hp _ _ _ _ part := by
    refine tendsto_const_nhds.congr' (h.mono fun i b => ?_)
    dsimp only
    rw [(b.period hp part 1 zero_le_one).epi.im,charge_full,sub_self]
  sharp B _ hp _ _ hu := h.mono fun _ b => b.sharp B hp hu
  crossing hp _ hd _ _ align w := h.mono fun _ b => by
    rw [← (b.isCross hp hd align.cross).eval w]
    exact Arr.ker_le_ker_comp ..

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
end

/-!
# UI criterion yields covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet Filter Topology

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V : Coh} [W.Here] [V.Here] {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {L : Limit U (fun _ => W) V}

variable {X : ι → (W.R P).Ob}

theorem exists_test [RFTransport] (F : W.Strong V) [F.Here] (hx : UP.Fits U X) :
    ∃ R : V.C.RF, ∃ c, TestRF U P (fun i => W.rf (X i)) R c := by
  have h := Eventually.of_forall (f := (U : Filter ι)) fun i => (W.isRF (X i)).toWeakRF
  by_cases z : ∀ A : (W.R P).Ob, A.rk = 0
  · refine ⟨_,0,.of_weak h (V.isRF 0) le_rfl ?_ ?_⟩
    · simp [W.rho_rf,z]
    · intro B w
      rw [zero_mul]
      refine tendsto_const_nhds.congr fun i => ?_
      have e : X i = 0 := Ob.full_eq_bot.mp (Ob.rk_eq_zero.mp (z _))
      change 0 = W.d ((W.vertex P (.slot B w)).ob (X i))
      rw [e,Sheet.Map.ob_zero,W.d_zero]
  push Not at z
  obtain ⟨A,n⟩ := z
  refine ⟨_, (UP.ob U X).rk / A.rk, .of_weak h (V.isRF ((F.rf P).ob A))
    (div_nonneg (Ob.rk_nonneg _) A.rk_nonneg) ?_ ?_⟩
  · rw [V.rho_rf, (F.rf P).rk_ob (by wt),div_mul_cancel₀ _ n]
    exact (UP.ob_rk hx).congr fun i => (W.rho_rf _).symm
  · intro B w
    change Tendsto _ _ (𝓝 (_ * V.d ((V.vertex P (.slot B w)).ob ((F.rf P).ob A))))
    rw [F.ob_vertex_rf,F.d,mul_comm,← mul_div_assoc]
    refine (((UP.ob_rk hx).const_mul _).div_const _).congr fun i => ?_
    exact (div_eq_iff n).mpr (W.d_vertex (.slot B w) A (X i))

def HasCovers (L : Limit U (fun _ => W) V) (P : GoodSet)
    [W.RRegular P] [V.RRegular P] : Prop :=
  ∀ ⦃X : ι → (W.R P).Ob⦄, UP.Fits U X →
    ∃ Y : (V.R P).Ob, Nonempty (L.Cover (fun i => W.rf (X i)) (V.rf Y))

theorem hasCovers [RFUITheory.{u}] [FreeUl U] [V.Scaled] [RFTransport]
    (F : W.Strong V) [F.Here]
    (lines : ∀ p : Nat.Primes, L.Lines (fun _ => W.place p) (V.place p)) :
    L.HasCovers P := by
  intro X hx
  obtain ⟨_,_,test⟩ := exists_test F hx
  have h := RFUITheory.criterion L lines test
  obtain ⟨Y,a,_⟩ := L.exists_cover (fun i => W.rf (X i)) h.adm h.valid
    (fun j => L.g.upLink (h.adm j).fits) (fun _ => rfl)
  obtain ⟨Z,rfl⟩ := (V.rack P).exists_ob (h.rf a)
  exact ⟨Z,⟨a⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
end

/-!
# The RF ultraproduct functor from covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet Filter Topology

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V : Coh} [W.Here] [V.Here] {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {L : Limit U (fun _ => W) V}

variable (k : L.HasCovers P)

abbrev RCover (L : Limit U (fun _ => W) V)
    (X : ι → (W.R P).Ob) (Y : (V.R P).Ob) :=
  L.Cover (fun i => W.rf (X i)) (V.rf Y)

structure CArr {X X' Y Y'} (a : L.RCover (P := P) X Y) (b : L.RCover (P := P) X' Y')
    (f : ι → (W.R P).Arr) (g : (V.R P).Arr) : Prop where
  host : ∀ᶠ i in U, f i :ₒ X i ⟶ X' i
  on : g :ₒ Y ⟶ Y'
  vertex (j) : (a.pt j).Arr (b.pt j) (fun i => (W.vertex P j).arr (f i)) ((V.vertex P j).arr g)

include k in
def atlas : UP.Atlas U (fun _ => W.R P) (V.R P) where
  Bind := L.RCover
  Arr := CArr
  source h := k h
  host := CArr.host
  on := CArr.on
  rk {X Y} a := by
    have r : Tendsto (fun i => (W.rf (X i)).ρ) U (𝓝 (V.rf Y).ρ) :=
      (a.pt (.tape 1)).g.rk
    simpa only [rho_rf] using r
  total a b f t := by
    have u := t.mono fun _ e => (W.rack P).isHom_raw_of_on e
    obtain ⟨g,hg,eq⟩ := (V.rack P).full (a.isHom_hom b u)
    exact ⟨g,t,hg,fun j => (eq j).symm ▸ a.arr_hom b u j⟩
  unique h s := (V.rack P).faithful (h.on.par s.on) fun j => (h.vertex j).unique (s.vertex j)
  congr h e :=
    ⟨(h.host.and e).mono (fun _ t => t.2 ▸ t.1),h.on,
      fun j => (h.vertex j).congr (e.mono fun _ x => congrArg _ x)⟩
  id a := by
    refine ⟨.of_forall (fun _ => ⟨rfl,rfl⟩),⟨rfl,rfl⟩,fun j => ?_⟩
    rw [Sheet.Map.arr_idT]
    exact (Ultra.BLink.Arr.id _).congr (.of_forall fun _ => (Sheet.Map.arr_idT ..).symm)
  comp h s := by
    refine ⟨(h.host.and s.host).mono (fun _ t => t.1.comp t.2),h.on.comp s.on,fun j => ?_⟩
    rw [Sheet.Map.arr_compT _ (s.on.tgt.trans h.on.src.symm)]
    exact ((h.vertex j).comp (s.vertex j)).congr
      ((h.host.and s.host).mono fun _ t => (Sheet.Map.arr_compT _ (t.2.tgt.trans t.1.src.symm)).symm)
  add h s := by
    refine ⟨h.host.mono (fun _ t => ⟨t.src,t.tgt⟩),⟨h.on.src,h.on.tgt⟩,fun j => ?_⟩
    rw [Sheet.Map.arr_addT _ (h.on.par s.on)]
    exact ((h.vertex j).add (s.vertex j)).congr
      ((h.host.and s.host).mono fun _ t => (Sheet.Map.arr_addT _ (t.1.par t.2)).symm)
  exact_of h s e := by
    have := V.reflects_gv P (i := .tape 1) (by simp)
    apply ((V.gv P (.tape 1)).exact_arr_iffT (h.on.tgt.trans s.on.src.symm)).mp
    exact (h.vertex (.tape 1)).eta.exact_of (s.vertex _).eta
      (e.mono fun _ t => (W.gv P (.tape 1)).exact_arrT t)

instance : (atlas k).Torsor where
  ext {X Y a b} h := by
    change CArr a b _ _ at h
    apply Ultra.Cover.ext
    intro j
    have t := h.vertex j
    rw [Sheet.Map.arr_idT] at t
    have eq := Ultra.BBind.eq_of_id (t.congr (.of_forall fun _ => Sheet.Map.arr_idT ..))
    exact congrArg (fun z => z.link.g) eq
  move {X Y} a {X' Y' g} e t iso := by
    change L.RCover X Y at a
    obtain ⟨b,h⟩ := a.move (X' := fun i => W.rf (X' i))
      (e.mono fun _ s => congrArg _ s) (V.isRF Y').valid
      ((V.rack P).isHom_raw_of_on t) (fun j => (V.vertex P j).iso_arrT iso)
    exact ⟨b,e.mono (fun _ s => ⟨rfl,s⟩), t, fun j =>
      (h j).congr (.of_forall fun _ => (Sheet.Map.arr_idT ..).symm)⟩

def package (k : L.HasCovers P) : L.RFPackage P where
  functor := (atlas k).functor
  cover := (atlas k).label
  arr h j := CArr.vertex ((atlas k).label_linked h) j
  surj := (atlas k).label_surjective

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
