/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.NoEscape

/-!
# Passing sharp isogenies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.BLink.Arr
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} {L : Ultra U W V}
  {a b c : L.BLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

theorem isogeny (h : a.Arr b f f')
    (e : ∀ᶠ i in U, (W i).Isogeny (a.src i) (b.src i) (f i)) :
    V.Isogeny a.tgt b.tgt f' :=
  ⟨a.bundle_tgt,b.bundle_tgt,h.on,h.eta.iso (e.mono fun _ k => k.generic)⟩

variable [L.BundleLaws]

theorem im_le (h : a.Arr b f f') (k : c.Arr b g g')
    (mono : ∀ᶠ i in U, (g i).Mono)
    (l : ∀ᶠ i in U, (f i).im ≤ (g i).im) :
    f'.im ≤ g'.im := by
  have r := a.arr_self c (f := fun i => (f i).into (g i)) (by
    filter_upwards [h.host,k.host] with i p q
    wt)
  rw [← (k.comp r).eq_of h (by
    filter_upwards [h.host,k.host,mono,l] with i p q m le
    exact Sheet.Arr.comp_into m (by wt) le)]
  exact Sheet.Arr.im_comp_le_im ..

variable [∀ i, (W i).Strict] [V.Strict]
  {v : ∀ i, (W i).Place} {w : V.Place}

theorem sharp (h : a.Arr b f f') (p : L.Lines v w) {lo hi : ℝ}
    (e : ∀ᶠ i in U, (v i).Sharp (a.src i) (b.src i) (f i) lo hi) :
    w.Sharp a.tgt b.tgt f' lo hi := by
  obtain ⟨_,s⟩ := e.exists
  exact {
    toIsogeny := h.isogeny (e.mono fun _ k => k.toIsogeny)
    nonneg := s.nonneg
    le := s.le
    lower := h.im_le (p.arr_incoming s.nonneg b)
      (e.mono fun _ k => Place.mono_incoming _ s.nonneg k.target)
      (e.mono fun _ k => k.lower)
    upper := (p.arr_incoming s.hi_nonneg b).im_le h
      (e.mono fun _ k => k.mono) (e.mono fun _ k => k.upper)
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.BLink.Arr
end

/-!
# Once admissible: passing RF
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {Y : V.C.RF} (a : L.Cover X Y)
variable (lines : ∀ p : Nat.Primes, L.Lines (fun i => (W i).place p) (V.place p))

include h a

theorem cover_rho : Y.ρ = c * R.ρ := h.tape_mult a.tape

omit h [∀ i, (W i).Here] [V.Here] in
theorem cover_bundle (B : Box) (w : ℝ) : V.Bundle (Y.S B w) :=
  (a.pt (.slot B w)).bundle_tgt

theorem cover_rank (B : Box) (w : ℝ) : V.r (Y.S B w) = Y.ρ * B.mass := by
  rw [h.cover_rho a]
  exact tendsto_nhds_unique (a.pt (.slot B w)).g.rk (h.rank_S B w)

theorem cover_degree (B : Box) (w : ℝ) : V.d (Y.S B w) = c * V.d (R.S B w) :=
  tendsto_nhds_unique (a.pt (.slot B w)).d (h.degree B w)

include lines

theorem cover_base : Y.BaseRF P where
  toRFLaws := a.rfLaws h.laws
  tape := h.tape a.tape
  bundle_S := cover_bundle a
  rank_S := h.cover_rank a
  period {p} hp {t κ} _ {A} part := by
    let := Fintype.ofFinite κ
    have := part.nonempty
    let w := t * logPrime p
    have w0 : 0 ≤ w := by
      rw [show w = _ from part.sum_mass.symm]
      exact Finset.sum_nonneg fun i _ => (A i).mass_nonneg
    have epi : (V.place p).LocalEpi (Y.joint A w) := by
      apply (Completion.localEpi_period_iff a.valid part
        (fun _ => cover_bundle a ..) (fun _ => h.cover_rank a ..)).mpr
      rw [h.cover_rho a]
      exact (h.codim_period hp part le_rfl (lines p) a.tape
        (fun j => ((a.eval (A j) w).red (lines p) zero_le_one).ker)).ge
    refine epi.localIso (Y.joint_on A w) ((h.tape a.tape).bundle w)
      ((V.bundle_stack_iff _).mpr (fun _ => cover_bundle a ..)) ?_
    rw [V.r_stack]
    simp only [Table.slots_part,h.cover_rank a, ←Finset.mul_sum,part.sum_mass]
    exact ((h.tape a.tape).rank w |>.trans (by rw [max_eq_left w0]; rfl)).le

theorem cover_sharp (B : Box) {p : Nat.Primes} (hp : p ∈ P)
    {u v : ℝ} (hu : u ≤ v) :
    (V.place p).Sharp (Y.S B u) (Y.S B v) ((Y.slot B).rad p u v)
      (B.lowDepth p (v-u)) (B.highDepth p (v-u)) :=
  ((a.slot B).rad p u v).sharp (lines p) (h.sharp B hp hu)

theorem cover_weak : Y.WeakRF P where
  toBaseRF := h.cover_base a lines
  other B _ _ _ hq ne _ _ hu :=
    (h.cover_sharp a lines B hq hu).localIso (V.coprime (by simpa))
  sharp B _ hp _ _ hu := h.cover_sharp a lines B hp hu
  bound := by
    obtain ⟨b,hb⟩ := h.refRF.bound
    refine ⟨b,fun B w => ?_⟩
    rw [h.cover_degree a,h.cover_rho a,mul_assoc c,mul_assoc c]
    exact mul_le_mul_of_nonneg_left (hb B w) h.nonneg
  crossing {p} hp _ hd {B A} ha := .of_forall fun w =>
    ((a.eval B w).red (lines p) hd).ker.mono ((a.eval A w).red (lines p) hd).ker
      (h.crossing hp hd ha w)

variable [V.KD P]

theorem cover_rf : Y.IsRF P where
  toWeakRF := h.cover_weak a lines
  full B := by
    have t := (h.refRF.full B).const_mul c
    rw [mul_zero] at t
    refine t.congr fun w => ?_
    unfold Table.defect
    rw [scale_ker (h.cover_weak a lines) h.refRF.toWeakRF (h.cover_rho a),
      h.cover_degree a, mul_add]

omit a in
theorem pass [FreeUl U] [SlotTheory] : PassRF L.toUltra P X where
  adm := h.adm lines
  valid e := h.valid.mono fun _ t => t e
  rf a := h.cover_rf a lines

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
