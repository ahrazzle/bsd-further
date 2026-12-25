/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.CoverLaws
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Lower
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr

/-!
# Passing local codimensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable [Small.{1} ι] [UPTheory]

namespace Ultra.TLink

variable {L : Ultra U W V} [L.FractionLaws] [L.CutLaws] {x : L.TLink}

theorem Cut.codim {X Y} (h : x.Cut X Y) :
    Tendsto (fun i => (W i).charge.codim (x.src i) (X i)) U
      (𝓝 (V.charge.codim x.tgt Y)) :=
  x.d.sub h.charge

theorem Cut.of_ge {X X' : ∀ i, (W i).C.Cut} {Y} (h : x.Cut X Y)
    (le : ∀ᶠ i in U, X i ≤ X' i)
    (host : ∀ᶠ i in U, X' i ≤ (x.src i).full)
    (dim : Tendsto (fun i => (W i).charge.codim (x.src i) (X' i)) U
      (𝓝 (V.charge.codim x.tgt Y))) :
    x.Cut X' Y := by
  have k := x.cut_self host
  have e := tendsto_nhds_unique k.codim dim
  unfold Charge.codim at e
  rwa [V.eq_of_charge_le (h.mono k le) k.le
    ((x.tor_tgt.cut h.le).trans (x.tor_tgt.cut k.le).symm)
    (sub_right_injective e).le]

theorem Cut.inf' {κ : Type*} {X : κ → ∀ i, (W i).C.Cut} {Y : κ → V.C.Cut}
    (h : ∀ j, x.Cut (X j) (Y j)) {s : Finset κ} (hs : s.Nonempty) :
    x.Cut (fun i => s.inf' hs (fun j => X j i)) (s.inf' hs Y) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using h j
  | cons j _ _ hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (h j).inf ih

end Ultra.TLink

namespace TestRF

variable [∀ i, (W i).Here] [V.Here] {L : Limit U W V}
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

theorem codim_period (h : TestRF U P X R c)
    {p : Nat.Primes} (hp : p ∈ P)
    {κ : Type} [Fintype κ] [Nonempty κ] {t} {A : κ → Box}
    (part : Box.Period p t A) {w : ℝ} (hw : t * logPrime p ≤ w)
    (l : L.Lines (fun i => (W i).place p) (V.place p))
    {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)
    {K : κ → V.C.Cut}
    (cut : ∀ j, (l.red zero_le_one (a.pt w)).Cut
      (fun i => (((W i).place p).redArr 1 ((X i).eval (A j) w)).ker) (K j)) :
    V.charge.codim ((V.place p).red 1 (T.obj w))
      (Finset.univ.inf' Finset.univ_nonempty K) =
      c * R.ρ * (t * logPrime p) :=
  tendsto_nhds_unique (Ultra.TLink.Cut.inf' cut Finset.univ_nonempty).codim
    (h.red_joint_codim hp part hw)

end TestRF
end OAI.NumberTheory.BSD.RADCOM.Coh
end

/-!
# Passing tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

open OAI.NumberTheory.HeckeWeil.AR

variable (h : TestRF U P X R c)
include h

theorem adm_T (w : ℝ) : Adm U W (fun i => (X i).T w) :=
  Adm.of_neutral (h.neutral w) ⟨_, (h.rank_T w).eventually (ge_mem_nhds (lt_add_one _))⟩

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

theorem exists_tape (L : Limit U W V) :
    ∃ T, Nonempty (L.Cover (fun i => (X i).tape) T) := by
  obtain ⟨T,a,_⟩ := L.exists_cover (fun i => (X i).tape) h.adm_T
    (fun e => h.laws.mono fun _ l => l.tape_laws.valid e)
    (fun w => L.g.upLink (h.adm_T w).fits) (fun _ => rfl)
  exact ⟨T, ⟨a⟩⟩

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)

include a

theorem tape_neutral (w : ℝ) : V.Neutral (T.obj w) :=
  (a.pt w).neutral (h.neutral w)

theorem tape_rank (w : ℝ) :
    V.r (T.obj w) = c * R.ρ * max w 0 :=
  tendsto_nhds_unique (a.pt w).g.rk (h.rank_T w)

theorem tape_mult : T.mult = c * R.ρ := by
  rw [Table.mult,h.tape_rank a,max_eq_left zero_le_one,mul_one]

theorem tape : T.IsTape P where
  toRadialLaws := a.radialLaws (h.laws.mono fun _ l => l.tape_laws)
  neutral := h.tape_neutral a
  rank w := by rw [h.tape_rank a,h.tape_mult a]
  two {p q} hp hq ne {u v} hu hv := by
    have e := (a.rad p u (u+v)).copair (a.rad q v (u+v))
    have t := e.on
    change _ :ₒ T.obj u ⊞ T.obj v ⟶ T.obj (u+v) at t
    have n := (h.tape_neutral a u).plus (h.tape_neutral a v)
    refine n.bundle.iso t ?_ (by rw [n.eq,(h.tape_neutral a (u+v)).eq])
    refine Arr.Epi.iso_of_le ?_ ?_
    · have z := tendsto_nhds_unique ((a.pt (u+v)).g.rk.sub e.eta.len)
        ((h.two hp hq ne hu hv).congr' (e.eta.host.mono fun _ ht => by
          dsimp only; rw [ht.tgt]; rfl))
      exact Arr.epi_of_le (by rw [e.eta.tgt]; exact (sub_eq_zero.mp z).le)
    · rw [(V.η.arr_on t).src,(V.η.arr_on t).tgt]
      change V.r _ ≤ V.r _
      rw [r_plus,h.tape_rank a,h.tape_rank a,h.tape_rank a,
        max_eq_left hu,max_eq_left hv,max_eq_left (add_nonneg hu hv),mul_add]

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
end

/-!
# Kernel proposals on a limit tape

Lift generic evaluation kernel limits and bound quotient degrees.
No slot links required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)

open OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

def K (B : Box) (w : ℝ) : V.G.Cut :=
  (a.pt w).g.cut (fun i => (X i).evalKer B w)

include h

theorem integral_eval (B : Box) (w : ℝ) :
    ∀ᶠ i in U, (W i).Integral ((X i).T w) ((X i).S B w) ((W i).η.arr ((X i).eval B w)) := by
  filter_upwards [h.bundle_T w,h.bundle_S B w,h.valid] with i t s hi
  exact (W i).integral_eta t s (hi.eval ..)

theorem reg_evalKer (B : Box) (w : ℝ) :
    ∀ᶠ i in U, (W i).Reg ((X i).T w) ((X i).evalKer B w) := by
  filter_upwards [h.bundle_T w,h.valid] with i t hi
  exact t.reg_ker (hi.eval ..).src

theorem cut_K (B : Box) (w : ℝ) :
    (a.pt w).g.Cut (fun i => (X i).evalKer B w) (K a B w) :=
  (a.pt w).g.cut_self ((h.reg_evalKer B w).mono fun _ b => b.le)

theorem mono_K {B A : Box} (l : A ≤ B) (w : ℝ) :
    K a B w ≤ K a A w := by
  refine (h.cut_K ..).mono (h.cut_K ..) ?_
  filter_upwards [h.laws] with i hi
  unfold Table.evalKer
  rwₒ [← hi.res_eval l, Map.arr_compT]
  exact Arr.ker_le_ker_comp ..

theorem radix_K (B : Box) (p : Nat.Primes) (u v : ℝ) :
    (V.η.arr (T.rad p u v)).map (K a B u) ≤ K a B v := by
  refine ((a.rad p u v).eta.map (h.cut_K ..)).mono (h.cut_K ..) ?_
  filter_upwards [h.laws] with i hi
  unfold Table.evalKer
  rwₒ [Arr.map_le_iff_le_comap,← Arr.ker_comp,← Map.arr_compT,(hi.eval_hom B).rad,Map.arr_compT]
  exact Arr.ker_le_ker_comp ..

variable {p : Nat.Primes} (hp : p ∈ P) {B : Box} {w : ℝ}
    (hw : B.h * logPrime p ≤ w)
include hp hw

theorem codim_K : (V.η.ob (T.obj w)).codim (K a B w) = c * R.ρ * B.mass :=
  tendsto_nhds_unique ((a.pt w).g.rk.sub (h.cut_K a B w).len) (h.eval_codim hp hw)

theorem bound'_K {Y : ∀ i, (W i).G.Cut}
    (hy : ∀ᶠ i in U, (W i).Reg ((X i).S B w) (Y i))
    (small : Tendsto (fun i => len (Y i)) U (𝓝 0))
    {δ : ℝ} (large : ∀ᶠ i in U, δ ≤ (W i).deg ((X i).S B w) (Y i)) :
    V.Reg (T.obj w) (K a B w) ∧ V.qdeg (T.obj w) (K a B w) ≤ c * V.d (R.S B w) - δ :=
  Ultra.BLink.qdeg_ker_le (a := a.pt w) (h.integral_eval B w) (h.cut_K ..)
    (by simpa only [sub_self] using (h.rank_S B w).sub (h.eval_len hp hw))
    (h.degree B w) (h.ui B w) hy small large

theorem bound_K :
    V.Reg (T.obj w) (K a B w) ∧ V.qdeg (T.obj w) (K a B w) ≤ c * V.d (R.S B w) := by
  rw [← sub_zero (c * _)]
  exact h.bound'_K a hp hw ((h.bundle_S B w).mono fun _ b => b.reg_bot)
    (by simp) ((h.bundle_S B w).mono fun _ b => b.deg_bot.ge)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
end

/-!
# Kernel proposals meet the completion criterion

Specializations through limit lines agree with limits of local kernels:
inclusion plus no missing length, via asymptotic local surjectivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)
variable (lines : ∀ p : Nat.Primes, L.Lines (fun i => (W i).place p) (V.place p))

variable {p : Nat.Primes}

include h

theorem spec_K (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    ((lines p).red hd (a.pt w)).Cut
      (fun i => (((W i).place p).redArr d ((X i).eval B w)).ker)
      ((V.place p).spec d (T.obj w) (K a B w)) := by
  have r := (h.bound_K a hp hw).1
  have spec := Ultra.PlaceLaws.spec_reg (lines p) hd (a.pt w) (h.cut_K a B w)
    ((h.reg_evalKer B w).mono fun _ b => b.dom _) r
  refine spec.of_ge ?_ ?_ ?_
  · filter_upwards [h.valid,h.bundle_T w,h.bundle_S B w] with i hi t s
    exact ((W i).place p).le_ker_red hd (hi.eval ..) t s
  · filter_upwards [h.valid] with i hi
    change _ ≤ (((W i).place p).red d ((X i).T w)).full
    wt
  · change Tendsto _ _ (𝓝 (V.charge.codim ((V.place p).red d (T.obj w))
      ((V.place p).spec d (T.obj w) (K a B w))))
    rw [Charge.codim,charge_obj,Place.d_red _ hd r.bundle,(r.dom _).charge_spec hd,
      place_weight,one_mul,← mul_sub]
    change Tendsto _ _ (𝓝 (d * (V.η.ob (T.obj w)).codim (K a B w)))
    exact (h.codim_K a hp hw).symm ▸ h.red_eval_codim hp hd hw

include lines

theorem lower_K (hp : p ∈ P) {B : Box}
    {s : ℝ} (hs : 0 ≤ s) {w : ℝ} (hw : B.h * logPrime p ≤ w + s) :
    ((V.place p).redArr (B.lowDepth p s) (T.rad p w (w+s))).im ≤
      (V.place p).spec (B.lowDepth p s) (T.obj (w+s)) (K a B (w+s)) := by
  have hd := B.lowDepth_nonneg p s
  refine ((a.rad p w (w+s)).red (lines p) hd).im.mono (h.spec_K a lines hp hd hw) ?_
  filter_upwards [h.laws, h.sharp B hp (le_add_of_nonneg_right (a := w) hs)] with i hi r
  rw [add_sub_cancel_left] at r
  rwₒ [← Place.vanishes_comp,(hi.eval_hom B).rad]
  exact (((W i).place p).vanishes_iff _ r.on.tgt |>.mpr r.lower).pre (by wt)

theorem late {b : ℝ} (bound : R.Bound b) : T.LateKernels P b (K a) := by
  obtain ⟨p₀,hp₀⟩ := P.exists_mem
  refine {
    tape := h.tape a
    reg := fun B => (eventually_ge_atTop _).mono fun _ hw => (h.bound_K a hp₀ hw).1
    codim := fun B => (eventually_ge_atTop (B.h * logPrime p₀)).mono fun _ hw => by
      rw [h.codim_K a hp₀ hw,h.tape_mult a]
    bound := fun B => (eventually_ge_atTop (B.h * logPrime p₀)).mono fun w hw => by
      rw [h.tape_mult a,mul_assoc c,mul_assoc c]
      exact (h.bound_K a hp₀ hw).2.trans (mul_le_mul_of_nonneg_left (bound B w) h.nonneg)
    radix := fun B => .of_forall fun _ p _ _ _ => h.radix_K a B p _ _
    mono := fun l => .of_forall (h.mono_K a l)
    period := ?_
    crossing := ?_
    lower := fun B _ hp _ hs => (eventually_ge_atTop _).mono fun _ hw =>
      h.lower_K a lines hp hs (hw.trans (le_add_of_nonneg_right hs))
  }
  · intro p hp t κ _ _ A part
    filter_upwards [eventually_ge_atTop (t * logPrime p),
      eventually_all.mpr (fun j => eventually_ge_atTop ((A j).h * logPrime p))] with w hw l
    rw [h.tape_mult a]
    exact (h.codim_period hp part hw (lines p) a
      (fun j => h.spec_K a lines hp zero_le_one (l j))).ge
  · intro p hp d hd B A ha
    filter_upwards [eventually_ge_atTop (B.h * logPrime p), eventually_ge_atTop (A.h * logPrime p)]
      with w u v
    exact (h.spec_K a lines hp hd u).mono (h.spec_K a lines hp hd v) (h.crossing hp hd ha w)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
