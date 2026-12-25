/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Deficit
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Gaussian
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.HeckeWeil.T.Parity.Test

/-!
# Exact thermal widths

In an already symmetric Sky, run the parity argument from `OAI.NumberTheory.HeckeWeil.T.Parity.Test`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open Filter Topology
open scoped Classical

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.T.Parity
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)

namespace OAI.NumberTheory.BSD.RADCOM.TPM

set_option linter.unusedSectionVars false

lemma frost_sublinear (H : Frost E K) {I X : Type} [Finite X]
    (L : Layout I X) (T : X → K) (f g : I → E) :
    H.ice.real (L.map (f + g)) T ≤ H.ice.real (L.map f) T + H.ice.real (L.map g) T := by
  let t : ℝ := 1/2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [t]
  have h := H.ice.joint L T f g ((t • ·) ∘ (f+g)) ht (fun i _ => by
    rw [Function.comp_apply, Pi.add_apply, smul_add,
      ← show AffineMap.lineMap (f i) (g i) t = t • f i + t • g i from by
        rw [AffineMap.lineMap_apply_module, show 1-t=t by norm_num [t]]]
    simp [Ice.Between, H.exact_dist, dist_left_lineMap, dist_lineMap_right,
      abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)])
  rw [Layout.map_comp, H.hom _ _ (by norm_num [t])] at h
  unfold t at h; linarith

namespace Sky
variable {σ₀ : Arch K} (A : Sky (Grove E) σ₀)

def dawn := A.frost.pull Grove.base Grove.base_map

lemma morning_eq {s : Finset E} (hs : s.Nonempty) : A.morning s = width s := by
  have : CharZero K := σ₀.charZero
  exact Ice.gaussian_full A.dawn hs

def base (v : Flavor K) (t : ℕ+) (ω : (A.law v t).Ω) :=
  ((A.law v t).q ω).pull Grove.base Grove.base_map.isom

variable (sy : A.Symmetric)
include sy

lemma base_shift (v : Flavor K) (t : ℕ+) (ω) {X : Type} [Finite X]
    (L : Layout E X) (T) (z : E) :
    (A.base v t ω).price.real (L.map (· + z)) T =
      (A.base v t ω).price.real L T := by
  have h := sy v t ω (L.map Grove.base) T _ (isometry_add_right z)
  rw [← Layout.map_comp] at h
  rw [base,Quote.pull_real,Quote.pull_real,← Layout.map_comp]
  exact h

lemma dawn_exact :
    ∃ H : ExactPrice E ℂ, PlacementAdd H ∧
      ∀ {X : Type} [Finite X] (L : Layout E X) (T),
        H.real L T = A.dawn.ice.real L T := by
  obtain ⟨ω⟩ := (A.law .cold 1).μ.nonempty
  let q := A.base .cold 1 ω
  have e {X : Type} [Finite X] (L : Layout E X) (T) :
      q.price.real L T = A.dawn.ice.real L T := A.cold 1 ω _ _
  let p := q.toHW (fun s hs => by
    change ((A.law .cold 1).q ω).baseWidth s = _
    rw [A.baseWidth_cold, A.morning_eq hs, Flavor.c, ite_eq_left rfl, add_zero])
  let H : ExactPrice E ℂ := {
    toPrice := p
    hom L T r hr := by
      change q.price.val _ T = OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot _ (q.price.val _ T)
      by_cases n : T = 0
      · simp [n]
      rw [q.price.val_eq_real _ n, q.price.val_eq_real _ n, e, e, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
        A.dawn.hom _ _ hr]
    transl L T z := by
      change q.price.val _ T = q.price.val _ T
      by_cases n : T = 0
      · simp [n]
      rw [q.price.val_eq_real _ n, q.price.val_eq_real _ n]
      exact congrArg _ (A.base_shift sy ..) }
  refine ⟨H, ?_, e⟩
  intro I X _ L T f g
  change q.price.real _ _ ≤ q.price.real _ _ + q.price.real _ _
  rw [e,e,e]
  exact frost_sublinear ..

omit sy in
lemma map_probe {I F : Type} [Fintype I] [Field F] (e : K →+* F) (n : ℕ) :
    e ∘ probe (I := I) (n := n) = probe := by
  ext
  rw [Function.comp_apply]
  unfold probe sync
  split <;> simp

variable (s : Finset E) [Nonempty (↥s)] (n : ℕ)

local notation "x" => (Subtype.val : s → E)
local notation "L" => (Layout.map (test x n) Grove.base)
local notation "m" => Nat.card (Cell s (n + 1))

lemma lower :
    m * (width s * Real.log 2) ≤ A.frost.ice.real L (σ₀ ∘ probe) := by
  obtain ⟨H,ha,e⟩ := A.dawn_exact sy
  have h := lowerProbe ha x n
  rw [show Finset.univ.image x = s from by ext; simp, e] at h
  rw [map_probe]
  exact h

variable (v : Flavor K) (t : ℕ+)

lemma raw_eq (ω) :
    (A.base v t ω).price.real (raw x n) sync =
      m * (((A.law v t).q ω).baseWidth s * Real.log 2) := by
  have ne : (delta : (s → Bit) → v.L) ≠ 0 := by
    intro h; simpa [delta] using congrFun h 0
  let : DecidableEq (↥s) := fun _ _ => Classical.propDecidable _
  rw [raw, sync_as, OAI.NumberTheory.ExtendedRiemannHypothesis.PriceCore.real_tpi _ _ (fun _ => ne)]
  simp_rw [A.base_shift sy]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [show delta = shared s Bit v.L from by ext; simp [delta, shared]]
  change _ * ((A.base v t ω).price.val (Layout.shared x Bit) (shared s Bit v.L)).unbotD 0 = _
  rw [QPrice.val_shared, show (Fintype.card Bit : ℝ) = 2 by simp [Bit,ZMod.card]]
  rfl

local notation "k" => Nat.card (Cell s n)
local notation "c" => Tariff.c (Flavor.tariff v t)

lemma upper (ω) :
    ((A.law v t).q ω).price.real L (v.emb σ₀ ∘ probe) ≤
      m * (((A.law v t).q ω).baseWidth s * Real.log 2) - c * (k * Real.log 2) := by
  have e : Real.log (Nat.card (Syndrome s n)) = k * Real.log 2 := by
    simp [Syndrome, Bit, Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [map_probe, le_sub_iff_add_le, ← A.raw_eq sy, ← e, v.c]
  exact (A.base v t ω).burst mask (mask_local x) mask_inj probe_ne
    (fun a => funext fun g => mask_sync a g)

def ratio (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  Nat.card (Cell I n) / (Nat.card (Cell I (n + 1)) : ℝ)

omit sy in
lemma ratio_tendsto : Tendsto (ratio s) atTop (𝓝 1) := by
  unfold ratio
  simpa [Parity.Cell, Nat.card_fun, div_pow] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow (Nat.card (↥s))

lemma excess_le :
    (A.law v t).excess L probe / (m * Real.log 2) ≤
      A.avgWidth s t v - (width s + c * ratio s n) := by
  have bw := (baseWidth_bounded s).comp (A.law v t).q
  have h := (A.law v t).μ.mono ((A.law v t).bounded ..)
    (((bw.mul (.const _)).const_mul _).sub (.const _)) (A.upper sy s n v t)
  rw [Mean.sub, Mean.const_mul, Mean.mul_const, Mean.const] at h
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ (mul_pos mp (Real.log_pos one_lt_two))]
  refine (sub_le_sub h (A.lower sy s n)).trans_eq ?_
  rw [avgWidth, ratio]
  field_simp
  ring

lemma balance (u : Finset (Flavor K)) (hu : Team u) :
    0 ≤ ∑ w ∈ u, (A.avgWidth s t w - (width s + (w.tariff t).c)) := by
  have h (w) : Tendsto
      (fun j => A.avgWidth s t w - (width s + (w.tariff t).c * ratio s j)) atTop
      (𝓝 (A.avgWidth s t w - (width s + (w.tariff t).c))) := by
    nth_rw 2 [← mul_one (w.tariff t).c]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.add ((ratio_tendsto s).const_mul _))
  refine ge_of_tendsto' (tendsto_finsetSum u (fun w _ => h w)) (fun j => le_trans ?_
    (Finset.sum_le_sum (fun w _ => A.excess_le sy s j w t)))
  rw [← Finset.sum_div]
  exact div_nonneg (A.pf t _ _ probe_int u hu)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le)

end Sky

public theorem parity : Parity := by
  rintro K _ _ _ σ₀ E _ _ _ ⟨A, sy⟩
  refine A.clean sy A.morning_eq ?_
  intro s hs
  have := hs.to_subtype
  exact A.balance sy s

end OAI.NumberTheory.BSD.RADCOM.TPM
