/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.BSD.RADCOM.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.BSD.RADCOM.Darboux

/-!
# Threshold optimization game with irreversible extensions

Starting with a stage and a threshold interval, find a chain of near optimizers
that cannot be significantly beaten even on **any extension**. We also capture
the release inequality (the chain's objective on cuts by a term has controlled
rise as more of the chain is released).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Set MeasureTheory
variable {B : Energy.Blocks} {v : Energy.Dims B} (O : Orchard v)

structure Game where
  start : O.Stage
  low : ℝ
  high : ℝ
  f : O.Stage → ℝ → O.Term → ℝ
  m : O.Stage → O.Term → ℝ

namespace Game

variable {O} (G : O.Game)

structure Rules : Prop extends O.Setup where
  lt : G.low < G.high
  mono (i) : Monotone (G.m i)
  range (i U) : G.m i U ∈ Icc 0 2
  stable {i j U} : G.start ≤ i → i ≤ j → O.Fresh i U → ∀ t, G.f j t U = G.f i t U
  affine (i t u U) : G.f i t U - G.f i u U = (u - t) * G.m i U
  supnd (i t U V) : G.f i t U + G.f i t V ≤ G.f i t (U ⊓ V) + G.f i t (U ⊔ V)
  bottom {i U} : G.start ≤ i → O.Fresh i U → G.f i G.high U ≤ G.f i G.high ⊥
  top {i U} : G.start ≤ i → O.Fresh i U → G.f i G.low U ≤ G.f i G.low ⊤

structure Near (i : O.Stage) (t : ℝ) (U : O.Term) (δ : ℝ) : Prop where
  fresh : O.Fresh i U
  good {j V} : i ≤ j → O.Fresh j V → G.f j t V ≤ G.f j t U + δ

structure Chain (i : O.Stage) (p : ℝ → O.Term) (δ : ℝ) : Prop where
  above : G.start ≤ i
  anti : AntitoneOn p (Icc G.low G.high)
  low : p G.low = ⊤
  high : p G.high = ⊥
  near (t) : t ∈ Icc G.low G.high → G.Near i t (p t) δ

namespace Rules

variable {G} (h : G.Rules)
include h

lemma extend {i j t U δ} (hij : i ≤ j) (hu : G.Near i t U δ) :
    G.Near j t U δ :=
  ⟨h.fresh_mono hij hu.fresh, fun le => hu.good (hij.trans le)⟩

lemma greedy {i} (hi : G.start ≤ i) {t δ} (ht : t ≤ G.high) (hd : 0 < δ) :
    ∃ j V, i ≤ j ∧ G.Near j t V δ ∧ (t = G.high → V = ⊥) := by
  rcases ht.lt_or_eq with lt | rfl
  case inr =>
    exact ⟨i, ⊥, le_rfl, ⟨h.fresh_bot _, fun hj hv =>
      (h.bottom (hi.trans hj) hv).trans (le_add_of_nonneg_right hd.le)⟩, fun _ => rfl⟩
  let E := {x | ∃ j V, i ≤ j ∧ O.Fresh j V ∧ x = G.f j t V}
  have ne : E.Nonempty := ⟨_, i, ⊥, le_rfl, h.fresh_bot i, rfl⟩
  have bd : BddAbove E := by
    refine ⟨G.f i G.high ⊥ + (G.high - t) * 2, ?_⟩
    rintro _ ⟨j, V, hj, hv, rfl⟩
    linarith only [h.bottom (hi.trans hj) hv, h.stable hi hj (h.fresh_bot i) G.high,
      h.affine j t G.high V,
      mul_le_mul_of_nonneg_left (h.range j V).2 (sub_nonneg.mpr ht)]
  obtain ⟨_, ⟨j, V, hj, hv, rfl⟩, lb⟩ :=
    exists_lt_of_lt_csSup ne (show sSup E - δ < sSup E by linarith)
  refine ⟨j, V, hj, ⟨hv, ?_⟩, fun he => (lt.ne he).elim⟩
  intro k W hk hw
  rw [h.stable (hi.trans hj) hk hv]
  exact (le_csSup bd ⟨k, W, hj.trans hk, hw, rfl⟩).trans (by linarith)

lemma move {i t U δ s ε} (hu : G.Near i t U δ) (ht : t ≤ s) (he : δ + (s-t)*2 ≤ ε) :
    G.Near i s U ε := by
  refine ⟨hu.fresh, ?_⟩
  intro j V hj hv
  linarith only [he, hu.good hj hv, h.affine j t s V, h.affine j t s U,
    mul_le_mul_of_nonneg_left (h.range j U).2 (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr ht) (h.range j V).1]

lemma trim {i t s U V δ ε} (hu : G.Near i t U δ) (hv : G.Near i s V ε) (ht : t ≤ s) :
    G.Near i s (U ⊓ V) (δ+ε) := by
  refine ⟨h.fresh_inf hu.fresh hv.fresh, ?_⟩
  intro j W hj hw
  have le : G.m j U ≤ G.m j (U ⊔ V) := h.mono j le_sup_left
  linarith only [hv.good hj hw,
    hu.good hj (h.fresh_mono hj (h.fresh_sup hu.fresh hv.fresh)),
    h.affine j t s U, h.affine j t s (U ⊔ V), h.supnd j s U V,
    mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht)]

/-- Extend the chain to the right, spending part of the remaining error at each step. -/
private lemma build {ε : ℝ} (he : 0 < ε) {a : ℝ} (ha : a ≤ G.high)
    {i} (hi : G.start ≤ i) {U δ} (hd : δ < ε / 2)
    (hu : G.Near i a U δ) (endpt : a = G.high → U = ⊥) :
    ∃ j, ∃ p : ℝ → O.Term, i ≤ j ∧ p a = U ∧ p G.high = ⊥ ∧ AntitoneOn p (Icc a G.high) ∧
      ∀ t ∈ Icc a G.high, G.Near j t (p t) ε := by
  -- At a step from a to b, the remaining chain is available for every admissible choice at b.
  revert i hi U δ hd hu endpt
  apply Subdivision.retreat (show 0 < ε / 4 by positivity) ha
  · intro i hi U δ hd hu endpt
    refine ⟨i, fun _ => U, le_rfl, rfl, endpt rfl, fun _ _ _ _ _ => le_rfl, ?_⟩
    exact fun _ ht => h.move hu ht.1 (by linarith [ht.2])
  · intro a b _ hab hb gap ih i hi U δ hd hu _
    obtain ⟨η, hη, lt⟩ := exists_between (sub_pos.mpr hd)
    obtain ⟨j, V, hj, hv, ep⟩ := h.greedy hi hb hη
    have nb := h.trim (h.extend hj hu) hv hab.le
    obtain ⟨k, q, hk, qb, qh, anti, near⟩ :=
      ih (hi.trans hj) (show δ + η < ε / 2 by linarith) nb
        (fun e => by rw [ep e, inf_bot_eq])
    refine ⟨k, fun t => if t < b then U else q t, hj.trans hk, ite_eq_left hab,
      (ite_eq_right (not_lt.mpr hb)).trans qh, ?_, ?_⟩
    · intro t ht u hu' le
      dsimp only
      split
      next lt => rw [ite_eq_left (le.trans_lt lt)]
      next ge =>
        have ub : u ∈ Icc b G.high := ⟨not_lt.mp ge, hu'.2⟩
        split
        · exact (anti ⟨le_rfl, hb⟩ ub ub.1).trans (qb.trans_le inf_le_left)
        next ge' => exact anti ⟨not_lt.mp ge', ht.2⟩ ub le
    · intro t ht
      dsimp only
      split
      next lt =>
        exact h.move (h.extend (hj.trans hk) hu) ht.1
          (by linarith)
      next ge => exact near _ ⟨not_lt.mp ge, ht.2⟩

lemma chain {δ : ℝ} (hd : 0 < δ) : ∃ i p, G.Chain i p δ := by
  obtain ⟨i, p, hi, lo, ep, anti, near⟩ :=
    h.build hd h.lt.le le_rfl (half_pos hd)
      ⟨h.fresh_top _, fun hj hv => by simpa using h.top hj hv⟩ (fun e => (h.lt.ne e).elim)
  exact ⟨i, p, hi, anti, lo, ep, near⟩

end Rules

def ob (j : O.Stage) (p : ℝ → O.Term) (V : O.Term) (L t : ℝ) : ℝ :=
  G.f j t (V ⊓ p t) - L * G.f j t (p t)

def rate (j : O.Stage) (p : ℝ → O.Term) (V : O.Term) (L t : ℝ) : ℝ :=
  G.m j (V ⊓ p t) - L * G.m j (p t)

/-- An ε-maximizing chain, with release accuracy also ε. -/
structure Releasing (i : O.Stage) (p : ℝ → O.Term) (ε : ℝ) : Prop extends G.Chain i p ε where
  integrable (j V L) : IntervalIntegrable (G.rate j p V L) volume G.low G.high
  release {j V L t u}
    : i ≤ j → O.Fresh j V → L ∈ Icc 0 1 → G.low ≤ t → t ≤ u → u ≤ G.high
      → G.ob j p V L t - G.ob j p V L u ≤ (∫ v in t..u, G.rate j p V L v) + ε

namespace Rules

variable {G} (h : G.Rules)
include h

lemma one_step {δ i p} (hd : 0 ≤ δ) (hp : G.Chain i p δ)
    {j V L t u} (hj : i ≤ j) (hv : O.Fresh j V) (hL : L ∈ Icc 0 1)
    (ht : G.low ≤ t) (le : t ≤ u) (hu : u ≤ G.high) :
    G.ob j p V L t - G.ob j p V L u ≤
      (u-t)*(G.m j (V ⊓ p t) - L*G.m j (p u)) + 2*δ := by
  have tm : t ∈ Icc G.low G.high := ⟨ht, le.trans hu⟩
  have um : u ∈ Icc G.low G.high := ⟨ht.trans le, hu⟩
  have nt := hp.near t tm
  have nu := hp.near u um
  have ft := h.fresh_mono hj nt.fresh
  have fu := h.fresh_mono hj nu.fresh
  have cmp := h.supnd j u (V ⊓ p t) (p u)
  rw [inf_assoc, inf_eq_right.mpr (hp.anti tm um le)] at cmp
  unfold ob
  linarith only [cmp, nu.good hj (h.fresh_sup (h.fresh_inf hv ft) fu),
    mul_le_mul_of_nonneg_left (nt.good hj fu) hL.1,
    congrArg (L * ·) (h.affine j t u (p u)),
    h.affine j t u (V ⊓ p t),
    mul_le_mul_of_nonneg_right hL.2 hd]

theorem releasing {ε : ℝ} (he : 0 < ε) : ∃ i p, G.Releasing i p ε := by
  let r := ε / 8
  let steps := 1 + (G.high - G.low) / r
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < steps := by
    dsimp [steps]
    linarith only [div_nonneg (sub_nonneg.mpr h.lt.le) hr.le]
  let δ := min ε ((ε / 4) / steps)
  have hd : 0 < δ := lt_min he (div_pos (by positivity) hs)
  have de : δ ≤ ε := min_le_left ..
  obtain ⟨i, p, hp⟩ := h.chain hd
  have am (j) : AntitoneOn (fun t => G.m j (p t)) (Icc G.low G.high) := fun _ hs _ ht le =>
    h.mono j (hp.anti hs ht le)
  have av (j V) : AntitoneOn (fun t => G.m j (V ⊓ p t)) (Icc G.low G.high) := fun _ hs _ ht le =>
    h.mono j (inf_le_inf le_rfl (hp.anti hs ht le))
  refine ⟨
    i,
    p,
    ⟨
      hp.above,
      hp.anti,
      hp.low,
      hp.high,
      fun t ht => h.move (hp.near t ht) le_rfl (by linarith only [de])
    ⟩,
    ?_,
    ?_
  ⟩
  · intro j V L
    rw [← uIcc_of_le h.lt.le] at am av
    exact (av j V).intervalIntegrable.sub ((am j).intervalIntegrable.const_mul L)
  · intro j V L t u hj hv hL ht le hu
    apply (Darboux.quadrature (av j V)
      (g := fun t => L * G.m j (p t))
      (fun _ hs _ ht le => mul_le_mul_of_nonneg_left (am j hs ht le) hL.1)
      (fun ht => h.one_step hd.le hp hj hv hL ht)
      (by positivity) hr ht le hu).trans
    rw [add_assoc]
    apply add_le_add le_rfl
    have osc (U W) : G.m j U - G.m j W ≤ 2 := (sub_le_self _ (h.range j W).1).trans (h.range j U).2
    rw [← mul_sub]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (osc _ _) (mul_le_mul_of_nonneg_left (osc _ _) hL.1))
        (by positivity))
      le_rfl).trans
    have step_le : 1 + (u - t) / r ≤ steps := by
      exact add_le_add (show (1 : ℝ) ≤ 1 from le_rfl)
        (div_le_div_of_nonneg_right (sub_le_sub hu ht) hr.le)
    have err_bound := mul_le_mul_of_nonneg_right step_le (show 0 ≤ 2 * δ by positivity)
    have hδ : δ * steps ≤ ε / 4 :=
      (le_div_iff₀ hs).mp (min_le_right ε ((ε / 4) / steps))
    have osc_cost : r * (2 + L * 2) ≤ ε / 2 := by
      dsimp [r]
      linarith only [mul_le_mul_of_nonneg_right hL.2 he.le]
    have err_cost : (1 + (u - t) / r) * (2 * δ) ≤ ε / 2 := by
      linarith only [err_bound, hδ]
    linarith only [osc_cost, err_cost]

end Rules
end Game
end OAI.NumberTheory.BSD.RADCOM.Orchard
