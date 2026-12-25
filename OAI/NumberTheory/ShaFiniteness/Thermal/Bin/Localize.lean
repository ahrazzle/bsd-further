/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Budget

/-!
## Localization to one bin

Bisect the score band without losing budget: split at an optimizer
(game value adds exactly; values after the probes and values of the
auxiliary game are superadditive). Keep infinitely many probe registers
through this finite process. We won't need a product decomposition by all
bins: continue with one normalized bin for each small step size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter

private lemma bisect {s : Set ℝ} (hs : s.Nonempty) (step : ∀ x ∈ s, x/2 ∈ s)
    (e : ℝ) (he : 0 < e) : ∃ x ∈ s, x ≤ e := by
  by_contra! h
  have lb : e ∈ lowerBounds s := fun x hx => (h x hx).le
  have pos := he.trans_le (le_csInf hs (fun _ hx => lb hx))
  obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt hs (show sInf s < sInf s * 2 by linarith)
  linarith [csInf_le (show BddBelow s from ⟨_,lb⟩) (step x hx)]

universe u
variable
  {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L] (D : Input p ι L)

/-!
### Selecting a block near the supremal variance

Call a block high if its game value is at least `exp ((1/2 + δ) * B)`.
The moment bound leaves room to extend a high block by a probe.
Choose its variance `B` so close to the supremum that every such extension
exceeds the supremum. The extended block can no longer be high, which
gives the upper bound on its game value used in `select`.
-/
namespace Input
variable [Nonempty ι] {B : ℝ} {k : ℕ} {X : Lab p ι L}

private def high : Set ℝ :=
  {B | ∃ k, ∃ X : Lab p ι L, D.adm B k X.x ∧
        exp ((1/2 + δ p) * B) ≤ X.game.value ⊤}

private lemma high_nonempty : (high D).Nonempty :=
  ⟨0, 0, 0, D.empty, by rw [Lab.zero_value, D.S.total_eq, mul_zero, exp_zero]⟩

private lemma cover (h : D.adm B k X.x) :
    ∃ Y, Lab.Covers Y X ∧ Y.game.value ⊤ ≤ exp (B/2 + p.P^2) := by
  obtain ⟨J,hJ,hc,hb⟩ := (D.data h).2.2.2
  obtain ⟨Y,hy,hv⟩ := X.exists_cover J hJ hc
  exact ⟨Y,hy,hv.trans hb⟩

private lemma high_bound (h : B ∈ high D) : B ≤ p.P ^ 2000 - 1 := by
  obtain ⟨k,X,ha,hv⟩ := h
  obtain ⟨Y,hy,hb⟩ := cover D ha
  have e := exp_le_exp.mp ((hv.trans (hy.value ⊤)).trans hb)
  have : δ p * B ≤ p.P ^ 2 := by linear_combination e
  -- `B = P ^ 1000 * (δ * B) ≤ P ^ 1002`, and `P ^ 1002 + 1 ≤ 2 * P ^ 1002 ≤ P ^ 2000`.
  have hP := p.P_pos
  have hB : B ≤ p.P ^ 1002 := by
    have e : B = p.P ^ 1000 * (δ p * B) := by
      unfold δ; rw [← mul_assoc, mul_one_div_cancel (pow_pos hP _).ne', one_mul]
    rw [e, show p.P ^ 1002 = p.P ^ 1000 * p.P ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h1 : 1 ≤ p.P ^ 1002 := one_le_pow₀ p.one_lt_P.le
  have h2 := p.mul_P_pow_le (c := 2) (by norm_num) (a := 1002) (b := 2000) (by norm_num)
  linarith

lemma select (hN : p.P^95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t) (ht' : t ≤ min D.eta (δ p)) :
    ∃ k, ∃ X Y : Lab p ι L, X.Supported (D.box k) ∧ Y.Covers X ∧
      ∀ j, k ≤ j → X.Pays Y (D.reg j) t ⊤ := by
  have hbdd : BddAbove (high D) := ⟨_, fun _ => high_bound D⟩
  obtain ⟨B,hB,near⟩ := exists_lt_of_lt_csSup (high_nonempty D)
    (sub_lt_self _ (pow_pos (mul_pos ht (scale_pos (steps p))) 2))
  have bound := high_bound D hB
  obtain ⟨k,X,ha,hv⟩ := hB
  obtain ⟨Y,hy,hb⟩ := cover D ha
  refine ⟨k,X,Y,(D.data ha).2.1,hy, fun j hj => ?_⟩
  have pw : Y.game.value ⊤ / N ι ^ θ p < δ p * X.game.value ⊤ := by
    have hm : exp (p.P ^ 2) < δ p * N ι ^ θ p := by
      -- `δ = 1 / P ^ 1000 ≥ exp (-P)` and `N ^ θ = exp (log N / P ^ 80) ≥ exp (P ^ 15)`.
      have hP := p.P_pos
      have hδ : exp (-p.P) ≤ δ p := by
        rw [exp_neg]; unfold δ; rw [one_div]
        exact inv_anti₀ (pow_pos hP _) (p.P_pow_le_exp (by norm_num))
      have hθ : exp (p.P ^ 15) ≤ N ι ^ θ p := by
        rw [rpow_def_of_pos (N_pos ι), exp_le_exp]
        unfold θ
        calc p.P ^ 15 = p.P ^ 95 * (1 / p.P ^ 80) := by
              rw [mul_one_div, eq_div_iff (pow_pos hP 80).ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
      have h2 := p.mul_P_pow_le (c := 2) (by norm_num) (a := 2) (b := 15) (by norm_num)
      have h3 : p.P < p.P ^ 2 := by nlinarith [p.one_lt_P]
      calc exp (p.P ^ 2) < exp (-p.P) * exp (p.P ^ 15) := by
            rw [← exp_add, exp_lt_exp]; linarith
        _ ≤ δ p * N ι ^ θ p := mul_le_mul hδ hθ (exp_pos _).le (δ_pos p).le
    have gx : exp (B/2) ≤ X.game.value ⊤ := by
      refine (exp_le_exp.mpr ?_).trans hv
      linear_combination mul_nonneg (δ_pos p).le (D.data ha).1
    rw [div_lt_iff₀ (rpow_pos_of_pos (N_pos ι) _), mul_right_comm]
    rw [exp_add, mul_comm] at hb
    exact hb.trans_lt (mul_lt_mul hm gx (exp_pos _) ((exp_pos _).trans hm).le)
  unfold Lab.Pays
  rw [show (1/2 + 3*δ p) * X.game.value ⊤ =
      (1/2 + 2*δ p) * X.game.value ⊤ + δ p * X.game.value ⊤ by ring]
  refine add_lt_add_of_le_of_lt (avg_le_const fun n => ?_) pw
  let s := t * scale n
  have hs : 0 < s := mul_pos ht (scale_pos _)
  have hs' : s ≤ t := mul_le_of_le_one_right ht.le (scale_le _)
  have hsd := hs'.trans (le_min_iff.mp ht').2
  have hw : D.adm (B + s^2) (j+1) (X.kick s (D.reg j)).x := by
    refine D.extend ha hj hs (hs'.trans (le_min_iff.mp ht').1) ?_
    have : s ^ 2 ≤ 1 := by nlinarith [δ_le_quarter p]
    exact (add_le_add_right this B).trans (le_sub_iff_add_le.mp bound)
  have low : (X.kick s (D.reg j)).game.value ⊤ < exp ((1/2 + δ p) * (B + s^2)) := by
    by_contra! hh
    have e : B + s^2 ≤ sSup (high D) :=
      le_csSup hbdd ⟨_, X.kick s (D.reg j), hw, hh⟩
    refine (sub_lt_iff_lt_add.mp near).not_ge ((add_le_add_right ?_ B).trans e)
    exact pow_le_pow_left₀ (mul_pos ht (scale_pos _)).le
      (mul_le_mul_of_nonneg_left (scale_anti (Nat.lt_succ_iff.mp n.isLt)) ht.le) _
  rw [div_le_iff₀ (pow_pos hs _), sub_le_iff_le_add]
  refine low.le.trans ?_
  rw [mul_add, exp_add]
  refine (mul_le_mul hv (small_exp hs hsd) (exp_pos _).le (X.game.value_nn _)).trans ?_
  exact le_of_eq (by ring)

end Input

/-- A normalized thermal bin with an infinite supply of probes. -/
structure Bin where
  t : ℝ
  pos : 0 < t
  X : Lab p ι L
  Y : Lab p ι L
  covers : Y.Covers X
  I : Seg L
  j : ℕ → ℕ
  inc : StrictMono j
  supp (n) : X.Supported (D.box (j n))
  left (n) : I.fst ∈ D.box (j n)
  right (n) : I.snd ∈ D.box (j n)
  band : X.game.Band I (-(t ^ 4)) 0
  norm : I.d X.game.a = 1
  pays (n) : X.Pays Y (D.reg (j n)) t I

variable [Nonempty ι]

lemma Input.exists_bin (hN : p.P^95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t)
    (ht' : t ≤ min D.eta (δ p)) :
    ∃ b : Bin D, b.t = t := by
  obtain ⟨k,X,Y,hx,hy,hp⟩ := D.select hN t ht ht'
  let good (I : Seg L) := ∃ᶠ j in atTop, X.Pays Y (D.reg j) t I
  let widths : Set ℝ := {w | ∃ (I : Seg L) (z : ℝ), I.fst ∈ D.box k ∧ I.snd ∈ D.box k ∧
                              good I ∧ X.game.Band I (z-w) z}
  have init : widths.Nonempty := by
    obtain ⟨z,hz⟩ := X.exists_band ⊤
    exact ⟨z - -z, ⊤, z, (D.box k).bot_mem, (D.box k).top_mem,
      ((eventually_ge_atTop k).mono (fun _ => hp _)).frequently, by rwa [sub_sub_cancel]⟩
  have step (w) : w ∈ widths → w/2 ∈ widths := by
    rintro ⟨I,z,l,r,g,b⟩
    obtain ⟨x,xm,o⟩ := X.optimal hx l r (z-w/2)
    have hsplit : good (I.left o.mem) ∨ good (I.right o.mem) :=
      frequently_or_distrib.mp (g.mono (fun _ h => h.split o))
    rcases hsplit with h|h
    · exact ⟨I.left o.mem, z, l,xm,h,b.left o⟩
    · refine ⟨I.right o.mem, z-w/2,xm,r,h,?_⟩
      rw [show z-w/2-w/2 = z-w by ring]
      exact b.right o
  obtain ⟨w,⟨I,z,l,r,g,b⟩,hw⟩ := bisect init step (t^4) (pow_pos ht _)
  obtain ⟨j,hj,ok⟩ := extraction_of_frequently_atTop (g.and_eventually (eventually_ge_atTop k))
  have apos : 0 < I.d X.game.a := by
    by_contra! h
    exact (ok 0).1.pos.not_ge (X.game.value_le _ h (b.upper.trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)))
  let c := (exp (z / ρ p) * I.d X.game.a)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have re := X.rebase z cp
  refine ⟨⟨t,ht, X.move z c, Y.move z c, hy.move .., I, j, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun n => (hx.move z c).mono (D.box_mono (ok n).2)
  · exact fun n => D.box_mono (ok n).2 l
  · exact fun n => D.box_mono (ok n).2 r
  · exact (b.rebase re).widen (by linarith) (by linarith)
  · rw [re.a, mul_assoc, inv_mul_cancel₀ (by positivity : exp (z / ρ p) * I.d X.game.a ≠ 0)]
  · exact fun n => (ok n).1.move z cp

open Topology

/-- Ultrafiltered sequence of bins at the origin. -/
structure Frame where
  logN : log (N ι) ≤ p.P ^ 105
  ultra : Ultrafilter (Bin D)
  lim : Tendsto Bin.t (ultra : Filter (Bin D)) (𝓝 0)

lemma Input.frame (hN : log (N ι) ∈ Set.Icc (p.P^95) (p.P^105)) :
    Nonempty (Frame D) := by
  let f := comap (Bin.t : Bin D → ℝ) (𝓝 0)
  have : f.NeBot := by
    refine comap_neBot_iff.mpr (fun s hs => ?_)
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s ∧ 0 < t ∧ t ≤ min D.eta (δ p) :=
      Eventually.and (mem_nhdsWithin_of_mem_nhds hs)
        (Ioc_mem_nhdsGT (lt_min D.eta_pos (δ_pos p)))
    obtain ⟨t,ht,h₁,h₂⟩ := near.exists
    obtain ⟨b,e⟩ := D.exists_bin hN.1 t h₁ h₂
    exact ⟨b,e.symm ▸ ht⟩
  exact ⟨⟨hN.2, Ultrafilter.of f, tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩⟩

end OAI.NumberTheory.ShaFiniteness.Thermal
