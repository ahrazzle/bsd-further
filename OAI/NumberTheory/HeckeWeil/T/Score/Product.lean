/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

/-!
# Scored product law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y : Type} [Finite X] [Finite Y]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Compare two prices using the same bids indexed by pairs of marginal cuts.
Each bid is a lower bound for both scaled prices. Combining the bids costs
at most the sum of the two marginal errors. -/
private lemma eq_of_pair_bids {a b : WithBot ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ n : ℕ, 0 < n → ∃ F : Marginal V n × Marginal W n → WithBot ℝ,
      n • a ≤ soft w F ∧ n • b ≤ soft w F ∧ ∀ i, F i ≤ n • a ∧ F i ≤ n • b) :
    a = b := by
  have both (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      n • a ≤ n • b + ↑(n * ε) ∧ n • b ≤ n • a + ↑(n * ε) := by
    filter_upwards [eventually_gt_atTop 0, marginal_light V hw (half_pos he),
      marginal_light W hw (half_pos he)] with n hn l k
    obtain ⟨F, ha, hb, bids⟩ := h n hn
    have bound {c} (hc : ∀ i, F i ≤ c) : soft w F ≤ c + ↑(n * ε) := by
      rw [soft_prod, show n * ε = n * (ε / 2) + n * (ε / 2) by ring,
        WithBot.coe_add, ← add_assoc]
      exact l.bound hw fun i => k.bound hw fun j => hc (i, j)
    exact ⟨ha.trans (bound fun i => (bids i).2), hb.trans (bound fun i => (bids i).1)⟩
  exact le_antisymm (le_of_thin fun ε he => (both ε he).mono fun _ h => h.1)
    (le_of_thin fun ε he => (both ε he).mono fun _ h => h.2)

lemma sc_prod (hs : V.Score s) (ht : W.Score t) (T : X → K) (U : Y → K) :
    P.score (V.prod W) (fun i => s i.1 + t i.2) (tmul T U) =
      P.score V s T + P.score W t U := by
  obtain ⟨u, hu, hv⟩ := finite_cover (V.fin.union W.fin)
  have h := P.fold hu
  refine eq_of_pair_bids (V := V) (W := W) h.nonneg fun n hn => ?_
  -- Group words by the two marginal types separately.
  let x (z : Fin n → X × Y) i := (z i).1
  let y (z : Fin n → X × Y) i := (z i).2
  let f (z) := (marginal V (x z), marginal W (y z))
  let b (i : Marginal V n × Marginal W n) := i.1.mark s + i.2.mark t
  have box (i) : Box ((V.prod W).pow n) {z | f z = i} := by
    have left : Box ((V.prod W).pow n) (x ⁻¹' i.1.cell) :=
      i.1.box.pull fun _ _ _ r j => (r j).1
    have right : Box ((V.prod W).pow n) (y ⁻¹' i.2.cell) :=
      i.2.box.pull fun _ _ _ r j => (r j).2
    simpa only [f, Prod.ext_iff, Marginal.cell, Set.preimage_ofPred_eq,
      Set.ofPred_and] using left.inter right
  have mono (i) : Mono (tsumScore (fun j : X × Y => s j.1 + t j.2) n)
      ({z | f z = i}.indicator (tpow (tmul T U) n)) (b i) := by
    refine mono_indicator.mpr ?_
    rintro z (e : f z = i) _
    rw [tsumScore, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Marginal.on hs (show x z ∈ i.1.cell from congrArg Prod.fst e))
      (Marginal.on ht (show y z ∈ i.2.cell from congrArg Prod.snd e))
  let F (i) := P.book.vval ((V.prod W).pow n)
    ({z | f z = i}.indicator (tpow (tmul T U) n)) + ↑(b i)
  -- Each product cut is the tensor product of its two factor cuts.
  have split (p : Marginal V n) (q : Marginal W n) :
      F (p, q) = (P.book.vval (V.pow n) (p.cut T) + ↑(p.mark s)) +
        (P.book.vval (W.pow n) (q.cut U) + ↑(q.mark t)) := by
    simp only [F, b, WithBot.coe_add]
    rw [add_add_add_comm (P.book.vval (V.pow n) _), ← P.rules.vval_tmul]
    congr 1
    refine P.rules.vval_iso (Equiv.arrowProdEquivProdArrow ..) ?_ ?_
    · exact fun _ _ _ => forall_and
    · intro z
      simp [Marginal.cut, Set.indicator, f, x, y, Marginal.cell, Finset.prod_mul_distrib, ite_and]
      split_ifs <;> rfl
  rw [nsmul_add]
  refine ⟨F, ?_, ?_, ?_⟩
  · refine (P.sc_nsmul_le _ _ _ hn).trans ?_
    nth_rw 1 [← sum_bucket f (tpow (tmul T U) n)]
    exact P.sc_cover h (((V.prod W).supp_pow n).trans ((V.supp_prod W).trans hv)) _ b mono
  · rw [soft_prod]
    simp_rw [split, soft_const_add, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
    exact add_le_add (P.cut_soft h (Set.subset_union_left.trans hv) hn hs T)
      (P.cut_soft h (Set.subset_union_right.trans hv) hn ht U)
  · rintro ⟨p, q⟩
    refine ⟨P.sector hn (box _) (mono _), ?_⟩
    rw [split]
    exact add_le_add (P.cut_le hn hs p T) (P.cut_le hn ht q U)

lemma sc_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {V : ∀ i, View E (A i)} {s : ∀ i, A i → ℝ} (hs : ∀ i, (V i).Score (s i)) (T) :
    P.score (View.pi V) (fun x => ∑ i, s i (x i)) (tpi T) = ∑ i, P.score (V i) (s i) (T i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · simp only [Fintype.sum_empty, P.sc_const, P.rules.vval_subsingleton]
    simp
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P.score (V i) (s i) (T i)) i,
    ← sc_pi (fun j : {j // j ≠ i} => hs j) (fun j => T j),
    ← P.sc_prod (hs i) (OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score.pi (fun _ => hs _))]
  refine P.sc_iso (Equiv.piSplitAt i A) ?_
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
  refine fun a x y => ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
  by_cases e : j = i
  · subst j; exact r.1
  · exact r.2 ⟨j, e⟩
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

end Price

end OAI.NumberTheory.HeckeWeil.T
