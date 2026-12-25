/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Product

/-!
# Scored sum laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X] [Fintype I]
variable {V : View E X} {s : X → ℝ}
variable {n : ℕ}

variable {u : Finset E} {w : ℝ}

omit [Fintype I] in
lemma sc_word (hs : V.Score s) (A : I → X → K) (f : Fin n → I) :
    P.score (V.pow n) (tsumScore s n) (word A f) = ∑ i, P.score V s (A (f i)) :=
  P.sc_pi (fun _ => hs) _

lemma sc_fold (h : Fold P.book u w) (hv : V.supp ⊆ u) (hs : V.Score s)
    (A : I → X → K) :
    P.score V s (∑ i, A i) ≤ soft w (fun i => P.score V s (A i)) := by
  refine P.le_of_cuts hs fun n _ m => ?_
  rw [Marginal.cut, sum_word, ind_sum, OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft]
  refine (add_le_add (h.vbound ((V.supp_pow n).trans hv) _) le_rfl).trans ?_
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono h.nonneg fun f => ?_
  rw [← P.sc_word hs, ← P.sc_mono (m.mono hs _)]
  exact P.sc_box m.box _ _

lemma sc_sum_le (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    (A : I → X → K) :
    P.score V s (∑ i, A i) ≤ soft (width u + C.c) (fun i => P.score V s (A i)) +
      ↑(u.card * C.c * Real.log (Nat.card I)) := by
  refine (P.sc_fold (P.fold_sharp hu) hv hs A).trans (le_add_of_nonneg_right ?_)
  exact WithBot.coe_nonneg.mpr
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C.c_nonneg) (log_natCard_nonneg _))

lemma sc_direct (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    {A : I → X → K} (hd : DisjointFamily u V A) :
    P.score V s (∑ i, A i) = soft (width u + C.c) (fun i => P.score V s (A i)) := by
  have hw := add_nonneg (Width.nonneg u) C.c_nonneg
  have direct (n) (m : Marginal V n) :
      P.book.vval (V.pow n) (∑ f, m.cell.indicator (word A f)) =
        soft (width u + C.c) (fun f => P.book.vval (V.pow n) (m.cell.indicator (word A f))) := by
    refine (P.split hu).vdirect ((V.supp_pow n).trans hv) ?_
    intro a ha i j x y r hx hy
    have hi : word A i x ≠ 0 := fun e => hx (by simp only [Set.indicator, e, ite_self])
    have hj : word A j y ≠ 0 := fun e => hy (by simp only [Set.indicator, e, ite_self])
    exact funext fun k => hd a ha _ _ _ _ (r k)
      (fun z => hi (Finset.prod_eq_zero (Finset.mem_univ k) z))
      (fun z => hj (Finset.prod_eq_zero (Finset.mem_univ k) z))
  refine le_antisymm (P.sc_fold (P.fold_sharp hu) hv hs A) ?_
  apply le_of_thin
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V hw he] with n hn l
  let F (f : Fin n → I) (m : Marginal V n) :=
    P.book.vval (V.pow n) (m.cell.indicator (word A f)) + ↑(m.mark s)
  have word_le (f : Fin n → I) :
      ∑ i, P.score V s (A (f i)) ≤ soft (width u + C.c) (F f) := by
    rw [← P.sc_word hs, ← sum_bucket (marginal V) (word A f)]
    refine (P.sc_fold (P.fold_sharp hu) ((V.supp_pow n).trans hv) (hs.pow n) _).trans_eq ?_
    exact soft_congr (fun m => P.sc_mono (m.mono hs _))
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft]
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw word_le).trans ?_
  rw [soft_comm]
  have cut (m) : soft (width u + C.c) (fun f => F f m) ≤ n • P.score V s (∑ i, A i) := by
    unfold F
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, ← direct, ← ind_sum, ← sum_word]
    exact P.cut_le hn hs m _
  exact l.bound hw cut

lemma sc_fiber (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    {f : X → I} (hf : ∀ a ∈ u, V.Has a f) (T : X → K) :
    P.score V s T = soft (width u + C.c) (fun i => P.score V s ({x | f x = i}.indicator T)) := by
  rw [← P.sc_direct hu hv hs, sum_bucket]
  intro a ha i j x y r hx hy
  replace hx : f x = i ∧ T x ≠ 0 := by simpa [Set.indicator] using hx
  replace hy : f y = j ∧ T y ≠ 0 := by simpa [Set.indicator] using hy
  exact hx.1.symm.trans ((hf a ha r).trans hy.1)

lemma ghz_score (hu : u.Nonempty) (s : I → ℝ) (T : I → K) :
    P.score (ghzView u I) s T = soft (width u + C.c) (fun x => C.scalar (T x) + ↑(s x)) := by
  obtain ⟨a, ha⟩ := hu
  rw [P.sc_fiber (V := ghzView u I) (s := s) ⟨a, ha⟩ (View.supp_copies u id)
    (.site a (fun _ _ r => congrArg s (r ha)))
    (f := id) (fun _ h => View.has_copies h _)]
  refine soft_congr fun i => ?_
  rw [← P.sc_single (ghzView u I)]
  congr 1; ext x; by_cases h : x = i <;> simp [h]

lemma sc_atom (e : E) (s : X → ℝ) (T : X → K) :
    P.score (View.atom e X) s T = C.marks s T := by
  let := Fintype.ofFinite X
  rw [show View.atom e X = ghzView {e} X by ext; simp [ghzView],
    P.ghz_score (Finset.singleton_nonempty e), width_singleton, zero_add, C.marks_eq]

end Price

end OAI.NumberTheory.HeckeWeil.T
