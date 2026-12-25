/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Sigma
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.MonotoneLift
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted

/-!
# Approximation with limiting slope and order

Work with sequences only. Approximate regular targets together with
their vertical degrees by templates together with their limiting
slopes. By modularity and upper semicontinuity, for ordered targets
we can take meets and joins and retain the convergence. Thus we may
keep order on path nodes (and keep endpoints exact).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk.World
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable
  {s : Kit} {Ω : Samples} {D C : Type} {a : D → C} [Finite D]
  {G : Sheet} [G.Length]
  {U : Ultrafilter (HMat D)}
  (w : World s Ω a G)

structure Approx
    (U : Ultrafilter (HMat D)) (i : ℕ → w.r.Idx) (X : G.Cut) (p : ∀ n, (w.r.stage (i n)).Tpl)
    : Prop where
  reg : w.v.Reg X
  cut : Tendsto (fun n => w.r.eval (i n) (p n)) atTop (𝓝 X)
  degree : Tendsto (fun n => w.sigma U (p n)) atTop (𝓝 (w.v.deg X))

variable {i j : ℕ → w.r.Idx} [s.Law] (hU : Hess.Generic U)
include hU

variable {w} in
lemma Approx.lift {X p} (h : w.Approx U i X p)
    {e : ∀ n, (w.r.stage (i n)).Ext (w.r.stage (j n))}
    (he : ∀ n, w.r.Fits (i n) (j n) (e n)) :
    w.Approx U j X (fun n => (e n).lift (p n)) :=
  ⟨h.reg,
   h.cut.congr (fun n => (he n _).symm),
   h.degree.congr (fun n => (w.sigma_lift hU (e n) _).symm)⟩

variable [Finite C]

lemma exists_approx {X} (h : w.v.Reg X) :
    ∃ i p, w.Approx U i X p := by
  obtain ⟨i, p, Q, hs, ht, hl, hh⟩ := w.recover.recover h
  refine ⟨i, p, h, ht, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hl.inner (𝕜 := ℝ) tendsto_const_nhds)
    (hh.inner (𝕜 := ℝ) tendsto_const_nhds)
    (fun n => w.sigma_strong hU (hs n))
    (fun n => w.sigma_le hU _)

lemma batch {ι : Type*} [Finite ι] {x : ι → G.Cut} (hx : ∀ k, w.v.Reg (x k))
    (root : w.r.Idx) :
    ∃ j, (∀ n, w.r.Le root (j n)) ∧ ∀ k, ∃ p, w.Approx U j (x k) p := by
  choose i p hp using fun k => w.exists_approx hU (hx k)
  choose j hj using fun n =>
    w.law.directed_finite (fun k : Option ι => k.elim root fun a => i a n)
  refine ⟨j, fun n => hj n none, fun k => ?_⟩
  choose e he using fun n => show w.r.Le (i k n) (j n) from hj n (.some k)
  exact ⟨_, (hp k).lift hU he⟩

lemma approx_upper {X} (hr : w.v.Reg X) {p : ∀ n, (w.r.stage (i n)).Tpl}
    (ht : Tendsto (fun n => w.r.eval (i n) (p n)) atTop (𝓝 X)) (b) (hb : w.v.deg X < b) :
    ∀ᶠ n in atTop, w.sigma U (p n) < b := by
  have h : Tendsto (fun n => w.r.eval (i n) (p n)) atTop (𝓝[{X | w.v.Reg X}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => w.recover.ok _ _⟩
  filter_upwards [h.eventually (w.weak.usc _ hr b hb)] with n hn
    using (w.sigma_le hU _).trans_lt hn

omit hU in
private lemma pair {f g : ℕ → ℝ} {x y : ℝ}
    (h : Tendsto (fun n => f n + g n) atTop (𝓝 (x+y)))
    (hf : ∀ b > x, ∀ᶠ n in atTop, f n < b) (hg : ∀ b > y, ∀ᶠ n in atTop, g n < b) :
    Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 y) := by
  have hx : Tendsto f atTop (𝓝 x) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, hf⟩
    obtain ⟨b, hy, hb⟩ := exists_between (show y < x+y-a by linarith)
    filter_upwards [(tendsto_order.mp h).1 (a+b) (by linarith), hg b hy] with n h₁ h₂
    linarith
  exact ⟨hx, by simpa using h.sub hx⟩

variable {w} in
lemma Approx.clean {X Y p q} (hx : w.Approx U i X p) (hy : w.Approx U i Y q)
    (hle : X ≤ Y) :
    w.Approx U i X (fun n => p n ⊓ q n) ∧ w.Approx U i Y (fun n => p n ⊔ q n) := by
  have hi : Tendsto (fun n => w.r.eval (i n) (p n ⊓ q n)) atTop (𝓝 X) := by
    simpa only [w.law.inf, inf_eq_left.mpr hle] using hx.cut.inf_nhds hy.cut
  have hs : Tendsto (fun n => w.r.eval (i n) (p n ⊔ q n)) atTop (𝓝 Y) := by
    simpa only [w.law.sup, sup_eq_right.mpr hle] using hx.cut.sup_nhds hy.cut
  obtain ⟨hi', hs'⟩ := pair
    ((hx.degree.add hy.degree).congr fun n => (w.sigma_val hU (p n) (q n)).symm)
    (w.approx_upper hU hx.reg hi) (w.approx_upper hU hy.reg hs)
  exact ⟨⟨hx.reg, hi, hi'⟩, ⟨hy.reg, hs, hs'⟩⟩

variable
  {N : Type} [Fintype N] [LinearOrder N] [OrderBot N] [OrderTop N] [Nontrivial N] {B : N → G.Cut}

lemma nodes_of_approx (F : ∀ n, w.frame (i n)) (hK : w.Approx U i (B ⊥) (fun n => (F n).K))
    (hT : w.Approx U i (B ⊤) (fun n => (F n).T)) (hm : Monotone B)
    (h : ∀ k, ∃ p, w.Approx U i (B k) p) :
    ∃ b : ∀ n, N → (w.r.stage (i n)).Tpl,
      (∀ n, Nodes (F n) (b n)) ∧ (∀ k, w.Approx U i (B k) (fun n => b n k)) := by
  let : BoundedOrder N := {}
  have (n : ℕ) : Fact ((F n).K ≤ (F n).T) := ⟨(F n).input.le⟩
  let Y := ∀ n : ℕ, Set.Icc (F n).K (F n).T
  let R (p : Y) (k : N) := w.Approx U i (B k) (fun n => (p n).1)
  have lift (k : N) : ∃ p, R p k := by
    obtain ⟨p, hp⟩ := h k
    have low := (hp.clean hU hT (hm le_top)).1
    exact ⟨fun n => ⟨(F n).K ⊔ p n ⊓ (F n).T, le_sup_left,
      sup_le (F n).input.le inf_le_right⟩, (hK.clean hU low (hm bot_le)).2⟩
  have join : ∀ ⦃p q x z⦄, R p x → R q z → x ≤ z → R (p ⊔ q) z := by
    intro p q x z hp hq hxz
    exact (Approx.clean hU hp hq (hm hxz)).2
  obtain ⟨f, mono, bot, top, ok⟩ :=
    exists_monotone_lift_bounded R Set.finite_univ (fun k _ => lift k) join hK hT
  exact ⟨fun n k => (f k n).1,
    fun n => ⟨fun _ _ hxy => mono hxy n, congrArg (fun y : Y => (y n).1) bot,
      congrArg (fun y : Y => (y n).1) top⟩, fun k => ok k (Set.mem_univ _)⟩

lemma approx_nodes {ι : Type*} [Finite ι] {x : ι → G.Cut} (hx : ∀ a, w.v.Reg (x a))
    {k : w.r.Idx} (F : w.frame k)
    (hB : Label B w.v (w.r.eval k F.K) (w.r.eval k F.T)) :
    ∃ (j : ℕ → w.r.Idx)
      (e : ∀ n, (w.r.stage k).Ext (w.r.stage (j n)))
      (b : ∀ n, N → (w.r.stage (j n)).Tpl),
      (∀ n, w.r.Fits k (j n) (e n)) ∧
      (∀ n, Nodes (F.lift (e n)) (b n)) ∧
      (∀ l, w.Approx U j (B l) (fun n => b n l)) ∧
      (∀ a, ∃ p, w.Approx U j (x a) p) := by
  have hm : ∀ a, w.v.Reg (Sum.elim B x a) := by rintro (l|a); exact hB.reg _; exact hx _
  obtain ⟨j, hj, hp⟩ := w.batch hU hm k
  choose e he using hj
  have h (A : (w.r.stage k).Tpl) (hA : w.sigma U A = w.v.deg (w.r.eval k A)) :
      w.Approx U j (w.r.eval k A) (fun n => (e n).lift A) := by
    have h₀ : w.Approx U (fun _ => k) (w.r.eval k A) (fun _ => A) :=
      ⟨w.recover.ok k A, tendsto_const_nhds, hA ▸ tendsto_const_nhds⟩
    exact h₀.lift hU he
  obtain ⟨b, hn, hb⟩ := w.nodes_of_approx hU (fun n => F.lift (e n))
    (by rw [hB.bot]; exact h F.K (w.sigma_K hU F))
    (by rw [hB.top_eq]; exact h F.T (w.sigma_T hU F))
    hB.mono (fun l => hp (.inl l))
  exact ⟨j, e, b, he, hn, hb, fun a => hp (.inr a)⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Walk.World
