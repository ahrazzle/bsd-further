/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Stage
import OAI.NumberTheory.BSD.RADCOM.Midpoint
import OAI.NumberTheory.BSD.RADCOM.C04.First.KoszulProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldProof

/-!
# Uniform width increments
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

/-- Concavity doubles upper increment estimates going left; a bounded-below
concave function also has nonnegative increments going right. -/
private lemma width_estimate {v : ℝ} (f : ℝ → ℝ)
    (conc : ∀ x ≥ v, ∀ s ≥ 0, f x + f (x+s+s) ≤ 2 * f (x+s))
    {L H : ℝ} (range : ∀ x ≥ v, f x ∈ Icc L H)
    (n : ℕ) (x s : ℝ) (hs : 0 ≤ s) (hx : v + 2^n*s ≤ x) :
    0 ≤ f (x+s) - f x ∧ 2^n * (f (x+s) - f x) ≤ H - L := by
  have ha : v ≤ x := (le_add_of_nonneg_right (by positivity)).trans hx
  constructor
  · refine sub_nonneg.mpr (sub_nonpos.mp (le_of_double (P := fun u : ℝ => 0 ≤ u)
      (f := fun u => f x - f (x + u)) (B := f x - L) ?_ ?_ hs))
    · exact fun u hu => sub_le_sub_left (range _ (ha.trans (le_add_of_nonneg_right hu))).1 _
    · intro u hu
      exact ⟨u + u, add_nonneg hu hu, by rw [← add_assoc]; linarith only [conc x ha u hu]⟩
  · rcases hs.eq_or_lt with h | h
    · simpa [← h] using (sub_nonneg.mpr ((range _ ha).1.trans (range _ ha).2))
    have hl := le_sub_iff_add_le.mpr hx
    have m := secant_of_midpoint (f := fun x => -f x)
      (sub_le_self x (by positivity : 0 ≤ 2^n*s)) (le_add_of_nonneg_right hs)
      (fun _ ht _ => neg_le_neg (range _ (hl.trans ht)).1)
      (by
        intro t u ht hu _
        rw [add_comm t u, add_comm t (u + t)]
        linarith only [conc u (hl.trans hu) t ht])
    apply le_of_mul_le_mul_left _ h
    linarith only [m, mul_le_mul_of_nonneg_left (sub_le_sub (range _ ha).2 (range _ hl).1) hs]

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

namespace Stage

variable (G : Stage C D a c w) {v : ℝ}

lemma lower_bound (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v)
    {q} (hq : E.PGood q) (hqv : 2 * M.B.h * lg q < v) :
    (v - 2 * M.B.h * lg q) * M.B.avgNu * len (G.run M) ≤ G.amt v M := by
  apply (ENNReal.ofReal_le_iff_le_toReal (G.bill_finite _ hw hv)).mp
  refine le_fee fun y hy => ?_
  have h := ENNReal.tendsto_ofReal (hy.const_mul (2 * v * M.B.nuHi))
  rw [mul_zero, ENNReal.ofReal_zero] at h
  refine le_trans ?_ (add_zero _).le
  refine le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal
    ((G.tendsto_len hw hv).const_mul _)) ((tendsto_ultraliminf _).add h) ?_
  filter_upwards [G.base, G.setup.unram q hq] with n ⟨_,here⟩ hu
  rw [dist_comm]
  exact here.price.lower q hu hqv
    (here.page.hom_desc hv _ (fun _ => rational here.sub M.P) (M.desc _)) _

lemma step (M) (p q) (hv : M.B.mass ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ n in G.U, (G.T n).TwoStep p q s
      (G.cut v M n) (G.cut (v+s) M n) (G.cut (v+s+s) M n) := by
  filter_upwards [G.base] with n ⟨_,h⟩
  constructor <;> apply h.page.step_desc _ _ (fun _ => rational h.sub M.P) (M.desc _) hs
    <;> linarith

variable [AngleAPI.{1, 0}]

lemma concave (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v)
    {s} (hs : 0 ≤ s) : G.amt v M + G.amt (v+s+s) M ≤ 2 * G.amt (v+s) M := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne Nat.Primes
  have hb : G.bill v M + G.bill (v+s+s) M ≤ 2 * G.bill (v+s) M :=
    fee_concave G.setup.valid hpq hs (M.B.mass_nonneg.trans hv) rfl rfl (G.step M p q hv hs)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (G.bill_finite _ hw (by linarith))) hb
  rw [ENNReal.toReal_add (G.bill_finite _ hw hv) (G.bill_finite _ hw (by linarith)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  exact h

lemma increment
    (M : Motif E k) {s ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
    ∀ᶠ w in atTop, ∀ (G : Stage C D a c w) (v : ℝ), w ≤ v →
      let f := len (G.run M) * (M.B.avgNu * s)
      G.amt (v+s) M - G.amt v M ∈ Icc f (f + ε * G.scale) := by
  obtain ⟨q,hq⟩ := E.eventually_pgood.exists

  let t := max M.B.mass (2 * M.B.h * lg q + 1)
  let L := -(2 * M.B.h * lg q) * M.B.avgNu
  let H := std D a M.B M.P 0
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M.B.mass * |H-L| / ε) one_lt_two
  rw [div_lt_iff₀ he] at hn
  filter_upwards [eventually_ge_atTop (t + 2^n*s)] with w hw G v hv
  have hv' := hw.trans hv
  have h0 : M.B.mass ≤ t := le_max_left ..
  have hw' : M.B.mass ≤ w :=
    h0.trans ((le_add_of_nonneg_right (by positivity)).trans hw)
  let u := len (G.run M)
  let f := fun x => G.amt x M - u * (M.B.avgNu * x)
  have conc : ∀ x ≥ t, ∀ r ≥ 0, f x + f (x+r+r) ≤ 2 * f (x+r) := by
    intro x hx r hr
    unfold f
    linarith only [G.concave M hw' (h0.trans hx) hr]
  have hr : ∀ x ≥ t, f x ∈ Icc (u * L) (u * H) := by
    intro x hx
    have lo := G.lower_bound M hw' (h0.trans hx) hq
      ((lt_add_of_pos_right _ one_pos).trans_le ((le_max_right ..).trans hx))
    have hi := G.std_bound M hw' (h0.trans hx)
    constructor
    · unfold f u L
      linarith only [lo]
    · rw [show std D a M.B M.P x = H + M.B.avgNu * x by unfold H std boxRate; ring] at hi
      unfold f u
      linarith only [hi]
  obtain ⟨lo,hi⟩ := width_estimate f conc hr n v s hs hv'
  have hi' : f (v+s) - f v ≤ ε * G.scale := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    apply hi.trans
    calc
      _ = u * (H-L) := (mul_sub ..).symm
      _ ≤ u * |H-L| := mul_le_mul_of_nonneg_left (le_abs_self _) (len_nonneg _)
      _ ≤ (G.scale * M.B.mass) * |H-L| :=
        mul_le_mul_of_nonneg_right (G.len_cap M hw') (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, ← mul_assoc _ ε, mul_comm _ G.scale]
        exact mul_le_mul_of_nonneg_left hn.le G.scale_nonneg
  unfold f u at lo hi'
  constructor <;> linarith only [lo, hi']

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
