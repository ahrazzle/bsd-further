/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
## Endpoint response decreases at dyadic scales

Concavity of pairing; inside the bin we subtract pairing against
the lower boundary, but this latter pairing is linear as we can
work in a joint flat there. The scalar exponential transform costs a
shift in the midpoint inequality. By `cosh y ≤ exp (y ^ 2 / 2)` this shift is
proportional to the scale, so it disappears on taking the tangent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology

/-- Ultrafilter uniformization from the convergent-parameter criterion. -/
lemma ultra_uniform {B X : Type*} [TopologicalSpace X] {u : Ultrafilter B}
    {s : Set X} (hs : IsCompact s) {P : B → X → Prop}
    (h : ∀ x ∈ s, ∀ f : B → X, (∀ b, f b ∈ s) → Tendsto f u (𝓝 x) →
      ∀ᶠ b in (u : Filter B), P b (f b)) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ s, P b x := by
  rcases s.eq_empty_or_nonempty with h'|⟨x₀,h₀⟩
  · simp [h']
  have pick (b) : ∃ x ∈ s, P b x → ∀ y ∈ s, P b y := by
    by_cases g : ∀ y ∈ s, P b y
    · exact ⟨_, h₀, fun _ => g⟩
    · push Not at g
      obtain ⟨y,hy,hn⟩ := g
      exact ⟨y,hy, fun h => False.elim (hn h)⟩
  choose f hf e using pick
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ b in (u : Filter B), f b ∈ s from .of_forall hf))
  exact (h x hx f hf ht).mono e

/-- Shift paid for the midpoint inequality of the exponential at scale `s` on `[-M, M]`. -/
private def drift (a s M : ℝ) := a * s * M ^ 2 / 2

/-- After division by `exp (a * s * x)` this is `cosh y ≤ exp (y ^ 2 / 2)` at `y = a * s * x`. -/
private lemma mid_exp (a s : ℝ) {M x : ℝ} (hx : x ∈ Set.Icc (-M) M) :
    1 + exp (a * ((s * 2) * x)) ≤ 2 * exp (a * (s * x + s * drift a s M)) := by
  have sq : (a * s * x) ^ 2 ≤ (a * s * M) ^ 2 := by
    rw [mul_pow, mul_pow _ M]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) (sq_nonneg _)
  have h : cosh (a * s * x) ≤ exp ((a * s * M) ^ 2 / 2) :=
    (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right sq zero_le_two))
  calc
    _ = 2 * (exp (a * s * x) * cosh (a * s * x)) := by
      rw [cosh_eq, mul_div_assoc', mul_div_cancel₀ _ two_ne_zero, mul_add, ← exp_add, ← exp_add,
        add_neg_cancel, exp_zero, add_comm]
      ring_nf
    _ ≤ 2 * (exp (a * s * x) * exp ((a * s * M) ^ 2 / 2)) := by gcongr
    _ = _ := by
      rw [← exp_add, drift]
      ring_nf

universe u
variable
  {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L] {D : Input p ι L}

omit [Fintype ι] in
private lemma mid_pair {x y z : F L} {S} (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (I : Seg L) (hi : indic I.fst ∈ S) (h : cadd x y ≤ dil 2 z) :
    (pair (indic I.snd) x - pair (indic I.fst) x) +
      (pair (indic I.snd) y - pair (indic I.fst) y) ≤
      2 * (pair (indic I.snd) z - pair (indic I.fst) z) := by
  have g := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd) h
  change pair (indic I.snd) _ - pair (indic I.fst) _ ≤
    pair (indic I.snd) _ - pair (indic I.fst) _ at g
  rw [pair_dil_right (by norm_num), pair_dil_right (by norm_num),
    pair_comm, pair_comm _ (cadd x y), hs.flat.linear hx hy hi] at g
  rw [pair_comm _ x, pair_comm _ x, pair_comm _ y, pair_comm _ y]
  linear_combination g + pair_cadd x y (indic I.snd)

omit [Fintype ι] in
private lemma mid_pot {a s M : ℝ} (ha : 0 < a) (hp : 0 < s)
    {S} (hs : MaxFlat S) {x y : F L} (hx : x ∈ S) (hy : y ∈ S)
    (cx : Capped x) (cy : InCap (-M) M y) (I : Seg L) (hi : indic I.fst ∈ S) :
    I.d (pot a x) + I.d (pot a (cadd x (dil (s*2) y))) ≤
      2 * I.d (pot a (cadd x (dil s (shift y (drift a s M))))) := by
  let ε := drift a s M
  obtain ⟨μ,m⟩ := hs.scores
  have y₁ := hs.flat.dil_mem hy (s*2)
  have y₂ := hs.flat.dil_mem (hs.shift_mem hy ε) s
  have x₁ := hs.flat.cadd_mem hx y₁
  have x₂ := hs.flat.cadd_mem hx y₂
  have c₁ := cx.cadd (cy.capped.dil (s*2))
  have c₂ := cx.cadd ((cy.capped.shift ε).dil s)
  have f := heat_mem a hs hx cx
  have g := heat_mem a hs x₁ c₁
  have k := heat_mem a hs x₂ c₂
  refine mid_pair hs f g I hi (m.le_of_ae hs (hs.flat.cadd_mem f g) (hs.flat.dil_mem k _) ?_)
  filter_upwards [m.ae_cadd f g, m.ae_dil k (by norm_num : (0:ℝ) ≤ 2),
    ae_heat a hs m hx cx, ae_heat a hs m x₁ c₁, ae_heat a hs m x₂ c₂,
    m.ae_cadd hx y₁, m.ae_cadd hx y₂, m.ae_dil hy (show 0 ≤ s*2 by positivity),
    m.ae_dil (hs.shift_mem hy ε) hp.le, m.ae_shift hy ε, m.ae_cap hs hy cy]
    with ω e d u v w b c l r t m
  rw [e,d,u,v,w,b,c,l,r,t, mul_add a, exp_add, mul_add a, exp_add, mul_add s]
  have hm := mid_exp a s m
  linear_combination (exp (a * ω x) / a) * hm

private lemma Bin.mid_reply (b : Bin D) (n) (i : ι) {s : ℝ} (hp : 0 < s)
    {x} (hx : x ∈ b.I) :
    b.reply n (some i) (s*2) (D.probe (some i)) x ≤
      b.reply n (some i) s (shift (D.probe (some i)) (drift (α p (some i)) s (M p))) x := by
  have hy := D.send_on (b.j n) (D.probe_lives (some i))
  obtain ⟨_,hs,mx,my,mi,-⟩ := D.S.flat_rect (b.disjoint n) (b.supp n (some i)) hy
    (D.S.on_indic.mpr (b.left n)) hy
  have d (s T) : b.reply n (some i) s T x =
      (b.I.left hx).d (b.reply n (some i) s T) := by simp [Seg.d]
  rw [d, d s, d_reply, d_reply, after, after, D.send_shift]
  have e := mid_pot (α_pos p i) hp hs mx my (b.X.cap _)
    (D.send_bound _ (D.probe_bound _)) (b.I.left hx) mi
  linear_combination (1 / (s*2)) * e

lemma Frame.P_double (r : Frame D) (n) (i : ι) {c : ℝ} (hc : 0 < c) (x) :
    r.P n (some i) (2*c) x ≤ r.P n (some i) c x := by
  have shrink : Tendsto (fun b : Bin D => drift (α p (some i)) (b.t * c) (M p)) r.u (𝓝 0) := by
    simpa [drift] using
      (((r.lim_scale c).const_mul (α p (some i))).mul_const (M p ^ 2)).div_const 2
  have lim := r.lim_shift n (some i) hc (D.probe_cap (some i)) shrink x.mem
  rw [zero_mul, add_zero] at lim
  refine le_of_tendsto_of_tendsto' (r.lim_resp n _ (by positivity) (D.probe_cap _) x) lim
    fun b => ?_
  rw [mul_comm 2, ← mul_assoc]
  exact b.mid_reply n i (mul_pos b.pos hc) (x.mem b)

end OAI.NumberTheory.ShaFiniteness.Thermal
