/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace Sweep

open Filter Topology

/- Closeness to a multiple of `p` is measured by the norm on the circle `AddCircle p`. -/

lemma circle_small (p : ℝ) {x ε : ℝ} (h : |x| ≤ ε) : ‖(x : AddCircle p)‖ ≤ ε :=
  QuotientAddGroup.norm_mk_le_norm.trans h

variable {I : Type}

/-- In a compact group the multiples of an element return arbitrarily close to zero. -/
lemma recur [Finite I] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    {ε : ℝ} (h : 0 < ε) (M : ℝ) :
    ∃ t : ℝ, M ≤ t ∧ ∀ i, ‖(t : AddCircle (p i))‖ ≤ ε := by
  have (i : I) : Fact (0 < p i) := ⟨hp i⟩
  have near : ∀ᶠ g : ∀ i, AddCircle (p i) in 𝓝 0, ∀ i, ‖g i‖ < ε :=
    eventually_all.mpr fun i =>
      (continuous_apply i).norm.tendsto' 0 0 norm_zero |>.eventually (gt_mem_nhds h)
  obtain ⟨n, hn, hM⟩ := (((mapClusterPt_zero_atTop_nsmul fun i => ((1 : ℝ) : AddCircle (p i)))
    |>.frequently near).and_eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M))).exists
  exact ⟨n, hM, fun i => by simpa [← AddCircle.coe_nsmul] using (hn i).le⟩

variable {A : Type}

structure Source (A : Type) where
  period : A → ℝ
  pos : ∀ a, 0 < period a
  late (δ : ℝ) (h : 0 < δ) : ∀ᶠ t in atTop, ∃ a, |period a - t| ≤ δ

lemma Source.next (S : Source A) [Finite I] (a : I → A) (δ : ℝ)
    {ε : ℝ} (h : 0 < ε) :
    ∃ b, ∀ i, ‖((S.period b - δ : ℝ) : AddCircle (S.period (a i)))‖ ≤ ε := by
  obtain ⟨M, e⟩ := eventually_atTop.mp (S.late _ (half_pos h))
  obtain ⟨t, ht, g⟩ := recur (S.period ∘ a) (fun _ => S.pos _) (half_pos h) (M - δ)
  obtain ⟨b, hb⟩ := e (t + δ) (by linarith)
  refine ⟨b, fun i => ?_⟩
  rw [show S.period b - δ = t + (S.period b - (t + δ)) by ring, AddCircle.coe_add]
  exact (norm_add_le_of_le (g i) (circle_small _ hb)).trans_eq (add_halves ε)

namespace Source

variable [Finite I] (S : Source A)

lemma dense_fin (s : Finset I) {ε : ℝ} (h : 0 < ε) :
    ∃ (a : I → A) (R : ℝ), 0 ≤ R ∧ ∀ x : I → ℝ, ∃ t ∈ Set.Icc 0 R,
      ∀ i ∈ s, ‖((t - x i : ℝ) : AddCircle (S.period (a i)))‖ ≤ ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨_, a, _⟩ := (S.late _ h).exists
    exact ⟨fun _ => a, 0, le_rfl, fun _ => ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩⟩
  | @insert i s hi ih =>
    let δ := ε / 3
    have pos : 0 < δ := by unfold δ; positivity
    obtain ⟨a, R, R0, g⟩ := ih pos
    obtain ⟨L, hL⟩ := exists_nat_gt (R / δ)
    have L0 := lt_of_le_of_lt (div_nonneg R0 pos.le) hL
    obtain ⟨b, step⟩ := S.next a δ (div_pos pos L0)
    have bp := S.pos b
    have : Fact (0 < S.period b) := ⟨bp⟩
    refine ⟨Function.update a i b, S.period b + L * S.period b, by positivity, ?_⟩
    intro x
    obtain ⟨u, ⟨hz0, hz⟩, e⟩ : (x i : AddCircle (S.period b)) ∈ _ '' Set.Icc 0 (0 + S.period b) :=
      AddCircle.coe_image_Icc_eq (S.period b) 0 ▸ Set.mem_univ _
    rw [zero_add] at hz
    obtain ⟨t, ⟨t0, tt⟩, hit⟩ := g (fun j => x j - u)
    let n := ⌊t / δ⌋₊
    have ne : (n : ℝ) ≤ t / δ := Nat.floor_le (by positivity)
    have le := ne.trans ((div_le_div_of_nonneg_right tt pos.le).trans hL.le)
    have err : |(n : ℝ) * δ - t| ≤ δ := by
      rw [abs_le]
      have ne' : t / δ < n + 1 := Nat.lt_floor_add_one _
      constructor
      · linarith [(div_lt_iff₀ pos).mp ne']
      · linarith [(le_div_iff₀ pos).mp ne]
    refine ⟨u + n * S.period b, ⟨add_nonneg hz0 (by positivity),
      add_le_add hz (mul_le_mul_of_nonneg_right le bp.le)⟩, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|jmem
    · rw [Function.update_self, ← nsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_add, e,
        add_sub_cancel_left, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero, norm_zero]
      exact h.le
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ jmem))]
      have nearness : ‖((n • (S.period b - δ) : ℝ) : AddCircle (S.period (a j)))‖ ≤ δ := calc
        _ ≤ n * (δ / L) := norm_nsmul_le.trans (by gcongr; exact step j)
        _ ≤ L * (δ / L) := by gcongr
        _ = δ := by field_simp
      rw [show u + n * S.period b - x j =
        (t - (x j - u)) + n • (S.period b - δ) + (n * δ - t) by rw [nsmul_eq_mul]; ring,
        AddCircle.coe_add, AddCircle.coe_add, ← add_thirds ε]
      exact norm_add_le_of_le (norm_add_le_of_le (hit j jmem) nearness) (circle_small _ err)

lemma monochrome {ε : ℝ} (h : 0 < ε) (color : ℝ → I → Prop)
    (hc : ∀ᶠ t in atTop, ∃ i, color t i) :
    ∃ (i : I) (a : A), ∀ M x : ℝ, ∃ t ≥ M, color t i ∧
      ‖((t - x : ℝ) : AddCircle (S.period a))‖ ≤ ε := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a, R, -, g⟩ := S.dense_fin (I := I) Finset.univ h
  by_contra! bad
  choose M x miss using fun i => bad i (a i)
  obtain ⟨d, late⟩ := eventually_atTop.mp
    (hc.and (eventually_all.mpr fun i => eventually_ge_atTop (M i)))
  obtain ⟨t, ⟨t0, -⟩, hit⟩ := g (fun i => x i - d)
  obtain ⟨⟨i, hi⟩, hm⟩ := late (t + d) (by linarith)
  refine (miss i (t + d) (hm i) hi).not_ge ?_
  rw [show t + d - x i = t - (x i - d) by ring]
  exact hit i (Finset.mem_univ i)

theorem cover (δ : ℝ) (h : 0 < δ) (color : ℝ → I → Prop) (hc : ∀ᶠ t in atTop, ∃ i, color t i)
    : ∃ (i : I) (a : A) (J : Type),
      Finite J
        ∧ ∀ M : ℝ, ∃ f : J → ℝ,
          (∀ j, M ≤ f j ∧ color (f j) i)
            ∧ ∀ x : ℝ, ∃ (j : J) (k : ℤ), x + k * S.period a ∈ Set.Ioo (f j) (f j + δ) := by
  have h4 : 0 < δ / 4 := by positivity
  obtain ⟨i, a, g⟩ := S.monochrome h4 color hc
  have : Fact (0 < S.period a) := ⟨S.pos a⟩
  obtain ⟨J, _, fin, net⟩ :=
    (isCompact_univ (X := AddCircle (S.period a))).finite_cover_balls h4
  refine ⟨i, a, J, fin, fun M => ?_⟩
  choose r hr using fun j : J => QuotientAddGroup.mk_surjective j.val
  choose f ge col hit using fun j : J => g M (r j - δ / 2)
  refine ⟨f, fun j => ⟨ge j, col j⟩, fun x => ?_⟩
  obtain ⟨y, m, d⟩ := Set.mem_iUnion₂.mp (net (Set.mem_univ (x : AddCircle (S.period a))))
  let j : J := ⟨y, m⟩
  rw [mem_ball_iff_norm, ← show _ = y from hr j] at d
  have hw := (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le d (hit j))
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.norm_eq, abs_lt] at hw
  refine ⟨j, -round ((S.period a)⁻¹ * (x - r j - (f j - (r j - δ / 2)))), ?_⟩
  push_cast
  constructor <;> linarith

end Source

open PNT

def prime
    (D : ℝ) (hD : 0 < D) (pnt : Basic) (good : Nat.Primes → Prop) (hg : ∀ᶠ p in cofinite, good p)
    : Source {p : Nat.Primes // good p} where
  period p := D * logp p
  pos _ := mul_pos hD (logp_pos _)
  late δ h := by
    rw [eventually_cofinite] at hg
    obtain ⟨M, hm⟩ := (Set.Finite.image logp hg).bddAbove
    have lim : Tendsto (· / D) atTop atTop := tendsto_id.atTop_div_const hD
    filter_upwards [lim.eventually (pnt.prime (div_pos h hD)),
      lim.eventually (eventually_ge_atTop M)] with t ht tm
    obtain ⟨p, l, r⟩ := ht
    rw [add_zero] at l
    rw [← add_div] at r
    have gp : good p := by
      by_contra np
      exact (tm.trans_lt l).not_ge (hm ⟨p, np, rfl⟩)
    refine ⟨⟨p, gp⟩, ?_⟩
    change |D * logp p - t| ≤ δ
    rw [abs_le]
    constructor
    · linarith [(div_lt_iff₀ hD).mp l]
    · linarith [(lt_div_iff₀ hD).mp r]

end Sweep

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
