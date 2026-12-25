/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Near
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.FactorizedRational

/-!
# Radicals on the upper half-plane

A holomorphic function whose zero orders are all divisible by `n` has a holomorphic `n`th root.
On a disk there are finitely many zeros: divide them out and take a root of the rest.
Then normalize at a basepoint and glue over the hyperbolic disks about it.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)

open UpperHalfPlane
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Filter Topology
open scoped Manifold

variable {n : ℕ} {s : Set ℂ} {f g : ℂ → ℂ}

lemma root_scale (hn : n ≠ 0) (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (he : Set.EqOn (f^n) (g^n) s) :
    ∃ c : ℂ, c^n = 1 ∧ Set.EqOn f (c • g) s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨1,one_pow _,fun _ h => h.elim⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn
  generalize (Complex.exp _) = ζ at hζ
  have h : ∀ᶠ z in 𝓝[≠] a, ∃ i : Fin n, f z = ζ ^ (i:ℕ) * g z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ha)] with z hz
    have e : f z ^ n = g z ^ n := he hz
    by_cases h : g z = 0
    · rw [h,zero_pow hn] at e
      exact ⟨⟨0,Nat.pos_of_ne_zero hn⟩,by rw [h,mul_zero]; exact eq_zero_of_pow_eq_zero e⟩
    have : NeZero n := ⟨hn⟩
    obtain ⟨i,hi,hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := f z/g z)
      (by rw [div_pow,e,div_self (pow_ne_zero _ h)])
    exact ⟨⟨i,hi⟩,(div_eq_iff h).mp hj.symm⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  exact ⟨ζ ^ (i:ℕ), by rw [pow_right_comm,hζ.pow_eq_one,one_pow],
    hf.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const.mul hg) hc ha hi⟩

/-- A slightly larger closed disk has finitely many zeros. Divide them out, take a root of the
nonvanishing factor, and put the zeros back with their orders divided by `n`. -/
lemma root_ball (hn : n ≠ 0) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall a r))
    (h : ∀ z ∈ Metric.closedBall a r, ∃ m : ℕ, analyticOrderAt f z = (m * n : ℕ)) :
    ∃ g, AnalyticOnNhd ℂ g (Metric.ball a r) ∧ Set.EqOn (g ^ n) f (Metric.ball a r) := by
  let D := MeromorphicOn.divisor f (Metric.closedBall a r)
  have hD (z : ℂ) : 0 ≤ D z ∧ (n : ℤ) ∣ D z := by
    by_cases hz : z ∈ Metric.closedBall a r
    · obtain ⟨m, hm⟩ := h z hz
      have e : D z = (m * n : ℕ) := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, hm]
        rfl
      exact e ▸ ⟨Int.natCast_nonneg _, Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)⟩
    · simp [D, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hz]
  have fin : (D : ℂ → ℤ).HasFiniteSupport := D.finiteSupport (isCompact_closedBall a r)
  obtain ⟨g, hg, hg₀, e⟩ := hf.meromorphicOn.extract_zeros_poles (fun ⟨z, hz⟩ => by
    obtain ⟨m, hm⟩ := h z hz
    rw [(hf z hz).meromorphicOrderAt_eq, hm]
    exact WithTop.coe_ne_top) fin
  have sub {z} (hz : z ∈ Metric.ball a r) := Metric.ball_subset_closedBall hz
  have ob : IsOpen (Metric.ball a r) := Metric.isOpen_ball
  have := (convex_ball a r).contractibleSpace ⟨a, Metric.mem_ball_self hr⟩
  obtain ⟨k, hk, ek⟩ := Complex.exists_continuousOn_pow_eq
    (inferInstanceAs (SimplyConnectedSpace (Metric.ball a r))) ob
    (hg.continuousOn.mono Metric.ball_subset_closedBall)
    (by rintro ⟨z, hz, h⟩; exact hg₀ ⟨z, sub hz⟩ h) hn
  have ak : AnalyticOnNhd ℂ k (Metric.ball a r) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ob
    have nz : k z ≠ 0 := fun e => hg₀ ⟨z, sub hz⟩ (by rw [← ek, e, zero_pow hn])
    exact (HasDerivAt.of_comp_left (hk.continuousAt (ob.mem_nhds hz)) (hasDerivAt_pow n _)
      (hg z (sub hz)).differentiableAt.hasDerivAt (by simp [hn, nz])
      (.of_forall ek)).differentiableAt.differentiableWithinAt
  have hQ : (∏ᶠ b, (· - b) ^ (D b / n)) ^ n = ∏ᶠ b, ((· - b) ^ D b : ℂ → ℂ) := by
    rw [finprod_pow (fin.subset fun b hb hz => hb (by simp [show D b = 0 from hz]))]
    simp_rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hD _).2]
  have aQ : AnalyticOnNhd ℂ ((∏ᶠ b, (· - b) ^ (D b / n)) * k) (Metric.ball a r) := fun z hz =>
    (Function.FactorizedRational.analyticAt (d := fun b => D b / n)
      (Int.ediv_nonneg (hD z).1 (Int.natCast_nonneg n))).mul (ak z hz)
  refine ⟨_, aQ, fun z hz => ((((aQ z hz).pow n).continuousAt
    |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hf z (sub hz)).continuousAt).mp ?_).eq_of_nhds⟩
  filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp e z (sub hz),
    mem_nhdsWithin_of_mem_nhds (ob.mem_nhds hz)] with w hw mw
  rw [hw (sub mw), mul_pow, hQ, Pi.mul_apply, Pi.pow_apply, ek]
  rfl

lemma proportional (hn : n ≠ 0) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (he : F^n = G^n) :
    ∃ c : ℂ, c^n = 1 ∧ F = c • G := by
  obtain ⟨c,hc,h⟩ := root_scale hn isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (anOn hF) (anOn hG)
    (fun _ _ => congrFun he _)
  exact ⟨c,hc,funext fun z => by simpa using h z.im_pos⟩

/-- Take roots with a fixed value at a base point on hyperbolic disks about it. They agree. -/
lemma root_holo (hn : n ≠ 0) {F : ℍ → ℂ} (hF : MDiff F) (hF₀ : F ≠ 0)
    (h : ∀ z, ∃ m : ℕ, ord z F = (m*n : ℕ)) :
    ∃ G : ℍ → ℂ, MDiff G ∧ G^n = F := by
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := not_forall.mp (fun e => hF₀ (funext e))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (F x) (Nat.pos_of_ne_zero hn)
  have hc' : c ≠ 0 := fun e => hx (by rw [← hc, e, zero_pow hn])
  let u (y : ℍ) : Set ℂ := (↑) '' Metric.ball x (dist y x + 1)
  have hu y : u y = Metric.ball _ _ := image_coe_ball x _
  have ou y : IsOpen (u y) := hu y ▸ Metric.isOpen_ball
  have cu y : Convex ℝ (u y) := hu y ▸ convex_ball ..
  have mx y : (x : ℂ) ∈ u y := ⟨x, Metric.mem_ball_self (by positivity), rfl⟩
  have my y : (y : ℂ) ∈ u y := ⟨y, lt_add_one (dist y x), rfl⟩
  have ext (y : ℍ) : ∃ g, AnalyticOnNhd ℂ g (u y) ∧
      Set.EqOn (g ^ n) (F ∘ ofComplex) (u y) ∧ g x = c := by
    obtain ⟨g, a, e⟩ := root_ball (f := F ∘ ofComplex) hn
      (mul_pos x.im_pos (Real.sinh_pos_iff.mpr (by positivity : 0 < dist y x + 1)))
      (by rw [← image_coe_closedBall]; rintro _ ⟨z, _, rfl⟩; exact an hF z)
      (by rw [← image_coe_closedBall]; rintro _ ⟨z, _, rfl⟩; exact h z)
    rw [← hu] at a e
    have eg : g x ^ n = F x := by simpa using e (mx y)
    have ng : g x ≠ 0 := fun t => hx (by rw [← eg, t, zero_pow hn])
    refine ⟨(c / g x) • g, analyticOnNhd_const.mul a, fun z hz => ?_, div_mul_cancel₀ _ ng⟩
    rw [← e hz, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow, hc, eg, div_self hx,
      one_mul, Pi.pow_apply]
  choose g a e b using ext
  have compare y z : Set.EqOn (g y) (g z) (u y ∩ u z) := by
    obtain ⟨d, _, ed⟩ := root_scale hn ((ou y).inter (ou z)) ((cu y).inter (cu z)).isPreconnected
      ((a y).mono Set.inter_subset_left) ((a z).mono Set.inter_subset_right)
      (fun _ m => (e y m.1).trans (e z m.2).symm)
    have hd := ed ⟨mx y, mx z⟩
    rw [b, Pi.smul_apply, b, smul_eq_mul] at hd
    rwa [mul_right_cancel₀ hc' (by rw [one_mul, ← hd] : d * c = 1 * c), one_smul] at ed
  refine ⟨fun y => g y y, fun y => ?_, funext fun y => by simpa using e y (my y)⟩
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine ((a y y (my y)).congr ?_).differentiableAt
  filter_upwards [(ou y).mem_nhds (my y), isOpen_upperHalfPlaneSet.mem_nhds y.im_pos] with z hz pz
  rw [Function.comp_apply, ofComplex_apply_of_im_pos pz]
  exact compare y ⟨z, pz⟩ ⟨hz, my ⟨z, pz⟩⟩

lemma horizontal_value {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x)
    {w} (hw : XPlace w) :
    ∃ y ∈ L, y ≠ 0 ∧ w x = w y ^ n := by
  obtain ⟨y,hy,e⟩ := hx.unit w hw
  have yn : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn,div_zero,map_zero] at e
    exact zero_ne_one e
  rw [map_div₀,map_pow,div_eq_one_iff_eq (pow_ne_zero n (w.pos yn).ne')] at e
  exact ⟨y,hy,yn,e⟩

lemma light_root {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x) (hl : Light x) :
    ∃ F : ℍ → ℂ, MDiff F ∧ F^n = face x := by
  apply root_holo hn hl.holo (hl.face_ne hx.ne)
  intro z
  obtain ⟨m,h,e⟩ := hl.spot_pow hx.ne z
  obtain ⟨y,_,yn,ey⟩ := horizontal_value hn hx (spot_place z)
  obtain ⟨i,hi⟩ := spot_range z yn
  rw [e,hi,← zpow_natCast,← zpow_natCast (tint ^ i),← zpow_mul] at ey
  have eq : (m : ℤ) = i * n :=
    (zpow_right_strictAnti₀ tint_pos tint_lt).injective ey
  obtain ⟨k,hk⟩ : n ∣ m := Int.natCast_dvd_natCast.mp (by rw [eq]; exact dvd_mul_left ..)
  exact ⟨k,by rw [h,hk,Nat.mul_comm]⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
