/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Flex

/-! # Tap pledges -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable {z w : Signal R L α} {p : Pair S.Site}

lemma prong_sub :
    d.prong i p (z-w) ≤ d.prong i p z + d.prong i p w := by
  unfold prong port
  rw [map_sub,← mint_prod]
  exact via (tap_sub ..)

lemma prong_mul {x : S.Site} {a b : ℝ} :
    d.prong i ⟨x,a+b⟩ (z*w) ≤ d.prong i ⟨x,a⟩ z + d.prong i ⟨x,b⟩ w := by
  simp only [prong,port,heat,billPair,map_mul,add_div,← mint_prod]
  exact via (tap_mul ..)

lemma prong_root {x : S.Site} {a b : ℝ} {k : ℕ} (hk : 0 < k) :
    d.prong i ⟨x,a⟩ z ≤ d.prong i ⟨x,k*a⟩ (z^k) + d.prong i ⟨x,b⟩ z +
      coin (|a-b| * k/i.t) := by
  simp only [prong,port,heat,billPair,map_pow,mul_div_assoc,← mint_prod]
  have e : |a-b| * (k / i.t) = |a/i.t-b/i.t| * k := by
    rw [← sub_div,abs_div,abs_of_nonneg (d.tpos i).le]; ring
  rw [e,← mint_bonus]
  exact via (tap_pow_recover _ _ _ _ _ hk)

/-- Inner in finite normed mode. -/
structure Nominal : Prop where
  k_eq : d.k = 1
  norm : ∀ x, d.v x = ‖x‖

variable [Finite α] [Nonempty α]

omit [Nonempty α] in
lemma prong_held (hd : d.Nominal) {f : α → L} (h : ∀ a, ‖f a‖ ≤ Real.exp (-p.score)) :
    d.prong (R:=R) i p (ofFun f) ≤ plant (stamp (d.market i) p.site f) := by
  rw [prong,route_ofFun,← issue_port]
  refine plant_le_plant (stamp_port fun a ha => ?_)
  rw [d.log_w,congrArg (· * Real.log (d.v (f a))) hd.k_eq,hd.norm,one_mul]
  change p.score / _ + _ ≤ _
  rw [← add_div]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [(Real.log_le_iff_le_exp (norm_pos_iff.mpr ha)).mpr (h a)]) (d.tpos i).le
