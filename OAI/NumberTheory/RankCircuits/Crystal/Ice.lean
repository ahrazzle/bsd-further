/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Winter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Deck
local notation "G" => Grid J.d

namespace Winter
variable {r} (w : Winter r)

lemma eval_X (A : Polynomial ℂ) {d} (hd : A.natDegree ≤ d)
    (coef : ∀ k, v (A.coeff k) ≤ 1) :
    (center r.pin).At (d+d) (fun t => A.eval (r.page.X r.pin t)) := by
  have x : (center r.pin).At 2 _ := (r.peak_X r.pin).mild
  have term (i : ℕ) (hi : i ∈ Finset.range (A.natDegree+1)) :=
    ((x.pow i).smul (r.p.ble.mpr (coef i))).inflate (show i • 2 ≤ d+d by
      simp at hi ⊢;omega)
  refine (at_sum term).congr fun t => ?_
  simp [Polynomial.eval_eq_sum_range]

lemma sharp {α : w.b.Order} (small : w.b.size α ≤ J.d^3) :
    ∃ a, (r.soft 1).Fr (w.b.size α + w.b.size α) (r.page.X a ∘ w.action α) := by
  set d := w.b.size α
  by_cases z : d = 0
  · have c : α = 0 := by
      apply w.b.cast_injective
      unfold d at z
      rw [map_zero,←norm_eq_zero,← sq_eq_zero_iff,← w.b.size_real, z, Nat.cast_zero]
    rw [c,map_zero]
    exact ⟨r.pin,(at_c ((r.peak_X r.pin).mild.bd 0)).fr⟩
  have z := Nat.pos_of_ne_zero z
  let a : r.page.Pole := {
    val := w.raw α r.pin.val
    mem := w.raw_grid _ r.pin.mem
    outer := by
      intro h
      have h := w.raw_grid (star α) h
      rw [w.raw_norm _ r.pin.mem] at h
      exact J.b_nsmul z small (grid_main h)
  }
  use a
  suffices ((center r.pin).soft 1).Fr (d+d) (r.page.X a ∘ w.action α) from
    this.pull center_pull_crystal.soft
  obtain ⟨A,B,da,db,ca,cb,h⟩ := w.kummer α.re α.im
  have eq : α.re^2 + w.tr*α.re*α.im + r.q.val*α.im^2 = QuadraticAlgebra.norm α := by
    rw [QuadraticAlgebra.norm_def]; simp only [b]; ring
  rw [eq] at da db
  have part (t) := h _ (r.full_add r.pin t) (r.pin.avoids t)
    ((w.action α t).val + a.val)
    ((map_add (w.raw α) _ _).symm) (a.avoids _)
  exact ⟨_, fun t => (part t).1, (eval_X B db cb).soft, _, eval_X A da ca,
    fun t => (part t).2.mono (by decide)⟩

variable {U n : ℕ}

lemma re_im {α : w.b.Order} (s : r.Span U) (small : w.b.size α ≤ U) :
    6*α.re^2+3 ≤ ((U^20:ℕ):ℤ) ∧ 6*α.im^2+3 ≤ ((U^20:ℕ):ℤ) := by
  have one : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ 100 by decide).trans s.1
  have q : (w.b.q:ℝ) ≤ U := by exact_mod_cast s.2.1
  have size : ‖w.b.cast α‖^2 ≤ U := by rw [← w.b.size_real]; exact_mod_cast small
  have root : (1 + 2*Real.sqrt w.b.q)^2 ≤ 9*U := by
    linarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) w.b.q),sq_nonneg (Real.sqrt w.b.q - 1)]
  have re : (α.re:ℝ)^2 ≤ 9*U^2 := by
    calc
      _ = |(α.re:ℝ)|^2 := (sq_abs _).symm
      _ ≤ ((1 + 2*Real.sqrt w.b.q) * ‖w.b.cast α‖)^2 := by gcongr; exact w.b.re_le α
      _ = (1 + 2*Real.sqrt w.b.q)^2 * ‖w.b.cast α‖^2 := mul_pow ..
      _ ≤ 9*U * U := by gcongr
      _ = 9*U^2 := by ring
  have im : (α.im:ℝ)^2 ≤ 4*U := by
    rw [← sq_abs]; cash only [w.b.im_le α,size,abs_nonneg (α.im:ℝ)]
  have room : (54*U^2 + 3 : ℝ) ≤ U^20 := by
    exact_mod_cast (show 54*U^2 + 3 ≤ U^20 by spade [s])
  constructor
  · have : 6*(α.re:ℝ)^2 + 3 ≤ U^20 := by linarith
    exact_mod_cast this
  · have : 6*(α.im:ℝ)^2 + 3 ≤ U^20 := by cash only [im,room,one]
    exact_mod_cast this

theorem effect {α : w.b.Order} (s : r.Span U) (hn : n ≤ U^2) (small : w.b.size α ≤ U) :
    Effect r.pin (w.action α) n (w.b.size α) (U^100) := by
  obtain ⟨a,h⟩ := w.sharp (α:=α) (by spade [s,small])
  have eq : ⇑(w.action α) = r.page.combine α.re α.im ∘ (fun t => (id t,r.spin w.σ t)) :=
    funext fun t => by rw [action_apply,pi_eq]; rfl
  rw [eq] at h ⊢
  have lim : U^20 < J.d^2 := by spade [s]
  obtain ⟨re,im⟩ := w.re_im s small
  exact (effect_id r.pin).combine (w.frost.effect s hn) re im lim lim a h
    (by
      dsimp
      have hq : r.q.val ≤ U := s.2.1
      calc
        _ ≤ U^2 * (U^20*1 + (U^20*U + U^60) + (U + U)) + (U^20*1 + (U^20*U + U^60)) +
            U^2 * (U^20*1 + (U^20*U + U^60)) := by gcongr
        _ ≤ U^100 := by
          ring_nf
          linarith only [s.reach 99 3, s.reach 99 20, s.reach 99 21, s.reach 99 22,
            s.reach 99 23, s.reach 99 60, s.reach 99 62, s.absorb 99, Nat.zero_le (U^99)])

end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
