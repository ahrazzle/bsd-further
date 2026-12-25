/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spindle.Nodes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface NumberField WPrism Real

variable
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ}

local notation "R" => Surface p (period K p)
local notation "T" => Over K R
local notation "G" => Gal(K/ℚ)
local notation "q" => (p.val : ℝ)

namespace Loom
variable (P : Loom v J)
local notation "U" => (Over.ofL K u : T)

open Module

variable (j : Shift J)

private def frame (x : G → T) := Matrix.of fun σ τ : G => P.eval (j, σ) (x τ)

private def spans (x : G → T) : Prop :=
  ∀ y : T, ∃ a : G → R, ∀ σ, P.eval (j, σ) y = ∑ τ, P.eval (j,σ) (x τ) * P.ζ j (a τ)

private lemma compare [DecidableEq G] {x : G → T} (hx : P.spans j x) (y : G → T) :
    ‖(P.frame j y).det‖ ≤ ‖(P.frame j x).det‖ := by
  choose a ha using fun τ => hx (y τ)
  let A := Matrix.of fun σ τ => a τ σ
  have e : P.frame j y = P.frame j x * (P.ζ j).mapMatrix A := by
    ext σ τ; rw [Matrix.mul_apply]; exact ha τ σ
  rw [e,Matrix.det_mul,norm_mul, ← RingHom.map_det]
  exact mul_le_of_le_one_right (norm_nonneg _) ((P.strand j).bound _)

private lemma volume_sq [DecidableEq G] {x : G → T} (hx : P.spans j x) :
    ‖(P.frame j x).det‖ ^ 2 = ‖(discr K : Cp p)‖ := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ G :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis (integralBasis K),
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])
  let b := (RingOfIntegers.basis K).reindex e
  let y := fun τ => (Over.ofR R (b τ))
  have hy : P.spans j y := by
    intro z
    refine ⟨fun τ => Over.coord b τ z,fun σ => ?_⟩
    conv => lhs; rw [← Over.expand b z]
    simp [map_sum,y,mul_comm]
  have gram : (P.frame j y).transpose * P.frame j y =
      (algebraMap ℚ (Cp p)).mapMatrix
        (Algebra.traceMatrix ℚ (integralBasis K ∘ e.symm)) := by
    ext σ τ
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,frame,y,Matrix.of_apply,eval_ofR,
      ← map_mul, ← map_sum, ← trace_eq_sum_automorphisms]
    simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply,integralBasis_apply]
  rw [le_antisymm (P.compare j hy x) (P.compare j hx y), ← norm_pow,
    sq]
  nth_rw 1 [← Matrix.det_transpose]
  rw [← Matrix.det_mul, gram, ← RingHom.map_det, ← Algebra.discr_def,
    Algebra.discr_reindex, ← coe_discr,map_intCast]

section
variable [LinearOrder Gal(K/ℚ)]

private def flag (s : Finset G) (σ : G) := ∏ τ ∈ s with τ < σ, P.β (j,τ)

/-- Successive division by the branch factors gives an exact expansion in the
tensor product. The remainder is a multiple of their product. -/
private lemma flag_expansion (s : Finset G) (y : T) :
    ∃ (a : G → R) (z : T), y =
      (∑ τ ∈ s, P.flag j s τ * Over.ofL K (a τ)) + (∏ τ ∈ s, P.β (j, τ)) * z := by
  induction s using Finset.induction_on_min generalizing y with
  | empty => exact ⟨0, y, by simp⟩
  | insert h s lt ih =>
    have nh : h ∉ s := fun e => lt_irrefl _ (lt h e)
    obtain ⟨x, w, rfl⟩ := P.div_beta (j, h) y
    obtain ⟨a, z, rfl⟩ := ih w
    have first : P.flag j (insert h s) h = 1 := by
      rw [flag, Finset.filter_insert, ite_eq_right (lt_irrefl _),
        Finset.filter_false_of_mem (fun τ ht => (lt τ ht).not_gt), Finset.prod_empty]
    refine ⟨Function.update a h x, z, ?_⟩
    rw [Finset.sum_insert nh, first, one_mul, Function.update_self, Finset.prod_insert nh,
      mul_add, ← mul_assoc, ← add_assoc, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro τ ht
    have skip : h ∉ s.filter (· < τ) := by simp [nh]
    simp only [flag, Finset.filter_insert, ite_eq_left (lt τ ht), Finset.prod_insert skip,
      Function.update_of_ne (lt τ ht).ne', mul_assoc]

private lemma flag_discr :
    (P.ρ j ^ (∑ σ : G, ∑ τ : G with τ < σ, P.overlap (j,σ) (j,τ))) ^ 2 =
      ‖(discr K : Cp p)‖ := by
  have hx : P.spans j (P.flag j Finset.univ) := by
    intro y
    obtain ⟨a, z, rfl⟩ := P.flag_expansion j Finset.univ y
    refine ⟨a, fun σ => ?_⟩
    rw [P.prod_beta, map_add, map_mul, eval_ofL, (P.strand j).zero, zero_mul, add_zero]
    simp only [map_sum, map_mul, eval_ofL]
  rw [← P.volume_sq j hx, Matrix.det_of_isLowerTriangular, norm_prod,
    ← Finset.prod_pow_eq_pow_sum]


  · congr 1
    apply Finset.prod_congr rfl
    intro σ _
    rw [frame, Matrix.of_apply,flag,map_prod,norm_prod,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun τ h => (P.overlap_norm (fun e =>
      (Finset.mem_filter.mp h).2.ne' (congrArg Prod.snd e))).symm
  · intro σ τ h
    rw [frame,Matrix.of_apply,flag,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩)
      (P.eval_zero _)

end

lemma full_discr :
    P.ρ j ^ (∑ σ : G, ∑ τ : G, P.overlap (j,σ) (j,τ)) = ‖(discr K : Cp p)‖ := by
  let : LinearOrder G := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin G).injective
  rw [← P.flag_discr j,sq,← pow_add]
  congr 1
  simp only [Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rcases lt_trichotomy τ σ with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt,add_zero]
  · simp [P.overlap_self]
  · rw [ite_eq_left h, ite_eq_right h.not_gt,zero_add,P.overlap_symm]

lemma overlap_translate (σ τ ω : G) :
    P.overlap (j,σ) (j,τ) = P.overlap (j,σ * ω) (j,τ * ω) := by
  by_cases h : σ = τ
  · rw [h,P.overlap_self,P.overlap_self]
  apply (P.anti_ρ j).injective
  have h₁ := P.overlap_norm (show (j,σ) ≠ (j,τ) from fun e => h (congrArg Prod.snd e))
  have h₂ := P.overlap_norm (show (j,σ*ω) ≠ (j,τ*ω) from
    fun e => h (mul_right_cancel (congrArg Prod.snd e)))
  change _ = P.ρ j ^ _ at h₁ h₂
  beta_reduce
  rw [← h₁, ← h₂,P.eval_same_shift,P.eval_same_shift,mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

lemma overlap_sum (σ : G) :
    (∑ τ, (P.overlap (j,σ) (j,τ) : ℝ)) * P.μ = q ^ (-j.val) * diffLog K p := by
  have row (ω : G) : ∑ τ, P.overlap (j,ω) (j,τ) = ∑ τ, P.overlap (j,σ) (j,τ) := by
    refine Fintype.sum_equiv (Equiv.mulRight (ω⁻¹ * σ)) _ _ (fun τ => ?_)
    rw [P.overlap_translate j ω τ (ω⁻¹ * σ), mul_inv_cancel_left]
    rfl
  rw [diffLog, ← P.full_discr j, log_pow,P.log_ρ,Finset.sum_congr rfl (fun ω _ => row ω),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    smul_eq_mul, Nat.cast_mul, Nat.cast_sum]


  have : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have := W.q_pos p
  field_simp

end Loom

end OAI.NumberTheory.RankCircuits.Spindle
