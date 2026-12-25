/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Combinatorics.Hall.Finite
import OAI.NumberTheory.HammingConcentration

/-!
# A finite concentration argument

For TPM symmetrization we will average over random frames.
Use finite averages for ease of commuting with a mean.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E I : Type}

section Net

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
A finite set of rotations (orthogonal transformations). Invariant
under right multiplication up to small operator norm error.
-/
structure Mesh (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  r : I → E →ₗᵢ[ℝ] E
  close (f : E →ₗᵢ[ℝ] E) : ∃ e : Equiv.Perm I, ∀ i x, dist (r i (f x)) (r (e i) x) ≤ ε * ‖x‖

def Packed (ε : ℝ) (r : I → E →ₗᵢ[ℝ] E) : Prop :=
  ∀ i j, (∀ x, dist (r i x) (r j x) ≤ ε * ‖x‖) → i = j

variable (E) [FiniteDimensional ℝ E] {ε : ℝ}

lemma max_packed (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → E →ₗᵢ[ℝ] E),
      Packed ε r ∧
        ∀ {J : Type} [Fintype J] (s : J → E →ₗᵢ[ℝ] E),
          Packed ε s → Fintype.card J ≤ Fintype.card I := by
  let S : Set ℕ := {n | ∃ (I : Type) (_ : Fintype I) (r : I → E →ₗᵢ[ℝ] E),
    Packed ε r ∧ n = Fintype.card I}
  have one : 1 ∈ S := ⟨Unit, inferInstance, fun _ => .id .., fun _ _ _ => rfl, by simp⟩
  suffices b : BddAbove S by
    obtain ⟨I,t,r,p,e⟩ := Nat.sSup_mem ⟨1,one⟩ b
    exact ⟨I,t,Fintype.card_pos_iff.mp (e ▸ le_csSup b one),
      r, p, fun {J} t s p => e ▸ le_csSup b ⟨J,t,s,p,rfl⟩⟩
  obtain ⟨N,hN,cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).totallyBounded _ (half_pos hε)
  let := hN.fintype
  use Fintype.card N
  rintro _ ⟨I,t,r,p,rfl⟩
  let f i := (r i).toContinuousLinearMap
  have h (i : I) : ∃ x : N, dist (f i) x.val ≤ ε / 2 := by
    have m : f i ∈ Metric.closedBall 0 1 := by
      simpa using (r i).norm_toContinuousLinearMap_le
    obtain ⟨x,hx,d⟩ := Set.mem_iUnion₂.mp (cov m)
    exact ⟨⟨x,hx⟩, (Metric.mem_ball.mp d).le⟩
  choose g hg using h
  refine Fintype.card_le_of_injective g (fun i j e => p i j (fun x => ?_))
  have d : dist (f i) (f j) ≤ ε := by
    refine (dist_triangle_right _ _ (g i).val).trans ?_
    exact (add_le_add (hg i) (e.symm ▸ hg j)).trans_eq (add_halves _)
  rw [dist_eq_norm] at d ⊢
  exact ((f i - f j).le_opNorm x).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))

lemma Mesh.exists_mesh (hε : 0 < ε) : Nonempty (Mesh E ε) := by
  classical
  obtain ⟨I,t,n,r,p,m⟩ := max_packed E hε
  refine ⟨{ I := I, r := r, close := fun f => ?_ }⟩
  have surj : Function.Surjective f :=
    LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective
  let F (i : I) := univ.filter fun j => ∀ x, dist (r i (f x)) (r j x) ≤ ε * ‖x‖
  suffices hall : ∀ s : Finset I, #s ≤ #(s.biUnion F) by
    obtain ⟨e,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
    exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),
      fun i => (mem_filter.mp (h i)).2⟩
  intro s
  let c := (s.biUnion F)ᶜ
  have a (i : s) (j : c) : ¬ (∀ x, dist (r i (f x)) (r j x) ≤ ε * ‖x‖) :=
    fun h => mem_compl.mp j.property
      (mem_biUnion.mpr ⟨i, i.property, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  let r' : s ⊕ c → E →ₗᵢ[ℝ] E := Sum.elim (fun i => (r i).comp f) (fun j => r j)
  have p' : Packed ε r' := by
    rintro (i|i) (j|j) h
    · refine congrArg _ (Subtype.ext (p i j (fun x => ?_)))
      obtain ⟨y,rfl⟩ := surj x
      rw [f.norm_map]
      exact h y
    · exact (a i j h).elim
    · exact (a j i (fun x => by rw [dist_comm]; exact h x)).elim
    · exact congrArg _ (Subtype.ext (p i j h))
  have := m r' p'
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_compl] at this
  omega

end Net

attribute [local instance] Mesh.fin Mesh.ne

open scoped Classical

variable {m : ℕ}

public section

/--
Finite distribution on isometric frames in a high dimensional space.
Rotating a random frame makes little difference to any fixed test.
-/
structure FrameLot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ε : ℝ) where
  F : Type
  [group : NormedAddCommGroup F]
  [inner : InnerProductSpace ℝ F]
  [fin : FiniteDimensional ℝ F]
  J : Type
  [fintype : Fintype J]
  [ne : Nonempty J]
  frame : J → E →ₗᵢ[ℝ] F
  estimate
    (f : E →ₗᵢ[ℝ] E)
    (g : (E →ₗᵢ[ℝ] F) → ℝ)
    {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ r s δ, 0 ≤ δ → (∀ x, dist (r x) (s x) ≤ δ * ‖x‖) → |g r - g s| ≤ δ * C)
    : (𝔼 j, |g ((frame j).comp f) - g (frame j)|) ≤ ε * C

attribute [instance] FrameLot.group FrameLot.inner FrameLot.fin FrameLot.fintype FrameLot.ne

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Mesh

variable {n : ℝ} (M : Mesh E (1 / n)) (hn : 0 < n) (hm : (m : ℝ) = n ^ 4)

def frame (a : Fin m → M.I) : E →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m => E) where
  toFun x := WithLp.toLp 2 (fun i => (n ^ 2)⁻¹ • M.r (a i) x)
  map_add' x y := PiLp.ext fun i => by simp [smul_add]
  map_smul' r x := PiLp.ext fun i => by simp; exact smul_comm ..
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [norm_smul, hm]
    field_simp

lemma frame_dist (a b) (x y : E) :
    dist (M.frame hn hm a x) (M.frame hn hm b y) ^ 2 =
      (n^4)⁻¹ * ∑ i, dist (M.r (a i) x) (M.r (b i) y) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change dist ((n^2)⁻¹ • _) ((n^2)⁻¹ • _) ^ 2 = _
  rw [dist_smul₀, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← pow_mul]

lemma frame_near (f : E →ₗᵢ[ℝ] E) : ∃ e : Equiv.Perm (Fin m → M.I), ∀ a x,
    dist ((M.frame hn hm a).comp f x) (M.frame hn hm (e a) x) ≤ 1 / n * ‖x‖ := by
  obtain ⟨e,h⟩ := M.close f
  refine ⟨Equiv.piCongrRight (fun _ => e), fun a x => le_of_sq_le_sq ?_ (by positivity)⟩
  change dist (M.frame hn hm a (f x)) _ ^ 2 ≤ _
  rw [frame_dist]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (h (a i) x) _))
    (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm, inv_mul_cancel_left₀]
  positivity

lemma frame_mismatch (a b) (x) :
    dist (M.frame hn hm a x) (M.frame hn hm b x) ≤
      (Real.sqrt (hammingDist a b) / n^2 * 2) * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frame_dist, mul_assoc, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← pow_mul, div_eq_inv_mul (hammingDist a b : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hammingDist, card_filter, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : a i = b i
  · simp [h]
  simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one, one_mul, two_mul]
  exact pow_le_pow_left₀ dist_nonneg ((dist_le_norm_add_norm ..).trans_eq (by simp)) _

include M hn hm in
lemma lot [FiniteDimensional ℝ E] {ε : ℝ} (h : 9 / n ≤ ε) : Nonempty (FrameLot E ε) := by
  let r := M.frame hn hm
  refine ⟨{ F := _, J := _, frame := r, estimate := fun f g C hC hg => ?_ }⟩
  obtain ⟨e, he⟩ := M.frame_near hn hm f
  obtain ⟨c, hc⟩ := HammingConcentration.center hn hm (C := 2 * C) (by positivity) (g ∘ r)
    (fun a b => (hg _ _ _ (by positivity) (M.frame_mismatch hn hm a b)).trans_eq (by ring))
  calc
    _ ≤ 𝔼 i, (1/n * C + (|g (r (e i)) - c| + |g (r i) - c|)) := by
      refine expect_le_expect fun i _ => (abs_sub_le ..).trans
        (add_le_add (hg _ _ _ (by positivity) (he i)) ?_)
      rw [abs_sub_comm (g (r i)) c]
      exact abs_sub_le ..
    _ ≤ 9 / n * C := by
      rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib,
        Fintype.expect_equiv e _ (fun i => |g (r i) - c|) (fun _ => rfl)]
      exact (add_le_add le_rfl (add_le_add hc hc)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right h hC

end Mesh

public lemma FrameLot.exists_lot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (h : 0 < ε) : Nonempty (FrameLot E ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (9 / ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  obtain ⟨M⟩ := Mesh.exists_mesh E (one_div_pos.mpr hn')
  exact M.lot (m := n^4) hn' (by push_cast; rfl)
    ((div_lt_iff₀' hn').mpr ((div_lt_iff₀ h).mp hn)).le

end OAI.NumberTheory.BSD.RADCOM.TPM
