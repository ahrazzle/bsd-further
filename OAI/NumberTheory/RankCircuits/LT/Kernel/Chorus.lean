/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open scoped InnerProductSpace

variable
  {E H J : Type}
  [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Module Module.End

/-- Orthonormal joint eigenfamily lifting through L and seeing P fully. -/
structure Chorus (L : E →ₗ[ℂ] H) (B : J → End ℂ E) (S : Set J) (P : H →L[ℂ] H) where
  I : Type
  v : I → E
  orth : Orthonormal ℂ (fun i => L (v i))
  sing (i) (j : J) (h : j ∈ S) : ∃ c : ℂ, B j (v i) = c • v i
  live (i) : P (L (v i)) ≠ 0
  full (x : H) (h : ∀ i, ⟪L (v i), x⟫_ℂ = 0) : P x = 0

open Submodule Complex in
/-- Build a chorus when the compact symmetric operator P sends H into
the lift, and on the lift comes from one of our commuting operators. -/
lemma chorus {L : E →ₗ[ℂ] H} (inj : Function.Injective L)
    {P : H →L[ℂ] H} (compact : IsCompactOperator P) (symm : P.IsSymmetric)
    (rg : ∀ y, ∃ x, L x = P y)
    {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (adj : ∀ i ∈ S, ∃ j ∈ S, ∀ x y,
      ⟪L x, L (B i y)⟫_ℂ = ⟪L (B j x), L y⟫_ℂ)
    {p : J} (pm : p ∈ S) (pull : ∀ x, P (L x) = L (B p x)) :
    Nonempty (Chorus L B S P) := by
  choose ai hai using fun i : S => adj i.1 i.2
  let ad (i : S) : S := ⟨ai i, (hai i).1⟩
  have decomp (μ : {μ : ℂ // μ ≠ 0}) :
      ∃ (ι : Type) (v : ι → E), Orthonormal ℂ (fun i => L (v i)) ∧
        (∀ i, P (L (v i)) = μ.1 • L (v i)) ∧
        (∀ i j, j ∈ S → ∃ c : ℂ, B j (v i) = c • v i) ∧
        ∀ y, (∀ i, ⟪L (v i), y⟫_ℂ = 0) → ∀ z ∈ eigenspace P.toLinearMap μ.1, ⟪z, y⟫_ℂ = 0 := by
    let R := eigenspace P.toLinearMap μ.1
    have : FiniteDimensional ℂ R := ContinuousLinearMap.finite_dimensional_eigenspace compact μ.1 μ.2
    let e : R.comap L ≃ₗ[ℂ] R := LinearEquiv.ofBijective (L.restrict fun _ h => h)
      ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), fun z => by
        obtain ⟨x, hx⟩ := rg (μ.1⁻¹ • z.1)
        have hL : L x = z.1 := by
          rw [hx, map_smul, show P z.1 = μ.1 • z.1 from mem_eigenspace_iff.mp z.2,
            smul_smul, inv_mul_cancel₀ μ.2, one_smul]
        exact ⟨⟨x, show L x ∈ R from hL.symm ▸ z.2⟩, Subtype.ext hL⟩⟩
    have eL (z : R) : L (e.symm z).1 = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
    have st (i : S) : ∀ x ∈ R.comap L, B i.1 x ∈ R.comap L := fun x hx => by
      have hp : B p x = μ.1 • x := inj (by rw [← pull, map_smul]; exact mem_eigenspace_iff.mp hx)
      exact mem_eigenspace_iff.mpr (show P (L (B i.1 x)) = μ.1 • L (B i.1 x) by
        rw [pull, comm p pm i.1 i.2, hp, map_smul, map_smul])
    let f (i : S) : End ℂ R := e.toLinearMap ∘ₗ (B i.1).restrict (st i) ∘ₗ e.symm.toLinearMap
    have fc (a b : S) (x : R) : f a (f b x) = f b (f a x) := by
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact Subtype.ext (congrArg L (comm a.1 a.2 b.1 b.2 (e.symm x).1))
    let T : S × Bool → End ℂ R := fun ⟨i, b⟩ =>
      if b then I • (f (ad i) - f i) else f i + f (ad i)
    have Ts (k) : (T k).IsSymmetric := by
      rcases k with ⟨i, b⟩; intro x y
      have fa (u v : R) : ⟪u, f i v⟫_ℂ = ⟪f (ad i) u, v⟫_ℂ := by
        change ⟪u.1, L (B i.1 (e.symm v).1)⟫_ℂ = ⟪L (B (ad i).1 (e.symm u).1), v.1⟫_ℂ
        rw [← eL u, ← eL v]; exact (hai i).2 _ _
      have h1 : ⟪f i x, y⟫_ℂ = ⟪x, f (ad i) y⟫_ℂ := by
        rw [← inner_conj_symm, fa y x, inner_conj_symm]
      cases b <;> simp [T, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, h1, (fa x y).symm] <;> ring
    have Tc : Pairwise (Function.onFun Commute T) := fun ⟨i, bi⟩ ⟨j, bj⟩ _ =>
      LinearMap.ext fun x => by
        change T (i, bi) (T (j, bj) x) = T (j, bj) (T (i, bi) x)
        cases bi <;> cases bj <;> simp [T, map_add, map_sub, map_smul] <;>
          rw [fc i j, fc i (ad j), fc (ad i) j, fc (ad i) (ad j)] <;> module
    let Q (χ : S × Bool → ℂ) := ⨅ k, eigenspace (T k) (χ k)
    let b (χ) := stdOrthonormalBasis ℂ (Q χ)
    refine ⟨Σ χ, Fin (finrank ℂ (Q χ)), fun i => (e.symm (b i.1 i.2).1).1,
      ⟨fun i => by dsimp only; rw [eL]; exact (b i.1).orthonormal.1 i.2, ?_⟩,
      fun i => by dsimp only; rw [eL]; exact mem_eigenspace_iff.mp (b i.1 i.2).1.2, ?_, ?_⟩
    · rintro ⟨χ, a⟩ ⟨ψ, c⟩ ne; dsimp only; rw [eL, eL]
      by_cases hχ : χ = ψ
      · subst hχ; exact (b χ).orthonormal.2 fun h => ne (by subst h; rfl)
      · exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces Ts hχ (b χ a) (b ψ c)
    · rintro ⟨χ, a⟩ j hj
      let i : S := ⟨j, hj⟩; let z := (b χ a).1
      let c := (χ (i, false) + I * χ (i, true)) / 2
      have he (t) : T (i, t) z = χ (i, t) • z :=
        mem_eigenspace_iff.mp ((mem_iInf _).mp (b χ a).2 (i, t))
      refine ⟨c, inj ?_⟩
      dsimp only; rw [map_smul, eL]
      refine congrArg Subtype.val (smul_right_injective R (two_ne_zero : (2 : ℂ) ≠ 0) (show (2 : ℂ) • f i z = (2 : ℂ) • (c • z) by
        rw [show (2 : ℂ) • f i z = T (i, false) z + I • T (i, true) z by
              simp [T, smul_smul]; module, he false, he true, smul_smul, ← add_smul, smul_smul]
        congr 1; ring))
    · intro y hy z hz
      have hle : ⨆ χ, Q χ ≤ (ℂ ∙ y)ᗮ.comap R.subtype := iSup_le fun χ w hw => by
        rw [mem_comap, coe_subtype, mem_orthogonal_singleton_iff_inner_left,
          show w.1 = ∑ a, ⟪(b χ a).1.1, w.1⟫_ℂ • (b χ a).1.1 by
            simpa using congrArg (fun u : Q χ => u.1.1) ((b χ).sum_repr' ⟨w, hw⟩).symm, sum_inner]
        exact Finset.sum_eq_zero fun a _ => by
          rw [inner_smul_left, ← eL (b χ a).1, hy ⟨χ, a⟩, mul_zero]
      rw [LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute Ts Tc] at hle
      exact mem_orthogonal_singleton_iff_inner_left.mp (hle (trivial : (⟨z, hz⟩ : R) ∈ ⊤))
  choose ι v orth ev sing full using decomp
  refine ⟨Σ μ : {μ : ℂ // μ ≠ 0}, ι μ, fun i => v i.1 i.2, ⟨fun i => (orth i.1).1 i.2, ?_⟩,
    fun i => sing i.1 i.2, fun i => by
      rw [ev i.1 i.2]
      exact smul_ne_zero i.1.2 (norm_ne_zero_iff.mp (((orth i.1).1 i.2).symm ▸ one_ne_zero)),
    fun y hy => ?_⟩
  · rintro ⟨μ, a⟩ ⟨ν, b⟩ ne
    by_cases h : μ = ν
    · subst h; exact (orth μ).2 fun h => ne (by subst h; rfl)
    · exact symm.orthogonalFamily_eigenspaces (fun e => h (Subtype.ext e))
        ⟨L (v μ a), mem_eigenspace_iff.mpr (ev μ a)⟩
        ⟨L (v ν b), mem_eigenspace_iff.mpr (ev ν b)⟩
  · have hpy : P y ∈ (⨆ μ, eigenspace P.toLinearMap μ)ᗮ := by
      rw [← iInf_orthogonal, mem_iInf]; intro μ z hz
      rw [show ⟪z, P y⟫_ℂ = ⟪P z, y⟫_ℂ from (symm z y).symm,
        show P z = μ • z from mem_eigenspace_iff.mp hz, inner_smul_left]
      by_cases hμ : μ = 0
      · simp [hμ]
      · exact mul_eq_zero_of_right _ (full ⟨μ, hμ⟩ y (fun a => hy ⟨⟨μ, hμ⟩, a⟩) z hz)
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot compact symm,
      mem_bot] at hpy

open Filter Topology

/-- Parseval when y pairs to zero against the perpendicular. -/
lemma listen_sum {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (h : ∀ z, (∀ i, ⟪v i,z⟫_ℂ = 0) → ⟪y,z⟫_ℂ = 0) :
    HasSum (fun i => ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ) ⟪x,y⟫_ℂ := by
  let a i := ⟪v i,x⟫_ℂ
  obtain ⟨w,sum⟩ : Summable (fun i => a i • v i) :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
      (hv.inner_products_summable x)
  have hw : ⟪x,y⟫_ℂ = ⟪w,y⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    refine inner_eq_zero_symm.mp (h (x-w) (fun i => ?_))
    rw [inner_sub_right, sub_eq_zero]
    have t := ((show Continuous (fun z => ⟪v i,z⟫_ℂ) by fun_prop).tendsto w).comp sum
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact (hv.inner_right_sum a hs).symm
  rw [hw]
  have t := ((show Continuous (fun z => ⟪z,y⟫_ℂ) by fun_prop).tendsto w).comp sum
  simp only [Function.comp_def,sum_inner,inner_smul_left,a,inner_conj_symm] at t
  exact t

omit [CompleteSpace H] in
lemma listen_bound {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (s : Finset J) :
    ‖∑ i ∈ s, ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  calc
    _ ≤ ∑ i ∈ s, (‖⟪v i,x⟫_ℂ‖^2 + ‖⟪v i,y⟫_ℂ‖^2) := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [norm_mul, norm_inner_symm]
      nlinarith [sq_nonneg (‖⟪v i,x⟫_ℂ‖ - ‖⟪v i,y⟫_ℂ‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hv.sum_inner_products_le x) (hv.sum_inner_products_le y)

omit [CompleteSpace H] in
lemma listen_countable {v : J → H} (hv : Orthonormal ℂ v)
    {X : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {f : X → H} (c : Continuous f) (detect : ∀ i, ¬ ∀ x, ⟪f x, v i⟫_ℂ = 0) :
    Countable J := by
  obtain ⟨s,cs,dense⟩ := TopologicalSpace.exists_countable_dense X
  let g i x := ‖⟪v i, f x⟫_ℂ‖^2
  have cover := cs.biUnion (t := fun x _ => Function.support (fun i => g i x))
    (fun x _ => (hv.inner_products_summable (f x)).countable_support)
  apply Set.countable_univ_iff.mp
  refine cover.mono (fun i _ => ?_)
  by_contra e
  apply detect i
  intro x
  refine inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  have cl : IsClosed {z | g i z = 0} := isClosed_eq (by unfold g; fun_prop) continuous_const
  exact cl.closure_subset (closure_mono
    (fun y hy => not_ne_iff.mp (fun ne => e (Set.mem_iUnion₂.mpr ⟨y,hy,ne⟩)))
    (dense x))

end OAI.NumberTheory.RankCircuits.LT.Kernel
