/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.NoTwo
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Width
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Arr
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Dispersion
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.OrbitSign
import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/-!
# Clearance via grade onto permutation bit labels
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR Sheet PermCharge

public theorem Sheet.noTwo_of_linear (C : Sheet) (K : Type*) [Field K] [CharZero K] [C.Linear K]
    : C.NoTwo := by
  intro X x hx heq
  rw [← Ob.id_apply hx, ← Linear.one (K := K), ← add_halves (1 : K), Linear.add,
    Arr.add_apply (.refl _), ← map_add, heq, map_zero]

open OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

private theorem gradeNear {C : Sheet} [C.Length] [C.Complete] {ι : Type} [Fintype ι]
    (s : C.Stack ι) (x y : s.total.Flag) (S : Sublattice (Set.Iic s.total.full))
    (h : ∀ i, s.blocks.block i ∈ S) (sx : Simple x) (hx : ∀ t, cut x t ∈ S)
    {κ : Type} [Fintype κ]
    (p : ι → κ)
    (c : κ → ℝ) (hy : (s.blocks.coarsen p).Fits y)
    : ∃ z : s.total.Flag,
      Simple z ∧ (∀ t, cut z t ∈ S) ∧ dist x z ≤ 2 * dist x y
        ∧ s.width z (fun i => c (p i)) ≤ 0 := by
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  let b := s.blocks.coarsen p
  have lat : IsBasisLattice (S : Set (Set.Iic s.total.full)) := by
    obtain ⟨a, ha⟩ := sx.bot_mem
    obtain ⟨d, hd⟩ := sx.top_mem
    exact ⟨S.isSublattice, ha ▸ hx a, hd ▸ hx d⟩
  have block (i) : b.block i ∈ S := s.blocks.mask_mem lat h _
  have hz := b.simpleOn_grF lat block (x := x) ⟨sx, hx⟩

  refine ⟨b.grF x, hz.simple, hz.mem, ?_, ?_⟩
  · rw [two_mul]
    refine (dist_triangle _ y _).trans (add_le_add le_rfl ?_)
    have d := le_of_sq_le_sq (b.dist_sq_grF y x) dist_nonneg
    rwa [show b.grF y = y from hy.grF, dist_comm y x] at d
  · rw [Stack.width_eq]
    change s.blocks.width _ (c ∘ p) ≤ 0
    rw [← Blocks.width_coarsen]
    exact (b.width_of_split _ c (b.fits_grF x)).le

/-- A flag of good width can be moved a bounded distance to one of zero width at each sign vector,
keeping its cuts in a given sublattice. -/
public theorem PermObj.GoodWidth.exists_clearance
    {C : Sheet} [C.Length] [C.Complete]
    {ι : Type} {I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
    {P : PermObj C ι I} {K γ : ℝ} {n : ℕ}
    (hw : P.GoodWidth K γ n) (h2 : C.NoTwo) (hK : 1 ≤ K)
    : ∃ b : OAI.NumberTheory.ShaFiniteness.Blocks (Set.Iic P.X.total.full) ι,
      (∀ i, (b.block i).1 = (P.X.inc i).im) ∧ (∀ Y a, P.X.width Y a = b.width Y a)
    ∧ ∀ z : Signs I, ∀ S : Sublattice (Set.Iic P.X.total.full),
      (∀ i, b.block i ∈ S) → (∀ t, cut P.F t ∈ S)
        → ∃ Y : P.X.total.Flag,
          OAI.NumberTheory.ShaFiniteness.Simple Y ∧ (∀ t, cut Y t ∈ S)
            ∧ dist P.F Y ≤ 100 * K * Real.sqrt P.X.total.rk
            ∧ P.X.width Y (fun i => single (P.π i) z) ≤ 0 := by
  refine ⟨
    P.X.blocks,
    fun i => (P.X.coe_block i).trans (P.X.mask_singleton i),
    P.X.width_eq,
    fun z S hb hf => ?_
  ⟩
  let p : ι → I → ZMod 2 := fun i j => z.2 (P.π i j)
  let c (w : I → ZMod 2) : ℝ := (∑ j, signVal (z.1 j) * signVal (w j)) / Real.sqrt (Fintype.card I)
  obtain ⟨y, d, h⟩ := P.X.exists_signFixed_bits P.F p
  have fit := P.X.coarsen_split_of_separates h2 y p h
  obtain ⟨Y, hY, m, D, W⟩ := gradeNear P.X P.F y S hb hw.simple hf p c fit
  refine ⟨Y, hY, m, D.trans ?_, W⟩
  have k : 0 ≤ K := by linarith
  have dy : dist P.F y ≤ 4 * K * Real.sqrt P.X.total.rk := by
    apply le_of_sq_le_sq (d.trans ?_) (by positivity)
    apply Finset.expect_le
    · exact Finset.univ_nonempty
    · intro u _
      refine (P.parity_sq_le (u, z.2)).trans ?_
      rw [mul_pow, Real.sq_sqrt P.X.total.rk_nonneg]
      linarith [hw.dispersion_le]
  nlinarith [Real.sqrt_nonneg P.X.total.rk]

end OAI.NumberTheory.BSD.RADCOM
