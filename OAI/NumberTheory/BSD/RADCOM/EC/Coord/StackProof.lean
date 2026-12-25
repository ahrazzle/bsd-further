/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandStack

/-! # Stacked rows, from model jet interpolation -/

namespace OAI.NumberTheory.BSD.RADCOM
namespace Curve
open scoped Matrix

/--
Proper jet length stacked rows are surjective. See also `Local.Rows` for the
strengthening over a good model.
-/
public theorem stackRows_surjective {ι : Type*} [Fintype ι]
    {E : Curve} {P : ι → E.Point KB} (hp : Function.Injective P)
    {n : ℕ} {J : ι → Matrix (Fin n) (Fin n) KB} (hJ : ∀ i, E.JetRowsFlag (P i) (J i))
    {k : ι → ℕ} (hk : ∑ i, k i < n) : Function.Surjective (stackRows k J).mulVec := by
  intro y
  have hk' (i) : k i < n :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)) hk
  have surj (i) : ∃ x, cutRows (k i) (J i) *ᵥ x = fun j => y ⟨i, j⟩ := by
    obtain ⟨x, hx⟩ :=
      (Matrix.mulVec_surjective_iff_isUnit.mpr (hJ i).unit) (fun j =>
        if h : j.val < k i then y ⟨i, ⟨j, h⟩⟩ else 0)
    refine ⟨x, funext fun j => ?_⟩
    rw [cutRows_mulVec_le _ _ (hk' i).le, hx]
    simp
  choose x hx using surj
  obtain ⟨a, ha⟩ :=
    E.bandJets_stack_surjective
      (fun i => (P i).toProj)
      (fun _ _ he =>
        hp ((E.project KB).injective (Proj.map_injective (IsLocalRing.residue KB).injective he)))
      k hk
      (fun i => E.bandJets (P i).toProj n (k i) *ᵥ x i)
  refine ⟨a, ?_⟩
  funext ⟨i, j⟩
  have hz : cutRows (k i) (J i) *ᵥ (a - x i) = 0 := by
    rw [(hJ i).van (hk' i), ← bandJets_van, Matrix.mulVec_sub, ha, sub_self]
  rw [Matrix.mulVec_sub, sub_eq_zero, hx] at hz
  exact congrFun hz j

end Curve

public theorem stackRows_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Curve} {P : ι → E.Point KB} (hp : Function.Injective P)
    {n : ℕ} {J : ι → Matrix (Fin n) (Fin n) KB} (hJ : ∀ i, E.JetRowsFlag (P i) (J i))
    {k : ι → ℕ} (hk : ∑ i, k i < n)
    : ∃ B : Matrix (Fin n) ((i : ι) × Fin (k i)) KB, stackRows k J * B = 1 := by
  choose x hx using fun j => Curve.stackRows_surjective hp hJ hk (Pi.single j 1)
  refine ⟨Matrix.of (fun i j => x j i), ?_⟩
  ext i j
  rw [Matrix.one_apply, ← Pi.single_apply]
  exact congrFun (hx j) i

end OAI.NumberTheory.BSD.RADCOM
