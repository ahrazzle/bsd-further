/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandBasis

/-!
# Stacked jet surjectivity

Via residue field Riemann-Roch and elementary lifting.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Matrix IsLocalRing

lemma stackLift {A : Type} [CommRing A] [IsLocalRing A]
    {m n : Type*} [Fintype m] [Fintype n] (T : Matrix m n A)
    (h : Function.Surjective (T.map (residue A)).mulVec) :
    Function.Surjective T.mulVec := by
  classical
  choose x hx using fun j => h (Pi.single j 1)
  choose r hr using residue_surjective (R := A)
  let B : Matrix n m A := of fun i j => r (x j i)
  have h1 : (T * B).map (residue A) = 1 := by
    ext i j
    simp only [map_apply, mul_apply, map_sum, map_mul, B, of_apply, hr]
    rw [one_apply, ←Pi.single_apply]
    exact congrFun (hx j) i
  have hu : IsUnit (T * B).det := by
    rw [←residue_ne_zero_iff_isUnit, RingHom.map_det]
    change ((T * B).map (residue A)).det ≠ 0
    simp [h1]
  exact fun y => ⟨B *ᵥ ((T * B)⁻¹ *ᵥ y),
    by rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A] {n : ℕ}

/-- Stacked rank theorem for unary jets over local models. -/
public theorem bandJets_stack_surjective {ι : Type*} [Fintype ι]
    (P : ι → E.Proj A) (hP : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
    (k : ι → ℕ) (hk : ∑ i, k i < n) (y : ∀ i, Fin (k i) → A)
    : ∃ x, ∀ i, E.bandJets (P i) n (k i) *ᵥ x = y i := by
  let T : Matrix ((i : ι) × Fin (k i)) (Fin n) A := of fun p => E.bandJets (P p.1) n (k p.1) p.2
  suffices h : Function.Surjective (T.map (residue A)).mulVec by
    obtain ⟨x, hx⟩ := stackLift T h (fun p => y p.1 p.2)
    exact ⟨x, fun i => funext fun j => congrFun hx ⟨i, j⟩⟩
  let Q (i) := (P i).map (residue A)
  have := E.smooth_map (residue A)
  have hr := (AG.Line.HasDiv.nsmul_theta n).jetSeqs_surjective Q hP k (by exact_mod_cast hk)
  intro z
  obtain ⟨s, hs⟩ := hr (fun i j => z ⟨i, j⟩)
  obtain ⟨x, hx⟩ := E.exists_bandSec _ (by omega : 0 < n) s.property
  refine ⟨x, ?_⟩
  funext p
  obtain ⟨i, j⟩ := p
  change ((E.bandJets (P i) n (k i)).map (residue A) *ᵥ x) j = _
  rw [E.map_bandJets, E.bandJets_mulVec, hx]
  exact congrFun (congrFun hs i) j

public theorem bandJets_surjective (P : E.Proj A) {k : ℕ} (hk : k < n) :
    Function.Surjective (E.bandJets P n k).mulVec := by
  intro y
  obtain ⟨x, hx⟩ :=
    E.bandJets_stack_surjective
      (fun _ : Unit => P) (Function.injective_of_subsingleton _) (fun _ => k) (by simpa using hk)
      (fun _ => y)
  exact ⟨x, hx ()⟩

end Curve
end OAI.NumberTheory.BSD.RADCOM
