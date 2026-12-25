/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Places

For a local ring A, field K over A, algebraically closed field k receiving
the residue field of A, there is a k-place of K over A. Indeed choose a
minimal valuation subring V centered over A. The elements of V with residue
integral over A form an integrally closed subring, so if it were not V, some
smaller valuation subring would contain it; thus the residue field is
algebraic over that of A.
This tool lets us specialize zeros of sections on proper objects.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Place

open IsLocalRing

variable {A K k : Type*} [CommRing A] [Field K] [Field k]

private theorem exists_minimal (f : A →+* K) (V₀ : ValuationSubring K) (h₀ : ∀ a, f a ∈ V₀)
    : ∃ V : ValuationSubring K, V ≤ V₀ ∧ Minimal (fun V => ∀ a, f a ∈ V) V := by
  refine zorn_ge_nonempty₀ {V : ValuationSubring K | ∀ a, f a ∈ V} (fun c hc hch _ _ => ?_) V₀ h₀
  let S := ⨅ V : c, V.val.toSubring
  have h (x : K) : x ∈ S ∨ x⁻¹ ∈ S := by
    simp only [S, Subring.mem_iInf, ValuationSubring.mem_toSubring]
    by_contra! h
    obtain ⟨⟨V, hV⟩, W, hW⟩ := h
    rcases hch.total V.property W.property with h | h
    · exact hV (h ((W.val.mem_or_inv_mem x).resolve_right hW))
    · exact hW (h ((V.val.mem_or_inv_mem x).resolve_left hV))
  exact ⟨.ofSubring S h, fun a => Subring.mem_iInf.mpr fun V => hc V.property a,
    fun V hV => iInf_le (fun W : c => W.val.toSubring) ⟨V, hV⟩⟩

/-- The residue field of a minimal `V` is integral over `F` if the residues of `A` are. Otherwise
some valuation subring `W` omits an element of `V` but contains all those with integral residue.
Then `W` contains the maximal ideal of `V`, which forces `W ≤ V`. -/
private theorem residue_integral (f : A →+* K) {V : ValuationSubring K}
    (hV : Minimal (fun V => ∀ a, f a ∈ V) V) {F : Type*} [Field F] [Algebra F (ResidueField V)]
    (hf : ∀ a, IsIntegral F (residue V ⟨f a, hV.1 a⟩)) :
    Algebra.IsIntegral F (ResidueField V) := by
  let C := (integralClosure F (ResidueField V)).toSubring
  let T := C.comap (residue V)
  let S := T.map V.subtype
  have mem (v : V) : (v : K) ∈ S ↔ residue V v ∈ C :=
    ⟨fun ⟨_, h, e⟩ => V.subtype_injective e ▸ h, fun h => ⟨v, h, rfl⟩⟩
  have closed : IsIntegrallyClosedIn S K := Subring.isIntegrallyClosedIn_iff.mpr fun {x} hx => by
    let e := T.equivMapOfInjective V.subtype V.subtype_injective
    have hT : IsIntegral T x := hx.map_of_comp_eq e.symm.toRingHom (.id K) <| RingHom.ext fun s =>
      congrArg Subtype.val (e.apply_symm_apply s)
    obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hT.tower_top (A := V))
    have hv := (isIntegral_algebraMap_iff.mp hT).map_of_comp_eq
      ((residue V).restrict T C fun _ h => h) (residue V) rfl
    exact (mem v).mpr (isIntegral_trans (A := integralClosure F (ResidueField V)) _ hv)
  constructor
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective x
  by_contra hy
  obtain ⟨W, hS, hW⟩ := S.exists_le_valuationSubring_of_isIntegrallyClosedIn (mt (mem y).mp hy)
  refine hW (hV.2 (fun a => hS ((mem _).mpr (hf a))) (fun w hw => ?_) y.2)
  by_contra hn
  have hm : w⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (.inr hn)
  let u : V := ⟨w⁻¹, V.nonunits_subset hm⟩
  have hu : residue V (u * y) ∈ C := by
    rw [map_mul, (residue_eq_zero_iff u).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hm),
      zero_mul]
    exact zero_mem C
  have hw₀ : w ≠ 0 := by rintro rfl; exact hn V.zero_mem
  exact hW (mul_inv_cancel_left₀ hw₀ (y : K) ▸ W.mul_mem _ _ hw (hS ((mem _).mpr hu)))

/-- Existence of a place over a local base. -/
public theorem exists_place
    [IsLocalRing A] [IsAlgClosed k] (f : A →+* K) (g : A →+* k) [IsLocalHom g]
    : ∃ (V : ValuationSubring K) (i : A →+* V) (p : V →+* k),
      (∀ a, ↑(i a) = f a) ∧ (∀ a, p (i a) = g a) := by
  obtain ⟨V₀, h₀, hh₀⟩ := exists_factor_valuationRing f
  obtain ⟨V, hv, hmin⟩ := exists_minimal f V₀ h₀
  let i : A →+* V := f.codRestrict V.toSubring hmin.1
  have : IsLocalHom i := ⟨fun a h => hh₀.1 a (h.map (V.inclusion V₀ hv))⟩
  let := (ResidueField.map i).toAlgebra
  have : Algebra.IsIntegral (ResidueField A) (ResidueField V) :=
    residue_integral f hmin fun a => isIntegral_algebraMap (x := residue A a)
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField V) := Algebra.IsIntegral.isAlgebraic
  let := (ResidueField.lift g).toAlgebra
  let p : ResidueField V →ₐ[ResidueField A] k := IsAlgClosed.lift
  refine ⟨V, i, p.toRingHom.comp (residue V), fun _ => rfl, fun a => ?_⟩
  change p (residue V (i a)) = g a
  rw [← ResidueField.map_residue]
  exact p.commutes _

end OAI.NumberTheory.BSD.RADCOM.Place
