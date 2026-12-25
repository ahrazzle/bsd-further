/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.FieldTheory.AlgebraicClosure
public import OAI.NumberTheory.RankCircuits.XL.Reef.Geometry
import OAI.NumberTheory.RankCircuits.XL.Reef.Uniform
import OAI.NumberTheory.ShaFiniteness.Green.Galois

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type} [Field F] [CharZero F]

open Cardinal in
private lemma embedding (F : Type) [Field F] [CharZero F] [Countable F] :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨e⟩ : #s ≤ #t := by
    have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 h]
    exact mk_le_aleph0.trans h.le
  let R := Algebra.adjoin ℚ (Set.range (Subtype.val : s → F))
  let j := hs.1.aevalEquiv.symm.trans (ht.1.comp e e.injective).aevalEquiv
  let f := (Subalgebra.val _).comp j.toAlgHom
  let : Algebra R ℂ := f.toRingHom.toAlgebra
  have : Module.IsTorsionFree R ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (Subtype.val_injective.comp j.injective)
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[R] ℂ).toRingHom⟩

variable [IsAlgClosed F]

open IntermediateField ShaFiniteness in
omit [CharZero F] in
/-- A complex number with finitely many conjugates over an algebraically closed subfield
is algebraic over it, hence lies in it. -/
private lemma orbit (i : F →+* ℂ) {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z ∈ s) :
    z ∈ Set.range i := by
  let K : Amb := i.fieldRange.toIntermediateField fun q => ⟨q, by simp⟩
  have hz : IsAlgebraic K z :=
    isAlgebraic_of_finite_orbit hs fun g hg => h g fun x => hg _ ⟨x, rfl⟩
  have : IsAlgClosed K := .of_ringEquiv F K i.rangeRestrictFieldEquiv
  rw [← mem_algebraicClosure_iff, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K ℂ)] at hz
  obtain ⟨⟨_, x, rfl⟩, rfl⟩ := hz
  exact ⟨x, rfl⟩

private lemma countable_fiber [Countable F] (E : WeierstrassCurve F) [E.IsElliptic] :
    Fibrous (Pt E) := by
  intro n hn Q
  obtain ⟨i⟩ := embedding F
  let j := Pt.map i (rfl : E.map i = _)
  have ji := Pt.map_injective i (rfl : E.map i = _)
  have hc := complex_fibrous (E.map i)
  rw [← hc n hn (j Q)]
  refine Nat.card_eq_of_bijective (Pull.map j) ⟨Pull.map_injective ji, ?_⟩
  rintro ⟨P,hP⟩
  have := hc.finite hn (j Q)
  have hg (g : ℂ ≃+* ℂ) (h : ∀ x, g (i x) = i x) :
      ∃ U : Pull n (j Q), U.val.x = g P.x ∧ U.val.y = g P.y := by
    have e : (E.map i).map g.toRingHom = E.map i := by
      rw [E.map_map]; exact congrArg E.map (RingHom.ext h)
    have eq : Pt.map g.toRingHom e (j Q) = j Q := by
      apply Pt.ext <;> simp [j,h]
    exact ⟨⟨Pt.map g.toRingHom e P, by rw [← map_nsmul, hP, eq]⟩,Pt.x_map ..,Pt.y_map ..⟩
  obtain ⟨P',rfl⟩ := Pt.exists_map i (rfl : E.map i = _) (Q := P)
    (orbit i (Set.finite_range (fun U : Pull n (j Q) => U.val.x)) (fun g h => by
      obtain ⟨U,u,_⟩ := hg g h; exact ⟨U,u⟩))
    (orbit i (Set.finite_range (fun U : Pull n (j Q) => U.val.y)) (fun g h => by
      obtain ⟨U,_,u⟩ := hg g h; exact ⟨U,u⟩))
  exact ⟨⟨P', ji (by rw [map_nsmul]; exact hP)⟩, rfl⟩

open Cardinal in
omit [CharZero F] in
private lemma countable_closure (s : Set F) (hs : s.Countable) :
    ∃ K : Subfield F, Countable K ∧ IsAlgClosed K ∧ s ⊆ K := by
  have : Countable s := hs
  let K := Subfield.closure s
  let L := algebraicClosure K F
  have hK : #K ≤ ℵ₀ :=
    (Subfield.cardinalMk_closure_le_max s).trans (max_le mk_le_aleph0 le_rfl)
  refine ⟨L.toSubfield, show Countable L from mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le hK le_rfl)),
    (IsAlgClosed.algebraicClosure_eq_bot_iff L F).mp
      (algebraicClosure.algebraicClosure_eq_bot K F), ?_⟩
  intro x hx
  exact L.algebraMap_mem (⟨x,Subfield.subset_closure hx⟩ : K)

private lemma card_from_patches {X : Type} (n : ℕ) (hn : n ≠ 0)
    (h : ∀ s : Set X, s.Countable → ∃ (T : Type) (f : T → X),
      Nat.card T = n ∧ Function.Injective f ∧ s ⊆ Set.range f) :
    Nat.card X = n := by
  have : Finite X := by
    by_contra! hx
    let i := Infinite.natEmbedding X
    obtain ⟨T,f,hT,_,hs⟩ := h _ (Set.countable_range i)
    have := Nat.finite_of_card_ne_zero (hT ▸ hn : Nat.card T ≠ 0)
    exact Set.infinite_range_of_injective i.injective ((Set.finite_range f).subset hs)
  obtain ⟨T,f,hT,hf,hs⟩ := h _ (Set.to_countable Set.univ)
  exact (Nat.card_eq_of_bijective f ⟨hf,fun _ => hs trivial⟩).symm.trans hT

private lemma fiber (E : WeierstrassCurve F) [E.IsElliptic] : Fibrous (Pt E) := by
  intro n hn Q
  apply card_from_patches _ (pow_ne_zero _ hn)
  intro s hs
  let coords := (fun P : Pull n Q => P.val.x) '' s ∪ (fun P => P.val.y) '' s
  let base : Set F := {E.a₁,E.a₂,E.a₃,E.a₄,E.a₆,Q.x,Q.y}
  have hb : base.Countable := by simp [base]
  obtain ⟨K,hK,ha,inc⟩ := countable_closure (base ∪ coords)
    (hb.union ((hs.image _).union (hs.image _)))
  let mk (x : F) (hx : x ∈ base) : K := ⟨x,inc (.inl hx)⟩
  let D : WeierstrassCurve K :=
    ⟨mk E.a₁ (by simp [base]), mk E.a₂ (by simp [base]), mk E.a₃ (by simp [base]),
     mk E.a₄ (by simp [base]), mk E.a₆ (by simp [base])⟩
  have e : D.map K.subtype = E := rfl
  have : D.IsElliptic := by
    constructor
    refine isUnit_iff_ne_zero.mpr (fun hz => E.isUnit_Δ.ne_zero ?_)
    exact (congrArg WeierstrassCurve.Δ e.symm).trans (by rw [map_Δ,hz,map_zero])
  let j := Pt.map K.subtype e
  have ji : Function.Injective j := Pt.map_injective ..
  obtain ⟨Q',eq⟩ := Pt.exists_map K.subtype e (Q := Q)
    ⟨mk Q.x (by simp [base]),rfl⟩ ⟨mk Q.y (by simp [base]),rfl⟩
  let f : Pull n Q' → Pull n Q :=
    fun P => ⟨j P, ((map_nsmul _ _ _).symm.trans (congrArg j P.prop)).trans eq⟩
  refine ⟨_,f,countable_fiber D n hn Q',
    fun _ _ h => Subtype.ext (ji (congrArg Subtype.val h)), ?_⟩
  intro P hp
  obtain ⟨P',eP⟩ := Pt.exists_map K.subtype e (Q := P.val)
    ⟨⟨_, inc (.inr (.inl ⟨P,hp,rfl⟩))⟩,rfl⟩
    ⟨⟨_, inc (.inr (.inr ⟨P,hp,rfl⟩))⟩,rfl⟩
  exact ⟨⟨P',ji (by unfold j; rw [map_nsmul, eP, P.prop, eq])⟩,Subtype.ext eP⟩

theorem geometry : Geometry := ⟨fiber⟩
end OAI.NumberTheory.RankCircuits.XL.Reef
