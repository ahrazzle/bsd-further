/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Silk.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Samples
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F] {G : Type*} [Group G] [MulSemiringAction G F]

/-- Invariance under every element of the subgroup. -/
def Quiet (H : Subgroup G) (x : F) : Prop := ∀ ⦃g⦄, g ∈ H → g • x = x

/-- Stability. -/
def Stays (H : Subgroup G) (R : Span F) : Prop :=
  ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, x ∈ R → g • x ∈ R

/-- Invariants in R (R need not be stable). -/
def hush (H : Subgroup G) (R : Span F) : Span F :=
  Span.ofPred (fun x => x ∈ R ∧ Quiet H x)
    ⟨zero_mem R, fun _ _ => smul_zero _⟩
    fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, fun _ hg => by rw [smul_sub, hx.2 hg, hy.2 hg]⟩

variable {H : Subgroup G} {R S : Span F} {x y : F}

lemma mem_hush : x ∈ hush H R ↔ x ∈ R ∧ Quiet H x := Span.mem_ofPred

lemma box_hush (H : Subgroup G) (h : Box R) : Box (hush H R) where
  one := Span.one_le.mpr (mem_hush.mpr ⟨h.one_mem, fun _ _ => smul_one _⟩)
  over := Span.mul_le.mpr fun _ _ hx hy => by
    rw [mem_hush] at *
    exact ⟨h.mul_mem hx.1 hy.1, fun _ hg => by rw [smul_mul', hx.2 hg, hy.2 hg]⟩

/-- Only finitely many actions on R. -/
def Rolls (H : Subgroup G) (R : Span F) : Prop :=
  ((fun g : G => fun x : (R : Set F) => g • x.val) '' H).Finite

/-- Representatives for actions on R. -/
structure Tab (H : Subgroup G) (R : Span F) (t : Finset G) : Prop where
  one : 1 ∈ t
  mem : ∀ ⦃g⦄, g ∈ t → g ∈ H
  get : ∀ ⦃g⦄, g ∈ H → ∃ h ∈ t, ∀ ⦃x⦄, x ∈ R → g • x = h • x
  sep : ∀ ⦃g⦄, g ∈ t → ∀ ⦃h⦄, h ∈ t → (∀ ⦃x⦄, x ∈ R → g • x = h • x) → g = h

lemma Rolls.tab (h : Rolls H R) : ∃ t, Tab H R t := by
  obtain ⟨t, one, mem, get, sep⟩ := samples_with h H.one_mem
  refine ⟨t, one, mem, fun _ hg => ?_, fun _ hg _ hk eq => sep hg hk ?_⟩
  · obtain ⟨k, hk, eq⟩ := get hg
    exact ⟨k, hk, fun x hx => congrFun eq ⟨x,hx⟩⟩
  · exact funext fun x => eq x.property

lemma Rolls.of_code {β : Type*} {c : G → β} (h : (c '' H).Finite)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → c g = c k → ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    Rolls H R :=
  finite_via h fun _ hg _ hk e => funext fun x => sep hg hk e x.property

lemma Rolls.mono (h : Rolls H R) {J : Subgroup G} (hj : J ≤ H) (hs : S ≤ R) :
    Rolls J S :=
  of_code (h.subset (Set.image_mono hj))
    fun _ _ _ _ e x hx => congrFun e ⟨x,hs hx⟩

lemma Rolls.finite (h : Rolls H R) {β : Type*} {f : G → β}
    (hf : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H →
      (∀ ⦃x⦄, x ∈ R → g • x = k • x) → f g = f k) :
    (f '' H).Finite :=
  finite_via h fun _ hg _ hk e => hf hg hk fun x hx => congrFun e ⟨x,hx⟩

lemma Rolls.orbit (h : Rolls H R) (hx : x ∈ R) : ((fun g : G => g • x) '' H).Finite :=
  h.finite fun _ _ _ _ e => e hx

variable {t : Finset G}

/-- Bound by any finite encoding. -/
lemma Tab.bound (ht : Tab H R t) {ι : Type*} [Fintype ι] (P : G → ι → Prop)
    (total : ∀ ⦃g⦄, g ∈ H → ∃ i, P g i)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → ∀ ⦃i⦄, P g i → P k i →
      ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    t.card ≤ Fintype.card ι := by
  choose i hi using fun g : t => total (ht.mem g.property)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective i fun g k e =>
    Subtype.ext (ht.sep g.property k.property (sep (ht.mem g.property) (ht.mem k.property)
      (hi g) (e.symm ▸ hi k)))

lemma Tab.trace (ht : Tab H R t) (hx : x ∈ R) :
    Quiet H (∑ g ∈ t, g • x) := by
  intro k hk
  choose j hj e using fun g (hg : g ∈ t) => ht.get (H.mul_mem hk (ht.mem hg))
  change MulSemiringAction.toRingHom G F k (∑ g ∈ t, g • x) = _
  rw [map_sum]
  refine Finset.sum_bij j hj ?_ ?_ ?_
  · intro g hg g' hg' he
    refine ht.sep hg hg' fun y hy => ?_
    apply MulAction.injective k
    beta_reduce
    rw [← mul_smul, ← mul_smul, e g hg hy, e g' hg' hy, he]
  · intro i hi
    obtain ⟨g,hg,eq⟩ := ht.get (H.mul_mem (H.inv_mem hk) (ht.mem hi))
    refine ⟨g,hg, ht.sep (hj g hg) hi fun y hy => ?_⟩
    rw [← e g hg hy, mul_smul, ← eq hy, mul_smul, smul_inv_smul]
  · intro g hg
    change k • (g • x) = _
    rw [← mul_smul, e g hg hx]

/-- Product over a whole orbit (without repetition). In particular if
there is only one non-unit in the orbit this is a unit times that element. -/
lemma quiet_product (h : ((fun g : G => g • x) '' H).Finite) :
    ∃ rest : Finset F, (∀ ⦃y⦄, y ∈ rest → y ≠ x ∧ ∃ g ∈ H, g • x = y) ∧
      Quiet H (x * (∏ y ∈ rest, y)) := by
  classical
  refine ⟨h.toFinset.erase x, fun y hy => ?_, ?_⟩
  · rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
    exact hy
  have hx : x ∈ h.toFinset := h.mem_toFinset.mpr ⟨1,H.one_mem, one_smul _ _⟩
  rw [Finset.mul_prod_erase _ (fun x => x) hx]
  have step {k : G} (hk : k ∈ H) {y} (hy : y ∈ h.toFinset) : k • y ∈ h.toFinset := by
    obtain ⟨g,hg,rfl⟩ := h.mem_toFinset.mp hy
    exact h.mem_toFinset.mpr ⟨k*g, H.mul_mem hk hg, mul_smul ..⟩
  intro k hk
  change MulSemiringAction.toRingHom G F k (∏ y ∈ _, y) = _
  rw [map_prod]
  exact Finset.prod_bij (fun y _ => k • y) (fun _ => step hk)
    (fun _ _ _ _ e => MulAction.injective k e)
    (fun y hy => ⟨k⁻¹ • y, step (H.inv_mem hk) hy, smul_inv_smul k y⟩)
    (fun _ _ => rfl)

variable [CharZero F]

/-- The points of `R` fixed by one `g` form a subgroup with torsion-free quotient. If these
subgroups covered `R`, B. H. Neumann's lemma would give one of finite index. -/
private lemma primitive (h : ∀ g ∈ t, ∃ x ∈ R, g • x ≠ x) :
    ∃ x ∈ R, ∀ g ∈ t, g • x ≠ x := by
  by_contra! e
  let f (g : G) : R →ₗ[ℤ] F :=
    ((DistribSMul.toAddMonoidHom F g - .id F).comp (AddSubgroupClass.subtype R)).toIntLinearMap
  obtain ⟨g, hg, hi⟩ := Submodule.exists_finiteIndex_of_cover (s := t) (p := fun g => (f g).ker)
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨g, hg, hx⟩ := e x x.property
      exact Set.mem_biUnion hg (sub_eq_zero.mpr hx))
  obtain ⟨x, hx, hn⟩ := h g hg
  obtain ⟨n, hp, -, hz⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero hi.index_ne_zero ⟨x, hx⟩
  change f g (n • ⟨x, hx⟩) = 0 at hz
  rw [map_nsmul, smul_eq_zero] at hz
  exact hn (sub_eq_zero.mp (hz.resolve_left hp.ne'))

private def boxRing (h : Box S) : Subring F where
  carrier := S
  zero_mem' := zero_mem _
  one_mem' := h.one_mem
  add_mem' := add_mem
  neg_mem' := neg_mem
  mul_mem' := h.mul_mem

open Polynomial in
omit [CharZero F] in
/-- Coefficients of the monic polynomial over `S` with the given roots. -/
private lemma expand (h : Box S) {α : Type*} (s : Finset α) (x : α → F)
    (hx : ∀ i ∈ s, x i ∈ S) :
    ∃ c : Fin (s.card + 1) → F, (∀ j, c j ∈ S) ∧
      ∀ a : F, ∑ j, a ^ j.val * c j = ∏ i ∈ s, (a - x i) := by
  let p : (boxRing h)[X] := ∏ i ∈ s.attach, (X - C ⟨x i, hx i i.property⟩)
  have hp : p.natDegree < s.card + 1 := by simp [p, natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨fun j => p.coeff j, fun j => (p.coeff j).property, fun a => ?_⟩
  have e := eval₂_eq_sum_range' (boxRing h).subtype hp a
  rw [Finset.sum_range] at e
  simp only [mul_comm (a ^ _)]
  refine e.symm.trans ?_
  rw [eval₂_finsetProd, ← Finset.prod_attach s]
  simp

private lemma inlay (ht : Tab H R t) (hr : Stays H R) (hs : Box S)
    (hm : Over S R) (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    ∃ v : Fin t.card → F, (∀ i, v i ∈ K) ∧ ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  classical
  let u := t.erase 1
  have sub : u ⊆ t := Finset.erase_subset ..
  obtain ⟨b,hb,dist⟩ := primitive (R := S) (t := u) fun g h => by
    by_contra! e
    exact (Finset.mem_erase.mp h).1 (ht.sep (sub h) ht.one fun x hx =>
      (sep (ht.mem (sub h)) e hx).trans (one_smul _ _).symm)
  obtain ⟨a,ha,r⟩ := expand hs u (fun g => g • b)
    (fun _ h => hg (ht.mem (sub h)) hb)
  let d := ∑ i, b ^ i.val * a i
  have dn : d ≠ 0 := (r b).trans_ne <| Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (dist _ h).symm
  have hd : d ∈ S := sum_mem fun i _ => hs.mul_mem (hs.pow_mem hb _) (ha i)
  have card : t.card = u.card + 1 := (Finset.card_erase_add_one ht.one).symm
  rw [card]
  refine ⟨fun i => a i * d⁻¹, fun i => hk.box.mul_mem (le (ha i)) (hk.inv (le hd)), ?_⟩
  intro x hx
  refine ⟨fun i => ∑ g ∈ t, g • (x * b ^ i.val), fun i => ?_, ?_⟩
  · have hxb : x * b ^ i.val ∈ R := by
      rw [mul_comm]; exact hm.mul_mem (hs.pow_mem hb _) hx
    exact mem_hush.mpr ⟨sum_mem fun _ h => hr (ht.mem h) hxb, ht.trace hxb⟩
  · simp only [Finset.sum_mul, smul_mul', smul_pow']
    rw [Finset.sum_comm]
    have eq (g : G) :
        ∑ i, g • x * (g • b) ^ i.val * (a i * d⁻¹) =
          g • x * (∑ i, (g • b) ^ i.val * a i) * d⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp_rw [eq]
    rw [Finset.sum_eq_single_of_mem 1 ht.one]
    · rw [one_smul, one_smul]
      exact mul_inv_cancel_right₀ dn x
    · intro g h hn
      rw [r, Finset.prod_eq_zero (show g ∈ u from Finset.mem_erase.mpr ⟨hn,h⟩) (sub_self _),
        mul_zero, zero_mul]

/-- Integral spanning family indexed by a table of automorphisms.
R needs to be stable, but not integrally closed or Noetherian. The
vectors need not themselves belong to R. -/
lemma Tab.spanning (ht : Tab H R t) (hr : Stays H R) (hb : Box R) :
    ∃ v : Fin t.card → F, ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  have safe : Safe (⊤ : Span F) := ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩
  obtain ⟨v,_,hv⟩ := inlay ht hr hb hb.over hr (fun _ _ h => h) safe le_top
  exact ⟨v,hv⟩

/-- Galois descent into the same field. -/
lemma Rolls.descent (h : Rolls H R) (hr : Stays H R) (hs : Box S) (hm : Over S R)
    (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    R ≤ K * hush H R := by
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv,span⟩ := inlay ht hr hs hm hg sep hk le
  rw [mul_comm]
  intro x hx
  obtain ⟨_,hc,rfl⟩ := span x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (hv i)

lemma Rolls.small (h : Rolls H R) (hr : Stays H R) (hb : Box R) :
    ∃ s : Finset F, R ≤ hush H R * hull s := by
  classical
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  refine ⟨Finset.univ.image v, fun x hx => ?_⟩
  obtain ⟨_,hc,rfl⟩ := hv x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (mem_hull (Finset.mem_image_of_mem v (Finset.mem_univ i)))

lemma Tab.dependent (ht : Tab H R t) (hr : Stays H R) (hb : Box R)
    {n : ℕ} (hn : t.card < n) (f : Fin n → F) (hf : ∀ i, f i ∈ R) :
    ∃ c : Fin n → F, (∀ i, c i ∈ hush H R) ∧ (∃ i, c i ≠ 0) ∧ ∑ i, c i * f i = 0 := by
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  choose a ha e using fun i => hv _ (hf i)
  let A := boxRing (box_hush H hb)
  obtain ⟨c, hc, i, hn'⟩ := Fintype.not_linearIndependent_iff.mp
    fun h : LinearIndependent A fun i j => (⟨a i j, ha i j⟩ : A) =>
      hn.not_ge (by simpa using h.fintype_card_le_finrank)
  refine ⟨fun i => (c i : F), fun i => (c i).property,
    ⟨i, fun E => hn' (Subtype.ext E)⟩, ?_⟩
  have z (j) : ∑ i, (c i : F) * a i j = 0 := by
    simpa using congrArg A.subtype (congrFun hc j)
  simp_rw [← e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,z]

end OAI.NumberTheory.RankCircuits.XL.Fiber
