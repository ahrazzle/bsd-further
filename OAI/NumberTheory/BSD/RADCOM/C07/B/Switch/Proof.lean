/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KernelPart
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerBoolean
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
## Spectral splitting

Simultaneous spectral decomposition of finitely many commuting elements of
2-power order. Lagrange interpolation at the roots of unity gives the
eigenprojections of each element. Their products split 1.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Switch
noncomputable section

variable {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]

open Polynomial in
/-- Lagrange interpolation at the roots of unity splits 1 into eigenvectors of
an operator of finite order. -/
private lemma eigensplit [IsAlgClosed K] {A : Type*} [CommRing A] [Algebra K A]
    {n : ℕ} (hn : 0 < n) {d : A} (hd : d ^ n = 1) :
    ∃ e : nthRootsFinset n (1 : K) → A, ∑ z, e z = 1 ∧ ∀ z, d * e z = z.val • e z := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  let Z := nthRootsFinset n (1 : K)
  refine ⟨fun z => aeval d (Lagrange.basis Z id z.val), ?_, fun z => ?_⟩
  · rw [Finset.sum_coe_sort Z (fun z => aeval d (Lagrange.basis Z id z)), ← map_sum,
      Lagrange.sum_basis Function.injective_id.injOn ⟨ζ, hζ.mem_nthRootsFinset hn⟩, map_one]
  · have h : (X - C z.val) * Lagrange.basis Z id z.val =
        C (Lagrange.nodalWeight Z id z.val) * (X ^ n - 1) := by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div z.2, X_pow_sub_one_eq_prod hn hζ,
        mul_left_comm]
      exact congrArg _ (EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero _)
        (Lagrange.X_sub_C_dvd_nodal id z.2))
    simpa [hd, sub_mul, sub_eq_zero, Algebra.smul_def] using congrArg (aeval d) h

open scoped IsMulCommutative in
/-- To prove an additive property of 1, prove it on projectors
where each commuting operator acts as a scalar. -/
lemma simultaneous [IsAlgClosed K] {ι : Type*} [Finite ι] (n : ℕ)
    (d : ι → R) (comm : ∀ i j, Commute (d i) (d j))
    (ord : ∀ i, d i ^ (2^n : ℕ) = 1)
    (P : R → Prop)
    (add : ∀ q r, q * q = q → r * r = r → q * r = 0 → r * q = 0 →
      P q → P r → P (q + r))
    (base : ∀ p, p * p = p → ∀ z : ι → K,
      (∀ i, z i ^ (2^n : ℕ) = 1) → (∀ i, d i * p = z i • p) → P p) :
    P 1 := by
  classical
  cases nonempty_fintype ι
  let A := Algebra.adjoin K (Set.range d)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact comm i j)
  let a (i : ι) : A := ⟨d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  choose e one eig using fun i => eigensplit (K := K) (d := a i)
    (by positivity : 0 < 2 ^ n) (Subtype.ext (ord i))
  -- Multiply out the product of the resolutions of 1.
  let Z := Polynomial.nthRootsFinset (2 ^ n) (1 : K)
  let E (z : ι → Z) := ∏ i, e i (z i)
  have eigE i z : a i * E z = (z i).val • E z := by
    unfold E
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, eig, smul_mul_assoc]
  have hE : CompleteOrthogonalIdempotents E := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun z w hzw => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hzw
      have h : (z i).val • (E z * E w) = (w i).val • (E z * E w) := by
        rw [← smul_mul_assoc, ← eigE, ← mul_smul_comm, ← eigE, mul_left_comm, mul_assoc]
      rw [← sub_eq_zero, ← sub_smul] at h
      exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun h => hi (Subtype.ext h))
    · rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
      exact Finset.prod_eq_one fun i _ => one i
  replace hE := hE.map A.val.toRingHom
  rw [← hE.complete]
  induction (Finset.univ : Finset (ι → Z)) using Finset.induction_on with
  | empty => exact base 0 (mul_zero _) 1 (by simp) (by simp)
  | @insert z s hz ih =>
    rw [Finset.sum_insert hz]
    refine add _ _ (hE.idem z) hE.isIdempotentElem_sum (hE.mul_sum_of_notMem hz) ?_
      (base _ (hE.idem z) (fun i => (z i).val)
        (fun i => (Polynomial.mem_nthRootsFinset (by positivity) _).mp (z i).2)
        fun i => congrArg Subtype.val (eigE i z)) ih
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun w hw => hE.ortho (ne_of_mem_of_not_mem hw hz)

end
end OAI.NumberTheory.BSD.RADCOM.Switch

/-!
## Binary cost of a scalar switch
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Switch
open Sheet Ob Arr Cut

variable {W : Coh} [W.Coords] {A : W.C.Ob}


/-- Pair the two quotient maps; the resulting integral map is
generically invertible at cost ≤ sum of the two quotient degrees. -/
lemma bit {U V : W.G.Cut} (hp : IsComplOn ⊥ (W.η.ob A).full U V)
    (hd : 0 ≤ W.d A) (hu : W.Reg A U) (hv : W.Reg A V)
    (x y : KB) :
    ∃ f, W.Rational A A f ∧ W.pole A A f ≤ W.qdeg A U + W.qdeg A V ∧
      (W.η.ob A).proj U ⊚ f = x • (W.η.ob A).proj U ∧
      (W.η.ob A).proj V ⊚ f = y • (W.η.ob A).proj V := by
  let u := (W.η.ob A).proj U
  let v := (W.η.ob A).proj V
  let q := u.pair v
  let q' := (x • u).pair (y • v)
  have iso : q.Iso := by
    unfold q u v
    constructor
    · rw [Mono, ker_pair (by wt), ker_proj hp.left.2, ker_proj hp.right.2, hp.inf]
    · rw [epi_pair (by wt), ker_proj hp.left.2, ker_proj hp.right.2, hp.sup]
      exact ⟨epi_proj .., epi_proj .., by rw [src_proj]⟩
  have h : W.Integral A (W.post A U ⊞ W.post A V) q :=
    hu.integral_proj.pair hv.integral_proj
  have h' : W.Integral A (W.post A U ⊞ W.post A V) q' :=
    (hu.integral_proj.smul _).pair (hv.integral_proj.smul _)
  have k := h.rational.inv iso
  let f := q.inv ⊚ q'
  refine ⟨f, k.comp h'.rational, (k.pole_precomp_le h').trans ?_, ?_⟩
  · rw [h.rational.pole_inv iso, h.pole_zero, zero_add, W.d_plus, hu.d_post, hv.d_post]
    exact sub_le_self _ hd
  have eq : (u ⊚ f).pair (v ⊚ f) = (x • u).pair (y • v) := by
    rw [← pair_comp (by wt)]
    change q ⊚ q.inv ⊚ q' = q'
    rw [← comp_assoc, iso.comp_inv, id_comp (by wt)]
  constructor
  · have e := congrArg (u.tgt.fst v.tgt ⊚ ·) eq
    rwₒ [fst_comp_pair, fst_comp_pair] at e
    exact e
  · have e := congrArg (u.tgt.snd v.tgt ⊚ ·) eq
    rwₒ [snd_comp_pair, snd_comp_pair] at e
    exact e

lemma higher {X : W.G.Ob} {U V : W.G.Cut} {f : W.G.Arr} {x : KB}
    (hx : X.proj U ⊚ f = x • X.proj U) (hu : U ≤ V) (hv : V ≤ X.full) :
    X.proj V ⊚ f = x • X.proj V := by
  rw [← outOf_comp (epi_proj X U) (f := X.proj V) (by wt)
    (by rw [ker_proj (hu.trans hv), ker_proj hv]; exact hu),
    comp_assoc, hx, comp_smul]

lemma scalar {ι : Type*} [Finite ι] {k : ι → W.G.Cut}
    (hp : KernelPart ⊥ (W.η.ob A).full k)
    (ha : W.Bundle A) (hd : 0 ≤ W.d A) {c : ℝ}
    (cost : ∀ S, W.Reg A (kerSet (W.η.ob A).full k S) ∧
      W.qdeg A (kerSet (W.η.ob A).full k S) ≤ c)
    (n : ℕ) (z : ι → KB) (hz : ∀ i, z i ^ (2^n : ℕ) = 1) :
    ∃ f, W.Rational A A f ∧ W.pole A A f ≤ 2 * n * c ∧
      ∀ i, (W.η.ob A).proj (k i) ⊚ f = z i • (W.η.ob A).proj (k i) := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨_, (W.integral_id ha).rational, by simp [(W.integral_id ha).pole_zero], ?_⟩
    simp only [pow_zero, pow_one] at hz
    intro i
    rw [hz, one_smul, comp_id (by wt)]
  | succ n ih =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : KB) (show 0 < 2^n by positivity)
    have ny : y ≠ 0 := by
      rintro rfl
      simp at hy
    let S := {i | z i ^ (2^n : ℕ) = 1}
    let a (i) := if i ∈ S then 1 else y
    have na (i) : a i ≠ 0 := by unfold a; split <;> simp [ny]
    have lower (i) : (z i / a i) ^ (2^n : ℕ) = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (na _))]
      unfold a
      split
      · rw [one_pow]
        assumption
      · rename_i h
        rw [hy]
        exact (sq_eq_one_iff.mp (by rw [← pow_mul, ← pow_succ, hz])).resolve_left h
    obtain ⟨f, hf, cf, ef⟩ := ih _ lower
    obtain ⟨g, hg, cg, eu, ev⟩ := bit (hp.compl S) hd (cost _).1 (cost _).1 1 y
    refine ⟨_, hf.comp hg, ?_, ?_⟩
    · apply ((hf.pole_comp hg).trans (add_le_add cf
        (cg.trans (add_le_add (cost S).2 (cost _).2)))).trans_eq
      push_cast
      ring
    intro i
    have eg : (W.η.ob A).proj (k i) ⊚ g = a i • (W.η.ob A).proj (k i) := by
      unfold a
      split
      · exact higher eu (kerSet_le _ _ ‹_›) (hp.mem i).2
      · exact higher ev (kerSet_le _ _ ‹_›) (hp.mem i).2
    rw [← comp_assoc, ef, smul_comp, eg, ← mul_smul, div_mul_cancel₀ _ (na i)]

end OAI.NumberTheory.BSD.RADCOM.Switch
end

/-!
## Spectral switch estimate
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Switch
open Sheet Ob Arr Cut

variable {W : Coh} {A Y : W.C.Ob}


open OAI.NumberTheory.HeckeWeil.AR (len)

/-- Tensoring a rational map by an integral map costs at most
the original pole times the *image* rank of the integral map. -/
lemma pole_mul_integral [W.Strict] {f g : W.G.Arr}
    (hf : W.Rational A A f) (hg : W.Integral Y Y g) :
    W.pole (A * Y) (A * Y) (f * g) ≤ W.pole A A f * len g.im := by
  have tf := hf.on
  have tg := hg.on
  let i := (W.η.ob Y).incl g.im
  have hx := hg.rational.reg_im
  have hi : W.Integral (W.pre Y g.im) Y i := hx.integral_incl
  have eq : i ⊚ g.into i = g := comp_into (mono_incl ..) (by wt)
    (im_incl (by wt)).ge
  have ho : W.Integral Y (W.pre Y g.im) (g.into i) :=
    (hx.integral_incl_comp (by wt)).mp (eq.symm ▸ hg)
  have h := (hf.mul hi.rational).pole_precomp_le ((W.integral_id hf.left).mul ho)
  rwₒ [← comp_mul_comp, comp_id, eq] at h
  apply (h.trans (hf.pole_mul hi.rational)).trans_eq
  rw [hx.r_pre, hi.pole_zero, mul_zero, zero_add]

lemma len_add {p q : Y.End} (hp : p * p = p) (hq : q * q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    len (W.η.arr (p + q).arr).im =
      len (W.η.arr p.arr).im + len (W.η.arr q.arr).im := by
  have idem {r : Y.End} (hr : r * r = r) :
      (W.η.arr r.arr).Proj (W.η.ob Y) := by
    refine ⟨by wt, ?_⟩
    rwₒ [← Map.arr_compT, ← Hom.arr_mul, hr]
  have orth {r s : Y.End} (hrs : r * s = 0) :
      (W.η.arr s.arr).im ≤ (W.η.arr r.arr).ker := by
    rwₒ [← comp_eq_zero_iff, ← Map.arr_compT, ← Hom.arr_mul,
      hrs, Hom.arr_zero, Map.arr_zeroT]
    congr 1 <;> wt
  rwₒ [Hom.arr_add, Map.arr_addT,
    ((idem hp).on_im.add (idem hq).on_im (orth hpq) (orth hqp)).im,
    len_sup ((idem hp).disjoint.mono_right (orth hpq))]

lemma comap_eq {C : Sheet} {f g p : C.Arr} {x : C.Cut}
    (hf : f.tgt = p.src) (hg : g.tgt = p.src) (hx : p.ker ≤ x)
    (e : p ⊚ f = p ⊚ g) :
    f.comap x = g.comap x := by
  have h {a : C.Arr} (ha : a.tgt = p.src) :
      (p ⊚ a).comap (p.map x) = a.comap x := by
    rw [comap_comp ha, comap_map,
      sup_eq_right.mpr (le_inf hx p.ker_le_full),
      comap_inf, comap_full ha, inf_eq_left.mpr (comap_le_full ..)]
  rw [← h hf, ← h hg, e]

/-- Commuting endomorphisms of 2-power order on a neutral `Y` can be switched between the
cells of a kernel partition of `A` by one rational map of small pole. -/
public theorem spectral_switch {W : Coh} [W.Coords] {ι : Type*} [Finite ι]
    {A Y : W.C.Ob} (ha : W.Bundle A) (hd : 0 ≤ W.d A) (hn : W.Neutral Y)
    {k : ι → W.G.Cut} (hp : KernelPart ⊥ (W.η.ob A).full k)
    {c : ℝ}
    (cost : ∀ S, W.Reg A (kerSet (W.η.ob A).full k S) ∧
      W.qdeg A (kerSet (W.η.ob A).full k S) ≤ c)
    {n : ℕ} {d : ι → Y.End} (comm : ∀ i j, Commute (d i) (d j))
    (ord : ∀ i, d i ^ (2 ^ n : ℕ) = 1) :
    ∃ f, W.Rational (A * Y) (A * Y) f ∧ W.pole (A * Y) (A * Y) f ≤ 2 * n * c * W.r Y ∧
      ∀ i ⦃x : W.G.Cut⦄, k i * (W.η.ob Y).full ≤ x →
        f.comap x = ((W.η.ob A).id * W.η.arr (d i).arr).comap x := by
  let r (i) := (W.η.ob A).proj (k i)
  let P (p : Y.End) := ∃ f, W.Rational (A * Y) (A * Y) f ∧
    W.pole (A * Y) (A * Y) f ≤ 2 * n * c * len (W.η.arr p.arr).im ∧
    ∀ i, r i * (W.η.ob Y).id ⊚ f = r i * W.η.arr (d i * p).arr
  suffices ok : P 1 by
    obtain ⟨f, hf, cf, ef⟩ := ok
    rw [Hom.arr_one, Map.arr_idT, im_id] at cf
    refine ⟨f, hf, cf, fun i x hx => ?_⟩
    have tf := hf.on
    apply comap_eq (p := r i * (W.η.ob Y).id) (by wt) (by wt)
    · unfold r
      rwa [ker_mul_id, ker_proj (hp.mem i).2]
    · rwₒ [ef, mul_one, ← comp_mul_comp, comp_id, id_comp]
  apply simultaneous (K := KB) n d comm ord P
  · rintro p q h1 h2 h3 h4 ⟨f,hf,cf,ef⟩ ⟨g,hg,cg,eg⟩
    refine ⟨_, hf.add hg, ?_, ?_⟩
    · rw [len_add h1 h2 h3 h4, mul_add]
      exact (hf.pole_add hg).trans (add_le_add cf cg)
    intro i
    have tf := hf.on
    have tg := hg.on
    rwₒ [comp_add, ef, eg, mul_add, Hom.arr_add, Map.arr_addT, mul_add_arr]
  · intro p _ z hz ez
    obtain ⟨f, hf, cf, ef⟩ := scalar hp ha hd cost n z hz
    have hg := W.integral hn.bundle hn.bundle p.on rfl
    refine ⟨_, hf.mul hg.rational, (pole_mul_integral hf hg).trans
      (mul_le_mul_of_nonneg_right cf (Cut.len_nonneg _)), ?_⟩
    intro i
    have tf := hf.on
    unfold r
    rwₒ [← comp_mul_comp, ef, id_comp, ez, Hom.arr_smul, Map.arr_smulT,
      smul_mul_arr, mul_smul_arr]

end OAI.NumberTheory.BSD.RADCOM.Switch
end
