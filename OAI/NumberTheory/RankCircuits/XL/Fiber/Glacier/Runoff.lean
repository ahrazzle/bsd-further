/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

section Inert
omit [DistribMulAction GA M]

lemma Inert.zero : Inert q (0 : M) := by intro _ _; simp

lemma Inert.add (hx : Inert q x) (hy : Inert q y) : Inert q (x+y) := by
  intro t ht
  rw [smul_add, hx _ ht, hy _ ht]

lemma Inert.neg (hx : Inert q x) : Inert q (-x) := by
  intro t ht
  rw [smul_neg, hx _ ht]

lemma Inert.sub (hx : Inert q x) (hy : Inert q y) : Inert q (x-y) := by
  intro t ht
  rw [smul_sub, hx _ ht, hy _ ht]

lemma Inert.localGal (hx : Inert q x) (u : GLoc q) : Inert q (loc q u • x) := by
  intro t ht
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  apply hx
  simpa [mul_assoc] using (inferInstance : (inertia q).Normal).conj_mem t ht u⁻¹

end Inert

lemma Inert.shift [SMulCommClass GA GQ M] (hx : Inert q x) (g : GA) :
    Inert q (g • x) := by intro t ht; rw [← smul_comm g, hx _ ht]

namespace Alt

lemma diff {g : GA} (e : evG q g = 1) (d : ∀ r, (evG r g).det = 1)
    (hx : Inert q x) : g • x - x ∈ Alt q M :=
  AddSubgroup.subset_closure ⟨g, e, d, x, hx, rfl⟩

lemma induction {P : M → Prop} (mem : x ∈ Alt q M)
    (diff : ∀ (g : GA), evG q g = 1 → (∀ r, (evG r g).det = 1) →
      ∀ x, Inert q x → P (g • x - x))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x)) :
    P x := by
  refine AddSubgroup.closure_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun x _ => neg x) mem
  rintro _ ⟨_, e, d, _, hx, rfl⟩
  exact diff _ e d _ hx

lemma map {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (mem : x ∈ Alt q M) (f : F)
    (a : ∀ (g : GA) x, f (g • x) = g • f x)
    (b : ∀ (s : GQ) x, f (s • x) = s • f x) :
    f x ∈ Alt q N := by
  refine induction (P := fun z => f z ∈ _) mem ?_ ?_ ?_ ?_
  · intro g e d _ hx
    rw [map_sub, a]
    exact diff e d (by intro _ ht; rw [← b, hx _ ht])
  · simp
  · intro _ _; rw [map_add]; exact (Alt q N).add_mem
  · intro _; rw [map_neg]; exact (Alt q N).neg_mem

variable [SMulCommClass GA GQ M]

lemma inert (mem : x ∈ Alt q M) : Inert q x :=
  induction mem
    (fun _ _ _ _ hx => (hx.shift _).sub hx)
    Inert.zero (fun _ _ => Inert.add) (fun _ => Inert.neg)

lemma shift (mem : x ∈ Alt q M) (g : GA) : g • x ∈ Alt q M := by
  refine induction (P := fun z => g • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    have s := diff (g := g * k * g⁻¹) (by simp [e]) (by intro; simp [d]) (hx.shift g)
    rw [← mul_smul, inv_mul_cancel_right, mul_smul] at s
    rwa [smul_sub]
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

lemma localGal (mem : x ∈ Alt q M) (u : GLoc q) :
    loc q u • x ∈ Alt q M := by
  refine induction (P := fun z => loc q u • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    rw [smul_sub, ← smul_comm k]
    exact diff e d (hx.localGal u)
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

end Alt

namespace Shallow

lemma zero : Shallow q (0 : M) :=
  ⟨(Alt q M).zero_mem, .zero⟩

lemma add (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x+y) :=
  ⟨(Alt q M).add_mem hx.alt hy.alt, hx.fixed.add hy.fixed⟩

lemma neg (hx : Shallow q x) : Shallow q (-x) :=
  ⟨(Alt q M).neg_mem hx.alt, hx.fixed.neg⟩

lemma sub (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x-y) :=
  ⟨(Alt q M).sub_mem hx.alt hy.alt, hx.fixed.sub hy.fixed⟩

variable (q M) in
def group : AddSubgroup M where
  carrier := {x | Shallow q x}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (hx : Shallow q x) (n : ℕ) : Shallow q (n • x) :=
  (group q M).nsmul_mem hx n

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    Shallow q (∑ i ∈ s, x i) :=
  (group q M).sum_mem hx

lemma away [SMulCommClass GA GQ M] (hx : Shallow q x)
    {g} (e : evG q g = 1) : Shallow q (g • x) :=
  ⟨Alt.shift hx.alt g, hx.fixed.shift_of_one e⟩

end Shallow

namespace Runoff

variable {f : M → M} (h : Runoff q f)
include h

/-- Runoff only needs to be additive on shallow vectors. -/
private def onShallow : Shallow.group q M →+ M :=
  AddMonoidHom.mk' (fun v : Shallow.group q M => f v) fun v w => h.add v.property w.property

lemma zero : f 0 = 0 := map_zero h.onShallow

lemma neg (hx : Shallow q x) : f (-x) = -f x :=
  map_neg h.onShallow ⟨x, hx⟩

lemma sub (hx : Shallow q x) (hy : Shallow q y) : f (x - y) = f x - f y :=
  map_sub h.onShallow ⟨x, hx⟩ ⟨y, hy⟩

lemma nsmul (n : ℕ) (hx : Shallow q x) : f (n • x) = n • f x :=
  map_nsmul h.onShallow n ⟨x, hx⟩

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  let v : s → Shallow.group q M := fun i => ⟨x i, hx i i.property⟩
  rw [← s.sum_attach x, ← s.sum_attach (fun i => f (x i))]
  change f (∑ i ∈ s.attach, (v i : M)) = _
  rw [← AddSubmonoidClass.coe_finsetSum]
  exact map_sum h.onShallow v s.attach

end Runoff
