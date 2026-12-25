/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Euler
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher

/-!
# Cohomology for width RR

Euler characteristics of lines (defined here), with their change along a divisor,
and two ways to descend vanishing of cohomology.
-/

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

@[expose]
public noncomputable def AG.Line.euler {F : Type} [Field F] {X : Space F} (L : Line X) : ℝ :=
  RRAux.euler F L.H

namespace RRAux

variable {F : Type} [Field F] {X Y : Space F}

private theorem point (L : Line (pt F)) : L.euler = 1 := by
  let e : L.sects ≃ₗ[F] F :=
    LinearEquiv.ofBijective (L.Γeval (show pt F (LR.self F) from ()))
      (L.eval_bijective (Universal.pt F))
  rw [Line.euler, euler_concentrated _ _ 0 (L.acyclic_of_affine (IsAffine.pt F)),
    ← L.equivH0.finrank_eq, e.finrank_eq, Module.finrank_self, pow_zero, Nat.cast_one, mul_one]

variable [X.Projective] [Y.Projective]

private theorem finite (L : Line X) (i : ℕ) : FiniteDimensional F (L.H i) :=
  (AG.Bundle.good_field L.bundle).finite i

private theorem divisor
    {L M : Line X} {s : X.Fn} (hs : s ∈ (M - L).sects) {f : Y ⟶ X} (hd : Divisor s f)
    : M.euler = L.euler + (M.pull f).euler := by
  have h := Line.les hs hd
  have := finite L
  have := finite M
  have := finite (M.pull f)
  exact euler_add (Filter.eventually_atTop.mpr L.H_bounded)
    (Filter.eventually_atTop.mpr M.H_bounded) (Filter.eventually_atTop.mpr (M.pull f).H_bounded) _ _
    _ h.inj_zero h.exact_b h.exact_c h.exact_a

public theorem euler_pt (L : Line (pt F)) : L.euler = 1 := point L

omit [X.Projective] [Y.Projective] in
public theorem euler_iso [X.Admissible] (L : Line X) (e : Y ≅ X) :
    L.euler = (L.pull e.hom).euler :=
  euler_equiv (L.HpullEquiv e)

/-- The Euler characteristic changes by that on the divisor. -/
public theorem euler_divisor (L T : Line X) {s : X.Fn} (hs : s ∈ T.sects) (hc : X.Cartier s)
    (f : Y ⟶ X) (hi : ∀ {R}, Function.Injective (fun y : Y R => f y))
    (hz : ∀ {R} (x : X R), s x = 0 ↔ ∃ y, f y = x)
    : L.euler = (L - T).euler + (L.pull f).euler :=
  divisor (s := s) (by rwa [sub_sub_cancel]) ⟨hc, fun _ => hi, hz⟩

omit [X.Projective] in
public theorem subsingleton_of_pic {L M : Line X} (h : L.pic = M.pic) {q : ℕ}
    (hM : Subsingleton (M.H q)) : Subsingleton (L.H q) :=
  (Line.nonempty_H_equiv h q).some.injective.subsingleton

omit [X.Projective] in
public theorem subsingleton_of_pull [X.Admissible] (L : Line X) (f g : X ⟶ X)
    {q : ℕ} (hi : Function.Injective (L.Hpull (g ≫ f) q)) (h : Subsingleton ((L.pull f).H q)) :
    Subsingleton (L.H q) := by
  refine ⟨fun x y => hi ?_⟩
  rw [← L.Hpull_Hpull, ← L.Hpull_Hpull, Subsingleton.elim (L.Hpull f q x) (L.Hpull f q y)]

end RRAux
end OAI.NumberTheory.BSD.RADCOM
