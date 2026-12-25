/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Splitting after amplification

A section for every epi after tensoring with a rank-one object gives
a generalized inverse for every arrow after such a tensor product.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Any epi splits after amplification. -/
@[expose] public def EpiLift (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ f : C.Arr, f.Epi →
  ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
    (f * S.id) ⊚ g = (f.tgt * S).id

namespace Lift

variable {C : Sheet}
open Sheet.Arr

private theorem retract {i p s : C.Arr} (h : Exact i p) (m : i.Mono)
    (t : s :ₒ p.tgt ⟶ p.src) (e : p ⊚ s = p.tgt.id) :
    ∃ g : C.Arr, (g :ₒ i.tgt ⟶ i.src) ∧ g ⊚ i = i.src.id := by
  have mid := h.mid
  let d := p.src.id + (-s) ⊚ p
  have a : d.im ≤ i.im := by
    rwₒ [h.eq, ← comp_eq_zero_iff]
    unfold d
    rwₒ [comp_add, ← comp_assoc, comp_neg, e]
    simp [add_neg_arr]
  refine ⟨d.into i, by wt, ?_⟩
  apply m.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, comp_into m (by wt) a]
  unfold d
  rwₒ [add_comp, comp_assoc, (comp_eq_zero_iff mid).mpr h.eq.le,
    comp_zero, add_zero_arr, id_comp]
  simp

variable [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ranked]

private theorem ampMono (h : EpiLift C) (f : C.Arr) (m : f.Mono) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
      g ⊚ (f * S.id) = (f.src * S).id := by
  have : C.Biexact := ProductLength.biexact
  let p := f.tgt.proj f.im
  have hp : Exact f p := ⟨by wt, (Ob.ker_proj (by wt)).symm⟩
  obtain ⟨S, s, hS, t, e⟩ := h p (by wt)
  obtain ⟨g, on, c⟩ := retract (s := s) (hp.mul_id S) (by wt) (by simpa using t)
    (by simpa using e)
  exact ⟨S, g, hS, by simpa using on, by simpa using c⟩

public theorem regular (h : EpiLift C) (f : C.Arr) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
      (f * S.id) ⊚ g ⊚ (f * S.id) = f * S.id := by
  have : C.Biexact := ProductLength.biexact
  obtain ⟨p, i, mid, e, m, rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨S, s, hS, t, a⟩ := h p e
  obtain ⟨T, u, hT, o, b⟩ := ampMono h (i * S.id) (by wt)
  have a' : (p * S.id * T.id) ⊚ (s * T.id) = (p.tgt * S * T).id := by
    rwₒ [← comp_mul_id, a, ← Ob.id_mul]
  have c : (i ⊚ p) * (S * T).id = (i * S.id * T.id) ⊚ (p * S.id * T.id) := by
    rwₒ [← comp_mul_id, ← comp_mul_id, mul_assoc, ← Ob.id_mul]
  refine ⟨S * T, (s * T.id) ⊚ u, by rw [Ob.rk_mul, hS, hT, one_mul], by wt, ?_⟩
  rwₒ [c, comp_assoc, comp_assoc, ← comp_assoc (g := s * T.id), a', id_comp,
    ← comp_assoc (g := i * S.id * T.id), b, id_comp]

end Lift
end OAI.NumberTheory.BSD.RADCOM.Split
