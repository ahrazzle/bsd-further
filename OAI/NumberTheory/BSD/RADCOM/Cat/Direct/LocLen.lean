/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs

/-! Local length criteria for direct sums. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Finset (univ)

variable {C : Sheet} {ι : Type*}
variable {s : Finset ι} {U A B : ι → C.Cut} (ℓ : C.LocLen)

lemma _root_.Finset.SupIndep.loc_sup (h : s.SupIndep U) (hl : ℓ.Local (s.sup U)) :
    ℓ (s.sup U) = ∑ i ∈ s, ℓ (U i) :=
  h.val_below ℓ le_rfl ℓ.zero (fun _ _ a b => ℓ.val (hl.of_le a) (hl.of_le b))

namespace Direct
variable [Fintype ι] {X : C.Ob}

variable [ℓ.Strict]

end Direct
end OAI.NumberTheory.BSD.RADCOM.Sheet
