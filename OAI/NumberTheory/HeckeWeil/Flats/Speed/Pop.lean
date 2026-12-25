/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.RadixSpec

/-!
# Mask counts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical

/-- Count a mask. -/
def pop {I : Type} (p : I → Prop) := Nat.card {i // p i}

variable {I : Type} [Finite I]

@[oom_hint] lemma pop_le (p : I → Prop) : pop p ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

lemma pop_eq {I : Type} [Fintype I] (p : I → Prop) :
    pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma pop_fin (n k : ℕ) (le : k ≤ n) : pop (fun i : Fin n => i.val < k) = k := by
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨_, i.2⟩, fun i => ⟨⟨i, by omega⟩, i.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [pop, Nat.card_congr e, Nat.card_fin]

@[wire_rule] lemma pop_gates :
    Gates (@pop I) (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  let := Fintype.ofFinite I
  rw [funext pop_eq]
  wire
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed
