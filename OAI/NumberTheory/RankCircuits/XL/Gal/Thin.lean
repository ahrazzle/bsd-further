/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

variable {p : Nat.Primes}

/-- At most p^n elements. -/
def Thin (p : Nat.Primes) (n : ℕ) (X : Type) : Prop := Finite X ∧ Nat.card X ≤ (p : ℕ) ^ n

namespace Thin

variable {X Y : Type} {m n : ℕ}

lemma inj (h : Thin p n Y) (f : X → Y) (hf : Function.Injective f) : Thin p n X :=
  have := h.1
  ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective _ hf).trans h.2⟩

lemma cancel [Nonempty Y] (h : Thin p n (X × Y)) (hy : (p : ℕ)^m ≤ Nat.card Y)
    {r : ℕ} (hn : n ≤ r + m) : Thin p r X := by
  have := h.1
  refine ⟨Finite.of_injective (fun x => (x, (Classical.ofNonempty : Y)))
    (fun _ _ e => congrArg Prod.fst e), ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos p.2.pos m)
  rw [← pow_add]
  exact (Nat.mul_le_mul_left _ hy).trans ((Nat.card_prod X Y).ge.trans
    (h.2.trans (Nat.pow_le_pow_right p.2.pos hn)))

lemma card_p : Nat.card (ZMod p) = (p : ℕ) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma card_module (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V = (p : ℕ)^Module.finrank (ZMod p) V :=
  (Module.natCard_eq_pow_finrank (K := ZMod p)).trans (by rw [card_p])

/-- At most n linear forms suffice, if the full family separates. -/
lemma detect {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (h : Thin p n V) {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin n → J, ∀ v, (∀ j, f (g j) v = 0) → v = 0 := by
  have := h.1
  obtain ⟨b, hb, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod p) (Set.range f)
  choose i hi using hb
  have hn : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range f)) ≤ n := by
    refine (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq.trans_le ?_)
    exact (Nat.pow_le_pow_iff_right p.2.one_lt).mp ((card_module p V).symm.trans_le h.2)
  refine ⟨fun j => if hj : j.val < _ then i ⟨j, hj⟩ else Classical.ofNonempty,
    fun v hv => sep v fun k => ?_⟩
  have hk : Submodule.span (ZMod p) (Set.range b) ≤ (Module.Dual.eval (ZMod p) V v).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [hi] using hv (Fin.castLE hn j)
  rw [hs] at hk
  exact hk (Submodule.subset_span (Set.mem_range_self k))

lemma coordinates {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin (Module.finrank (ZMod p) V) → J,
      Function.Bijective fun v j => f (g j) v := by
  obtain ⟨g,hg⟩ := detect ⟨inferInstance,(card_module p V).le⟩ f sep
  cases nonempty_fintype V
  refine ⟨g, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hg
    intro j
    rw [map_sub, sub_eq_zero]
    exact congrFun h j
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_module p V,
      Nat.card_fun, Nat.card_fin, card_p]

end Thin

end OAI.NumberTheory.RankCircuits.XL.Gal
