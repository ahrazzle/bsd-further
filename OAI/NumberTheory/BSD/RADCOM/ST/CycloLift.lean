/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Eddy
import Mathlib.GroupTheory.Index

noncomputable section
open Function Filter
open OAI.NumberTheory.RankCircuits.XL.North

namespace OAI.NumberTheory.BSD.RADCOM
namespace CycloLift

private abbrev U (n : ℕ) := (ZMod (2 ^ (n + 2)))ˣ

private lemma size (n : ℕ) : Nat.card (U n) = 2 ^ (n+1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- In the units modulo a power of two, the only element whose powers contain
minus one is minus one itself. Reduction modulo four excludes even powers. -/
private lemma forced {n : ℕ} {u : U n} (h : (-1 : U n) ∈ Subgroup.zpowers u) :
    u = -1 := by
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr h
  change u ^ k = -1 at hk
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ho
  · rw [← two_mul, mul_comm, pow_mul] at hk
    have div : 4 ∣ 2 ^ (n+2) := pow_dvd_pow 2 (show 2 ≤ n+2 by omega)
    let q := ZMod.castHom div (ZMod 4)
    have impossible : ∀ a : ZMod 4, a ^ 2 ≠ -1 := by decide
    have e := congrArg (fun v : U n => q v.val) hk
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      map_pow, map_neg, map_one] at e
    exact (impossible _ e).elim
  · have cp : (Nat.card (U n)).Coprime k := by
      rw [size]
      exact ho.coprime_two_left.pow_left _
    apply cp.pow_left_bijective.injective
    change u ^ k = (-1 : U n) ^ k
    rw [hk]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ho.neg_one_pow])

private abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

private def χ (n : ℕ) : GQ →* U n :=
  (Units.map (PadicInt.toZModPow (p := 2) (n + 2)).toMonoidHom).comp (cycl two)

private lemma onto (n : ℕ) : Surjective (χ n) := by
  intro a
  obtain ⟨g, _, e⟩ := cycl_onto_mod two (n+2) a
  exact ⟨loc two g, Units.ext e⟩

private lemma localχ (n : ℕ) : IsLocallyConstant (χ n) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact (Units.continuous_map (f := (PadicInt.toZModPow (p := 2) (n+2)).toMonoidHom)
    (continuous_toZModPow _)).comp (continuous_cycl two)

private lemma complexχ (n : ℕ) : χ n conjInf = -1 := by
  apply Units.ext
  change PadicInt.toZModPow (n+2) (cycl two conjInf : ℤ_[two]) = -1
  rw [cycl_conjInf, Units.val_neg, Units.val_one, map_neg, map_one]

end CycloLift

open CycloLift in
public theorem cycloLift
    {G : Type} [Group G] [Fintype G]
    (π : GQ →* G) (lc : IsLocallyConstant π) (surj : Surjective π)
    (N : ℕ)
    : ∃ (H : Type) (_ : Group H) (_ : Fintype H) (τ : GQ →* H) (r : H →* G) (bad : H → Prop),
      IsLocallyConstant τ ∧ Surjective τ ∧ Surjective r ∧ (∀ z, r (τ z) = π z) ∧ N < Nat.card r.ker
        ∧ (∀ h k, bad h → bad k → r h = r k → h = k)
        ∧ (∀ h, ¬ bad h → ∀ x : H, x⁻¹ * τ conjInf * x ∉ Subgroup.zpowers h) := by
  classical
  let n := N * Nat.card G
  let φ := π.prod (χ n)
  let τ := φ.rangeRestrict
  let r := (MonoidHom.fst G (U n)).comp φ.range.subtype
  let q := (MonoidHom.snd G (U n)).comp φ.range.subtype
  have rs : Surjective r := by
    intro g
    obtain ⟨z, rfl⟩ := surj g
    exact ⟨τ z, rfl⟩
  refine ⟨
    φ.range,
    inferInstance,
    Fintype.ofFinite _,
    τ,
    r,
    (fun h => q h = -1),
    ?_,
    φ.rangeRestrict_surjective,
    rs,
    fun _ => rfl,
    ?_,
    ?_,
    ?_
  ⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc z,
      (IsLocallyConstant.iff_eventually_eq _).mp (localχ n) z] with y hy hy'
    exact Subtype.ext (Prod.ext hy hy')
  · have qs : Surjective q := by
      intro a
      obtain ⟨z, rfl⟩ := onto n a
      exact ⟨τ z, rfl⟩
    have card := Nat.card_le_card_of_surjective q qs
    rw [size, ← r.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr rs,
        Subgroup.card_top]
      at card
    by_contra! h
    exact (show n + 1 < 2 ^ (n + 1) from Nat.lt_two_pow_self).not_ge
      ((card.trans (Nat.mul_le_mul_right _ h)).trans (Nat.le_succ n))
  · intro h k hh hk e
    exact Subtype.ext (Prod.ext e (hh.trans hk.symm))
  · intro h good x hx
    apply good
    apply forced
    have e : q (x⁻¹ * τ conjInf * x) = -1 := by
      rw [map_mul, map_mul, map_inv, mul_comm _ (q (τ conjInf)), mul_assoc, inv_mul_cancel, mul_one]
      exact complexχ n
    rw [← e]
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, (map_zpow q h m).symm.trans (congrArg q hm)⟩

end OAI.NumberTheory.BSD.RADCOM
