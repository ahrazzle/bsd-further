/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
public import OAI.NumberTheory.BSD.RADCOM.ST.Transfer
public import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy
import OAI.NumberTheory.RankCircuits.Place.Inertia
import OAI.NumberTheory.RankCircuits.XL.North.Current
import all OAI.NumberTheory.RankCircuits.XL.North.Sky

noncomputable section
open Function Filter NumberField
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM

namespace ScoutBridge

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K QB] {p : Nat.Primes}

private lemma local_restriction : IsLocallyConstant (AlgEquiv.restrictNormalHom K : GQ →* Gal(K/ℚ)) := by
  let i : Emb K := algebraMap K QB
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [i.eventually_smul g] with h e
  ext x
  apply (algebraMap K QB).injective
  exact (h.restrictNormal_commutes K x).trans
    ((congrArg (fun a : Emb K ↦ a x) e).trans (g.restrictNormal_commutes K x).symm)

private def complete (p : Nat.Primes) : QL p →+* Cp p := algebraMap (PadicAlgCl p) (Cp p)

private lemma norm_complete (x : QL p) : ‖complete p x‖ = ‖x‖ :=
  PadicComplex.norm_extends p.val x

private def place (p : Nat.Primes) : FinEmb K p :=
  (complete p).comp ((via p).comp (algebraMap K QB))

/-- Twisting an embedding by σ conjugates the restricted arithmetic Frobenius. -/
private lemma conjugate_frob (hu : Unram K p) (σ : Gal(K/ℚ)) :
    σ⁻¹ * (fr p).restrictNormal K * σ = frobeniusAt (padTwist (place p) σ) := by
  apply pad_frob_unique hu
  intro x hx
  change ‖complete p (via p (algebraMap K QB (σ x)))‖ ≤ 1 at hx
  change ‖complete p (via p (algebraMap K QB (σ (σ.symm ((fr p).restrictNormal K (σ x)))))) -
    complete p (via p (algebraMap K QB (σ x))) ^ p.val‖ < 1
  rw [norm_complete] at hx
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictNormal_commutes, fr, via_loc,
    ← map_pow, ← map_sub, norm_complete]
  exact froben_frob p _ hx

private lemma conjugacy (g : Gal(K/ℚ)) :
    ∀ᶠ p : Nat.Primes in cofinite,
    (∑ σ : Gal(K/ℚ), if σ⁻¹ * (fr p).restrictNormal K * σ = g then pWeight p else 0) =
      ∑ v : FinEmb K p, if frobeniusAt v = g then pWeight p else 0 := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  have hu : Unram K p := by
    rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have hb : Bijective (padTwist (place (K := K) p)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro σ τ h
      ext x
      exact (place p).injective (DFunLike.congr_fun h x)
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Embeddings.card]
  refine Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun σ ↦ ?_
  exact if_congr (congrArg (· = g) (conjugate_frob hu σ) |> Iff.of_eq) rfl rfl

end ScoutBridge

/--
For a finite Galois field, the p-adic embeddings form a torsor for the
Galois group. Its conjugacy counts therefore give the embedding weights.
-/
public theorem logChebot_of_scout
    (scout : ∀ (G : Type) [Group G] [Fintype G] (π : GQ →* G),
      IsLocallyConstant π → Surjective π → ∀ g : G, LogDensity (Chebot.hits (π ∘ fr) g) 1)
    : LogChebot where
  density {K} _ _ _ g := by
    let := (IsAlgClosed.lift : K →ₐ[ℚ] QB).toRingHom.toAlgebra
    exact (scout _ (AlgEquiv.restrictNormalHom K) ScoutBridge.local_restriction
      (AlgEquiv.restrictNormalHom_surjective QB) g).congr (ScoutBridge.conjugacy g)

end OAI.NumberTheory.BSD.RADCOM
