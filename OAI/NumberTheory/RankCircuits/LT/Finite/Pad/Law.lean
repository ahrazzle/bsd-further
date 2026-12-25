/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Couple
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Limit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {s : Finset Nat.Primes}

lemma tandems {t : Flight K L} (r : Rod t) (C : Carpet K s) :
    ∃ seq : ℕ → Tandem t C (r.lift C),
      Tendsto (fun n => (seq n).down.u.val) atTop (𝓝 0) ∧
      Tendsto (fun n => (seq n).up.u.val) atTop (𝓝 0) := by
  have ht := tendsto_pitch K s
  have hm := ((Bin.continuous_map s t.i).tendsto _).comp ht
  rw [map_zero] at hm
  have hr := ht.const_mul (Bin.diag s (t.N r.e))
  rw [mul_zero] at hr
  have h : ∀ᶠ n : ℕ in atTop, ∃ P : Tandem t C (r.lift C),
      P.down.u.val = (pitch s : Bin K s)^n := by
    filter_upwards [ht.eventually (eventually_surface C),
      hm.eventually (eventually_surface (r.lift C)),
      hr.eventually C.eventually_clip] with n hd hu hc
    have un := (pitch_unit K s).pow n
    obtain ⟨d,hd⟩ := hd un
    obtain ⟨u,hu⟩ := hu (un.map (Bin.map s t.i))
    exact ⟨⟨r,d,u,r.links_warp C,r.links_weft C,by rw [hd,hu,Function.comp_apply],by rwa [hd]⟩,hd⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose P hP using fun n => hN (n+N) (Nat.le_add_left _ _)
  refine ⟨P,?_,?_⟩
  · simp_rw [hP]
    exact ht.comp (tendsto_add_atTop_nat N)
  · simp_rw [← Tandem.scale,hP]
    exact hm.comp (tendsto_add_atTop_nat N)

end Pad

/-- A guided flight has matching pads at both ends, stable under its job. -/
theorem exists_pads
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (t : Flight F E) (ht : t.Guided) {S : Set Nat.Primes} (hS : S ∈ cofinite)
    : ∃ (W : ℕ → Amp (GL2 (Ade E))) (V : ℕ → Amp (GL2 (Ade F))),
      Pads S W ∧ Pads S V ∧ (∀ n, t.Matches (W n) (V n))
        ∧ (∀ n, (W n).push (GL2.map (Ade.map t.job)) = W n) := by
  have hf : Sᶜ.Finite := hS
  let s := hf.toFinset
  rw [show S = (s : Set Nat.Primes)ᶜ from by
    rw [show (s : Set _) = Sᶜ from hf.coe_toFinset, compl_compl]]
  obtain ⟨C⟩ := Pad.carpet_exists F s
  obtain ⟨r⟩ := Pad.rod_exists t ht
  obtain ⟨seq, hd, hu⟩ := Pad.tandems r C
  exact ⟨
    _,
    _,
    Pad.Surface.pads (fun n => (seq n).up) hu,
    Pad.Surface.pads (fun n => (seq n).down) hd,
    fun n => (seq n).matches_pair,
    fun n => (seq n).stable
  ⟩

end OAI.NumberTheory.RankCircuits.LT
