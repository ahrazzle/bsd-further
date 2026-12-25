/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Basic
import OAI.NumberTheory.HeckeWeil.T.Width.Basic
import OAI.NumberTheory.HeckeWeil.Flats.Proof
import OAI.NumberTheory.HeckeWeil.T.Exact.Exists
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.HeckeWeil.T.Core.Direct

/-!
# Arithmetic seed

Apply the height obstruction to the finite list of offers.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open Filter Topology Finset
open scoped Classical OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Seed

variable {K : Type} [Field K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type} [Finite X]

variable [NumberField K]

open NumberField

/-- Use the same finite-place map in the flavor and in its fiber. -/
def primePlace (p : Nat.Primes) (σ : OAI.NumberTheory.RankCircuits.FinEmb K p) : PPlace K p.val :=
  PPlace.ofHom p.val σ

/-- Place of a flavor (cold sent to a dummy). -/
def place : Flavor K → Place K
  | .cold => .inf (InfinitePlace.mk (Classical.ofNonempty : OAI.NumberTheory.RankCircuits.Arch K))
  | .fin w => .fin (primePlace w.1 w.2).val
  | .arch σ => .inf (InfinitePlace.mk σ)

lemma norm_eq {F : Type} [NormedField F] (x : F) :
    ‖x‖ = NormedField.toAbsoluteValue _ x := rfl

lemma abv {v : Flavor K} (hv : v ≠ .cold) (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) (x) :
    (place v).abv x = v.av (v.emb σ₀ x) := by
  cases v with
  | cold => contradiction
  | fin w =>
    have hav : (Flavor.fin w).av = OAI.NumberTheory.RankCircuits.cpAbsoluteValue w.1 := rfl
    have he : (Flavor.fin w).emb σ₀ = w.2 := rfl
    rw [hav, he, OAI.NumberTheory.RankCircuits.cpAbsoluteValue, ← norm_eq,
      place, primePlace, Place.abv_fin, PPlace.abv_ofHom]
  | arch σ =>
    rw [place, Place.abv_inf]
    rfl

lemma inf_iff {v : Flavor K} (hv : v ≠ .cold) : (place v).IsInf ↔ ¬ v.na := by
  cases v
  · contradiction
  · simp [place]
  · simp [place]

lemma fiber (w : Place K) :
    ∃ s : Finset (Flavor K), (∀ v, v ∈ s ↔ v ≠ .cold ∧ place v = w) ∧ s.card = w.deg := by
  cases w with
  | inf w =>
    refine ⟨image Flavor.arch {σ | InfinitePlace.mk σ = w}, ?_, ?_⟩
    · rintro (_|_|_) <;> simp [place]
    · rw [card_image_of_injective _ (fun _ _ => Flavor.arch.inj),
        InfinitePlace.card_filter_mk_eq, Place.deg_inf]
  | fin w =>
    let p := w.resPrime
    let u : PPlace K p.val := ⟨w, rfl⟩
    let A := {σ : OAI.NumberTheory.RankCircuits.FinEmb K p // primePlace p σ = u}
    let e : A ↪ Flavor K :=
      ⟨fun σ => .fin ⟨p,σ.val⟩, fun _ _ h =>
        Subtype.ext (eq_of_heq (Sigma.mk.inj (Flavor.fin.inj h)).2)⟩
    refine ⟨univ.map e, ?_, ?_⟩
    · intro v; constructor
      · intro h
        obtain ⟨σ,_,rfl⟩ := mem_map.mp h
        exact ⟨(by intro g; cases g), congrArg (Place.fin ∘ Subtype.val) σ.property⟩
      rintro ⟨hv,g⟩
      cases v with
      | cold => contradiction
      | arch => cases g
      | fin z =>
        obtain ⟨q,σ⟩ := z
        have h : (primePlace q σ).val = w := Place.fin.inj g
        have : p = q := Subtype.ext (by simpa [h] using (primePlace q σ).property)
        subst q
        exact mem_map.mpr ⟨⟨σ,Subtype.ext h⟩,mem_univ _,rfl⟩
    · rw [card_map, card_univ, ← Nat.card_eq_fintype_card]
      exact u.card_fiber _

lemma transfer {s : Finset (Flavor K)} (hs : Team s) (cap : Flavor K → ℝ)
    (Bid : Place K → ℝ → Prop)
    (hb : ∀ v, v ≠ .cold → Bid (place v) (if v ∈ s then cap v else 0))
    (h : ∀ b : Place K → ℝ, (∀ w ∈ s.image place, Bid w (b w)) →
      0 ≤ ∑ w ∈ s.image place, w.weight * b w) :
    0 ≤ ∑ v ∈ s, cap v := by
  let g (v : Flavor K) := if v ∈ s then cap v else 0
  have least (w) (hw : w ∈ s.image place) :
      ∃ b, Bid w b ∧ (w.deg : ℝ) * b ≤ ∑ v ∈ s with place v = w, cap v := by
    obtain ⟨u, hu, e⟩ := fiber w
    have ne : u.Nonempty := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨v, (hu v).mpr ⟨ne_of_mem_of_not_mem hv hs.2, rfl⟩⟩
    obtain ⟨a, ha, low⟩ := u.exists_min_image g ne
    obtain ⟨hn, rfl⟩ := (hu a).mp ha
    refine ⟨g a, hb a hn, ?_⟩
    rw [← e, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum low).trans_eq ?_
    unfold g
    rw [← sum_filter]
    congr 1
    ext v
    simp only [mem_filter, hu]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ne_of_mem_of_not_mem h.1 hs.2, h.2⟩, h.1⟩⟩
  choose! b hb using least
  have hp : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  apply (mul_nonneg hp.le (h b (fun w hw => (hb w hw).1))).trans
  rw [mul_sum, ← sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem place hv)]
  refine sum_le_sum fun w hw => ?_
  rw [← mul_assoc, Place.weight, mul_div_cancel₀ _ hp.ne']
  exact (hb w hw).2

variable {τ : ℝ} {v : Flavor K}

lemma mass_le (hp : 0 < τ) (hv : v ≠ .cold)
    (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) {T : X → K} (hT : T ≠ 0) :
    (placeTariff (place v) hp).charge ((placeTariff (place v) hp).F T) ≤
      ↑(τ * v.mass (v.emb σ₀ ∘ T)) := by
  have hf := (placeTariff (place v) hp).F_pos hT
  rw [Tariff.charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero hf.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_le_coe]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hf ?_) hp.le
  let := Fintype.ofFinite X
  have ha (x : K) : (placeTariff (place v) hp).abv x = v.av (v.emb σ₀ x) :=
    abv hv σ₀ x
  simp only [Tariff.F, Tariff.magnitude, Function.comp_apply, ha, finsum_eq_sum_of_fintype,
    show (placeTariff (place v) hp).arch ↔ ¬ v.na from inf_iff hv, ite_not]
  split
  · exact le_rfl
  · rw [Real.sqrt_le_iff, sq, sum_mul]
    refine ⟨sum_nonneg fun _ _ => v.av.nonneg _, sum_le_sum fun x hx => ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (fun i _ => v.av.nonneg (v.emb σ₀ (T i))) hx) (v.av.nonneg _)

lemma price_val {F : Type} [Field F] {C : Tariff F}
    (P : Price E C) (L : Layout E X) {T} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold Price.real
  cases h : P.val L T
  · exact (hT (P.val_eq_bot.mp h)).elim
  · rfl

lemma pad_le (hp : 0 < τ) (w : Place K) (s : Finset E) :
    width s + (if w.IsInf then τ else 0) ≤ postage (dist 0) s τ := by
  unfold postage
  simp_rw [dist_zero_left]
  split <;> nlinarith [Width.le_sum s, mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hp.le]

variable (H : ExactPrice E K)

lemma price_offer {s : Finset E} (hs : s.Nonempty)
    {L : Layout E X} (hL : L.supp ⊆ s)
    {T : X → K} (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) (hp : 0 < τ)
    (hv : v ≠ .cold)
    (D : Split T) (b : ℝ)
    (h : ∀ i, D.piece i ≠ 0 →
      H.real L (D.piece i) - H.real L T + τ * v.mass (v.emb σ₀ ∘ D.piece i)
        + postage (dist 0) s τ * Real.log (Nat.card D.I) ≤ b) :
    Anchor.Bid H (place v) hp L T b := by
  refine ⟨s, hs, hL, D.I, inferInstance, D.piece, D.total, fun i => ?_⟩
  by_cases hi : D.piece i = 0
  · rw [H.val_eq_bot.mpr hi, WithBot.bot_add]; exact bot_le
  rw [Tariff.mass]
  refine (add_le_add (price_val H.toPrice L hi).le (mass_le hp hv σ₀ hi)).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [h i hi, mul_le_mul_of_nonneg_right (pad_le hp (place v) s) (split_log_nonneg D)]

lemma lists_of_anchor (h : Anchor H)
    (q : Ice E K) (e : ∀ {X : Type} [Finite X] (L : Layout E X) (T), q.real L T = H.real L T) :
    Lists (dist 0) q := by
  intro X _ s hs L hL T hT hint
  simp only [e]
  intro τ hτ σ₀ u hu cap hc
  let Δ := fun U => H.real L U - H.real L T
  have hz : Continuous (postage (dist (0:E)) s) := by unfold postage; fun_prop
  have g : ∀ᶠ t in 𝓝[>] τ, ∀ v ∈ u, Offer T Δ t (postage (dist 0) s t) σ₀ v (cap v) :=
    (eventually_all_finset u).mpr fun v hv =>
      (hc v hv).eventually (fun _ _ => tendsto_const_nhds) (hz.continuousWithinAt)
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨t,offer,ht'⟩ := (g.and (self_mem_nhdsWithin)).exists
  have hp : 0 < t := hτ.trans_lt ht'
  refine transfer hu cap (fun w => Anchor.Bid H w hp L T) ?_
    (h.balance hp L hT hint (u.image place) ?_)
  · intro v hv
    split
    · rename_i hmem
      obtain ⟨D, hD⟩ := offer v hmem
      exact price_offer H hs hL σ₀ hp hv D _ fun i hi => (hD i hi).le
    · rename_i hi
      apply price_offer H hs hL σ₀ hp hv (.triv T)
      intro i _
      cases v with
      | cold => contradiction
      | arch σ => exact (hi (hu.1 σ)).elim
      | fin w =>
        simpa [Split.triv, Δ] using mul_nonpos_of_nonneg_of_nonpos hp.le
          (Flavor.fin_mass_nonpos w hint)
  · intro σ
    exact mem_image.mpr ⟨.arch σ.embedding, hu.1 _, congrArg Place.inf σ.mk_embedding⟩

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.ExtendedRiemannHypothesis (trivAV_ultra)

lemma ready [Nontrivial E] : Ready E K := by
  let := TensorPrice.Laws.hwAssembled
  obtain ⟨p, hd, hp, h⟩ := anchor_exists K (E := E) (by
    obtain ⟨u, hu⟩ := OAI.NumberTheory.HeckeWeil.Flats.flat (Module.finrank ℝ E) Module.finrank_pos
    refine ⟨u.pull (stdOrthonormalBasis ℝ E).repr, ?_⟩
    funext x y
    rw [TensorPrice.Price.d_pull, hu]
    exact LinearIsometryEquiv.dist_map _ _ _)
  let H := Convert.exactPrice p hd hp
  let q := Ice.ofPrice ((Convert.quote p).toUnitPrice (trivAV_ultra K))
  refine ⟨⟨q, ?_, ?_⟩, lists_of_anchor H h q (by intros; rfl)⟩
  · intro x y
    change (Convert.quote p).dist x y = _
    rw [Convert.quote_dist, hd]
  · intro X _ L T r hr
    change (H.val _ _).unbotD 0 = r * (H.val L T).unbotD 0
    rw [H.hom _ _ hr]
    cases H.val L T
    · exact (mul_zero _).symm
    · rfl

public theorem done : Seed := by
  intro K _ _ _ E _ _ _
  have h : Ready (Duet E ℂ) K := by
    have dim : 2 ≤ Module.finrank ℝ (Duet E ℂ) := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℂ)).finrank_eq, Module.finrank_prod,
        Complex.finrank_real_complex]
      omega
    have : Nontrivial (Duet E ℂ) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact ready
  exact h.pull (.inl Charts.euclidean)

end OAI.NumberTheory.BSD.RADCOM.TPM.Seed
