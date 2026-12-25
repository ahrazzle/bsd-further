/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Elementary price operations

Reindexing variables and forming n-ary tensor products only use the core
price laws. Restriction of scalars also transports the direct sum law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))

namespace ColumnBound

variable [Fintype Y] {c d : ℝ} {f : Y → K}

@[simp] lemma true_iff : ColumnBound v true c f ↔ ∀ y, v (f y) ≤ c := Iff.rfl

@[simp] lemma false_iff : ColumnBound v false c f ↔ ∑ y, v (f y) ≤ c := Iff.rfl

lemma of_sum (h : ∑ y, v (f y) ≤ c) : ColumnBound v na c f := by
  cases na with
  | false => exact false_iff.mpr h
  | true =>
    exact true_iff.mpr fun y =>
      (Finset.single_le_sum (f := fun y => v (f y))
        (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans h

lemma of_single (hc : 0 ≤ c) (h : ∀ y, v (f y) ≤ c)
    (hu : ∀ y z, f y ≠ 0 → f z ≠ 0 → y = z) :
    ColumnBound v na c f := by
  apply of_sum
  by_cases hall : ∀ y, f y = 0
  · simpa [hall]
  push Not at hall
  obtain ⟨y,hy⟩ := hall
  rw [Finset.sum_eq_single y]
  · exact h y
  · intro z _ ne
    rw [show f z = 0 by by_contra hz; exact ne (hu z y hz hy), map_zero]
  · simp

end ColumnBound

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)

namespace PriceCore

variable (P : PriceCore S v na k)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hinj : Function.Injective f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro x
    refine ColumnBound.of_single zero_le_one ?_ ?_
    · intro y
      by_cases hxy : x = f y <;> simp [hxy, hi]
    · intro y z hy hz
      have ey : x = f y := by by_contra hn; simp [hn] at hy
      have ez : x = f z := by by_contra hn; simp [hn] at hz
      exact hinj (ey.symm.trans ez)
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f) (hinj : Function.Injective f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf hinj (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf hinj fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he e.injective h)
    (P.val_le_of_pull he.symm e.symm.injective fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

lemma val_le_of_pull_mul_na (P : PriceCore S v true k)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro x y
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite Y
  exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro x; apply ColumnBound.of_sum; simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

/-- A general contraction principle. Pull back along a local injection `f`,
multiply pointwise by a bounded pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hinj : Function.Injective f)
    (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hinj hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) (fun _ _ _ => Subsingleton.elim ..) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id)
        (fun _ _ _ => Subsingleton.elim ..) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => c) = scaleBot k (logBot (v c)) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    scaleBot k (logBot (v (T x))) ≤ P.val L T := by
  rw [← P.val_const (Layout.subsingle S Unit)]
  exact P.val_pull_le T ((Layout.subsingle S Unit).local_const L x)
    (fun _ _ _ => Subsingleton.elim ..)

lemma val_delta_mul [DecidableEq X] (L : Layout S X) (x : X) (c : K) :
    P.val L (fun y => if y = x then c else 0) = scaleBot k (logBot (v c)) :=
  le_antisymm (by
    let U := Layout.subsingle S Unit
    rw [← P.val_const U]
    exact P.val_le_of_push (U.local_const L x) (by simp [eq_comm]))
    (by simpa using P.entry_le_val L (fun y => if y = x then c else 0) x)

end

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end PriceCore

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T :=
  P.toPriceCore.val_le_of_pull_mul_na hf hg hi h

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ _ => trivAV_le_one _) h

end

/-- A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero, scaleBot_one]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  simpa using P.toPriceCore.entry_le_val L T x

/-- Equality in the entry bound for simple tensors, at any maximizing entry. -/
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  simpa [logBot] using P.val_delta_mul L x 1

/-- Price at total collapse. -/
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx

lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]

lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))

end

end FlexPrice

section Restrict

variable {A : Type} [Field A] {W : Finset S → ℝ} {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

/-- Price a tensor over `K` by applying the embedding to each entry and pricing
the result over `A`. Preservation of absolute values transports the column bounds.
Injectivity preserves the support of each tensor, so a block decomposition
over `K` remains a block decomposition over `A` with the same widths. -/
def Price.restrict (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _, P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _, P.toPriceCore.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun x y => (h _).le.trans (hi x y))
      (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

end Restrict

end OAI.NumberTheory.ExtendedRiemannHypothesis
