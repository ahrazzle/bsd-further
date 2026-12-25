/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core
public import OAI.NumberTheory.RankCircuits.WAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open NumberField Filter Spectrum

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork

/-- All columns tagged subject to the entry list. -/
def Vineyard (e : I → Entry K) (x : Desk P α) (f : J → α → 𝓞 K) := ∀ i j, x.Tagged (e i) (f j)

def Separates (f : J → α → β) := Function.Injective (fun a j => f j a)

def hue (σ : Gal(K/ℚ)) : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom σ.toAlgHom.toRingHom

lemma hue_inj (σ : Gal(K/ℚ)) : Function.Injective (hue σ) := by
  intro a b h
  exact Subtype.ext (σ.injective (congrArg (fun x : 𝓞 K => (x:K)) h))

lemma width_hue {f : α → 𝓞 K} {B} (hf : Width f B) (σ : Gal(K/ℚ)) :
    Width (hue σ ∘ f) B := fun τ => hf (τ.comp σ.toAlgHom.toRingHom)

/-- Everywhere payable in this color, at this band. -/
def Offer (P : Setup K S) (e : I → Entry K) (b : Band) (σ : Gal(K/ℚ)) (r : ℝ) :=
  ∀ {α : Type} (x : Desk P α) (f : α → 𝓞 K),
    (∀ i, x.Tagged (e i) f)
      → ∃ (s : Finset (FinPlace K)) (m : FinPlace K → ℝ),
        (∀ v ∈ s, Reward x b (hue σ ∘ f) v (m v)) ∧ r ≤ wt K * ∑ v ∈ s, m v

variable {x y z : Desk P α} {e : I → Entry K} {f : J → α → 𝓞 K}
variable {b : Band} {σ : Gal(K/ℚ)} {B r d g g' h h' : ℝ}

/--
Action between desks; at income rate d, height slippage ≤g
and entropy loss ≤h.
-/
structure Move (x y : Desk P α) (d g h : ℝ) : Prop where
  carry : x.Carries id y id
  loss : x.e - y.e ≤ h
  ht : y.ht - x.ht + d * (x.e - y.e) ≤ g

lemma Move.refl (x : Desk P α) (d : ℝ) : Move x x d 0 0 :=
  ⟨.refl _ _, by simp,by simp⟩

lemma Move.mono (m : Move x y d g h) (gg : g ≤ g') (hh : h ≤ h') :
    Move x y d g' h' :=
  ⟨m.carry,m.loss.trans hh,m.ht.trans gg⟩

lemma Move.trans (m : Move x y d g h) (n : Move y z d g' h') :
    Move x z d (g+g') (h+h') :=
  ⟨m.carry.trans n.carry,
    by linarith [m.loss,n.loss], by linarith [m.ht,n.ht]⟩

/--
Chaining finitely many moves. Suppose that for every index `a`, from any desk
reached from `x` by a move we can make a further move with slippage `slip a`
and loss `loss a` to a desk satisfying `Q a`, and that moves preserve every
`Q a`. Then a single desk satisfies all `Q a` at once, and it is reached from
`x` with the slippages and losses added up over all indices.
-/
lemma Move.chain {A : Type} [Fintype A] (Q : A → Desk P α → Prop) (slip loss : A → ℝ)
    (keep : ∀ a {y z : Desk P α} {g h : ℝ}, Move y z d g h → Q a y → Q a z)
    (step : ∀ a (y : Desk P α) (g h : ℝ), Move x y d g h →
      ∃ z, Move y z d (slip a) (loss a) ∧ Q a z) :
    ∃ y, Move x y d (∑ a, slip a) (∑ a, loss a) ∧ ∀ a, Q a y := by
  classical
  suffices ∀ s : Finset A, ∃ y, Move x y d (∑ a ∈ s, slip a) (∑ a ∈ s, loss a) ∧
      ∀ a ∈ s, Q a y by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simpa using Move.refl x d, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y, m, hy⟩ := ih
    obtain ⟨z, n, hz⟩ := step a y _ _ m
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (slip a), add_comm (loss a)]
    refine ⟨z, m.trans n, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hz
    · exact keep c n (hy c hc)

variable [IsGalois ℚ K] [WAPI]

lemma carry_tagged {y : Desk P β} {f : α → 𝓞 K} {g : β → 𝓞 K} {p}
    (h : x.Carries f y g) (t : x.Tagged p f) : y.Tagged p g :=
  fun v F j hj => World.TagRules.carries_tag (h v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)

lemma Move.tag {f : α → 𝓞 K} (m : Move x y d g h) (t : x.Tag b f) : y.Tag b f :=
  fun v F j hj => World.TagRules.carries_tag ((m.carry.comp f) v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)

lemma Move.keep (m : Move x y d g h) (t : Vineyard e x f) : Vineyard e y f :=
  fun i j => carry_tagged (m.carry.comp (f j)) (t i j)

variable [DeskTheory.Laws P]

omit [IsGalois ℚ K] [WAPI] in
lemma Offer.move (q : Offer P e b σ r) {f : α → 𝓞 K} (tag : ∀ i, x.Tagged (e i) f)
    {w} (hB : 0 ≤ B) (hw : Width f B) (wg : 1 ≤ w) (rate : d ≤ r - (B+w)/b.a) :
    ∃ y : Desk P α, y.Tag b (hue σ ∘ f) ∧
      Move x y d (100 * Real.exp (-w)/b.a) b.ell := by
  obtain ⟨s,m,hm,le⟩ := q x f tag
  obtain ⟨y,step⟩ := Sensors.sensor x b (hue σ ∘ f)
  have nn : y.e ≤ x.e := step.dom.le_ent
  refine ⟨y,step.tag,step.carry,step.loss,?_⟩
  have diff := step.ht B w hB (width_hue hw σ) wg s m hm
  rw [← le_sub_iff_add_le]
  refine diff.trans ?_
  have rat : (B+w)/b.a - wt K * ∑ v ∈ s, m v ≤ -d := by linarith
  linarith only [mul_le_mul_of_nonneg_left rat (sub_nonneg.mpr nn)]

lemma Offer.collection [Fintype J] (q : Offer P e b σ r)
    (vine : Vineyard e x f) {w} (hB : 0 ≤ B)
    (hw : ∀ j, Width (f j) B) (wg : 1 ≤ w) (rate : d ≤ r - (B+w)/b.a) :
    ∃ y : Desk P α,
      Move x y d (Fintype.card J * (100 * Real.exp (-w)/b.a)) (Fintype.card J * b.ell) ∧
      ∀ j, y.Tag b (hue σ ∘ f j) := by
  -- Sense the columns one at a time; every move keeps the vineyard and earlier tags.
  have step (j : J) (y : Desk P α) (g h : ℝ) (m : Move x y d g h) :
      ∃ z, Move y z d (100 * Real.exp (-w) / b.a) b.ell ∧ z.Tag b (hue σ ∘ f j) := by
    obtain ⟨z, tj, n⟩ := q.move (fun i => m.keep vine i j) hB (hw j) wg rate
    exact ⟨z, n, tj⟩
  obtain ⟨y, m, t⟩ := Move.chain (fun j y => y.Tag b (hue σ ∘ f j))
    (fun _ => 100 * Real.exp (-w) / b.a) (fun _ => b.ell) (fun _ _ _ _ _ n t => n.tag t) step
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at m
  exact ⟨y, m, t⟩

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
