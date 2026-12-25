/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Config.Syntax
public import OAI.NumberTheory.RankCircuits.GWidth
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

/-- Which cost. -/
inductive Flavor (K : Type) [Field K] where
  | cold
  | fin (v : FinPlace K)
  | arch (σ : Arch K)

variable {K : Type} [Field K]

/-- Nonarchimedean (cold or finite). -/
inductive Flavor.NA : Flavor K → Prop where
  | cold : NA .cold
  | fin {v} : NA (.fin v)

/-- Exponential-law expectation with rate a. -/
def expAvg (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), a * Real.exp (-a*x) * g x


open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

def Gauge (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧ ∃ C : ℝ, ∀ x ≥ 0, |g x| ≤ C*(1+x)

/-- Arch cluster certificate. -/
structure Cert (b : I → Band) (z : I → α → 𝓞 K)
    (u : α → B) (σ : Arch K) (d : ℝ) where
  reach : ℝ
  theta : ℝ
  g : I → ℝ → ℝ
  h : I → ℝ → ℝ
  gauge_g (i) : Gauge (g i)
  gauge_h (i) : Gauge (h i)
  factor (M : ℝ) (ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (C : I → α → ℕ → ℕ → ℂ)
      (L : I → B → ℕ → ℕ → ℂ) (R : I → α → ℕ → ℕ → ℂ),
      (∀ i x (j k : ℕ),
        (j.choose k : ℂ) * σ (z i x) ^ (j - k) =
        ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
          C i x p q * L i (u x) j p * R i x k q) ∧

      (∀ x (p q : I → ℕ), (∀ i, p i ≤ M*t) → (∀ i, q i ≤ M*t) →
        ‖∏ i, C i x (p i) (q i)‖ ≤ Real.exp (t*(theta + ε))) ∧
      (∀ i x (j p : ℕ), p ≤ j → j ≤ M*t →
        ‖L i (u x) j p‖ ≤ Real.exp (d*(b i).a*(j-p) + t*(g i (j/t) + ε))) ∧
      (∀ i x (k q : ℕ), q ≤ k → k ≤ M*t →
        ‖R i x k q‖ ≤ Real.exp (reach*(k-q) + t*(h i (k/t) + ε)))

def Cert.bound {b : I → Band} {z : I → α → 𝓞 K} {u : α → B}
    {σ : Arch K} {d : ℝ} (c : Cert b z u σ d) : ℝ :=
  c.theta + ∑ i, (expAvg (b i).a (c.g i) + expAvg (b i).b (c.h i))

end Cluster

/-- Log cardinality of readings. -/
def rangeLog {α : Type} {B : Type*} (f : α → B) : ℝ := Real.log (Nat.card (Set.range f))

end OAI.NumberTheory.RankCircuits.Config
