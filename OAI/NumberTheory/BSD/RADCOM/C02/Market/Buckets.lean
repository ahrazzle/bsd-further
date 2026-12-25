/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Defs
public import OAI.NumberTheory.RankCircuits.Aero.Inner

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Aero Config Filter

variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {K : Type} [Field K] [NumberField K]
  {B : Board D K} {t : ℕ+} {J X : Type} [Finite X]

/-- arch priced after exponentiating scores -/
def archNet
    {P : Primer D K} {σ : Arch K} (p : Panel P (.arch σ) t)
    (L : Layout D.S.Site X) (w : X → ℝ) (T : X → ℂ)
    : ℝ :=
  p.price.real L fun x => (Real.exp (t * w x) : ℂ) * T x

/-- net value for scored tensor over K (intended for nonzero T) -/
def Panel.net
    {P : Primer D K} {v : Flavor K} (p : Panel P v t)
    (L : Layout D.S.Site X) (w : X → ℝ) (T : X → K)
    : ℝ :=
  match v, p with
  | .cold, p => (((Inner.cold P.σ₀).price p.state).sector L w (P.σ₀ ∘ T)).toReal
  | .fin v, p => (((Inner.fin v.2).price p.state).sector L w (v.2 ∘ T)).toReal
  | .arch σ, p => archNet p L w (σ ∘ T)

/-- Scored comparison outcomes for a nonzero integral tensor over K. -/
structure NetPF (pc : B.Panel .cold t) (N : Layout J X) (l : J → D.S.Site) (w : X → ℝ) (T : X → K)
    : Prop where
  /-- cold panel independence and homogeneity -/
  cold (p : B.Panel .cold t) {s : ℝ} (hs : 0 < s)
    : p.net (N.map (fun j => s • l j)) (fun x => s * w x) T = s * pc.net (N.map l) w T
  fin (v : FinPlace K) (p : B.Panel (.fin v) t) : p.net (N.map l) w T ≤ pc.net (N.map l) w T
  arch (σ : Arch K) (p : B.Panel (.arch σ) t)
    : p.net (N.map l) w T ≤ pc.net (N.map l) w T + (Flavor.arch σ).mass (σ ∘ T) / t
  /--
  lower comparison, expressed for upper bounds to sidestep
  independent mean boundedness proofs
  -/
  pf
    (s : Finset (FinPlace K))
    (g : ∀ v, B.Panel v t → ℝ)
    (h : ∀ v (p : B.Panel v t), p.net (N.map l) w T ≤ g v p) (hb : ∀ v, Mean.Bounded (g v))
    : ∑ v ∈ s, (pc.net (N.map l) w T - (B.μ _ t).avg (g (.fin v)))
      ≤ ∑ σ, ((B.μ _ t).avg (g (.arch σ)) - pc.net (N.map l) w T)

end OAI.NumberTheory.BSD.RADCOM.TPM
