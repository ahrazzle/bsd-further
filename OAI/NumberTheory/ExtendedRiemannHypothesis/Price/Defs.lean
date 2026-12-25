/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Tactic.DeriveFintype
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.BigOperators.Expect
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/--
Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments.
-/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

@[simp] lemma scaleBot_one (x : WithBot ℝ) : scaleBot 1 x = x := by
  cases x <;> simp [scaleBot]

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then
    Finset.univ.sup c
  else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S) (L : Layout S X) (T : I → X → K)
    : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/--
Bound on one column of a kernel (`na = true`: entrywise;
`na = false`: column sum; always taking absolute values).
-/
def ColumnBound
    {K : Type} [Field K]
    (v : AbsoluteValue K ℝ) (na : Bool)
    {Y : Type} [Fintype Y]
    (c : ℝ) (f : Y → K)
    : Prop :=
  if na then ∀ y, v (f y) ≤ c else ∑ y, v (f y) ≤ c

/-- Shared five-axiom base for multiplicative, kernel-monotone tensor prices. -/
structure PriceCore (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} : val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y) (T U)
    : val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T)
    : val L (c • T) = scaleBot k (logBot (v c)) + val L T
  mono_kernel
    {X Y : Type} [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {T U} {f : X × Y → K} (hf : (L.prod M).Pure f)
    (hi : ∀ x, ColumnBound v na 1 (fun y => f (x, y))) (h : ∀ y, U y = ∑ x, T x * f (x,y))
    : val M U ≤ val L T

/-- Real value, default zero for the zero tensor. -/
def PriceCore.real
    {S K X : Type} [Field K]
    {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (P : PriceCore S v na k)
    [Finite X]
    (L : Layout S X) (T : X → K)
    : ℝ :=
  (P.val L T).unbotD 0

/--
Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations.
-/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    extends PriceCore S v true 1 where
  ultra : IsNonarchimedean v

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct
    {X I : Type} [Finite X] [Fintype I]
    {s : Finset S} {L : Layout S X} {T : I → X → K}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T)
    : val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

end OAI.NumberTheory.ExtendedRiemannHypothesis
