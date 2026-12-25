/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (IsBlock soft logBot expBot scaleBot)
open MeasureTheory
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K]

/-- Gaussian width. -/
def width (s : Finset E) : ℝ :=
  letI := borel E
  if h : s.Nonempty then
    Real.sqrt (2 * Real.pi) * ∫ g, s.sup' h (fun x => ⟪g, x⟫) ∂(ProbabilityTheory.stdGaussian E)
  else
    0

/-- Pricing parameters. -/
structure Tariff (K : Type) [Field K] where
  abv : AbsoluteValue K ℝ
  arch : Prop
  ultra : ¬arch → IsNonarchimedean abv
  lam : ℝ
  pos : 0 < lam

namespace Tariff

/-- Trivial valuation: tariff for exact prices. -/
def cold (K : Type) [Field K] : Tariff K where
  abv := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K
  arch := False
  ultra := by
    intros _ a b
    by_cases ha : a = 0
    · rw [ha, zero_add]
      exact le_max_right _ _
    · apply le_max_of_le_left
      change (if a + b = 0 then (0 : ℝ) else 1) ≤ if a = 0 then 0 else 1
      rw [ite_eq_right ha]
      split <;> norm_num
  lam := 1
  pos := zero_lt_one

variable (C : Tariff K)

/-- Direct-sum correction. -/
def c : ℝ := if C.arch then C.lam / 2 else 0

/-- λ times natural log, including −∞ on zero. -/
def charge (r : ℝ) : WithBot ℝ := scaleBot C.lam (logBot r)

/-- Scalar cost. -/
def scalar (a : K) : WithBot ℝ := C.charge (C.abv a)

end Tariff

/-- Matrix application. -/
def mv {X Y R : Type} [AddCommMonoid R] [Mul R] (A : Matrix Y X R) (x : X → R) : Y → R := fun i =>
  ∑ᶠ j, A i j * x j

namespace Tariff

variable (C : Tariff K) {X Y : Type}

/-- Sequence norm (on nonnegative entries). -/
def magnitude (t : X → ℝ) : ℝ := if C.arch then Real.sqrt (∑ᶠ x, t x ^ 2) else (⨆ x, t x)

/-- Entry-list norm: Euclidean at infinity, max otherwise. -/
def F (T : X → K) : ℝ := C.magnitude (C.abv ∘ T)

/--
The largest column magnitude. If the absolute value of each finite sum is bounded by
the magnitude of its summands, this agrees with the induced operator norm. For the
usual Euclidean magnitude it can be strictly smaller.
-/
def columnNorm (A : Matrix Y X K) : ℝ := ⨆ x, C.F (fun y => A y x)

end Tariff

/-- A local matrix (product of maps on sites, times a scalar). -/
def IsLocal {E X Y : Type} (L : Layout E X) (M : Layout E Y) (A : Matrix Y X K) : Prop :=
  (M.prod L).Pure (fun i => A i.1 i.2)

/--
Price for a given tariff.

* `val L T` is a natural-log price, with bot precisely at zero. Finite arrays suffice for
  all based finite-dimensional tensors. `Layout E X` identifies the index set `X` as
  a product of legs over the sites (or `X` is empty); grouping legs at a site is inherent.
  Reindexing the grouped bases locally and inserting/removing trivial legs preserve price
  by `val_mv` applied both ways.
* Products are tensor products. `val_mv` bounds price change for local operations
  Tensoring with the identity preserves locality without increasing `columnNorm`.
* `direct`: summands already zero-padded into separate coordinate blocks at every
  site of the summing set; zero padding at individual sites preserves price by
  `val_mv` with inclusion and projection.
* `move`: move a single q-dimensional leg, possibly among other legs.
-/
structure Price
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type} [Field K]
    (C : Tariff K) where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U)
    : val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) : val L (a • T) = C.scalar a + val L T
  val_mv
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A)
    (T)
    : val M (mv A T) ≤ val L T + C.charge (C.columnNorm A)
  direct
    {X I : Type} [Finite X] [Fintype I]
    {s : Finset E} {L : Layout E X} {T : I → X → K}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T)
    : val L (∑ i, T i) = soft (width s + C.c) (fun i => val L (T i))
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T)
    : val ((Layout.atom b X).prod L) T
      ≤ val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X))

/-- Exact price: cold, homogeneous and translation-invariant. -/
structure ExactPrice
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Type) [Field K]
    extends Price E (Tariff.cold K) where
  hom {X : Type} [Finite X] (L : Layout E X) (T) {r : ℝ} (hr : 0 < r)
    : val (L.map (r • ·)) T = scaleBot r (val L T)
  transl {X : Type} [Finite X] (L : Layout E X) (T) (e : E) : val (L.map (· + e)) T = val L T

namespace Price

variable {C : Tariff K} {X Y : Type} [Finite X] [Finite Y]

/-- Price as real, dummy value zero at zero tensor. -/
def real (P : Price E C) (L : Layout E X) (T : X → K) : ℝ := (P.val L T).unbotD 0

end Price

variable [NumberField K]

/-- Thermal tariff at a place, using its normalized absolute value. -/
def placeTariff (v : Place K) {t : ℝ} (ht : 0 < t) : Tariff K where
  abv := v.abv
  arch := v.IsInf
  ultra := v.isNonarchimedean
  lam := t
  pos := ht

end OAI.NumberTheory.HeckeWeil.T
