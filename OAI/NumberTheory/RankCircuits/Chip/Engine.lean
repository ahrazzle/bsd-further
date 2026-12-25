/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Chip.Syntax
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import Mathlib.Data.EReal.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set Filter Spectrum MeasureTheory Momentum
open NumberField

variable {S : Scene}

/-- Tap bill: positive excess. -/
def tapBill (F : Frame S) (A : Book F.M) (p : Pair F.M) : ℝ :=
  ∫ k, max 0 (p.profile k - A.profile k) ∂Λ F.M

/-- Split bill: positive excess of the lower envelope. -/
def splitBill (F : Frame S) (A : Book F.M) (s : Split F.M) : ℝ :=
  ∫ k, max 0 (min (s.B.profile k) (s.lo.profile k) - A.profile k) ∂Λ F.M

/-- Siting condition for tap bills. -/
structure TapGood (F : Frame S) (A : Book F.M) (p : Pair F.M) : Prop where
  site : p.site ∈ A.sites
  low : p.score < A.row.score

/-- Siting options for split bills. -/
def SplitSites (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop :=
  s.lo.site ∈ A.sites ∨
    s.B.sites = A.sites ∨
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      A.sites = {Scene.xy b 0} ∧
      s.B.sites = {Scene.xy b 0,Scene.xy a 0} ∧
      s.lo.site = Scene.xy c 0

structure SplitGood (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop where
  fits : A.Fits s.B
  low : s.lo.score < A.row.score
  sites : SplitSites F A s
  bounded : ∃ C : ℝ, ∀ k, min (s.B.profile k) (s.lo.profile k) - A.profile k ≤ C

/-- Bound in the n-limit. -/
def AtMost (x : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ b + ε

variable {R K α L : Type} [Field K] [NormedField L]

/-- Elementary free-tap rules at pointwise levels. -/
inductive Free (c : Config S K α) (t : Extras S R L α) (n : ℕ) :
    Signal R L α → Pair S.Site → Prop
  | weaken {z p} : Has t n z p → Free c t n z p
  | held {p : Pair S.Site} {f : α → L} :
      c.Holds p.site f → (∀ a, ‖f a‖ ≤ Real.exp (-p.score)) → Free c t n (ofFun f) p
  | sub {z w p} : Has t n z p → Has t n w p → Free c t n (z - w) p
  | mul {z w x a b} :
      Has t n z ⟨x,a⟩ → Has t n w ⟨x,b⟩ → Free c t n (z*w) ⟨x,a+b⟩
  | bridge {z x y a b u d} :
      Has t n z ⟨S.core x,a⟩ → Has t n z ⟨S.core y,b⟩ →
      u ∈ Ioo (0 : ℝ) 1 → d < (1-u)*a+u*b →
      Free c t n z ⟨S.core ((1-u)*x+u*y),d⟩
  | root {z x a b} (k : ℕ) (hk : 0 < k) :
      Has t n z ⟨x,b⟩ → Has t n (z^k) ⟨x,k*a⟩ → Free c t n z ⟨x,a⟩

end OAI.NumberTheory.RankCircuits.Chip
