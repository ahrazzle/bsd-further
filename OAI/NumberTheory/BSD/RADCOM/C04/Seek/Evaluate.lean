/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Stage
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.SmoothDef

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace Play
variable {E : Curve} {g : ℕ}

/-- Estimates on prices of bins of small simplices. -/
structure BinPrices (s : Play E g) : Prop where
  bin {c} (hc : s.Legal c) (b : Fin s.n) (z : ℝ)
    : len (⨆ t : Fin (grids g s.n), s.hit z (s.card c b t)) = s.price z
  price_pos : 0 < s.price 0
  price_low : s.q * T g s.n ^ 2 / s.n ^ 10 ≤ s.price 0
  ratio {z} (hz : Window s.n z) : |s.price z / s.price 0 - Real.exp (-z)| ≤ 1 / N s.n
  lower {z} (hz : Window s.n z) : Real.exp (-(T g s.n ^ 2) / 2) / T g s.n ^ 2 ≤ s.price z

/-- Test estimates at restriction to peak. -/
structure HitOrders (s : Play E g) (todo : Finset (Axis g)) (deck : Finset (Cluster E g)) (z : ℝ)
    : Prop where
  tail (f : s.A.X) {x : ℝ} (hx : -(s.n : ℝ) ≤ x) (hf : InCap x s.n f)
    : gap (anchor x) (restr (s.peak deck z) (s.H f)) ≤ s.weight todo / N s.n
  order
    (f h : s.A.X)
    (hf : InCap (-(s.n : ℝ)) s.n f) (hh : InCap (-(s.n : ℝ)) s.n h) (split : Split f) (le : f ≤ h)
    : gap (restr (s.peak deck z) (s.H f)) (restr (s.peak deck z) (s.H h)) ≤ s.weight todo / N s.n

end Play

/-- Step discount factor; absorbs errors from coefficient and shifted threshold. -/
def discount (n : ℕ) : ℝ := 1 - 1 / Real.sqrt n

end OAI.NumberTheory.BSD.RADCOM.Find
