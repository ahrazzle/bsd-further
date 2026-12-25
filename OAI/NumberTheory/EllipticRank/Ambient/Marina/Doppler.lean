/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Baffle
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Scan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open WPrism Wind Spectrum DeskTheory
open Flow (Ctx Test)
open NumberField

namespace Earshot
variable {ι : Type} [Fintype ι] {S : Scene} {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {G : Setup F S} {C : Ctx G.flow} {v : FinEmb F p}

-- Variant of Ray.pay_row. The climb itself is the shared `Scanner.tune_of_row`.
open Pane
variable {K : Type} [Field K] [NumberField K] {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {I : Type} [Fintype I]

variable {a : Chart S ι} {k : Sector ι}
variable (R : Ray P S) {h : ℝ} {x : C.Ω → I → ℤ}
variable [Flow.Laws G.flow] [Probing G]

/-- A baffled row costs `k.mass * R.c.mu` per unit of `P.μ`: the aperture probe `pay_probe`
read on the ray. -/
lemma row_pays (focused : R.E = frame a) (hv : Baffled C v a k x) :
    R.RowPays h v x (k.mass * R.c.mu) := fun att r pHit uHit => by
  rw [mul_assoc]
  rw [R.heard, tone_smul, map_natCast, hit_p] at pHit
  rw [R.heard, tone_smul, hit_teich P.teich P.teich_norm, zero_sub] at uHit
  rcases R with ⟨D,E,b⟩
  change E = _ at focused
  subst E
  exact pay_probe hv att P.μ_pos.le (g := P.tone id r) (m := D.k) (b := b) (h := h)
    pHit uHit

/-- Scanner upgrade at price scaled by aperture mass. -/
lemma tune {g : Mesh p} (M : Scanner g P S)
    (focused : M.E = frame a) (hv : Baffled C v a k x)
    (fit : M.Fits h) {X Y} (hx : M.floor I ≤ X) (hy : X ≤ Y) :
    Pays C v (M.scan h x Y) (M.scan h x X)
      (k.mass * (∑ i, (g.cell i).mu * P.len (X i) (Y i))) := by
  simp only [Finset.mul_sum, ← mul_assoc]
  exact M.tune_of_row fit x (fun i => row_pays (M.ray i) focused hv) hx hy

end Earshot

end OAI.NumberTheory.EllipticRank.Casting
