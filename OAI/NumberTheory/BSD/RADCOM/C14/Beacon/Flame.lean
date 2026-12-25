/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Spark
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Mirror

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Beacon
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information

namespace Pad
variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] (S : Pad W G) {σ : Type}

/-- Mean-zero families on a pad's separator. -/
structure Plain (x : σ → Fl W) : Prop extends Good W S.sep x where
  aux : W.Register S.aux

/--
Fresh reading displacement. Quantified over all abelian output groups
(enough for joint readings by tensor product and for the desired stabilization).
-/
def Calm (q : Param) (τ : ℝ) (x : σ → Fl W) : Prop :=
  ∀ {α γ : Type} [AddCommGroup γ] (e : S.book.Enc α) {r : α → γ},
    Uniform r
      → ∀ (f : γ → G) (v : σ),
        let y := ((β q)⁻¹ • e.read r) * x v
        y.d₂ ((S.shift e (f ∘ r)).act y) ≤ τ

variable {D : ℕ}

/-- Digit displacement witnessed on the folded flag. -/
def movement {B : ℕ} (p : Polar W G D σ) (x : σ → Fl W) (b : S.book.Enc (ZMod B)) (t : G) : ℝ :=
  let y := (p.P S.sep x).ll (W.H b.box)
  y.d₁ ((S.shift b (fun a => (a.val : ℤ) • t)).act y)

/-- Shifted inputs for digit weights z. -/
def aimed
    (x : σ → Fl W) {α : Type} (e : S.book.Enc α) {d : ℕ} (z : α → Fin d → ℤ) (g : Fin d → G) (v : σ)
    : Fl W :=
  (S.shift e (fun a => dot (z a) g)).act ((x v).ll (W.H e.box))

/-- Requirements on inputs with a given movement threshold. -/
structure Bright (q : Param) (p : Polar W G D σ) (x : σ → Fl W) (m : ℝ) : Prop
    extends S.Plain x where
  moves : ∃ (b : S.book.Enc (ZMod (B q))) (t : G), m ≤ S.movement p x b t
  shines
    {d : ℕ} (hd : 0 < d)
    {a : ℝ} (ha : 1 ≤ a)
    {α : Type} (e : S.book.Enc α) (z : α → Fin d → ℤ) (hz : ∀ r i, |(z r i : ℝ)| ≤ a)
    : p.Glows q (e.box * S.sep) a Set.univ (S.aimed x e z)

end Pad

namespace Beacon

/-- Conclusion for controlled lenses. -/
structure Flare
    (q : Param)
    {p : Param} {W : Coh} [W.Metric]
    {G : Type} [AddCommGroup G]
    {σ : Type} (P : Polar W G p.D σ)
    (g : Gadget W p G)
    : Prop where
  bound
    {d : ℕ} (hd : 0 < d)
    {a : ℝ} (ha : 1 ≤ a)
    {J w} {L : Lens W G d} (lights : P.Lights J w L)
    {t err : ℝ} (fit : Fits q J d a w p.D t err)
    {α : Type} (e : g.book.Enc α) (z : α → Fin d → ℤ) (hz : ∀ r i, |(z r i : ℝ)| ≤ a)
    : L.Bound (e.box * g.sep) (fun h => g.out e (fun r => dot (z r) h)) t (g.theta + err)

end Beacon
end OAI.NumberTheory.BSD.RADCOM.C14
