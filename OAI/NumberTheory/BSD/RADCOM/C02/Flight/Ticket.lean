/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Stamp
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing

/-!
# Flight trimming for tickets

Use an unbounded `AirTicket` for each arithmetic ticket. This file
replaces the trim-limit mixed contraction cost by the device price
of the corresponding (unbounded) mixed contraction.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.RankCircuits ScoreSector OAI.NumberTheory.HeckeWeil.T Filter Topology
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM

namespace Flight

variable {S S' K R : Type}

/-- Expose row at a site as a record. -/
abbrev expose (x : Flight S (R → K)) [Finite R] (o : S) : Flight S K :=
  (atom o (fun _ => 0) (id : R → R)).join x (fun r u => u r)

variable [Field K] {C : Tariff K}

lemma quote_expose (P : Price Site C) (dir : Plane) (H : ℝ)
    (x : Flight Plane (R → K)) [Finite R] (k : ℕ) :
    ((x.move (· - H • dir)).expose 0).quote P k = (x.gene k).exposed P dir H := by
  exact congrArg (fun w => P.score (((OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom 0 R).prod
    ((x.gene k).view.map (· - H • dir))).map (cloud 1)) w (x.gene k).tensor)
    (funext fun _ => zero_add _)

variable {P : Price Site C} {f : Plane → S} {d : ℝ}
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} {Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v}

abbrev air (f : Plane → S) (d : ℝ) (Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) (x : Flight Plane K) : EReal :=
  (x.push f d).device.price Q

lemma Lands.real (h : Lands P f d Q) (x : Flight Plane K)
    (hx : air f d Q x ≠ ⊤ ∧ air f d Q x ≠ ⊥) :
    Tendsto (fun k => (x.quote P k).unbotD 0 * d) atTop (𝓝 (air f d Q x).toReal) := by
  refine ((EReal.tendsto_toReal hx.1 hx.2).comp (h x)).congr fun k => ?_
  rw [Function.comp_apply, EReal.toReal_mul, EReal.toReal_coe]
  cases x.quote P k <;> rfl

end Flight

namespace Stamp

variable {τ K : Type} {D : Decor τ} {I : Type 1}

/-- Ticket in the air (single thermal index). -/
structure AirTicket (D : Decor τ) (K : Type) where
  L : Layout τ
  R : Type
  [fin : Fintype R]
  [ne : Nonempty R]
  H : ℝ
  x : Flight Plane (R → K)
  y : Flight Plane (R × D.Let L → K)

attribute [instance] AirTicket.fin AirTicket.ne

namespace AirTicket

abbrev left (t : AirTicket D K) : Flight Plane (t.R → K) :=
  t.x.move (· - t.H • D.dir)

/-- Base Flight. -/
abbrev base (t : AirTicket D K) : Flight Plane K :=
  t.left.expose 0

abbrev layout (m : List (AirTicket D K)) := Layout.fold AirTicket.L m

variable [Field K]

abbrev card (t : AirTicket D K) : D.Air Plane K t.L :=
  t.left.fuse t.y

abbrev board (m : List (AirTicket D K)) : D.Air Plane K (layout m) :=
  D.airList 0 L card m

structure Models (i : I) (k : ℕ) (t : AirTicket D K) (u : Ticket D K I) : Prop where
  card : (⟨t.L, t.card.gene k⟩ : Sigma (Card K D)) = ⟨u.L, u.card i⟩
  base {C : Tariff K} (P : Price Site C) :
    (t.base.quote P k).unbotD 0 = u.base i P

variable (a : ℝ) {m : List (AirTicket D K)} {l : List (Ticket D K I)} {i : I} {k : ℕ}

variable {C : Tariff K} {P : Price Site C}
  {S : Type} {f : Plane → S} {d : ℝ} {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} {Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v}

open Flight

end AirTicket
end Stamp
end OAI.NumberTheory.BSD.RADCOM
