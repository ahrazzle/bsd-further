/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Needle
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Basin
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Detection
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Away
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Coil
import OAI.NumberTheory.RankCircuits.XL.Analytic.Inflame
import OAI.NumberTheory.RankCircuits.XL.Auto.Bridge
import OAI.NumberTheory.RankCircuits.XL.Quasi.Weights
import OAI.NumberTheory.RankCircuits.XL.Silk.ReesSpin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

/- Following Taylor–Wiles et al. -/
open Glacier

variable [Analytic.Globe] in
lemma Glacier.sound (p : Primes) : Sound (Analytic.V p) where
  gal := Analytic.sect_action
  rat a γ hg hb w := by
    have h : a = Duo.rat cyclHat γ := Duo.ext hg hb
    rw [h, Analytic.rat_smul]
  center := Analytic.scalar_V

variable {q : Primes}

open Rotor

variable [FiberAPI] [MicAPI X]

variable {p : Primes} (pq : p ≠ q)
include pq

lemma wild_cart (w : V p) (h : Glacier.Held q (ball q 1) w)
    (τ) (b : τ ∈ wild q) :
    Glacier.bow q τ (wild_le_inertia q b) • w - w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  have i := wild_le_inertia q b
  rw [← croon_cv i]
  exact (ripe.wild_cover (o.cool pq) (croon_verse i) b (m.up l)).cartier o ((r.smul _).sub r)

lemma rotor_cart (w : V p) (h : Glacier.Held q (ball q 1) w) :
    ∑ i ∈ Finset.range (q.val+1),
      Glacier.tie q (tau q) (tau_mem q) (rotor q) (det_rotor q) ^ i • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  obtain ⟨P,t,c⟩ := Verse.make (tau_mem q) (det_rotor q)
  rw [← c]
  exact (ripe.rotor_cover (o.cool pq) t (m.up l)).cartier o
    (rep_sum _ _ _ (fun _ _ => by rw [← map_pow]; exact r.smul _))

theorem shelf : Glacier.Shelf q (asleep p q) (cart p q) (toll q) where
  pos := toll_pos q
  anchor := Cart.anchored p q
  residue := Asleep.residue
  r_upper := Asleep.upper
  r_inertia := Asleep.inert
  r_froben := Asleep.froben
  graph := detection pq
  plain := plain_cart pq
  lift := lift_mast pq
  differences _ h a b away _ := differences h a b away
  wild := wild_cart pq
  torus := ⟨rotor q,det_rotor q,order_rotor q,rotor_cart pq⟩

omit pq

omit [FiberAPI] [MicAPI X] in
/-- The model at a distinct prime provides the local conditions on adelic Kummer classes. -/
theorem spec (p q : Primes) (ne : p ≠ q) : ∃ b, Case q (Sect (Analytic.V p)) b := by
  let := Auto.germs
  let := Quasi.weighted
  let := Analytic.fiberAPI
  let := Silk.micAPI X
  obtain ⟨m⟩ := (shelf ne).model (Glacier.sound p)
  exact m.limits

end OAI.NumberTheory.RankCircuits.XL.Fiber
