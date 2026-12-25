/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Rent
public import OAI.NumberTheory.RankCircuits.Aero.Spool

/-! # Compiling Chip extras onto spools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

/-- Tap segment. -/
def prong (p : Pair S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  port (d.price i) (d.heat i p) (route z)

/-- Split segment. -/
def fork (r : R) (s : Split S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  packet (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} r (route z) +
    coin (-d.rentUp i s.B s.lo)

def solder : Extra S R L α → Rack (d.market i) R α
| .tap z p => d.prong i (p n) z
| .split r z s => d.fork i r (s n) z

def solders : Extras S R L α →+ Rack (d.market i) R α where
  toFun t := (t.map (d.solder i n)).sum
  map_zero' := by simp
  map_add' := by simp

lemma solders_one (e : Extra S R L α) : d.solders i n {e} = d.solder i n e := by simp [solders]

lemma solder_pull (f : β → α) (e : Extra S R L α) :
    d.solder i n (e.pull f) = issue (link f) (d.solder i n e) := by
  cases e with
  | tap => rw [Extra.pull,solder,solder,prong,prong,route_pull,issue_port]
  | split => rw [Extra.pull,solder,solder,fork,fork,map_add,issue_coin,route_pull,link_packet]

lemma solder_wound {e : Extra S R L α} {a} (h : e.vars ⊆ a) : Wound a (d.solder i n e) := by
  cases e with
  | tap => exact wound_port (uses_route h)
  | split =>
    rw [Extra.vars,insert_subset_iff] at h
    exact (wound_packet _ _ _ _ (uses_route h.2) h.1).add (wound_coin ..)

variable {z : Signal R L α} {p : Pair S.Site}

lemma stock_prong : Stock (d.prong i p z) := stock_port ..

lemma solder_has {e : Extra S R L α} (h : e.Has n z p) :
    Hand (d.solder i n e) (d.prong i p z) := by
  cases e with
  | tap =>
    obtain ⟨rfl,hf⟩ := h
    exact (stock_port ..).hand.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
  | split r w s =>
    rw [solder,fork,packet,bank_singleton,prong]
    rcases h with ⟨rfl,q,hq,hf⟩ | ⟨rfl,hf⟩
    · rw [route_variableAt,port_neg]
      refine (Stock.hand (stock_bank ..)).more.more.more.free (stock_port ..).pos ?_
      exact (port_fit _ (d.heat_fits i hf) _).trans (port_le_bank (Finset.mem_image_of_mem _ hq))
    · rw [map_sub,route_variableAt,sub_neg_eq_add]
      exact (stock_port ..).hand.before.more.more.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
