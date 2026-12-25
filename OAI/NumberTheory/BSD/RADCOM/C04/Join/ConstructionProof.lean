/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Construction
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairSupply
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Scaled
import OAI.NumberTheory.BSD.RADCOM.C04.FA.AssemblyProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldProof
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Provide

namespace OAI.NumberTheory.BSD.RADCOM.C04
open Join FA Lift OAI.NumberTheory.HeckeWeil AR Coh Filter

public theorem construction
    [RecognitionAPI.{1}] [PairSupply] [Receive] [Outer.{0}] [SlotTheory] [Sheet.UPTheory]
    [SatTheory] [ReturnTheory.{0}] [RestrictionTheory] [JetLaw]
    [BookData.Keep] [Sep.Keep]
    : Construction where
  simultaneous s ne := by
    have hp : ∀ᶠ p in cofinite, ∀ E ∈ s, E.PGood p :=
      (eventually_all_finite s.finite_toSet).mpr (fun E _ => E.eventually_pgood)
    let P : GoodSet := ⟨{p | ∀ E ∈ s, E.PGood p}, hp⟩
    obtain ⟨D₀, t, valid, supply⟩ := PairSupply.supply
    obtain ⟨W, w, ready, r, hamper⟩ :=
      exists_hampers (ι := ↥s) (↑·)
        (fun i => t i)
        (fun i => valid i)
        P
        (fun i p h => h i i.property)
        D₀
        (by
          intro p
          obtain ⟨X, x, hx, all⟩ := supply s ne p
          exact ⟨X, x, hx, fun i => all i i.property⟩)
    have := ready.dense
    have := ready.trimmed
    have := ready.scaled
    obtain ⟨V, v, vd, vt, m, F⟩ := SatTheory.exists_sat W
    obtain ⟨F⟩ := F
    have tc := Monster.torComplete V
    have sc := F.scaled
    obtain ⟨d, hd⟩ := CoordTheory.push_coords F
    let := d.coords
    have : F.Coords := hd
    let := W.C.restrictLinear ℚ KB
    let := V.C.restrictLinear ℚ KB
    refine ⟨
      P,
      V,
      d.coords,
      vd,
      vt,
      tc,
      sc,
      m,
      inferInstance,
      BookData.Keep.strong F ready.bookable,
      ⟨D₀, Sep.Keep.strong F ready.sep⟩,
      fun E hE => ?_
    ⟩
    obtain ⟨H, h⟩ := hamper ⟨E, hE⟩
    obtain ⟨q, e, K, hK, f⟩ := Recovery.exists_full h
    refine ⟨fun p hp => (hp E hE).1, K, q.map F, hK, fun a => ⟨(f a).map F, ?_⟩⟩
    change ((q.toWallRep.shift (- HMat.diagId a)).map (F.rf P)).Triangle a
    rw [e]
    exact (h a).triangle.map _

end OAI.NumberTheory.BSD.RADCOM.C04
