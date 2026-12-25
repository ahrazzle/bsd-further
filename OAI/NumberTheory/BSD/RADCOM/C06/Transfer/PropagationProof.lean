/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Proof
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Origin
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rigid
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MovieSum
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength

/-!
# Propagation via grading and rigidity
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

section

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Movie
variable {C : Sheet} {d : Deck C W P} {S T : C.Ob}
  {A : HMat ℕ} {p : Wall ℤ} {v : QRow ℕ}
variable [C.Length] {M : Meter W} {cash : Cash E M.Q}

namespace Origin

variable [W.Scaled]
  [JetLaw] [PacketRF.Pricing] [WallTheory]
  {x : Movie d E} (h : x.Origin M cash)

include h

theorem split {i p} (ex : ShortExact i p)
    (star : x.Star M cash i.tgt) : x.Star M cash i.src ∧ x.Star M cash p.tgt := by
  have oi : i :ₒ i.src ⟶ i.tgt := ⟨rfl,rfl⟩
  have op : p :ₒ i.tgt ⟶ p.tgt := ⟨ex.mid.symm,rfl⟩
  have sharp s : Sharp (x.window i.tgt s) (x.projections i.tgt s)
      s (i.src.rk + p.tgt.rk) := by
    rw [← ex.rk_eq]
    exact ⟨star.valid.basic s, star.valid.triangle s, star.correct s⟩
  let grade (s) : Grading.Setup W P E s :=
    ⟨x.window i.src s, x.window i.tgt s, x.window p.tgt s,
      x.projections i.src s, x.projections i.tgt s, x.projections p.tgt s,
      _, _, i.src.rk, p.tgt.rk, x.projections_hom oi s, x.projections_hom op s,
      fun _ _ => Map.shortExact_arrT _ ex,
      x.rough h.ranks _ _, x.rough h.ranks _ _, sharp s⟩
  have vl := h.valid (S := i.src)
    ⟨i.src.rk_nonneg, fun s => (grade s).sharpL.basic, fun s => (grade s).sharpL.triangle⟩
  have vr := h.valid (S := p.tgt)
    ⟨p.tgt.rk_nonneg, fun s => (grade s).sharpR.basic, fun s => (grade s).sharpR.triangle⟩
  have le : (x.frame i.src).cash M + (x.frame p.tgt).cash M ≤
      (i.src.rk + p.tgt.rk) • cash := by
    rw [← ex.rk_eq, ← star.cost]
    intro j
    cases j with
    | price s r v => exact (grade s).price r v
    | pp t =>
      have w := x.play_valid M
      exact Rep.cost_shortExact (w _) (w _) (w _) (x.play_hom M oi) (x.play_hom M op)
        (fun y => (d.output M y).shortExact_arrT ex) t
  obtain ⟨l,r⟩ := cash_split h.extreme vl vr le
  exact ⟨h.star vl l,h.star vr r⟩

public theorem all [C.Ab] : ∀ S, x.Star M cash S := by
  refine h.gen _ (fun _ => id) (fun _ _ => h.sum) ?_ ?_
  · intro i m star
    have e : ShortExact i (i.tgt.proj i.im) :=
      ⟨⟨(Ob.src_proj ..).symm,(Ob.ker_proj i.im_le_full).symm⟩,m,Ob.epi_proj ..⟩
    exact (h.split e star).1
  · intro p epi star
    have e : ShortExact (p.src.incl p.ker) p :=
      ⟨⟨Ob.tgt_incl ..,Ob.im_incl p.ker_le_full⟩,Ob.mono_incl ..,epi⟩
    exact (h.split e (by rw [e.mid]; exact star)).2

end Origin
end Movie

end

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
