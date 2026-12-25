/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Bank
import OAI.NumberTheory.EllipticRank.Inv.BookReduction
import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
import OAI.NumberTheory.EllipticRank.Inv.Lock.Tower
import OAI.NumberTheory.EllipticRank.Inv.Game.Draft
import OAI.NumberTheory.EllipticRank.Inv.Execute.Close

namespace OAI.NumberTheory.EllipticRank.Inv.Palette

/-- Prepare a snapshot with the required hierarchy of production labels
and a final price lock. -/
theorem Bank.seal {P : Palette} {E : P.Extra} (W : Bank E) (B : P.Book) :
    Nonempty (Seal W B) := by
  obtain ⟨μ,x,t,l,c,m⟩ := W.stabilize B.toCabinet (B.atoms none)
    (by pay [B.atoms_card none]) (fun _ => B.atom)
  exact ⟨⟨μ,x,t,l,c _,m _⟩⟩

/--
Inventory pricing theorem:
a bank realizing the wallet laws implies simultaneous
prices and heights for every small set of tickets.
-/
public theorem inventory {P : Palette} {E : P.Extra} (W : P.Bank E) : P.Contract E := by
  refine of_books (fun B => ?_)
  by_contra bad
  obtain ⟨s⟩ := W.seal B
  obtain ⟨_, r⟩ := Book.threat bad
  exact s.deny r

end OAI.NumberTheory.EllipticRank.Inv.Palette
