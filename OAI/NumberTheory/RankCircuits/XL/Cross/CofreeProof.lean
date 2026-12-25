/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI
import OAI.NumberTheory.RankCircuits.XL.Auto.Ihara
import OAI.NumberTheory.RankCircuits.XL.Cross.CofreeLaws
import OAI.NumberTheory.RankCircuits.XL.Cross.Seen

public section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

theorem cofree {p : Nat.Primes} (odd : Odd p.val) {t} (d : Diagnostic p t) :
    CofreeLaws p t := by
  have hp : 3 ≤ p.val := by
    have := p.property.two_le
    obtain ⟨_, _⟩ := odd
    omega
  have := width
  have := ihara
  obtain ⟨C⟩ := exists_columns hp d
  exact C.cofree_laws d

end OAI.NumberTheory.RankCircuits.XL.Cross
