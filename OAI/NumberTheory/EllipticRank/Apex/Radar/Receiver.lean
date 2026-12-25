/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.High
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arena

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set

variable {S : Scene} {F : Frame S}
variable {K α : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
variable {H : XCfg.Costs S K}
variable [Finite α]

/-- A model realizes arena norms on words with leaves available at zero. -/
def Accepts (R : XArena H v) (c : XCfg S K α) (ts)
    {M : Model.{1} S (Cp p)} (x : M.Symbol α) :=
  ∀ (w : Word S (Cp p) α), w.All (c.Holds (S.core 0)) →
    ‖x.eval w‖ = R.N c ts 0 w

/-- The canonical profile supplies a joint model for all words. -/
lemma receiver (R : XArena H v) {c : XCfg S K α} {ts : Multiset (ATest S (Cp p) α)} (hc : XValid c ts) :
    ∃ M, ∃ x : Model.Symbol M α, Accepts R c ts x := by
  obtain ⟨M,x,e⟩ := (R.theory hc).model 0
  exact ⟨M,x,fun w _ => e w⟩

variable {M : Model.{1} S (Cp p)} {x : M.Symbol α} {d : ℝ}

lemma High.project {y : M.A} (h : High d y) {U : Set F.M} (u : IsCell U) :
    High d (M.act.e F U y) := (M.contraction F u y).trans h

omit [Finite α] in
lemma High.value (x : M.Symbol α) {z : α → Cp p} (h : ∀ i, High d (z i)) :
    High d (x.val z) := x.bound _ (Real.exp_pos _).le h

variable {R : XArena H v} {c : XCfg S K α} {ts : Multiset (ATest S (Cp p) α)}

lemma Accepts.cut (h : Accepts R c ts x) {w} (hw : Word.All (c.Holds (S.core 0)) w)
    {U : Set F.M} (u : IsCell U) :
    (R.N c ts 0 (w.cut F U u) ≤ Real.exp (-d)) ↔ High d (M.act.e F U (x.eval w)) := by
  rw [← h (w.cut F U u) hw]; rfl

open scoped RealInnerProductSpace

lemma Accepts.wall (h : Accepts R c ts x) (hc : XValid c ts)
    {z : α → Cp p} (unit : ∀ i, ‖z i‖ ≤ 1)
    (held : c.Holds (S.core 0) z) (a : F.M) (held' : c.Holds (F.site a) z)
    {U : Set F.M} (u : IsCell U) (b : ∀ t ∈ U, d ≤ ⟪a,t⟫) :
    High d (M.act.e F U (x.val z)) :=
  (h.cut (w := .leaf z) held u).mp ((R.theory hc).wall 0 F a z held (by simpa) unit u d b)

end OAI.NumberTheory.EllipticRank.Apex
