/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Recovery
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Launched
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Strong
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Retain
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Trident
import OAI.NumberTheory.BSD.RADCOM.C05.EI.AdvancedProof
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Threshold
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Growth
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Recover
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Greatest
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Complete
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Static
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PathExist

/-! Assembly of the swing theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy
universe uI uL

/--
There is a path reflecting intervals at the given tests and supporting
recovery of a degree system satisfying the energy inequality and
retaining separating width.
-/
public theorem swing
    {B : Blocks} {v : Dims B} {O : Orchard.{uI, uL} v} {C : Sheet}
    [C.Length] [C.Complete] [C.Linear KB]
    {I : Type} [Fintype I] [DecidableEq I]
    {π : O.Lane → Equiv.Perm I} {K γ : ℝ} {n : ℕ} {τ : ℝ}
    (h : O.Good) (hK : 1 ≤ K) (hπ : O.Launched C π K γ n τ)
    (Z : Set (Form v)) (hZ : Z.Countable)
    : ∃ (P : O.Path) (S : O.Band), (∀ X ∈ Z, P.Sees X) ∧ S.Good ∧ S.Recovery P
      ∧ S.Strong π K γ n τ := by
  obtain ⟨A, rfl, hw, ⟨W⟩⟩ := hπ
  obtain ⟨P, h0, hn, reflect, see⟩ :=
    h.basic.hasPaths W.stage (Set.range W.lifts) W.finite.countable
      (by rintro _ ⟨t, rfl⟩; exact W.fresh t) Z hZ
  obtain ⟨H⟩ := h.basic.hull P
  have pulse := dynamics H h reflect
  have g := Path.Hull.best h.basic pulse
  have hs := g.system
  have hb := Threshold.bound g pulse
  exact ⟨
    P,
    H.band h.basic,
    see,
    ⟨g.lanes, Deg.ThresholdBound.eiGood hb hs O.euler_symm⟩,
    g.recovery,
    retention hK hw W h0 (fun t => hn _ ⟨t, rfl⟩) g
  ⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
