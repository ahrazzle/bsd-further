/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofShifts
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-! Deck conclusions via positivity, LES and density. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space Function UnaryAux

theorem AG.Bundle.injective_Hpull_zsmul_pi
    {ι m : Type} [Finite ι] [Fintype m] [DecidableEq m] (E : ι → Curve)
    {F : Type} [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n : F) ≠ 0)
    (V : Bundle (pi fun i => (E i).X F) m) (q : ℕ) :
    Injective (V.Hpull (n • 𝟙 _) q) := by
  let := Fintype.ofFinite ι
  exact (shifts_pi E hn).injective (detect_pi F E) hn (fibers_pi E F hn)
    (fun _ => theta_descends E F (fun i => detect_curve _ _) (detect_pi F E) hn)
    V q

theorem AG.Line.injective_Hpull_zsmul_pi {ι : Type} [Finite ι] (E : ι → Curve)
    {F : Type} [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n : F) ≠ 0)
    (L : Line (pi fun i => (E i).X F)) (q : ℕ) :
    Injective (L.Hpull (n • 𝟙 _) q) :=
  Bundle.injective_Hpull_zsmul_pi E hn L.bundle q

private lemma descends_pi {ι : Type} [Finite ι] (E : ι → Curve)
    (F : Type) [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (L : Line (pi fun i => (E i).X F)) :
    Descends n L := by
  let := Fintype.ofFinite ι
  intro s
  exact BDescends.line ((shifts_pi E hn).descends (detect_pi F E) hn (fibers_pi E F hn)
    (fun _ => theta_descends E F (fun _ => detect_curve _ _) (detect_pi F E) hn) L.bundle)

theorem Curve.deckFacts_pi {ι : Type} [Finite ι] (E : ι → Curve)
    (F : Type) [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F] :
    DeckFacts (Space.pi fun i => (E i).X F) (Nat.card ι) :=
  deckFacts (detect_pi F E) (fibers_pi E F) (descends_pi E F)

theorem Curve.deckFacts (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    DeckFacts (E.X F) 1 :=
  UnaryAux.deckFacts (detect_curve E F) (fibers_curve E F) (fun hn =>
    Descends.of_retract (descends_pi (fun _ : Unit => E) F hn) (Hom.pi fun _ => 𝟙 _) (proj _ ())
      rfl rfl rfl)

end OAI.NumberTheory.BSD.RADCOM
