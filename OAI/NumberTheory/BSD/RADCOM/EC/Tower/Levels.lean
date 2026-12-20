/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter

/-!
# Finite levels of the division tower

Lightweight package; see the bridge to ordinary geometry for identification
and more properties.
-/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.BSD.RADCOM.Tower

/-- At positive level `D`, `T.level D W` consists of sections represented by
the standard line of width `D^2 • W` (zero space if not standard). -/
class Levels (T : Tower) : Prop where
  level_le (D W) : T.level D W ≤ T.H W
  eventually_level {W s} : s ∈ T.H W → ∀ᶠ D in divFilter, s ∈ T.level D W
  finite_level (D W) : FiniteDimensional KB (T.level D W)
  mul_level {D W V s t} :
    s ∈ T.level D W → t ∈ T.level D V → s * t ∈ T.level D (W + V)
  level_zero {D} : 0 < D → T.level D 0 = 1
  level_mono {D D'} (hD' : 0 < D') (h : D ∣ D') (W) :
    T.level D W ≤ T.level D' W
  level_standard {D W s} :
    s ∈ T.level D W → s ≠ 0 → 0 < D ∧ ((D^2) • W).Standard True color

export Levels (level_le eventually_level finite_level mul_level level_zero level_mono level_standard)

variable {T : Tower} [T.Levels] {D : ℕ} {W : HMat ℕ} {s : T.A}

end OAI.NumberTheory.BSD.RADCOM.Tower
