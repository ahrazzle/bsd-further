/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Transfer

/-!
# Acting on one slot of a scored price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

open scoped Kronecker

variable {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]

namespace Price

variable (P : Price E C)

-- Spectator can have finite support not dense; expand
lemma sc_pad {V : View E Z} (hv : V.Separates) (u : V.Space → ℝ)
    (W : View E X) (s : X → ℝ)
    (T : Z × X → K) {U : V.Space × X → K}
    (eqn : ∀ z x, U (V.encode z, x) = T (z, x))
    (off : ∀ z ∉ Set.range V.encode, ∀ x, U (z, x) = 0) :
    P.score (V.prod W) (pairScore (u ∘ V.encode) s) T =
    P.score (V.layout.view.prod W) (pairScore u s) U := by
  refine P.sc_embed (fun i => (V.encode i.1, i.2)) ?_
    (by simp) (fun _ _ => rfl) (fun _ => (eqn ..).symm) ?_
  · exact fun _ _ e => Prod.ext (hv.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · rintro ⟨z, x⟩ h
    obtain ⟨z, rfl⟩ : z ∈ Set.range V.encode := by_contra fun n => h (off _ n _)
    exact ⟨(z, x), rfl⟩

lemma sc_slot {V : View E Z} (hv : V.Separates) {u} (hu : V.Score u)
    {L : Layout E X} {M : Layout E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : L.view.Score s) (ht : M.view.Score t)
    {A : Matrix Y X K} (h : IsLocal L M A) {T : Z × X → K} {U : Z × Y → K}
    (eqn : ∀ z y, U (z, y) = mv A (fun x => T (z, x)) y) :
    P.score (V.prod M.view) (pairScore u t) U ≤
      P.score (V.prod L.view) (pairScore u s) T + C.columnToll s t A := by
  obtain ⟨w, hw, rfl⟩ := hu.extend_layout
  let I : Matrix V.Space V.Space K := 1
  let F (i : V.Space × X) := V.expand (fun z => T (z, i.2)) i.1
  have in_ok (z x) : F (V.encode z, x) = T (z, x) := hv.expand_encode ..
  have in_off (z) (hz : z ∉ Set.range V.encode) (x) : F (z, x) = 0 := V.expand_of_notMem _ hz
  rw [P.sc_pad hv _ _ _ T in_ok in_off,
    P.sc_pad hv _ _ _ U (U := mv (I ⊗ₖ A) F)]
  · refine (P.sc_mv (L := V.layout.prod L) (M := V.layout.prod M)
      (s := pairScore w s) (t := pairScore w t) (hw.prod hs) (hw.prod ht)
      ((IsLocal.one V.layout).kron h) F).trans (add_le_add le_rfl ?_)
    rw [C.toll_kron]; exact add_le_of_nonpos_left (C.toll_one _)
  · intro z y; rw [eqn, mv_kron]; simp [I, in_ok]
  · intro z hz y; rw [mv_kron]; simp [I, in_off z hz, ← Pi.zero_def, mv_zero]

end Price

end OAI.NumberTheory.HeckeWeil.T
