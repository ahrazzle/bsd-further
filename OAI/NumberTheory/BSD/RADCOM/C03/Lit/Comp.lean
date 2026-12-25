/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Composition instances for Zonal and Coords; criteria for preservation

* For `F.Zonal`, given `F.Here`, it suffices to check zonal projectors'
  images on tapes.
* Thus between Coords systems, preservation of line twists implies
  `F.Zonal`; preservation of literal data gives `F.Coords`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
variable {U W V : Coh}

namespace Map

section
variable [U.Zonal] [W.Zonal] [V.Zonal]
variable (F : W.Map V) {r : RP}

open OAI.NumberTheory.BSD.RADCOM.Sheet in
lemma zonal_of_tape [F.Here] (H : ∀ {r : RP} (S : Zone r) {h : ℝ}, 0 ≤ h →
    F.c.cut (W.project S ((W.place r).tape h)).im = (V.project S ((V.place r).tape h)).im) :
    F.Zonal where
  pr {r} S {A} a := by
    obtain ⟨h,k⟩ := a
    have wa := ((W.place r).killed_tape k.nonneg).isLocal
    have va := ((V.place r).killed_tape k.nonneg).isLocal
    let f := F.c.arr (W.project S ((W.place r).tape h))
    let q := V.project S ((V.place r).tape h)
    have on' := F.c.arr_on (W.project_on S ((W.place r).tape h))
    rw [(F.place r).tape] at on'
    have im : f.im = q.im := by
      unfold f q
      rw [← F.c.cut_imT]
      exact H S k.nonneg
    have idem : f ⊚ f = f := by
      unfold f
      rwₒ [← F.c.arr_compT, W.project_idem wa S]
    have eq : f = q := by
      -- The two commuting projections fix their common image pointwise.
      have pf : f.Proj ((V.place r).tape h) := ⟨on', idem⟩
      have pq : q.Proj ((V.place r).tape h) := ⟨V.project_on S _, V.project_idem va S⟩
      exact ((pq.comp_eq_iff pf.tgt).mpr im.le).symm.trans
        ((V.project_natural S va va on').trans ((pf.comp_eq_iff pq.tgt).mpr im.ge))
    unfold f q at eq
    rwₒ [W.project_via_tape S k, V.project_via_tape S ((F.place r).killed_iff.mpr k),
      F.c.arr_mul, F.c.arr_idT, eq]

end

variable [U.Coords] [W.Coords] [V.Coords] (F : W.Map V)

lemma zonal_of_line [F.Here]
    (H : ∀ d, F.c.ob (W.lit.line d) = V.lit.line d) :
    F.Zonal := by
  apply F.zonal_of_tape
  intro r S h p
  rw [W.lit_agrees.project S p, V.lit_agrees.project S p, F.cut_bandCut,
    (F.place r).line, F.c.ob_one, H]
  · rw [← (W.place r).zero]
    exact (W.place r).mono (neg_nonpos.mpr p)
  · rw [← W.lit.line_zero]
    exact W.lit.monotone (by simp) (by simp) (smul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) (Zone.bill_nonneg _))

lemma linear_of_lit (h : F.PreservesLit W.lit V.lit) : F.Linear KB := by
  apply linear_of_g
  apply F.g.linear_iff_unit_strict.mpr
  intro x
  rw [← W.lit_scalar, ← V.lit_scalar]
  exact h.map (Mold.Mat.global_num.mpr ⟨Budget.based_const x, 0, Budget.pays_const x⟩)

lemma coords_of_lit [F.Here] (h : F.PreservesLit W.lit V.lit) : F.Coords where
  toZonal := F.zonal_of_line (fun _ => h.line (by simp))
  toLinear := F.linear_of_lit h
  lit := h

end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
