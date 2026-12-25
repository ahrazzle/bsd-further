/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Fold
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open Sheet

/-- Resolution of identity. -/
structure Resolves {C : Sheet} (A : C.Ob) {ι : Type} [Fintype ι]
    (e : ι → C.Arr) : Prop where
  typed (j) : e j :ₒ A ⟶ A
  orth {j k} : j ≠ k → e j ⊚ e k = A.zero A
  sum : A.sumAll A e = A.id

lemma Resolves.idem {C : Sheet} {A : C.Ob} {ι : Type} [Fintype ι] {e : ι → C.Arr}
    (r : Resolves A e) (i : ι) : e i ⊚ e i = e i := by
  have hi := r.typed i
  calc
    _ = A.sumAll A e ⊚ e i := by
      rw [Ob.sumAll_comp _ hi, Ob.sumAll_eq_single i (hi.comp hi) (fun _ h => r.orth h)]
    _ = e i := by rw [r.sum, Arr.id_comp hi.tgt]

open Ob in
lemma Resolves.sum_prod {ι κ : Type} [Fintype ι] [Fintype κ]
    {C : Sheet} (A : C.Ob) (f : ι × κ → C.Arr) :
    A.sumAll A f = A.sumAll A (fun i => A.sumAll A (fun j => f (i, j))) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [sumAll_apply', Fintype.sum_prod_type, sumAll_apply]
  · simp_rw [sumAll_apply']
  · exact fun _ => ⟨rfl, rfl⟩

variable {W : Coh} [W.Zonal] {σ : Type}

abbrev red (W : Coh) [W.Zonal] := (W.place none).bred 2
abbrev redArr (W : Coh) [W.Zonal] := (W.place none).bredArr 2

/-- Resolution by blocks each belonging to a zone. -/
structure Blocks (W : Coh) [W.Zonal] (Z : σ → Zone none)
    (L : W.C.Ob) (ι : Type) [Fintype ι] where
  op : ι → W.C.Back.Arr
  parent : ι → σ
  resolves : Resolves (red W L) op
  sub (j) : (W.project (Z (parent j)) (red W L).front).back ⊚ op j = op j

/-- A fold appropriate to zone-indexed inputs and block outputs.
The same fold works for all widths and all block resolutions. -/
structure Fold.For (P : Fold W σ) (Z : σ → Zone none) : Prop
    extends P.Valid where
  support {ι : Type} [Fintype ι]
    {L A : W.C.Ob} (D : Blocks W Z L ι) (hL : W.Register L)
    {y : ι → Fl W} {a : ℝ}
    (hy : Family W A y) (hb : ∀ j, (y j).InCap (-1) 1) (hm : ∀ j, (y j).mean ≤ a) :
    ∃ F : Fl W, F.host = W.H (A*L) ∧ F.mean ≤ a ∧
      ∀ ⦃x : σ → Fl W⦄ ⦃T : W.C.Ob⦄ ⦃t : ℝ⦄ ⦃f : W.C.Back.Arr⦄,
        Good W A x → W.Affordable T t (W.H T).full →
        f :ₒ T.back ⟶ L.back →
        (∀ j, x (D.parent j) ≤ y j ∨ D.op j ⊚ redArr W f = (red W T).zero (red W L)) →
        ∀ s, (P A x).cut s * (W.Harr f).im ≤ F.cut (s - t)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
