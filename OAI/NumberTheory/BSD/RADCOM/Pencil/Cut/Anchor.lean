/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-!
# Rank tests on grids; anchor columns detect cut membership
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet HMat

variable {T : Tower} {C : Sheet} {F : Pen T C} {X : HMat ℕ → C.Cut}

/-- Separate midpoint concavity along the diagonal entries:
a scalar test for exactness of Lex modules, even on grids. -/
@[expose]
def DiagConcave (S : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Prop :=
  ∀ i ∈ S, ∀ u ∈ D, ∀ q : ℚ, 0 < q →
    f u + f (u + q • diagId {i} + q • diagId {i}) ≤
    2 * f (u + q • diagId {i})

section grid

variable {ℓ : C.LocLen} [ℓ.Strict]

lemma RawLex.rawEx_of_rank (h : F.RawLex) (hl : F.IsLocal ℓ)
    (he : DiagConcave F.supp F.dom (fun u => ℓ.obj (F.obj u))) :
    F.RawEx := { h with
  exists_ex hi := by
    obtain ⟨q,s,t,hq,hp,hi'⟩ := h.exists_lex hi
    refine ⟨q,s,t,hq,hp,?_⟩
    intro u hu
    have hv := h.step hu hi hq.le
    exact (hi' _ hu).ex_of_rank (hl hv) (hl (h.step hv hi hq.le)) (he _ hi _ hu _ hq)
}

variable [T.Laws] [Laws] [C.Reg] {D : Set (HMat ℕ)}

lemma RawLexCut.rawFlatCut_of_rank (hx : F.RawLexCut X) (hf : F.RawLex) (hl : F.IsLocal ℓ)
    (he : DiagConcave F.supp F.dom (fun u => ℓ (X u))) :
    F.RawFlatCut X := by
  apply (hf.rawFlatCut_iff hx.toStable).mpr
  apply (hx.sub hf).rawEx_of_rank (hl.sub X)
  intro i hi u hu q hq
  have hv := hf.step hu hi hq.le
  dsimp only
  rw [hl.rank_sub hx.toStable hu, hl.rank_sub hx.toStable hv,
    hl.rank_sub hx.toStable (hf.step hv hi hq.le)]
  exact he i hi u hu q hq

lemma LexCut.flatCut_of_grid_rank (hx : F.LexCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hg : Grid F.supp D) (hd : hull F.supp D = F.dom)
    (he : DiagConcave F.supp D (fun u => ℓ (X u))) :
    F.FlatCut X := by
  have hD : D ⊆ F.dom := hd ▸ hg.subset_hull
  exact hx.flatCut_of_grid hf hg hd (((hx.over hD).rawLexCut hg).rawFlatCut_of_rank
    (hf.rawLex.over hD hg) (hl.over hD) he)

end grid

/-! ## Covers -/

variable {S : Finset ℕ} {q : ℚ} {u v d : HMat ℕ} {ι : Type} {c : ι → T.A}

variable [C.Reg] [T.BasicLaws]

lemma GenCover.generate [Fintype ι] (hc : GenCover T S q d c) (hx : F.FlatCut X)
    (hf : F.Lex) (hs : S ⊆ F.supp)
    (hr : u - q • diagId S ∈ F.dom) (he : v-u = d) :
    ∀ y ∈ X v, ∃ x : ι → C.El, (∀ i, x i ∈ X u) ∧
      ∑ i, F.map u v (c i) (x i) = y := by
  subst d
  have hu := hf.toDomain.grid.of_reserve hs hc.pos.le hr
  have hv : v ∈ F.dom := hf.upper hu
    (by simpa using (hc.width.mono hs).add (hf.width hu)) (sub_nonneg.mp hc.nonneg)
  rw [← hx.im_incl hv]
  intro y hy
  rw [Arr.mem_im, src_incl] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨x,_,rfl⟩ := hc.surj (hx.sub hf) hs hr rfl z hz
  refine ⟨(fun i => F.incl X u (x i)), fun i => ?_, ?_⟩
  · rw [← hx.im_incl hu]
    exact Arr.apply_mem_im ..
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hx.incl.natural_apply hu hv (hc.mem i) _

end OAI.NumberTheory.BSD.RADCOM.Pen
