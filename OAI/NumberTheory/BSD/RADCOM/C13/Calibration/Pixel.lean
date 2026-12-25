/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelService
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.CutGram
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Move
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Deficit
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Pixel comparison from Gram valuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Conservation Sheet Pen OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion
variable {T : Tower} {W : Coh} [W.Linear KB]

variable [T.Laws] [Laws] [Eul.GramTheory]
variable {Y : Tests T W.G} {F G : Pen T W.G}
variable {X X' l l' r r' : HMat ℕ → W.G.Cut} {b : HMat ℕ}
variable (y : Y.Good) (f : F.Fine) (p : Pixel F X l r)

include y f p

omit [Eul.GramTheory] in
/-- Subtracting the two quotient Grams cancels the common constraint. -/
theorem Pixel.gram_quot (b : HMat ℕ) :
    gram F Y X l r b =
      (F.quot (X ⊔ r)).gram Y Ob.rk b - (F.quot (X ⊔ l)).gram Y Ob.rk b := by
  rw [sup_comm X r, sup_comm X l,
    eq_sub_iff_add_eq.mpr (y.gram_quot_sup_inf f p.right p.flat p.right_meet b),
    eq_sub_iff_add_eq.mpr (y.gram_quot_sup_inf f p.left p.flat p.left_meet b)]
  rw [y.gram_quot f p.right, y.gram_quot f p.left,
    y.gram_quot f p.right_meet, y.gram_quot f p.left_meet]
  unfold gram layer cutGram
  abel

private theorem beneath (hb : b ∈ F.dom) : gram F Y X l r b ≤ layer F Y l r b := by
  rw [gram, sub_le_self_iff]
  exact sub_nonneg.mpr (y.gram_sub_mono f p.right_meet p.left_meet
    (fun _ h => inf_le_inf (p.le h) le_rfl) hb)

/--
Comparing two pixels in place differing only in constraint.
As the kernel increases, gram decreases.
-/
private theorem anti (p' : Pixel F X' l r) (hb : b ∈ F.dom) (hx : X b ≤ X' b)
    : gram F Y X' l r b ≤ gram F Y X l r b := by
  have h := p.flat.le_all p'.flat.toLexCut f.toDomain hb hx
  have i : Set.EqOn ((r ⊓ X') ⊓ (l ⊓ X)) (r ⊓ X) F.dom := by
    intro u hu
    simp only [Pi.inf_apply]
    rw [inf_inf_inf_comm, inf_eq_left.mpr (p.le hu), inf_eq_right.mpr (h _ hu)]
  have hi := p.right_meet.congr i.symm
  have hs := p'.right_meet.sup_of_inf p.left_meet f.lex hi
  have k :=
    y.gram_sub_mono f hs p'.left_meet
      (fun _ hu => sup_le (inf_le_inf (p.le hu) le_rfl) (inf_le_inf le_rfl (h _ hu))) hb
  have valuation := eq_sub_iff_add_eq.mpr (y.gram_sub_sup_inf f p'.right_meet p.left_meet hi b)
  rw [valuation] at k
  rw [gram, gram, sub_le_sub_iff_left]
  unfold layer
  rw [← cutGram_congr f y hi i b, le_sub_iff_add_le', ← add_sub_assoc]
  exact k

private theorem iso_compare
    (g : G.Fine) (p' : Pixel G X' l' r') (s : F.supp = G.supp) (hb : b ∈ F.dom ∩ G.dom)
    {a} (i : F.Iso G a) (x : (a b).map (X b) ≤ X' b) (el : (a b).map (l b) = l' b)
    (er : (a b).map (r b) = r' b)
    : gram G Y X' l' r' b ≤ gram F Y X l r b ∧ layer G Y l' r' b = layer F Y l r b := by
  let R := F.over (F.dom ∩ G.dom)
  have r₁ : R.dom ⊆ F.dom := Set.inter_subset_left
  have r₂ : R.dom ⊆ G.dom := Set.inter_subset_right
  have f' := f.over r₁ (f.inter (s.symm ▸ g.toDomain)) ⟨_, hb⟩
  have p₁ := p.over r₁
  have iso : R.IsoOn G a R.dom := IsoOn.over i R.dom G.dom
  have eq {k k'} (u : R.FlatCut k) (u' : G.FlatCut k') (h : (a b).map (k b) = k' b)
      : ∀ w ∈ R.dom, (a w).comap (k' w) = k w := by
    intro w hw
    refine (u'.comap_iso r₂ iso).eq_all u f'.toDomain hb ?_ hw
    rw [← h]
    exact (iso.isIso hb).mono.comap_map (by rw [(iso.on hb).src]; exact u.le hb)
  let Z w := (a w).comap (X' w)
  obtain ⟨p₂, h⟩ :=
    p'.comap (X := Z) f' g s r₂ iso y
      (fun _ _ => rfl)
      (eq p₁.left p'.left el) (eq p₁.right p'.right er)
  have xz : X b ≤ Z b :=
    (Arr.map_le_iff_le_comap (by rw [(iso.on hb).src]; exact p₁.flat.le hb)).mp x
  rw [← gram_over r₁ f f' y.toValid p, ← layer_over r₁ f f' y.toValid p.left p.right, ← (h b hb).1,
    ← (h b hb).2.1]
  exact ⟨anti y f' p₁ p₂ hb xz, rfl⟩

private theorem compare
    (g : G.Fine) (p' : Pixel G X' l' r')
    {S c D e} (k : Compare F X l r S G X' l' r' c D e) (hb : b ∈ D)
    : (gram G Y X' l' r' (b + c)).onSet F.supp ≤ S.rk • gram F Y X l r b
      ∧ (layer G Y l' r' (b + c)).onSet F.supp = S.rk • layer F Y l r b := by
  have sd : D ⊆ (F.tensR S).dom ∩ (G.slice F.supp c).dom := fun _ h =>
    ⟨(k.mem h).1, f.width (k.mem h).1, (k.mem h).2⟩
  have f' := f.tensR (Biexact.flat S)
  have g' := g.slice k.subset ⟨_, (sd hb).2⟩
  obtain ⟨i, eq⟩ := k.iso.extend f'.lex g'.lex sd k.cofinal
  obtain ⟨u, hu⟩ := p.tensR f S y
  obtain ⟨z, hz⟩ := p'.slice (c := c) g y k.subset
  rw [← (hu b (sd hb).1).1, ← (hu b (sd hb).1).2.1, ← (hz b (sd hb).2).1, ← (hz b (sd hb).2).2]
  apply iso_compare y f' u g' z rfl (sd hb) i
  · rw [eq hb]; exact k.cone hb
  · rw [eq hb]; exact k.left hb
  · rw [eq hb]; exact k.right hb

/-- Transfer a deficit bound from a pixel to the comparison layer. -/
theorem Pixel.compare_deficit
    {S c D e} (k : Compare F X l r S G X' l' r' c D e)
    (g : G.Fine) (p' : Pixel G X' l' r') (hb : b ∈ D)
    {i j : ℕ} (hi : i ∈ F.supp) (hj : j ∈ F.supp) {ε : ℝ} {q : ℍ}
    (h : deficit (gram F Y X l r b) i j q ≤ ε ^ 2 * (gram F Y X l r b).diagonal j) :
    deficit (gram G Y X' l' r' (b + c)) i j q ≤
      ε ^ 2 * (layer G Y l' r' (b + c)).diagonal j := by
  obtain ⟨g₀, l₀⟩ := compare y f p g p' k hb
  have u :=
    h.trans (mul_le_mul_of_nonneg_left (HMat.diagonal_mono (beneath y f p (k.mem hb).1) j)
      (sq_nonneg ε))
  rw [← deficit_onSet _ hi hj, ← diagonal_onSet _ hj, l₀]
  refine (deficit_mono g₀ i j q).trans ?_
  rw [deficit_smul, HMat.diagonal_smul, mul_left_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_left u S.rk_nonneg

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
