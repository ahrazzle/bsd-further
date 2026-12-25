/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Zonal projection and parts of cuts

On local objects `A`, `W.part S A` decomposes cuts distributively.
Use at `W : Coh` with `[W.Zonal]`. No density required.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Ob Arr Cut

variable (W : Coh) [W.Zonal] {r : RP} (S T : Zone r)
  {A B : W.C.Ob} {U V : W.C.Cut} {f : W.C.Arr}

attribute [wt] project_src project_tgt

lemma project_add_compl (a : (W.place r).Local A) :
    W.project S A + W.project Sᶜ A = A.id := by
  rw [← W.project_sup a disjoint_compl_right, sup_compl_eq_top, W.project_top a]

lemma project_annihilate {S T : Zone r} (a : (W.place r).Local A) (d : Disjoint S T) :
    W.project S A ⊚ W.project T A = A.zero A := by
  rw [← W.project_inf a, d.eq_bot, W.project_bot a]

lemma ker_project (a : (W.place r).Local A) :
    (W.project S A).ker = (W.project Sᶜ A).im := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hx, hz⟩ := mem_ker.mp hx
    rw [project_src] at hx
    have e := congr_apply (W.project_add_compl S a) x
    rw [add_apply ((W.project_on S A).par (W.project_on Sᶜ A)), hz, zero_add, id_apply hx] at e
    exact e ▸ (W.project Sᶜ A).apply_mem_im x
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_im.mp hx
    refine mem_ker.mpr ⟨by simpa using (W.project Sᶜ A).apply_mem y, ?_⟩
    exact congr_apply (W.project_annihilate a (disjoint_compl_right (a := S))) y

/-! ## Basic properties in cut argument -/

@[wt] lemma part_le_full (A : W.C.Ob) (U) : W.part S A U ≤ A.full := by unfold part; wt

lemma part_full (A : W.C.Ob) :
    W.part S A A.full = (W.project S A).im := by rw [Arr.im, project_src, part]

lemma part_mono (A : W.C.Ob) (h : U ≤ V) : W.part S A U ≤ W.part S A V :=
  map_mono _ h

@[simp] lemma part_bot (A : W.C.Ob) : W.part S A ⊥ = ⊥ := by simp [part]

lemma part_le (a : (W.place r).Local A) (U) : W.part S A U ≤ U := by
  unfold part
  rw [← map_inf_src, project_src, ← im_incl_inf, Arr.im, ← map_comp,
    W.project_natural S (a.sub U) a (A.incl_on U), map_comp]
  exact incl_map_le ..

lemma part_eq_inf (a : (W.place r).Local A) (U) :
    W.part S A U = U ⊓ (W.project S A).im := by
  have := W.part_le S a U
  unfold part at *
  refine le_antisymm (le_inf this (map_le_im ..)) ?_
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_im.mp hx.2
  exact mem_map.mpr ⟨_, hx.1, congr_apply (W.project_idem a S) y⟩

lemma part_inf (a : (W.place r).Local A) (U V) :
    W.part S A (U ⊓ V) = W.part S A U ⊓ W.part S A V := by
  simp only [W.part_eq_inf S a]
  ac_rfl

lemma part_sup (A : W.C.Ob) (U V) :
    W.part S A (U ⊔ V) = W.part S A U ⊔ W.part S A V :=
  map_sup ..

lemma inf_part (a : (W.place r).Local A) (U V) :
    U ⊓ W.part S A V = W.part S A (U ⊓ V) := by
  simp only [W.part_eq_inf S a, inf_assoc]

lemma part_inf_left (a : (W.place r).Local A) (U V) :
    W.part S A U ⊓ V = W.part S A (U ⊓ V) := by
  rw [inf_comm, W.inf_part S a, inf_comm]

lemma part_eq_self (a : (W.place r).Local A) :
    W.part S A U = U ↔ U ≤ (W.project S A).im := by
  rw [W.part_eq_inf S a, inf_eq_left]

lemma part_le_iff (a : (W.place r).Local A) :
    W.part S A U ≤ V ↔ W.part S A U ≤ W.part S A V := by
  simp only [W.part_eq_inf S a, le_inf_iff, and_iff_left inf_le_right]

/-! ## Zone argument -/

lemma part_part (a : (W.place r).Local A) (U) :
    W.part S A (W.part T A U) = W.part (S ⊓ T) A U := by
  unfold part
  rw [W.project_inf a, map_comp]

lemma part_idem (a : (W.place r).Local A) (U) :
    W.part S A (W.part S A U) = W.part S A U := by
  rw [W.part_part S S a, inf_idem]

lemma part_zone_inf (a : (W.place r).Local A) (U) :
    W.part (S ⊓ T) A U = W.part S A U ⊓ W.part T A U := by
  rw [← W.part_part S T a, W.part_inf_left S a,
    inf_of_le_right (W.part_le T a U)]

lemma part_zone_mono {S T : Zone r} (a : (W.place r).Local A) (h : S ≤ T) (U) :
    W.part S A U ≤ W.part T A U :=
  inf_eq_left.mp (by rw [← W.part_zone_inf S T a, inf_of_le_left h])

lemma part_zone_bot (a : (W.place r).Local A) (U) : W.part (⊥ : Zone r) A U = ⊥ := by
  simp [part, W.project_bot a]

lemma part_zone_top_eq (a : (W.place r).Local A) (U) :
    W.part (⊤ : Zone r) A U = U ⊓ A.full := by
  rw [part, W.project_top a, map_id]

lemma part_zone_top (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.part (⊤ : Zone r) A U = U := by
  rw [W.part_zone_top_eq a, inf_of_le_left u]

lemma part_inter (a : (W.place r).Local A) (U V) :
    W.part S A U ⊓ W.part T A V = W.part (S ⊓ T) A (U ⊓ V) := by
  rw [W.part_inf_left S a, W.inf_part T a, W.part_part S T a]

lemma part_disjoint {S T : Zone r} (a : (W.place r).Local A) (d : Disjoint S T) (U V) :
    Disjoint (W.part S A U) (W.part T A V) :=
  disjoint_iff.mpr (by rw [W.part_inter S T a, d.eq_bot, W.part_zone_bot a])

lemma part_zone_sup (a : (W.place r).Local A) (U) :
    W.part (S ⊔ T) A U = W.part S A U ⊔ W.part T A U := by
  refine le_antisymm ?_ (sup_le (W.part_zone_mono a le_sup_left _)
    (W.part_zone_mono a le_sup_right _))
  refine le_trans ?_ (sup_le_sup_left (W.part_zone_mono a (sdiff_le (a := T) (b := S)) U) _)
  have d : Disjoint S (T \ S) := disjoint_sdiff_self_right
  rw [← sup_sdiff_self S T]
  unfold part
  rw [W.project_sup a d]
  apply map_le_iff.mpr
  intro x hx
  rw [add_apply ((W.project_on S A).par (W.project_on (T \ S) A))]
  exact add_mem_sup (mem_map_of_mem _ hx) (mem_map_of_mem _ hx)

lemma part_zone_finset_sup {ι : Type*} (a : (W.place r).Local A)
    (s : Finset ι) (f : ι → Zone r) (U) :
    W.part (s.sup f) A U = s.sup (fun i => W.part (f i) A U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.part_zone_bot a]
  | insert _ _ _ ih => simp [W.part_zone_sup _ _ a, ih]

lemma part_compl (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.part S A U ⊔ W.part Sᶜ A U = U := by
  rw [← W.part_zone_sup S _ a, sup_compl_eq_top, W.part_zone_top a u]

lemma sup_part_sector (F : NF) (a : (W.place r).Local A) (u : U ≤ A.full) :
    Finset.univ.sup (fun s : Sector F r => W.part s.zone A U) = U := by
  rw [← W.part_zone_finset_sup a, AV.sup_zone, W.part_zone_top a u]

/-! ## Functoriality -/

lemma part_map (a : (W.place r).Local A) (b : (W.place r).Local B)
    (hf : f :ₒ A ⟶ B) (U) :
    W.part S B (f.map U) = f.map (W.part S A U) := by
  unfold part
  rw [← map_comp, W.project_natural S a b hf, map_comp]

lemma project_plus (a : (W.place r).Local A) (b : (W.place r).Local B) :
    W.project S (A ⊞ B) = W.project S A ⊞ W.project S B := by
  apply tgt_plus_ext (W.project_tgt S _) (by simp)
  · rw [fst_plus (W.project_tgt S A) (W.project_tgt S B), project_src, project_src,
      W.project_natural S (a.plus b) a (show A.fst B :ₒ _ ⟶ _ from by wt)]
  · rw [snd_plus (W.project_tgt S A) (W.project_tgt S B), project_src, project_src,
      W.project_natural S (a.plus b) b (show A.snd B :ₒ _ ⟶ _ from by wt)]

lemma part_mul_left (a : (W.place r).Local A) (u : U ≤ A.full) (v : V ≤ B.full) :
    W.part S (A * B) (U * V) = W.part S A U * V := by
  unfold part
  rwₒ [W.project_left S a, map_mul_id]

lemma part_mul_right (b : (W.place r).Local B) (u : U ≤ A.full) (v : V ≤ B.full) :
    W.part S (A * B) (U * V) = U * W.part S B V := by
  unfold part
  rwₒ [W.project_right S b, map_id_mul]

lemma project_mul_project (a : (W.place r).Local A) (b : (W.place r).Local B) :
    W.project S A * W.project T B = W.project (S ⊓ T) (A * B) := by
  rwₒ [W.project_inf (a.mul_right B), W.project_left S a, W.project_right T b,
       ← comp_mul_comp, comp_id, id_comp]

lemma arr_ext_sector {g : W.C.Arr} (F : NF) (a : (W.place r).Local A)
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ B)
    (h : ∀ s : Sector F r, f ⊚ W.project s.zone A = g ⊚ W.project s.zone A) :
    f = g := by
  have : A.full ≤ (f - g).ker := by
    rw [← W.sup_part_sector F a le_rfl]
    refine Finset.sup_le fun s _ => ?_
    unfold part
    apply map_le_iff.mpr
    intro x _
    refine mem_ker.mpr ⟨by wt, ?_⟩
    rw [sub_apply (hf.par hg), sub_eq_zero]
    exact congr_apply (h s) x
  apply ext_mem (hf.par hg)
  intro x hx
  rw [hf.src] at hx
  have e := (mem_ker.mp (this hx)).2
  rwa [sub_apply (hf.par hg), sub_eq_zero] at e

end OAI.NumberTheory.BSD.RADCOM.Coh
