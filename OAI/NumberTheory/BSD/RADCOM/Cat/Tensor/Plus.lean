/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Defs

/-! Distributivity of tensor over biproducts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]
  {X Y Z : C.Ob} {f g : C.Arr}
  {U V W : C.Cut}

section
variable (X Y Z : C.Ob)

@[simp, wt] theorem src_plusMul : (plusMul X Y Z).src = (X ⊞ Y) * Z := by simp [plusMul]
@[simp, wt] theorem tgt_plusMul : (plusMul X Y Z).tgt = X * Z ⊞ Y * Z := by simp [plusMul]

theorem plusMul_on : plusMul X Y Z :ₒ (X ⊞ Y) * Z ⟶ X * Z ⊞ Y * Z := by wt

@[simp] theorem fst_plusMul :
    (X * Z).fst (Y * Z) ⊚ plusMul X Y Z = X.fst Y * Z.id := by
  rwₒ [plusMul, fst_comp_pair]

@[simp] theorem snd_plusMul :
    (X * Z).snd (Y * Z) ⊚ plusMul X Y Z = X.snd Y * Z.id := by
  rwₒ [plusMul, snd_comp_pair]

@[simp] theorem plusMul_inl :
    plusMul X Y Z ⊚ X.inl Y * Z.id = (X * Z).inl (Y * Z) := by
  rwₒ [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inl, snd_inl, zero_mul_arr, ← id_mul, pair_zero_right]
  simp

@[simp] theorem plusMul_inr :
    plusMul X Y Z ⊚ X.inr Y * Z.id = (X * Z).inr (Y * Z) := by
  rwₒ [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inr, snd_inr, zero_mul_arr, ← id_mul, pair_zero_left]
  simp

end

section
variable (Z X Y : C.Ob)

@[simp, wt] theorem src_mulPlus : (mulPlus Z X Y).src = Z * (X ⊞ Y) := by simp [mulPlus]
@[simp, wt] theorem tgt_mulPlus : (mulPlus Z X Y).tgt = Z * X ⊞ Z * Y := by simp [mulPlus]

theorem mulPlus_on : mulPlus Z X Y :ₒ Z * (X ⊞ Y) ⟶ Z * X ⊞ Z * Y := by wt

@[simp] theorem fst_mulPlus :
    (Z * X).fst (Z * Y) ⊚ mulPlus Z X Y = Z.id * X.fst Y := by
  rwₒ [mulPlus, fst_comp_pair]

@[simp] theorem snd_mulPlus :
    (Z * X).snd (Z * Y) ⊚ mulPlus Z X Y = Z.id * X.snd Y := by
  rwₒ [mulPlus, snd_comp_pair]

@[simp] theorem mulPlus_inl :
    mulPlus Z X Y ⊚ Z.id * X.inl Y = (Z * X).inl (Z * Y) := by
  rwₒ [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inl, snd_inl, mul_zero_arr, ← id_mul, pair_zero_right]
  simp

@[simp] theorem mulPlus_inr :
    mulPlus Z X Y ⊚ Z.id * X.inr Y = (Z * X).inr (Z * Y) := by
  rwₒ [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inr, snd_inr, mul_zero_arr, ← id_mul, pair_zero_left]
  simp

end

section
variable (X Y Z : C.Ob)

theorem plusMul_copair :
    plusMul X Y Z ⊚ (X.inl Y * Z.id).copair (X.inr Y * Z.id) =
      (X * Z ⊞ Y * Z).id := by
  rwₒ [comp_copair, plusMul_inl, plusMul_inr, copair_inl_inr]

theorem copair_plusMul :
    (X.inl Y * Z.id).copair (X.inr Y * Z.id) ⊚ plusMul X Y Z =
      ((X ⊞ Y) * Z).id := by
  rwₒ [plusMul, copair_pair, ← comp_mul_id, ← comp_mul_id,
       ← add_mul_arr, inl_fst_add_inr_snd, ← id_mul]

@[simp] theorem mono_plusMul : (plusMul X Y Z).Mono :=
  mono_of_left_inv ((copair_plusMul ..).trans (by rw [src_plusMul]))

@[simp] theorem epi_plusMul : (plusMul X Y Z).Epi :=
  epi_of_right_inv ((plusMul_copair ..).trans (by rw [tgt_plusMul]))

@[simp, wt] theorem iso_plusMul : (plusMul X Y Z).Iso :=
  ⟨mono_plusMul .., epi_plusMul ..⟩

end

section
variable (Z X Y : C.Ob)

theorem mulPlus_copair :
    mulPlus Z X Y ⊚ (Z.id * X.inl Y).copair (Z.id * X.inr Y) =
      (Z * X ⊞ Z * Y).id := by
  rwₒ [comp_copair, mulPlus_inl, mulPlus_inr, copair_inl_inr]

theorem copair_mulPlus :
    (Z.id * X.inl Y).copair (Z.id * X.inr Y) ⊚ mulPlus Z X Y =
      (Z * (X ⊞ Y)).id := by
  rwₒ [mulPlus, copair_pair, ← id_mul_comp, ← id_mul_comp,
       ← mul_add_arr, inl_fst_add_inr_snd, ← id_mul]

@[simp] theorem mono_mulPlus : (mulPlus Z X Y).Mono :=
  mono_of_left_inv ((copair_mulPlus ..).trans (by rw [src_mulPlus]))

@[simp] theorem epi_mulPlus : (mulPlus Z X Y).Epi :=
  epi_of_right_inv ((mulPlus_copair ..).trans (by rw [tgt_mulPlus]))

@[simp, wt] theorem iso_mulPlus : (mulPlus Z X Y).Iso :=
  ⟨mono_mulPlus .., epi_mulPlus ..⟩

theorem inv_mulPlus :
    (mulPlus Z X Y).inv = (Z.id * X.inl Y).copair (Z.id * X.inr Y) :=
  (iso_mulPlus ..).inv_eq_of_right (by wt) (by rw [mulPlus_copair, tgt_mulPlus])

end

theorem plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    plusMul X Y Z ⊚ (f.pair g) * h = (f * h).pair (g * h) := by
  rwₒ [plusMul, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pair, snd_comp_pair, id_comp]

theorem copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (f * h).copair (g * h) ⊚ plusMul X Y Z := by
  rwₒ [plusMul, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← add_mul_arr, ← nf, ← ng]
  rfl

theorem plusMul_nat (f g h : C.Arr) :
    plusMul f.tgt g.tgt h.tgt ⊚ (f ⊞ g) * h =
      (f * h ⊞ g * h) ⊚ plusMul f.src g.src h.src := by
  rwₒ [plus_eq_pair f g, plusMul_pair, plusMul, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]

theorem mulPlus_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    mulPlus Z X Y ⊚ h * (f.pair g) = (h * f).pair (h * g) := by
  rwₒ [mulPlus, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pair, snd_comp_pair, id_comp]

theorem mul_copair (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    h * (f.copair g) = (h * f).copair (h * g) ⊚ mulPlus Z X Y := by
  rwₒ [mulPlus, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← mul_add_arr, ← nf, ← ng]
  rfl

theorem mulPlus_nat (h f g : C.Arr) :
    mulPlus h.tgt f.tgt g.tgt ⊚ h * (f ⊞ g) =
      (h * f ⊞ h * g) ⊚ mulPlus h.src f.src g.src := by
  rwₒ [plus_eq_pair f g, mulPlus_pair, mulPlus, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]

theorem plusMul_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : f :ₒ X ⟶ X') (ng : g :ₒ Y ⟶ Y') (nh : h :ₒ Z ⟶ Z') :
    plusMul X' Y' Z' ⊚ (f ⊞ g) * h =
      (f * h ⊞ g * h) ⊚ plusMul X Y Z := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, plusMul_nat, nf.src, ng.src, nh.src]

theorem mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : f :ₒ X ⟶ X') (ng : g :ₒ Y ⟶ Y') (nh : h :ₒ Z ⟶ Z') :
    mulPlus Z' X' Y' ⊚ h * (f ⊞ g) =
      (h * f ⊞ h * g) ⊚ mulPlus Z X Y := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, mulPlus_nat, nf.src, ng.src, nh.src]

theorem im_copair_mul (t : f.tgt = g.tgt) (h : C.Arr) :
    ((f.copair g) * h).im = (f * h).im ⊔ (g * h).im := by
  rwₒ [copair_mul rfl rfl rfl t, (epi_plusMul ..).im_comp, im_copair]

theorem map_plusMul_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (plusMul X Y Z).map ((X.box Y U V) * W) =
      (X * Z).box (Y * Z) (U * W) (V * W) := by
  rw [box, sup_mul_cut, map_sup,
      ← map_mul_id hu hw,
      ← map_mul_id hv hw,
      ← map_comp, ← map_comp, plusMul_inl, plusMul_inr]
  rfl

theorem im_mul_copair (t : f.tgt = g.tgt) (h : C.Arr) :
    (h * (f.copair g)).im = (h * f).im ⊔ (h * g).im := by
  rwₒ [mul_copair rfl rfl rfl t, (epi_mulPlus ..).im_comp, im_copair]

theorem ker_mul_pair (s : f.src = g.src) (h : C.Arr) :
    (h * (f.pair g)).ker = (h * f).ker ⊓ (h * g).ker := by
  rwₒ [← (mono_mulPlus h.tgt f.tgt g.tgt).ker_comp,
       mulPlus_pair, ker_pair]

@[simp] theorem one_mulPlus (X Y : C.Ob) :
    mulPlus 1 X Y = (X ⊞ Y).id := by simp [mulPlus,id_one]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
