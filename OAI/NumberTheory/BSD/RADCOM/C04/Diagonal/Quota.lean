/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Quota excess lemmas

With primal kernel orientation the excess is an upper call on the
slope variable.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y D : W.G.Cut} {T : ℝ}

theorem excess_le_iff (hx : W.Reg A X) {c} :
    excess A T X ≤ c ↔ ∀ D, W.Reg A D → X ≤ D →
      W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ c := by
  rw [excess, hx.call_post_le_iff]
  refine forall_congr' fun D => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  suffices (W.D A).score T D - (W.D A).score T X =
      W.qdeg A X - W.qdeg A D - T * (len D - len X) by rw [this]
  change W.deg A D - T * len D - (W.deg A X - T * len X) = _
  unfold Coh.qdeg; ring

theorem excess_ker_le (ha : W.Bundle A) (hb : W.Bundle B) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (t : ℝ) :
    excess A t (W.η.arr f).ker ≤ (W.slope B).call t := by
  refine (excess_le_iff (ha.reg_ker hf.src)).mpr ?_
  intro D hd hle
  rw [hb.slope_call]
  refine le_trans ?_ (hb.fullOn.score_le_H t (hd.map hb hf))
  have h := W.map_supermod hf hd hb.reg_bot
  rw [hb.deg_bot, add_zero, Arr.comap_bot, inf_of_le_right hle, bot_sup_eq] at h
  have e := (W.η.arr f).len_map_add (U := D) (by simpa [hf.src] using hd.le)
  rw [inf_of_le_right hle] at e
  change _ ≤ W.deg B _ - t * len _
  unfold Coh.qdeg
  linear_combination h + t * e

theorem excess_tensor (hx : W.Reg A X) (hy : W.Reg B Y) (u v : ℝ) :
    excess (A*B) (u+v) ((W.η.ob A).qprod X (W.η.ob B) Y) ≤
      (W.η.ob B).codim Y * excess A u X + (W.η.ob A).codim X * excess B v Y := by
  have on := (W.proj_on A X).mul (W.proj_on B Y)
  have h := excess_ker_le (hx.bundle.mul hy.bundle)
    (hx.bundle_post.mul hy.bundle_post) on (u+v)
  rw [Coh.TensorCompat.mul hx.bundle_post hy.bundle_post, W.η.arr_mulT,
    hx.eta_proj, hy.eta_proj, Arr.ker_mul, Ob.ker_proj hx.le, Ob.ker_proj hy.le,
    Ob.src_proj, Ob.src_proj] at h
  refine h.trans ((SLaw.call_mul_le _ _ u v).trans_eq ?_)
  rw [hx.bundle_post.slope_mass, hy.bundle_post.slope_mass, hx.r_post, hy.r_post,
    mul_comm ((W.slope (W.post A X)).call u)]
  rfl

theorem le_excess (hx : W.Reg A X) (hd : W.Reg A D) (h : X ≤ D) (T : ℝ) :
    W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ excess A T X :=
  (excess_le_iff hx).mp le_rfl D hd h

theorem excess_nonneg (hx : W.Reg A X) (T : ℝ) : 0 ≤ excess A T X := by
  simpa using le_excess hx hx le_rfl T

theorem excess_anti (hx : W.Reg A X) {u v : ℝ} (huv : u ≤ v) :
    excess A v X ≤ excess A u X :=
  (excess_le_iff hx).mpr fun _ hd h =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right huv
      (sub_nonneg.mpr (len_mono h))) _).trans (le_excess hx hd h u)

theorem excess_full (ha : W.Bundle A) (T : ℝ) :
    excess A T (W.η.ob A).full = 0 := by
  refine le_antisymm ((excess_le_iff ha.reg_full).mpr ?_) (excess_nonneg ha.reg_full T)
  intro D hd h
  simp [hd.le.antisymm h]

/-- Bound the increment by testing only on an interval. -/
theorem excess_incr (hx : W.Reg A X) (hy : W.Reg A Y) (h : X ≤ Y) {c}
    (htest : ∀ D, W.Reg A D → X ≤ D → D ≤ Y →
      W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ c) :
    excess A T X - excess A T Y ≤ c := by
  refine sub_le_iff_le_add.mpr ((excess_le_iff hx).mpr ?_)
  intro D hd hl
  have h₁ := htest (Y ⊓ D) (hy.inf hd) (le_inf h hl) inf_le_left
  have h₂ := le_excess hy (hy.sup hd) le_sup_left T
  unfold Coh.qdeg at *
  linear_combination h₁ + h₂ + W.supermod hy hd + T * len_val Y D

theorem excess_inf (hx : W.Reg A X) (hy : W.Reg A Y) (T : ℝ) :
    excess A T (X ⊓ Y) ≤ excess A T X + excess A T Y := by
  refine sub_le_iff_le_add.mp (excess_incr (hx.inf hy) hy inf_le_right ?_)
  intro D hd hl hu
  have hc := le_excess hx (hx.sup hd) le_sup_left T
  have hi := W.supermod hx hd
  have hv := len_val X D
  have he : X ⊓ D = X ⊓ Y :=
    le_antisymm (inf_le_inf le_rfl hu) (le_inf inf_le_left hl)
  rw [he] at hi hv
  unfold Coh.qdeg at *
  linear_combination hc + hi + T * hv

theorem excess_comap (ha : W.Bundle A) (hy : W.Reg B Y)
    {f : W.C.Arr} (hf : f :ₒ A ⟶ B) (T : ℝ) :
    excess A T ((W.η.arr f).comap Y) ≤ excess B T Y := by
  refine (excess_le_iff (hy.comap ha hf)).mpr ?_
  intro D hd h
  have hc := le_excess hy (hy.sup (hd.map hy.bundle hf)) le_sup_left T
  have hi := W.map_supermod hf hd hy
  rw [inf_of_le_right h] at hi
  have hv := (W.η.arr f).gap_map (show D ≤ _ by simpa [hf.src] using hd.le) Y
  rw [gap_eq_sup, sup_comm, gap_eq, inf_of_le_right h] at hv
  unfold Coh.qdeg at *
  linear_combination hc + hi + T * hv

variable {E : Curve} {m : Move E} {c d : ℝ}

theorem Light.comap {Y : ℕ → W.G.Cut} (h : Light B c m Y)
    (ha : W.Bundle A) (hy : ∀ n, W.Reg B (Y n))
    {f : W.C.Arr} (hf : f :ₒ A ⟶ B) :
    Light A c m (fun n => (W.η.arr f).comap (Y n)) := by
  -- height nonnegative
  have nn n : 0 ≤ m.height n := by unfold Move.height; have := E.seed_pos; positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg (excess_nonneg ((hy n).comap ha hf) _) (nn n))
    (fun n => div_le_div_of_nonneg_right (excess_comap ha (hy n) hf _) (nn n))

theorem Light.tensor {X Y : ℕ → W.G.Cut}
    (h : Light A c m X) (k : Light B d m Y)
    (hx : ∀ n, W.Reg A (X n)) (hy : ∀ n, W.Reg B (Y n))
    (hreg : ∀ n, W.Reg (A*B) ((W.η.ob A).qprod (X n) (W.η.ob B) (Y n))) :
    Light (A*B) (c+d) m (fun n => (W.η.ob A).qprod (X n) (W.η.ob B) (Y n)) := by
  have nn n : 0 ≤ m.height n := by unfold Move.height; have := E.seed_pos; positivity
  unfold Light at *
  have hi := (h.const_mul (W.r B)).add (k.const_mul (W.r A))
  rw [mul_zero, mul_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => div_nonneg (excess_nonneg (hreg n) _) (nn n)) ?_
  intro n
  dsimp only
  rw [add_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right
    ((excess_tensor (hx n) (hy n) _ _).trans ?_) (nn n)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Y n).len_nonneg)
      (excess_nonneg (hx n) _))
    (mul_le_mul_of_nonneg_right (sub_le_self _ (X n).len_nonneg)
      (excess_nonneg (hy n) _))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
