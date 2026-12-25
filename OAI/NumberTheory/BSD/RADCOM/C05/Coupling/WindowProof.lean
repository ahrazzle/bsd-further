/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Window
import OAI.NumberTheory.BSD.RADCOM.HMat.Countable
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Folner

/-! Averaging windows in the additive group of grades. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Filter Topology
open scoped Classical

open OAI.NumberTheory.BSD.RADCOM.Folner

variable (a : PairData)

public theorem windows
    : ∃ w : ℕ → a.Window, ∀ H, a.grade H → Tendsto (fun n => (w n).loss H) atTop (𝓝 0) := by
  have ct : Set.Countable {H | a.grade H} := (HMat.countable_entriesIn qRat).mono fun _ h => h.2
  obtain ⟨f, hf⟩ := ct.exists_eq_range ⟨_, (a.frame.markClosed ∅).zero⟩
  have ok (n) : a.grade (f n) := show f n ∈ {H | a.grade H} from hf ▸ Set.mem_range_self _
  let dirs (n : ℕ) (i : Fin n) := f i
  choose m small using fun n => slow_cube (dirs n) 1
    (lt_add_of_pos_right 1 (show 0 < 1 / (n + 1 : ℝ) by positivity))
  let w (n : ℕ) : a.Window := {
    F := cube (dirs n) (m n)
    ne := cube_nonempty ..
    valid := by
      intro H h
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
      exact (Kinds.Valid.sum fun _ _ => (a.mono_L.valid (ok _)).nsmul _).axes
  }
  refine ⟨w, fun H h => ?_⟩
  obtain ⟨k, rfl⟩ := (hf ▸ h : H ∈ Set.range f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · exact .of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (w n).pos.le
  · filter_upwards [eventually_gt_atTop k] with n hn
    let edge := (w n).F.filter fun y => y + f k ∉ (w n).F
    have hcard : edge.card + (w n).F.card ≤ (cube (dirs n) (m n + 1)).card := by
      rw [← Finset.card_sdiff_add_card_eq_card (cube_mono (Nat.le_succ (m n)))]
      refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (· + f k) ?_
        (add_left_injective _).injOn) _
      intro y hy
      obtain ⟨inside, outside⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨cube_add (δ := dirs n) inside ⟨k, hn⟩
        (Nat.lt_succ_self _), outside⟩
    have h := (Nat.cast_le.mpr hcard).trans_lt (small n)
    rw [Nat.cast_add, add_mul, one_mul, add_comm] at h
    rw [Window.loss, Window.scale, ← div_eq_mul_inv, div_le_iff₀
      (by exact_mod_cast (w n).ne.card_pos)]
    exact (lt_of_add_lt_add_left h).le

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
