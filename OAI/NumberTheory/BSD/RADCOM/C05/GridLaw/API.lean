/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HMat
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Cloud observations API
-/

noncomputable section
open MeasureTheory Filter
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology

namespace OAI.NumberTheory.BSD.RADCOM.C05
public section

variable {l : Ultrafilter ℕ} {D : ℕ → Deck} {C : Cloud l D} {f g : View D}

namespace TailBound

theorem mono (hg : TailBound l g) (h : ∀ᶠ i in (l : Filter ℕ), ∀ a, |f i a| ≤ g i a)
    : TailBound l f := by
  intro ε he
  obtain ⟨R, hR⟩ := hg ε he
  use R
  filter_upwards [hR, h] with i hR h
  exact le_trans ((D i).avg_le fun a ↦
    max_le_max (sub_le_sub ((h a).trans (le_abs_self _)) le_rfl) le_rfl) hR

theorem add (h : TailBound l f) (h' : TailBound l g)
    : TailBound l (fun i a ↦ f i a + g i a) := by
  intro ε he
  obtain ⟨R, h⟩ := h _ (half_pos he)
  obtain ⟨S, h'⟩ := h' _ (half_pos he)
  use R + S
  filter_upwards [h, h'] with i h h'
  refine le_trans ?_ ((add_le_add h h').trans_eq (add_halves ε))
  rw [← Deck.avg_add]
  exact (D i).avg_le fun a ↦ by grind [abs_add_le (f i a) (g i a)]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → View D} (h : ∀ j ∈ s, TailBound l (F j))
    : TailBound l (fun i a ↦ ∑ j ∈ s, F j i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨0, by simpa using he.le⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)))

theorem const_mul (hf : TailBound l f) (c : ℝ) : TailBound l (fun i a ↦ c * f i a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  have ha : TailBound l (fun i a ↦ |f i a|) := by
    intro ε he
    simpa only [abs_abs] using hf ε he
  apply (sum (Finset.range n) (fun _ _ ↦ ha)).mono
  filter_upwards with i a
  rw [abs_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)

end TailBound

namespace GridLaw.Lift

variable {g : (i : ℕ) → (D i).α → HMat ℕ} {g' : C.Ω → HMat ℕ}

theorem good_comp (hg : Lift C g g') {f : HMat ℕ → ℝ} (hf : Pleasant f)
    : TailBound l (fun i a ↦ f (g i a)) := by
  obtain ⟨B, j, _, h⟩ := hf.growth
  exact ((hg.good j).const_mul B).mono (Eventually.of_forall fun i a ↦ by simpa using h (g i a))

theorem tends_avg (hg : Lift C g g') {f : HMat ℕ → ℝ} (hf : Pleasant f) (hc : Continuous f)
    : Tendsto (fun i ↦ (D i).avg (fun a ↦ f (g i a))) l (𝓝 (avg C.μ (fun x ↦ f (g' x)))) :=
  (C.transfer (hg.good_comp hf) (fun x ↦ (hc.tendsto _).comp (hg.tendsto x))).2.2

end GridLaw.Lift

end
end OAI.NumberTheory.BSD.RADCOM.C05
