/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Basic

/-!
# Finite-host induction for fitting cuts
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}

/-- Induct from single hosts and sup. -/
@[elab_as_elim]
theorem FitsCut.induction_sup
    {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (hx.cut h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B), p A ha → p B hb → p _ (ha.sup hb))
    (ha : FitsCut U A)
    : p A ha := by
  classical
  let holds (B : ∀ i, (C i).Cut) := ∃ h, p B h
  -- Restrict A to a varying set of fibers. Only the support bound is eventual.
  let part (T : ∀ i, Finset (C i).Ob) (i : ι) := (T i).sup fun X => A i ⊓ X.full
  have aux {B} (hb : FitsCut U B) (T : ∀ i, Finset (C i).Ob)
      (ht : ∀ᶠ i in (U : Filter ι), T i ⊆ (B i).support) : holds (part T) := by
    induction hb generalizing T with
    | @full X hx =>
      have bound : ∀ᶠ i in (U : Filter ι), part T i ≤ (X i).full := by
        filter_upwards [ht] with i hi
        apply Finset.sup_le
        intro Y hy
        obtain rfl := Finset.mem_singleton.mp (Cut.support_singleton le_rfl (hi hy))
        exact inf_le_right
      exact ⟨hx.cut bound, single X _ hx bound⟩
    | mono _ h ih =>
      exact ih T ((ht.and h).mono fun _ e => e.1.trans (Cut.support_mono e.2))
    | @sup B D _ _ ihB ihD =>
      -- Assign shared fibers to D. This partitions T at every index.
      obtain ⟨hd, pd⟩ := ihD (fun i => T i ∩ (D i).support)
        (.of_forall fun _ => Finset.inter_subset_right)
      obtain ⟨hb, pb⟩ := ihB (fun i => T i \ (D i).support) (by
        filter_upwards [ht] with i hi
        rw [Cut.support_sup] at hi
        exact sdiff_le_iff'.mpr hi)
      have join : holds _ := ⟨hb.sup hd, sup _ _ hb hd pb pd⟩
      simpa only [part, ← Finset.sup_union, Finset.sdiff_union_inter] using join
  have result := aux ha (fun i => (A i).support) (.of_forall fun _ => le_rfl)
  simp only [part, Cut.sup_inf_full] at result
  exact result.choose_spec

open Classical in
theorem FitsCut.cover (ha : FitsCut U A)
    : ∃ S : Finset (∀ i, (C i).Ob),
      (∀ X ∈ S, Fits U X) ∧ ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    refine ⟨{X}, by simpa using hx, ?_⟩
    filter_upwards [h] with i hi x h
    exact ⟨X, by simp, (Finset.mem_singleton.mp (Cut.support_singleton hi h)).symm⟩
  | sup _ _ _ _ ih ik =>
    obtain ⟨S, s, c⟩ := ih
    obtain ⟨T, t, d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨X, hx, rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X, hx, rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
