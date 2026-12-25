/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Real label from prescribed tails
Use Boolean cube joint realization. In fact we handle an arbitrary
generating intersection system with a given expected law on a standard Borel space.

The membership map `f` into the cube generates the σ-algebra, so by the Doob-Dynkin
lemma it has a measurable left inverse. The cube label is carried by the image of the
expected law, and its image under the left inverse is the required label.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped Classical

namespace Label
variable
  {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

def ofTail (p : ℝ → R) : Label R ℝ :=
  pick (fun L ↦ ∀ t, L.event (Ioi t) = p t) (fun _ ↦ inferInstance)

open MeasurableSpace

variable [RankedRing R] {ι : Type*}

/-- Extend from a generating π-system (closed under all intersections of pairs),
with an expected law. The generating sets needn't be distinct. -/
lemma exists_of_pi [CompleteSpace R] [StandardBorelSpace α] [Nonempty α]
    (g : ι → Set α) (hg : generateFrom (range g) = ‹_›)
    (p : ι → R) (hi : ∀ i, IsIdempotentElem (p i))
    (hc : Pairwise (fun i j ↦ Commute (p i) (p j)))
    (hmul : ∀ i j, ∃ k, g k = g i ∩ g j ∧ p k = p i * p j)
    (μ : Measure α) (htop : μ univ = ENNReal.ofReal (rr (1 : R)))
    (hr : ∀ i, μ (g i) = ENNReal.ofReal (rr (p i))) :
    ∃ L : Label R α, L.law = μ ∧ ∀ i, L.event (g i) = p i := by
  let f (x : α) (i : ι) := decide (x ∈ g i)
  have hf' i : f ⁻¹' bit i = g i := by ext; simp [f, bit]
  have hf : Measurable f := by
    rw [measurable_iff_le_map, ← gen_bit]
    refine generateFrom_le ?_
    rintro _ ⟨i,rfl⟩
    change MeasurableSet (f ⁻¹' bit i)
    rw [hf', ← hg]
    exact GenerateMeasurable.basic _ (mem_range_self i)
  have hid : Measurable[MeasurableSpace.comap f inferInstance] (id : α → α) := by
    refine measurable_id'' ?_
    rw [← hg]
    exact generateFrom_le (by rintro _ ⟨i,rfl⟩; exact ⟨_, measurableSet_bit i, hf' i⟩)
  -- The indicators determine a point measurably.
  obtain ⟨d,hd,hdf⟩ := hid.exists_eq_measurable_comp
  obtain ⟨B,hB⟩ := exists_bit p hi hc
  let C := {s | MeasurableSet s ∧ ∃ i, g i = f ⁻¹' s ∧ p i = B.event s}
  have hgen : generateFrom C = .pi :=
    le_antisymm (generateFrom_le fun _ h ↦ h.1)
      (gen_bit.symm.trans_le (generateFrom_mono (range_subset_iff.mpr fun i ↦
        ⟨measurableSet_bit i, i, (hf' i).symm, (hB i).symm⟩)))
  have hp : IsPiSystem C := by
    rintro s ⟨hs,i,hg,hp⟩ t ⟨ht,j,hg',hp'⟩ -
    obtain ⟨k,hgk,hpk⟩ := hmul i j
    rw [hg,hg'] at hgk
    rw [hp,hp'] at hpk
    exact ⟨hs.inter ht, k, hgk, hpk.trans (B.event_inter hs ht).symm⟩
  have hm : B.law = μ.map f := by
    refine ext_of_generate_finite C hgen.symm hp ?_ ?_
    · rintro s ⟨hs,i,hg,hp⟩
      rw [B.law_apply hs, Measure.map_apply hf hs, ← hg, hr, hp]
    rw [B.law_univ, Measure.map_apply hf .univ, preimage_univ, htop]
  refine ⟨B.map d, by rw [B.law_map hd, hm, Measure.map_map hd hf, ← hdf, Measure.map_id],
    fun i ↦ ?_⟩
  have hgi : MeasurableSet (g i) := hf' i ▸ hf (measurableSet_bit i)
  rw [B.event_map hd hgi, ← hB, B.event_eq_event (hd hgi) (measurableSet_bit i),
    ← measure_symmDiff_eq_zero_iff, hm,
    Measure.map_apply hf ((hd hgi).symmDiff (measurableSet_bit i)), preimage_symmDiff, hf',
    ← preimage_comp, ← hdf, preimage_id, symmDiff_self]
  exact measure_empty

lemma gen_Ioi : generateFrom (range (Ioi (α := ℝ))) = (inferInstance : MeasurableSpace ℝ) :=
  (borel_eq_generateFrom_Ioi ℝ).symm

lemma ext_Ioi {L M : Label R ℝ}
    (h : ∀ t, L.event (Ioi t) = M.event (Ioi t)) : L = M :=
  ext_of_generateFrom gen_Ioi (by rintro _ ⟨t,rfl⟩; exact h t)

lemma ofTail_eq {p : ℝ → R} {L : Label R ℝ}
    (h : ∀ t, L.event (Ioi t) = p t) : ofTail p = L := by
  have h' : ∀ t, (ofTail p).event (Ioi t) = p t :=
    pick_spec (p := fun J ↦ ∀ t, J.event (Ioi t) = p t) ⟨L,h⟩
  exact ext_Ioi fun t ↦ (h' t).trans (h t).symm

lemma spec_ofTail_of_law [CompleteSpace R]
    (p : ℝ → R) (hmul : ∀ s t, p s * p t = p (max s t))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (htop : μ.real univ = rr (1 : R))
    (hr : ∀ t, μ.real (Ioi t) = rr (p t)) :
    (ofTail p).law = μ ∧ ∀ t, (ofTail p).event (Ioi t) = p t := by
  obtain ⟨L,hl,h⟩ := exists_of_pi Ioi gen_Ioi p
    (fun t ↦ by unfold IsIdempotentElem; rw [hmul, max_self])
    (fun s t _ ↦ by change p s * p t = p t * p s; rw [hmul, hmul, max_comm])
    (fun s t ↦ ⟨_, Ioi_inter_Ioi.symm, (hmul s t).symm⟩) μ
    (by rw [← htop, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun t ↦ by rw [← hr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  rw [ofTail_eq h]
  exact ⟨hl,h⟩

end Label
end OAI.NumberTheory.BSD.RADCOM
