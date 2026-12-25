/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.CompleteSublattice

/-!
# Closed sublattices

A sublattice containing both endpoints of a rank lattice is complete
iff it is closed. The subtype is again a rank lattice.
-/

@[expose] public section
noncomputable section

open Filter Set OAI.NumberTheory.HeckeWeil.AR Topology

namespace CompleteSublattice

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  sSupClosed (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  sInfClosed (range_subset_iff.mpr h)

instance : InfSet (CompleteSublattice L) where
  sInf t :=
    mk' {x | ∀ s ∈ t, x ∈ s}
      (fun _ h s hs => sSupClosed fun _ hu => h hu s hs)
      (fun _ h s hs => sInfClosed fun _ hu => h hu s hs)

-- These lemmas concern the lattice of sublattices, not the elements of a
-- sublattice of sets as in Mathlib.Order.CompleteLattice.SetLike.
@[simp] lemma Family.mem_sInf {x : L} {t : Set (CompleteSublattice L)} :
    x ∈ sInf t ↔ ∀ s ∈ t, x ∈ s := Iff.rfl

@[simp] lemma Family.mem_iInf {x : L} {ι : Sort*} {f : ι → CompleteSublattice L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf]

end
end CompleteSublattice

namespace OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' ((tendsto_finsetSup_iSup f).gap tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end OAI.NumberTheory.ShaFiniteness

namespace CompleteSublattice

open OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

/-- Constructor from closure under finite operations and limits. -/
def ofClosed
    (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s) (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s)
    : CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finsetSup_iSup _)
      (.of_forall fun _ =>
        Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finsetInf_iInf _)
      (.of_forall fun _ =>
        Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Ici x)
  have ym : y ∈ S := sInfClosed inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨S.iSup_mem fm, le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n => (gap_le_dist ..).trans (d n)))

variable (S : CompleteSublattice L)

instance : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  complete := S.isClosed.completeSpace_coe

end CompleteSublattice
