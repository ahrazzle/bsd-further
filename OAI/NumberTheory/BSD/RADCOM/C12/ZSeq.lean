/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn
public import OAI.NumberTheory.BSD.RADCOM.ST.Z

/-!
# Compact-range phase sequences

`ZSeq G ι` is the group of sequences in `Z G` whose range is contained
in a compact set. Used in translation and alignment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Set Filter Topology

structure ZSeq (G : QGroup) (ι : Type*) where
  toFun : ι → Z G
  compact : ∃ K, IsCompact K ∧ ∀ i, toFun i ∈ K

namespace ZSeq

variable {G : QGroup} {ι κ : Type*}

instance : FunLike (ZSeq G ι) ι (Z G) where
  coe := toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

theorem exists_compact (x : ZSeq G ι) : ∃ K, IsCompact K ∧ ∀ i, x i ∈ K := x.compact

def const (z : Z G) : ZSeq G ι := ⟨fun _ => z, {z}, isCompact_singleton, fun _ => rfl⟩

def comp (x : ZSeq G ι) (f : κ → ι) : ZSeq G κ :=
  ⟨x ∘ f, let ⟨K, hK, h⟩ := x.compact; ⟨K, hK, fun _ => h _⟩⟩

instance : One (ZSeq G ι) := ⟨const 1⟩

@[simp] lemma one_apply (i : ι) : (1 : ZSeq G ι) i = 1 := rfl

instance : Inhabited (ZSeq G ι) := ⟨1⟩

/-- Compact-range ultralimit. -/
def lim (x : ZSeq G ι) (U : Ultrafilter ι) : Z G := limUnder U x

lemma tendsto (x : ZSeq G ι) (U : Ultrafilter ι) :
    Tendsto x U (𝓝 (x.lim U)) := by
  obtain ⟨K, hK, h⟩ := x.exists_compact
  have he : K ∈ U.map x := show ∀ᶠ i in (U : Filter ι), x i ∈ K from .of_forall h
  obtain ⟨z, _, hz⟩ := hK.ultrafilter_le_nhds' _ he
  exact tendsto_nhds_limUnder ⟨z, hz⟩

/-- Taking the limit along each row and then along `u` gives the limit along the composite. -/
theorem tendsto_row_lim {κ : ι → Type*} {Ω : Type*} (x : ZSeq G Ω)
    (u : Ultrafilter ι) (U : ∀ i, Ultrafilter (κ i)) (z : ∀ i, κ i → Ω)
    : Tendsto (fun i => (x.comp (z i)).lim (U i)) u (𝓝 (x.lim (fubiniOn u U z))) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨t, ht, hc, h⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [fubiniOn.eventually.mp ((x.tendsto _).eventually_mem ht)] with i hi
  exact h (hc.mem_of_tendsto ((x.comp (z i)).tendsto (U i)) hi)

variable (U : Ultrafilter ι)

@[simp] lemma lim_const (z : Z G) : (const z).lim U = z :=
  tendsto_nhds_unique ((const z).tendsto U) tendsto_const_nhds

@[simp] lemma lim_one : (1 : ZSeq G ι).lim U = 1 := lim_const U _

lemma tendsto_R (x : ZSeq G ι) :
    Tendsto (fun i => (x i).R) U (𝓝 (x.lim U).R) :=
  Z.continuous_R.continuousAt.tendsto.comp (x.tendsto U)

end ZSeq
end OAI.NumberTheory.BSD.RADCOM
