/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerCell
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Kernel partitions of a fan

Give each label a nonnegative depth, with sum equal to the span.
All the packets together have meet `lo`. Each packet and the meet of
the others form a complementary pair. These two facts give the kernel
partition and show that stable cuts split along it.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M G : Type*} [Lattice L] [Lattice M]
variable {lo hi u : L} {lo' hi' : M}

section Map

variable [Finite G] {f : L → M} {x : G → L} {y : G → M}

theorem LatMapOn.kerSet
    (hf : LatMapOn lo hi lo' hi' f) (hle : lo ≤ hi) (hx : ∀ i, x i ∈ Icc lo hi)
    (he : ∀ i, f (x i) = y i) (s)
    : f (kerSet hi x s) = kerSet hi' y s := by
  rw [OAI.NumberTheory.BSD.RADCOM.kerSet, hf.fmeet (right_mem_Icc.mpr hle) (fun i _ => hx i), hf.hi]
  exact fmeet_congr fun _ _ => he _

end Map

namespace IsFan

variable [Fintype G] {P : G → ℝ → L} {a : ℝ} {d : G → ℝ}
variable (h : IsFan lo hi a P) (hd : ∀ i, 0 ≤ d i) (ht : ∑ i, d i = a)
include h hd ht

theorem pair_kerAtom (i) : FanPair hi a P (P i (d i)) (kerAtom hi (fun i ↦ P i (d i)) i) := by
  classical
  have rest : ({i}ᶜ : Set G).toFinite.toFinset = Finset.univ.erase i := by
    ext j
    simp
  rw [kerAtom, kerSet, rest]
  exact h.pair_one (Finset.notMem_erase i _) (hd i) (fun j _ ↦ hd j)
    ((Finset.add_sum_erase _ d (Finset.mem_univ i)).trans ht)

theorem part : KernelPart lo hi (fun i ↦ P i (d i)) where
  le := h.le
  mem i := h.mem ..
  univ := by
    have all : (Set.univ : Set G).toFinite.toFinset = Finset.univ := by
      ext
      simp
    rw [kerSet, all]
    exact h.packetMeet_eq_lo (fun i _ ↦ hd i) ht
  sup i := (h.compl (h.pair_kerAtom hd ht i)).sup

theorem kerStable (hu : FanStable lo hi a P u) : KerStable lo hi (fun i ↦ P i (d i)) u :=
  ⟨hu.mem, fun i ↦ hu.splits (h.pair_kerAtom hd ht i)⟩

end IsFan
end OAI.NumberTheory.BSD.RADCOM
