/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Couple

namespace Pairs

variable (p : Pairs) (k : Kinds)

/-- Atom on coordinate pair i. -/
def atom (i : ℕ) : AtomPair k := AtomPair.axes k (p.axis false i) (p.axis true i)

/-- Slot of n consecutive coordinate pairs starting at i. -/
def run (i n : ℕ) : Slot k := ∑ j ∈ Finset.range n, (p.atom k (i + j)).slot 1

theorem run_add (i m n) : p.run k i (m + n) = p.run k i m + p.run k (i + m) n := by
  simp [run, Finset.sum_range_add, Nat.add_assoc]

@[simp]
theorem run_one (i) : p.run k i 1 = (p.atom k i).slot 1 := by simp [run]

theorem run_succ (i n) : p.run k i (n + 1) = p.run k i n + (p.atom k (i + n)).slot 1 := by
  rw [run_add, run_one]

theorem run_fin (i n) : p.run k i n = ∑ j : Fin n, (p.atom k (i+j)).slot 1 :=
  (Fin.sum_univ_eq_sum_range ..).symm

end Pairs

namespace Couple

/-- Increment in the second width. -/
def AtomPair.grade {k} (a : AtomPair k) (d : ℚ) : HMat ℕ := d • a.y.sq

theorem AtomPair.width_add {k} (a : AtomPair k) (t d : ℚ)
    : a.width (t + d) = a.width t + a.grade d := by
  simp only [width, grade, add_smul, add_assoc]

/--
Witness to a suitable change of two-atom frame.
`high_z`: rotated first grade sufficiently high along original first axis;
`high_y`: original second grade sufficiently high along rotated first axis.
-/
structure Rotation {k} (a b z w : AtomPair k) : Prop where
  same : (a.slot 1 + b.slot 1).Same (z.slot 1 + w.slot 1)
  width (t : ℚ) : a.width t + b.width t = z.width t + w.width t
  high_z {d : ℚ} (hd : 0 < d)
    : ∃ e : ℚ, 0 < e ∧ ∃ r : ℝ, 2 < r ∧ r • a.grade d ≤ z.grade (5 * d) + b.grade e
  high_y {d : ℚ} (hd : 0 < d)
    : ∃ e : ℚ, 0 < e ∧ ∃ r : ℝ, 2 < r ∧ r • z.grade (5 * d) ≤ b.grade (40 * d) + w.grade e

/-! ## Numerical response -/

/--
Properties of the relative volume with active and spectator slots.
The predicate is admissibility on a total slot.
-/
structure Response {k} (Admits : Slot k → Prop) (v : Slot k → Slot k → ℝ) : Prop where
  independent {T} : Admits T → T.Independent
  change {T T'} : Admits T → T.Same T' → Admits T'
  bounds {L R} : Admits (L + R) → 0 ≤ v L R ∧ v L R ≤ 1
  /-- Full if active pairing zero. -/
  full {L R} : Admits (L + R) → L.pair = 0 → v L R = 1
  /-- Insensitive to spectator width/anchor. -/
  spectator {L R R'} : Admits (L + R) → R.Same R' → v L R = v L R'
  mono {L R L'} : Admits (L + R) → L.Same L' → L.width ≤ L'.width → v L R ≤ v L' R
  /--
  Comes from monotonicity of volume deficit. In particular same v at equal widths
  regardless of anchor.
  -/
  deficit {L R L'}
    : Admits (L + R) → L.Same L' → L.width ≤ L'.width
      → 1 - v L R ≤ L.width.relDelta L'.width * (1 - v L' R)
  /-- Can get high relative volume by varying just one kind. -/
  cofinal {L R}
    : Admits (L + R)
      → ∀ c : Bool, ∀ ε : ℝ,
        0 < ε → ∃ L', L.Same L' ∧ L.shape.part (!c) = L'.shape.part (!c) ∧ 1 - ε ≤ v L' R
  split_upper {L M R} : Admits (L + M + R) → v (L + M) R ≤ v L (M + R)
  split_lower {L M R} : Admits (L + M + R) → v L (M + R) + v M (L + R) - 1 ≤ v (L + M) R

end Couple

end OAI.NumberTheory.BSD.RADCOM.C05
