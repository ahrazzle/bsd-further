/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.HeckeWeil.AR.Ultra
public import OAI.NumberTheory.HeckeWeil.AR.Cost

/-!
# Ultraproduct of costs

Relax nonnegative costs to the ultralimit space: take at each point
the least possible limiting value, over all representatives. More
precisely, use sublevel sets; the recovery property (realization of
that limit) and lower semicontinuity follow by diagonalization for
countably incomplete U. Used with unaugmented heights; see
`HeightTransfer`.

Also transfer of solar maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

open Filter Set OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

section
variable {ι : Type*} (U : Ultrafilter ι)
  {X : ι → Type*} [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
  (g : ∀ i, X i → WithTop ℝ)

/-- Levels at which a is in the ultralimit of the sublevel sets. -/
def levels (a : UL U o) : Set (WithTop ℝ) :=
  {r | a ∈ limSet (fun i => {x | g i x ≤ r})}

/-- Relaxed ultralimit cost. -/
def cost (a : UL U o) : WithTop ℝ :=
  sInf (levels U o g a)

variable {U o g} {a : UL U o} {x : ∀ i, X i}

variable (hg : ∀ i y, 0 ≤ g i y)
include hg

variable [Free U]

end

section
variable {ι : Type*} {U : Ultrafilter ι}
    {X Y : ι → Type*}

variable (U) [Free U] {R : ∀ i, X i → Y i}

end

end OAI.NumberTheory.Transcendence.Schanuel.CAT.UL
