/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Square
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Building squares from natural isomorphisms

`viaModel` given a functor modeling the horizontal maps S
at the ultrapower level (e.g. `UP.map`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Arr

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}


structure Model (φ : κ → ι) (S : ∀ i, (C (φ i)).Map (C' i))
    (R : (UP U C).Map (UP V C')) : Prop where
  tendsto : Tendsto φ V U
  fits {X} : Fits U X → Fits V (fun i => (S i).ob (X (φ i)))
  ob {X} : Fits U X →
    R.ob (UP.ob U X) = UP.ob V (fun i => (S i).ob (X (φ i)))
  arr {f} : FitsArr U f →
    R.arr (UP.arr U f) = UP.arr V (fun i => (S i).arr (f (φ i)))

theorem model_map {C' : ι → Sheet} [∀ i, (C' i).Length] [∀ i, (C i).Reg]
    (U : Ultrafilter ι)
    (S : ∀ i, (C i).Map (C' i)) [∀ i, (S i).Total] [∀ i, (S i).PP] [Uniform U S] :
    Model id S (UP.map U S) where
  tendsto := tendsto_id
  fits := Fits.ob S
  ob := map_ob S
  arr := map_arr S

variable [T.Total] [G.Total]
variable {R : (UP U C).Map (UP V C')} [R.Total]

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
