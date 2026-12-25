/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.HeckeWeil.AR.Rescale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u

namespace Rescale

/-- Transported cost (units of squared distance). -/
def cost (c : ℝ) {X : Type*} (g : X → WithTop ℝ) (x : Rescale c X) : WithTop ℝ :=
  ↑(factor c ^ 2 : ℝ) * g x.val

def map (c : ℝ) {X Y : Type*} (f : X → Y) (x : Rescale c X) : Rescale c Y := rescale c (f x.val)

lemma isSolar_map (c : ℝ) {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R) :
    IsSolar (map c R) where
  size x := by rw [map, size_rescale, hR.size, size_eq]
  dist_le x y := mul_le_mul_of_nonneg_left (hR.dist_le x.val y.val) (factor_pos _).le

lemma axialSolar_map (c : ℝ) {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y}
    (hR : AxialSolar R) : AxialSolar (map c R) :=
  ⟨isSolar_map c hR.toIsSolar, fun _ _ => Rescale.ext (hR.shift ..)⟩

end Rescale

/-- Compatibility of height data with metric rescaling. Proved in `RescaleCost`. -/
class RescaleAPI : Prop where
  arithmetic
    (c : ℝ)
    {P : Type} {ν : P → ℝ} {X : Type u} [BTCone X]
    {Y : P → Type u} [∀ v, WBT (Y v)]
    {R : ∀ v, X → Y v} {h : X → WithTop ℝ} (H : Arithmetic ν R h)
    : Arithmetic ν (fun v => Rescale.map c (R v)) (Rescale.cost c h)

namespace Rescale
export RescaleAPI (arithmetic)
end Rescale

end OAI.NumberTheory.HeckeWeil.AR
