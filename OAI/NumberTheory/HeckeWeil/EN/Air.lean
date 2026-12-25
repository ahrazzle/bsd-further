/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.LandSys

/-!
# Anchors of a hosted system and canonical inclusion into the upgrade

A hosting induces anchors. All images fit, so decode into the landing system.
We get an isometric morphism on generic states, preserving also solar-image
distances; height may drop.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν} {U : Upgrade T}
variable {A : Reg s}

namespace Site
variable {F : Frame} {W : Web F} {r : Recode (frame s) F}
variable {G H : Geo s} (i : Site G W r)

lemma size_apply (x : G A) : size (i x) = size x := by rw [size, ← i.zero, i.dist]; rfl

lemma center (x : G A) : Center (i x) := by
  rw [Center, ← W.size_act (r.zip A A) (_ ⊗ᵍ _), ← i.tensor, size_apply, size_apply, size_sq_tensor]
  ring

end Site

end OAI.NumberTheory.HeckeWeil.Ent
