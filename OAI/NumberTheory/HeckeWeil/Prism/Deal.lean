/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Mux
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Soft
public import OAI.NumberTheory.HeckeWeil.T.Volume
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology OAI.NumberTheory.Transcendence.Tensor

variable {K R : Type} [Field K] {T : Tariff K}

/-- Interpreting as packet. -/
@[reducible]
def ticket (g : Gen K R) : Feature Plane (R → K) :=
  ⟨g.X, g.view, g.sep, g.s, g.hs, fun x i => g.T i x⟩

/-- As packet at physical coordinates. -/
@[reducible]
def seat (r : ℝ) (g : Gen K R) : Feat (R → K) := (ticket g).move (cloud r)

/-- Include row query. -/
@[reducible]
def stub (r : ℝ) (g : Gen K R) (J : ℝ) (u : R → ℝ := 0) : Feat K :=
  (Feature.atom (hub J) u id).both (seat r g) fun i f => f i

variable [Finite R] [Nonempty R]

variable (P : Price Site T)

lemma sale_stub (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) :
    sale P (stub r g J) = ↑(P.hubReal r g J) := by
  have : Finite (stub r g J).X := inferInstanceAs (Finite (R × g.X))
  rw [SaleProof.sale_finite, Feature.score]
  rw [← P.scoreReal_mk (stub r g J).sep _ (show (stub r g J).val ≠ 0 from hg.tensor_ne_zero)]
  change costEmb ↑(P.scoreReal (g.place r (hub J)) (fun i => (0 : R → ℝ) i.1 + g.s i.2) g.tensor) = _
  rw [show (fun i : R × g.X => (0 : R → ℝ) i.1 + g.s i.2) = g.s ∘ Prod.snd from
    funext fun _ => zero_add _]
  rfl

omit [Nonempty R] in
lemma hub_limit [Quiet T] (r : ℝ) {g : Gen K R} (hg : g.Full) :
    Tendsto (fun J => P.hubReal r g J - J * Real.log (Nat.card R))
      atTop (𝓝 (P.vol r g)) := by
  have h := (Law.dirac P).vol_limit r hg
  simp only [show T.c = 0 from ite_eq_right Quiet.ultra, add_zero] at h
  exact h

end OAI.NumberTheory.HeckeWeil.Prism
