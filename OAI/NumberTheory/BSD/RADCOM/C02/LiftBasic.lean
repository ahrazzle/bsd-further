/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift
public import OAI.NumberTheory.HeckeWeil.G.TailSupport
import OAI.NumberTheory.HeckeWeil.G.Spike

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift

open OAI.NumberTheory.HeckeWeil AR Ent G

variable
  {s : Scale} {P : Type} {ν : P → ℝ} {S : Sys s ν} {T : Stage ν} {A : Reg s} (g : GaussianLift S T)

lemma gen_size (x : S.G A) : size (g.gen x) = size x := by
  rw [size, ← g.gen.zero, g.gen.dist]; rfl

lemma loc_size (v) (x : S.L v A) : size (g.loc v x) = size x := by
  rw [size, ← (g.loc v).zero, (g.loc v).dist]; rfl

lemma gen_dil (t : ℝ) (x : S.G A) : g.gen (dil t x) = dil t (g.gen x) :=
  similarity_dil (c := 1) g.gen.zero (by simp) ..

variable [RecognitionAPI.{1}]

private lemma normal_prox (x : S.G A) (t : ℝ) (ht : 0 < t) :
    Normal (Spike.prox T.h (g.gen x) t) := by
  have e := g.hn ν (fun v => (T.pos v).le) le_rfl ∅ (fun _ => 0) (dil t⁻¹ x)
  rw [gen_dil, aug_pair ν T.R, aug_empty] at e
  rw [Spike.prox_eq T.arith.btCost ht, ← e, ← gen_dil]
  exact g.normal _

variable [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

open M.Gauss

lemma spike {x : S.G A} (hx : 0 < size x) (z : ℝ) :
    T.h (ind (cut (g.gen x) (z * size x))) =
      ↑(dens z / size x : ℝ) * S.h x := by
  rw [← g.gen_size] at hx ⊢
  rw [Spike.spike T.arith.btCost T.arith.nonneg (g.normal _) (normal_prox g _) hx,
    g.height_eq]

end OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift
