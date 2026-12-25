/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.HeckeWeil.T.Exact.Convert
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly
import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

public theorem OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.hwAssembled
    : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws := by
  apply Schanuel.TensorPrice.of_estimates
  intro K S _ _ p
  let q := (Convert.quote p).toUnitPrice (trivAV_ultra K)
  have hd : q.d = p.d := by
    exact Convert.quote_dist p
  rw [← hd]
  exact OAI.NumberTheory.RankCircuits.Geo.price_laws q
