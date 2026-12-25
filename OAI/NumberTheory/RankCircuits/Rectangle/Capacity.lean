/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tin
public import OAI.NumberTheory.RankCircuits.Flow.Pack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

namespace Tin
open Flow Real

variable {F : Flow} {A I : Type} [AddCommGroup A]

def Small (f : A →+ (I → ℤ)) (w : ℝ) (d : Deck F A) := ∀ a ∈ d.support, ∀ i, |(f a i : ℝ)| ≤ w

variable {f : A →+ (I → ℤ)} {w : ℝ} {d : Deck F A}

namespace Small

theorem ent_le
    [Flow.Laws F] [Finite I] (h : Small f (exp w) d) (hw : 0 ≤ w) (inj : Function.Injective f)
    : d.ent ≤ Nat.card I * (w + 2) := by
  have := d.support_nonempty.coe_sort
  have := d.support_finite.to_subtype
  exact d.ent_le_log.trans (log_card_le hw (inj.comp Subtype.val_injective) (fun a => h _ a.2))

end Small

section

variable (e : A ≃+ (I → ℤ)) (w : ℝ)

def embed (b : I → X w) := e.symm (fun i => put (b i))

theorem injective : Function.Injective (embed e w) := fun _ _ h =>
  funext fun _ => inj_put w (congrFun (e.symm.injective h) _)

def Box (a : A) := ∀ i, In w (e a i)

theorem box_embed (b : I → X w) : Box e w (embed e w b) := by
  intro i; simpa [embed] using in_put (b i)

end

end Tin
end OAI.NumberTheory.RankCircuits.Square
