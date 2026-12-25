/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Radio
public import OAI.NumberTheory.RankCircuits.Momentum.Tails

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K] {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

namespace Ray
variable (R : Ray P S) {h : ℝ}

open MeasureTheory Momentum
open scoped RealInnerProductSpace

lemma slab_est (E : Frame S) (c : Band) : E.mass (E.slab c) ≤ c.mu := by
  have one : ‖E.H‖ = 1 := by
    have e := E.inner_H E.H
    rw [real_inner_self_eq_norm_sq] at e
    change ‖E.H‖ ^ 2 = 1 at e
    nlinarith [norm_nonneg E.H]
  let t (r : ℝ) := {x | r < ⟪E.H,x⟫}
  have val {r} (hr : 0 < r) : (Λ E.M).real (t r) = r⁻¹ := by
    rw [measureReal_def, Λ_halfspace _ hr, one, one_div, ENNReal.toReal_ofReal (by positivity)]
  have fin : Λ E.M (t c.a) < ⊤ := by rw [Λ_halfspace _ c.pos]; exact ENNReal.ofReal_lt_top
  have sub : t c.b ⊆ t c.a := fun _ h => c.lt.trans h
  have in' : E.slab c ⊆ t c.a \ t c.b := by
    intro x hx
    simp only [Set.mem_sdiff,t,Set.mem_ofPred,E.inner_H]
    exact ⟨hx.1,not_lt.mpr hx.2.le⟩
  refine (measureReal_mono in' ((measure_mono Set.sdiff_subset).trans_lt fin).ne).trans ?_
  rw [measureReal_sdiff sub (measurableSet_halfspace ..) fin.ne, val c.pos,
    val (c.pos.trans c.lt)]
  exact le_rfl

variable {F : Type} [Field F] [NumberField F] {G : Setup F S} {C : Ctx G.flow} {v : FinEmb F p}

lemma pay_row {t w} (att : Attest C v t w) (x : C.Ω → ι → ℤ) (r)
    (pHit : (p.val : P.R) • r ∈ R.hears h w x)
    (uHit : P.u • r ∈ R.hears h w x) :
    Pays C v t (.probe h R.label (P.tone x r)) (R.c.mu * P.μ) := by
  rw [R.heard, tone_smul, map_natCast, hit_p] at pHit
  rw [R.heard, tone_smul, hit_teich P.teich P.teich_norm, zero_sub] at uHit
  exact att.pay_level P.μ_pos.le (slab_est R.E R.c) pHit uHit

variable (h v) in
/-- A price per probe row: every row probe that both test hits allow costs at most `κ * P.μ`
on top of an attested sheet. `pay_row` gives the price `R.c.mu` for a plain ray. -/
abbrev RowPays (x : C.Ω → ι → ℤ) (κ : ℝ) : Prop :=
  ∀ {t w} (_ : Attest C v t w) (r), (p.val : P.R) • r ∈ R.hears h w x →
    P.u • r ∈ R.hears h w x → Pays C v t (.probe h R.label (P.tone x r)) (κ * P.μ)

variable [Flow.Laws G.flow] [Probing G]

/-- Annexing one row to `X` costs one row price. The probe check of the new row, added to the
old checks, implies the checks of the enlarged radio. -/
lemma pay_step {κ : ℝ} (fit : R.Fits h) (x : C.Ω → ι → ℤ) (row : R.RowPays h v x κ)
    {X r} (s : Step X r) :
    Pays C v (R.radio h x X) (R.radio h x (annex X r)) (κ * P.μ) := by
  have old := R.checks (v := v) fit x X
  obtain ⟨w,att⟩ := attest C v (R.radio h x X)
  have hX := old.forces_self att
  rw [← add_zero (κ * P.μ)]
  refine (row att r (hX s.p) (hX s.u)).step ?_
  exact (old.add Checks.probe).implies (R.checks fit x _)
    (fun _ ww => annex_le.mpr ww)

/-- Raising the radio from `X` to `Y` one annexed row at a time: at `κ * P.μ` per row the whole
climb costs `κ * P.len X Y`. The price `κ` is arbitrary, so the plain rays of `Scanner` and the baffled
rays of `Casting.Earshot` share this one induction. -/
lemma tune {κ : ℝ} (fit : R.Fits h) (x : C.Ω → ι → ℤ)
    (row : R.RowPays h v x κ) {X Y} (hx : R.D.floor ι ≤ X) (k : X ≤ Y) :
    Pays C v (R.radio h x X) (R.radio h x Y) (κ * P.len X Y) := by
  refine R.D.induct (fun A B => Pays C v (R.radio h x A) (R.radio h x B)
    (κ * P.len A B)) ?_ ?_ hx k
  · intro A _
    rw [P.len_zero le_rfl, mul_zero]
    exact Pays.free le_rfl
  · intro A r B m s b ih
    have a : A ≤ annex A r := le_sup_left
    rw [← P.len_add (R.D.finite m B) a b, s.len_annex, mul_add]
    exact (R.pay_step fit x row s).chain ih

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
