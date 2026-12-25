/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Overture
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.LongHold
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Result
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plots

/-! Transport all the attachments through the enlargement. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G C02 Exp Tape

namespace Gain

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {S : Signals F} {T : Signals (Exp.frame F D)}
  {σ : Type*} {r : σ → Room S} {r' : σ → Room T} {M : WeightPlan}
  (e : Gain r r') (b : Buoy M.scale S)

def model (a : σ) {p : Nat.Primes}
    (m : ModelMaps p b.r (b.atRoom (r a))) :
    ModelMaps p (e.buoy b).r ((e.buoy b).atRoom (r' a)) where
  send x := (e.p a).up (m.send x)
  dist_send x y := by rw [Promote.dist_up, m.dist_send]
  center x := ((e.p a).center_up _).mpr (m.center x)
  prod x y := by rw [m.prod, Promote.up_act, Promote.up_ten]
  pull d {_} g y := by
    change plainGate D (b.r.map _) ▷ᵍ _ = _
    rw [← Promote.up_act, m.pull]
  scalar d {_} ht := by rw [m.scalar d ht, e.buoy_at]

theorem emits (a : σ) {A B : Ent.Reg M.scale} {f : Ent.Value A B}
    {x : (r a).W (b.r A)} {y : (r a).W (b.r B)} (h : Emits b.r x f y) :
    Emits (e.buoy b).r ((e.p a).up x) f ((e.p a).up y) := by
  unfold Emits at *
  have eq : joint (e.buoy b).r (Ent.Gate.shear f) =
      plainGate D (joint b.r (Ent.Gate.shear f)) :=
    plain_ext _ _ rfl
  rw [eq, ← Promote.up_ten, ← Promote.up_act, h]

theorem repertoire {K : NF} {A : Finset Nat.Primes} {C : ℝ} {v : σ → Local K A}
    (h : Repertoire K M A C b v r) :
    Repertoire K M A C (e.buoy b) v r' := by
  obtain ⟨m,h⟩ := h
  refine ⟨fun a => e.model b a (m a), ?_⟩
  intro req w
  obtain ⟨N, hw, x, cost, hx⟩ := h req w
  refine ⟨N, hw, e.put x, (e.cost _).trans_le cost, fun a => ?_⟩
  obtain ⟨c,s,mx⟩ := hx a
  rw [funext (e.play a x), Promote.center_up, Promote.size_up]
  refine ⟨c,s,?_⟩
  constructor
  · intro t ht
    convert e.emits b a (mx.emits_zero ht) using 1
    exact ((e.p a).up_zero _).symm
  · intro t prec ht hprec
    exact e.emits b a (mx.emits_box ht hprec)

end Gain

theorem nonemptyBeat {P : Type} [Nonempty P] {ν : P → ℝ} (R : Rhythm ν) :
    Nonempty R.Beat := by
  obtain ⟨v⟩ := (inferInstance : Nonempty P)
  obtain ⟨j⟩ := (R.mean 0 v).nonempty
  exact ⟨0,v,j⟩

/-- With base data before enlargement, produce input to synchronization. -/
public theorem overture [EnlargeAPI]
    {C : ℝ} {D₀ : ℕ → ℕ} {K : NF} {M : WeightPlan} {A : Finset Nat.Primes}
    [Fintype (Local K A)] [Nonempty (Local K A)] (R : Rhythm (localWeight K A))
    {F : Frame} [Copies F] [Full F]
    {S : Signals F} {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)]
    {req : τ → Sep.Request} {r : R.Beat → Meter S τ} {pt : ∀ a, Paint (r a).W α}
    (h : Ready D₀ req r pt) (cmp : ∀ i v j, ComparesBoxes r pt (R.diff i v j) (R.rate i / R.mass))
    (graph : Graph.HasSample K (localNorm K A) Rhythm.Beat.v (R.zoom (fun a => (r a).room)))
    (b : Buoy M.scale S) (hold : ∀ a, LongHold b (r a) (R.rate a.i))
    (rep : Repertoire K M A C b Rhythm.Beat.v (R.zoom (fun a => (r a).room))) :
    Overture C D₀ K M A := by
  let := nonemptyBeat R
  obtain ⟨out⟩ := EnlargeAPI.enlarge h
  let g := out.expand.zoom (fun a => R.rate a.i)
  refine ⟨R, Exp.frame F out.D, inferInstance, out.T, out.rooms, out.clear,
    ?_, out.windows, out.center, out.sep,
    g.hasSample graph, g.buoy b,
    fun a => out.expand.hold_zoom (fun a => R.rate a.i) b a (hold a),
    g.repertoire b rep⟩
  intro i v j
  exact out.compares _ _
    ⟨R.diff_const i v j, R.diff_bound i v j⟩ (cmp i v j)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
