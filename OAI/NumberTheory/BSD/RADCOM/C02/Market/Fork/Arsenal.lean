/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.XCfg
public import OAI.NumberTheory.RankCircuits.Chip.Engine
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

@[expose] public section
noncomputable section

/-! ## Source: RC Config.Cost -/

namespace OAI.NumberTheory.RankCircuits.XCfg

open NumberField

export Config (Flavor Cert expAvg rangeLog)

variable {K : Type} [Field K]

/--
A bound for arch excesses, additive in sensors and plays.
`fee` depends only on band and read function.
-/
structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x
  showFee (q : Script K) : ℝ
  showFee_nonneg (q : Script K) : 0 ≤ showFee q

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K) (x : XCfg S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum
    + (x.tokens.map (fun z => f.showFee z.script)).sum

open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : XCfg S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

end Cluster

/-- Configuration costs. -/
structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : XCfg S K α) : ℝ
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : XCfg S K α} {y : XCfg S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : XCfg S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (XCfg.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : XCfg S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : XCfg S K α} (hx : x.Valid) (c : ℝ) :
    cost v (XCfg.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : XCfg S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : XCfg S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : XCfg S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  play_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : XCfg S K α} (hx : x.Valid) (q : Script K) {f : α → q.A} {c} (h : x.Holds (S.core c) f) :
    cost v (x + play q f c 0) = cost v x
  scale {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (XCfg.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid) (v : FinPlace K)
    : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid) (σ : Arch K)
    : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : XCfg S K α} (hx : x.Valid) (s : Finset (FinPlace K))
    : ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert
    {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d)
    {ε : ℝ} (hε : 0 < ε)
    : ∀ᶠ s : ℝ in atTop,
        cost (.arch σ) (cluster S b z s + record (S.core d) u)
          ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.XCfg

/-! ## Source: RC Spectrum.Test -/

namespace OAI.NumberTheory.RankCircuits

variable {S : Scene} {K α : Type} [Field K]

namespace Spectrum

variable {L : Type}

namespace ATest

def XHeld (t : ATest S L α) (c : XCfg S K α) := t.word.All (c.Holds (S.core t.center))

end ATest

/-- XValid test context. -/
structure XValid (c : XCfg S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.XHeld c

end Spectrum
end OAI.NumberTheory.RankCircuits

/-! ## Source: RC Chip.Engine -/

namespace OAI.NumberTheory.RankCircuits.Chip

open Set Filter Spectrum MeasureTheory Momentum

variable {S : Scene}

variable {R K α L : Type} [Field K] [NormedField L]

/-- Single-chip cost system. -/
structure XEngine (S : Scene) (R : Type) (v : K →+* L) where
  cost {α : Type} [Finite α] [Nonempty α]
    (c : XCfg S K α) (t : Extras S R L α) : EReal
  prod {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β]
    {d : XCfg S K β} (hd : d.Good) {w}
    (h : Disjoint (used t) (used w))
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost (c.prod d) (t.map (Extra.pull Prod.fst) + w.map (Extra.pull Prod.snd)) = ↑(f+g)
  pull {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β] (e : β ≃ α) :
    cost (XCfg.pull e c) (t.map (Extra.pull e)) = cost c t
  mono {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {d} (hd : XCfg.Good d) :
    cost c t ≤ cost (c+d) t
  mono_tap {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (z p) : cost c t ≤ cost c (t + {.tap z p})
  mono_split {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (r z s) (hr : r ∉ used t) (hz : r ∉ vars z) :
    cost c t ≤ cost c (t + {.split r z s})
  free {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + XCfg.record x f) t = cost c t
  convex {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {d e : XCfg S K α} (hd : d.Good) (he : e.Good) {w u}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (h : XCfg.Mix x c d e) (h' : Mix x t w u)
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost e u ≤ ↑((1-x)*f+x*g)
  bit {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    (z : α → Bool) (b : Band) (x d : ℝ) (hd : 0 < d) :
    cost (c + XCfg.record (S.core (x+d)) z) t ≤
      cost (c + XCfg.mask b (fun i => if z i then 1 else 0) x d) t +
        ↑(2*d * Real.log ((2*b.a+b.b)/(b.a+b.b)))
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size) (r : R) (hr : r ∉ used t) :
    cost (c + XCfg.sensor m) t =
      cost c (t + {.split r (reading v m) (fun _ => sensorSplit S hm)})
  free_sensor {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size)
    (z : Signal R L α)
    (h : ∀ᶠ n in atTop, Has t n z (minus S m) ∧ Has t n (reading v m - z) (plus S m))
    : cost (c + XCfg.sensor m) t = cost c t
  free_tap
    {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good)
    {t} {z} {p : ℕ → Pair S.Site} (h : ∀ᶠ n in atTop, Free c.base t n z (p n))
    : cost c (t + {.tap z p}) = cost c t
  tap
    {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good)
    {t} {z}
    (F : Frame S) (A : ℕ → Book F.M) (p : ℕ → Pair F.M)
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    (b : ℝ) (hb : AtMost (fun n => tapBill F (A n) (p n)) b)
    : cost c (t + {.tap z (fun n => (p n).map F.site)}) ≤ cost c t + b
  split
    {α : Type} [Finite α] [Nonempty α]
    {c : XCfg S K α} (hc : c.Good)
    {t} (r z) (hr : r ∉ used t) (hz : r ∉ vars z)
    (F : Frame S) (A : ℕ → Book F.M) (s : ℕ → Split F.M)
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0)
    : cost c (t + {.split r z (fun n => (s n).map F.site)}) = cost c t

end OAI.NumberTheory.RankCircuits.Chip
