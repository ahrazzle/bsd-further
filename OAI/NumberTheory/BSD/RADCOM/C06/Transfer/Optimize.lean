/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Supply
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringTask
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineMarker
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CashCompact
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PromotionProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Exit
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SupplyProof

/-!
# Convex optimization over states and the hybrid competitors

Competitors may forget all the state except one window, where they
supply a hybrid marker. They do not pay for PP tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

theorem State.Windows.cash_nonneg
    [PacketRF.Pricing]
    {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P]
    {E : Curve} {d : State W P E} {c : ℝ} (h : d.Windows c)
    (M : Meter W)
    : 0 ≤ d.cash M
  | .price s _ hr => (h.basic s).price_nonneg hr
  | .pp t => (d.play M).cost_nonneg t

namespace Optimize

variable
  {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]
  {E : Curve} {b : Blocks} {M : Meter W} {T : Tower}

/-- Cash vectors that cover a hybrid packet on the requested block. -/
def pool (P : GoodSet) [W.RRegular P] (E : Curve) (T : Tower) (b : Blocks) (M : Meter W) :
    Set (Cash E M.Q) :=
  { x | ∃ (q : PacketRF W P E) (m : MarkMap T (W.R P)), q.Basic b.s 1 ∧ b.Hybrid q m ∧
    ∀ r : PRTest E, ∀ hr : r.Valid b.s, q.price b.s r ≤ x (.price b.s r hr) }

theorem closed [UPTheory] {C : Controls E} (H : Facility W P C) :
    IsClosed (pool P E T b M) := by
  apply isClosed_of_closure_subset
  intro x hx
  let A := pool P E T b M
  choose q m hq hm le using fun y : A => y.property
  let l := comap (Subtype.val : A → _) (nhds x)
  have : l.NeBot := mem_closure_iff_comap_neBot.mp hx
  let U := Ultrafilter.of (l ×ˢ (atTop : Filter ℕ))
  have : FreeUl U := ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩
  have step : Tendsto (@Prod.fst A ℕ) (U : Filter _) l :=
    tendsto_fst.mono_left (Ultrafilter.of_le (l ×ˢ (atTop : Filter ℕ)))
  have bound {r : PRTest E} (hr : r.Valid b.s) {t} (ht : x (.price b.s r hr) < t) :
      ∀ᶠ y in (U : Filter (A × ℕ)), (q y.1).price b.s r ≤ t := by
    have lim : Tendsto (Subtype.val : A → _) l (nhds x) := tendsto_comap
    have h := tendsto_pi_nhds.mp (lim.comp step) (.price b.s r hr)
    exact (h.eventually (ge_mem_nhds ht)).mono
      fun y h => (le y.1 r hr).trans h
  have ctrl : Controlled C U b.s (q ∘ Prod.fst) (fun _ => 1) 1 :=
    ⟨.of_forall (fun y => hq y.1), tendsto_const_nhds,
      fun _ h => ⟨_, bound (C.valid h) (lt_add_one _)⟩⟩
  obtain ⟨L, hL⟩ := H.simple U
  have res := hL.result ctrl
  refine ⟨_, _, res.basic, hL.markedOn ctrl b.closed (m := m ∘ Prod.fst)
    (.of_forall fun y => hm y.1), fun r hr => ?_⟩
  exact le_of_forall_gt_imp_ge_of_dense fun t ht => res.price hr (bound hr ht)

theorem convex
    [JetLaw] [T.Laws] [W.Scaled]
    : Convex ℝ (pool P E T b M) := by
  rintro x ⟨q, m, hq, hm, hx⟩ y ⟨r, n, hr, hn, hy⟩ a d ha hd he
  obtain ⟨A, rfl⟩ := W.N.exists_rk_eq ha
  obtain ⟨D, rfl⟩ := W.N.exists_rk_eq hd
  have qa := hq.right A
  have rd := hr.right D
  have h := qa.plus rd
  rw [one_mul, one_mul, he] at h
  refine
    ⟨_, _, h, (hm.right b.closed hq.typed A).plus
      (hn.right b.closed hr.typed D) b.closed qa.toCore rd.toCore, ?_⟩
  intro p hp
  rw [qa.price_plus rd hp, hq.price_right A hp, hr.price_right D hp, mul_comm _ A.rk,
    mul_comm _ D.rk]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha) (mul_le_mul_of_nonneg_left (hy p hp) hd)

theorem dominates
    [UPTheory] [C05.Coupling] [WallFreezeTheory] [JetLaw] [PacketRF.Pricing]
    [T.Laws] [T.CouplingInput] [W.Scaled] {D₀ : ℕ → ℕ}
    {C : Controls E} (H : Facility W P C)
    (hp : ∀ d : State W P E, d.Valid 1 →
      Optimization.Extreme (attainable W P E M) (d.cash M) → HasSupply D₀ b (d.window b.s)) :
    attainable W P E M ⊆ pool P E T b M := by
  obtain ⟨K, hK, c, hc⟩ := cashCompact M H
  have nn : ∀ x ∈ attainable W P E M, 0 ≤ x := by
    rintro _ ⟨d, hd, rfl⟩
    exact hd.cash_nonneg M
  refine Optimization.dominates hc nn (closed H) convex ?_ ?_
  · rintro x y hxy ⟨q, m, hq, hm, le⟩
    exact ⟨q, m, hq, hm, fun _ hr => (le _ hr).trans (hxy _)⟩
  intro x hx
  obtain ⟨d, hd, rfl⟩ := hx.mem
  exact promotion T H (hp d hd hx)

end Optimize

/-- Use one facility for seeding, promotion, optimization and return. -/
theorem by_rounds [Builder.Whiskering.Available] [WallTheory] [WallFreezeTheory] [UPTheory]
    [C05.Coupling] [MachineTheory] [JetLaw] [PacketRF.Pricing] [PacketRF.Shortening] : Service where
  lift := by
    intro T _ _ W _ _ _ _ _ _ P _ E K D q good sep init _ _ hc
    obtain ⟨b, -, sub⟩ := Blocks.covering hc
    obtain ⟨C, H⟩ := MachineTheory.facility W P E good
    obtain ⟨M, supply⟩ := exists_supply (W := W) (P := P) (E := E) b sep
    obtain ⟨d, hd, hf⟩ := seed H init
    obtain ⟨r, m, hr, hm, h⟩ := Optimize.dominates (T := T) (b := b) H supply ⟨d, hd, rfl⟩
    have full : r.Full b.s 1 K :=
      ⟨hr, (hf b.s).K_nonneg, fun p hv => (h p hv).trans ((hf b.s).priceBound hv)⟩
    exact exit H full hm sub

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
