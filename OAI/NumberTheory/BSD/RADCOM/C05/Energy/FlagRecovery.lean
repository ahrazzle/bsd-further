/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EILimitDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.MonotoneLift
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagConeMetric
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.ValCone

/-!
# Recovery of flags

Lift finite sets of edges in order using the monotone lifting lemma.
Applications to flags include

* about-to-be-visible flags, assuming separate lifts for visible edges;
* degree recovery on flags, including vector-valued.

Flag lifts in these results are uniformly bounded in scores. We also
record that this uniformly bounded representative relation respects
metrics and pairings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {ι : Type*} {l : Filter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]

lemma FChain.finite_edge {X : Type*} [PartialOrder X] [BoundedOrder X] (c : FChain X) :
    {x | c.Edge x}.Finite := by
  refine ((finite_range c.hi).insert ⊥).subset ?_
  rintro x (rfl | ⟨i,rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_range_self _)

namespace RankCone

variable {xs ys : ∀ i, F (L i)} {x y : F M} [l.NeBot]

section ops
variable {r : ι → ℝ} {C : RankCone l L M r}

theorem bRep_zero (C : RankCone l L M r) : C.BRep 0 0 := ⟨uniform_zero, C.limF_zero⟩

theorem Rep.indic {as : ∀ i, L i} {a} (ha : C.Rep as a)
    : C.BRep (fun i => indic (as i)) (indic a) :=
  ⟨uniform_indic _, by rw [C.limF_indic, ha]⟩

end ops

section lim
variable {C : RankCone l L M}

theorem BRep.size (hx : C.BRep xs x) : Tendsto (fun i => size (xs i)) l (𝓝 (size x)) := by
  simpa only [hx.limF] using C.tendsto_size_limF' hx.uniform

theorem BRep.dist (hx : C.BRep xs x) (hy : C.BRep ys y)
    : Tendsto (fun i => dist (xs i) (ys i)) l (𝓝 (dist x y)) := by
  simpa only [hx.limF, hy.limF] using C.tendsto_dist_limF' hx.uniform hy.uniform

theorem BRep.pair (hx : C.BRep xs x) (hy : C.BRep ys y)
    : Tendsto (fun i => pair (xs i) (ys i)) l (𝓝 (pair x y)) := by
  simpa only [hx.limF, hy.limF] using C.tendsto_pair_limF' hx.uniform hy.uniform

end lim
end RankCone

private lemma trivialF [Subsingleton M] (x : F M) : x = 0 := by
  exact cut_ext fun _ => Subsingleton.elim _ _

section lift

open RankCone

variable
  {c : FChain M} {a : c.ι → ℝ} {f : ∀ i, M → L i}
  {m : ∀ i, Monotone (f i)} {b : ∀ i, f i ⊥ = ⊥} {t : ∀ i, f i ⊤ = ⊤}

local notation "cs" => (fun i => c.map (f i) (m i) (b i) (t i))

theorem RankCone.bRep_flag_map
    [l.NeBot]
    {r : ι → ℝ} {C : RankCone l L M r} (hf : ∀ z, c.Edge z → C.Rep (fun i => f i z) z)
    (ha : Antitone a)
    : C.BRep (fun i => (cs i).flag a) (c.flag a) := by
  have hu : Uniform l (fun i => (cs i).flag a) := by
    obtain ⟨A, hA⟩ := (finite_range a).bddBelow
    obtain ⟨B, hB⟩ := (finite_range a).bddAbove
    exact ⟨
      A,
      B,
      Eventually.of_forall fun _ =>
        FChain.inCap_flag ha (fun j => hA (mem_range_self _)) (fun j => hB (mem_range_self _))
    ⟩
  refine ⟨hu, C.limF_eq_of_cut hu fun s => ?_⟩
  simp_rw [FChain.map, FChain.cut_flag_mapOn ha]
  exact hf _ (c.edge_cut_flag ha s)

theorem FChain.eventually_simpleOn_flag_map
    {S : ∀ i, Set (L i)} (hf : ∀ z, c.Edge z → ∀ᶠ i in l, f i z ∈ S i) (ha : Antitone a)
    : ∀ᶠ i in l, SimpleOn (S i) ((cs i).flag a) := by
  filter_upwards [(eventually_all_finite c.finite_edge).mpr hf] with i hi
  refine (cs i).simpleOn_flag ha ?_
  simp only [FChain.map, FChain.edge_mapOn]
  rintro _ ⟨z, hz, rfl⟩
  exact hi z hz

theorem FChain.exists_monotone
    [Nontrivial M]
    (R : (∀ i, L i) → M → Prop) (hex : ∀ z, c.Edge z → ∃ y, R y z)
    (hsup : ∀ ⦃x y z w⦄, R x z → R y w → z ≤ w → R (x ⊔ y) w) (hb : R ⊥ ⊥) (ht : R ⊤ ⊤)
    : ∃ f : ∀ i, M → L i,
      (∀ i, Monotone (f i)) ∧ (∀ i, f i ⊥ = ⊥) ∧ (∀ i, f i ⊤ = ⊤)
        ∧ ∀ z, c.Edge z → R (fun i => f i z) z := by
  obtain ⟨f, m, b, t, h⟩ := exists_monotone_lift_bounded R c.finite_edge hex hsup hb ht
  exact ⟨fun i z => f z i, fun i _ _ h => m h i, congrFun b, congrFun t, h⟩

/-- Lift a finite visible flag using individual visible edge lifts. -/
theorem RankCone.bRep_simpleOn
    [l.NeBot]
    {r : ι → ℝ} {C : RankCone l L M r} {S : ∀ i, Set (L i)} {s : Set M} {x : F M}
    (hx : SimpleOn s x) (hex : ∀ z ∈ s, ∃ y, C.Rep y z ∧ ∀ᶠ i in l, y i ∈ S i)
    (hb : ∀ᶠ i in l, ⊥ ∈ S i) (ht : ∀ᶠ i in l, ⊤ ∈ S i)
    (hsup : ∀ᶠ i in l, ∀ ⦃a b⦄, a ∈ S i → b ∈ S i → a ⊔ b ∈ S i)
    : ∃ xs, C.BRep xs x ∧ ∀ᶠ i in l, SimpleOn (S i) (xs i) := by
  cases subsingleton_or_nontrivial M
  · rw [trivialF x]
    refine ⟨0, C.bRep_zero, ?_⟩
    filter_upwards [hb,ht] with i hb ht
    exact ⟨simple_zero, fun t => by rw [Pi.zero_apply, cut_zero]; split <;> assumption⟩
  · obtain ⟨c, a, -, ha, rfl⟩ := hx.simple.exists_fchain
    obtain ⟨f, m, b, t, h⟩ :=
      c.exists_monotone
        (fun y z => C.Rep y z ∧ ∀ᶠ i in l, y i ∈ S i)
        (fun z hz => hex z <| by obtain ⟨_, rfl⟩ := (c.edge_iff_flag ha).mp hz; exact hx.mem _)
        (by
          rintro y y' _ _ ⟨rfl, hy⟩ ⟨rfl, hy'⟩ h
          refine ⟨(C.lim_sup _ _).trans (sup_eq_right.mpr h), ?_⟩
          filter_upwards [hsup,hy,hy'] with i hi hy hy' using hi hy hy')
        ⟨C.lim_bot, hb⟩ ⟨C.lim_top, ht⟩
    exact ⟨
      fun i => (c.map _ (m i) (b i) (t i)).flag a,
      bRep_flag_map (fun z hz => (h z hz).1) ha.antitone,
      FChain.eventually_simpleOn_flag_map (fun z hz => (h z hz).2) ha.antitone
    ⟩

namespace Deg

variable [l.NeBot] {C : RankCone l L M}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [PartialOrder V]
variable {d : ∀ i, Deg (L i) V} {D : Deg M V} (hd : ∀ᶠ i in l, (d i).EBase) (hD : D.EBase)
include hd hD

omit [CompleteSpace V] in
theorem flagRec_zero : FlagRec C d D 0 0 where
  rep := C.bRep_zero
  reg := hD.finReg_zero
  ev := hd.mono fun _ h => h.finReg_zero
  lim := by
    rw [hD.fd_zero]
    exact tendsto_const_nhds.congr' (hd.mono fun _ h => h.fd_zero.symm)

theorem flagRec_flag_map
    (hf : ∀ z, c.Edge z → Recover l C.Rep d D (fun i => f i z) z) (ha : Antitone a)
    : FlagRec C d D (fun i => (cs i).flag a) (c.flag a) where
  rep := bRep_flag_map (fun z hz => (hf z hz).rep) ha
  reg := c.simpleOn_flag ha (fun z hz => (hf z hz).reg)
  ev := FChain.eventually_simpleOn_flag_map (fun z hz => (hf z hz).ev) ha
  lim := by
    rw [show D.fd (c.flag a) = _ from c.integral_layer_flag ha hD.deg_bot]
    exact (tendsto_finsetSum _ (fun j _ =>
        ((hf _ (c.edge_hi j)).lim.sub (hf _ (c.edge_lo j)).lim).const_smul (a j))).congr'
      (hd.mono fun i h => ((cs i).integral_layer_flag ha h.deg_bot).symm)

theorem exists_flagRec
    (hex : ∀ z, D.Reg z → ∃ y, Recover l C.Rep d D y z)
    (hsup : ∀ ⦃x y z w⦄,
      Recover l C.Rep d D x z → Recover l C.Rep d D y w → z ≤ w → Recover l C.Rep d D (x ⊔ y) w)
    (hb : Recover l C.Rep d D ⊥ ⊥) (ht : Recover l C.Rep d D ⊤ ⊤)
    {x} (hx : D.FinReg x)
    : ∃ xs, FlagRec C d D xs x := by
  cases subsingleton_or_nontrivial M
  · rw [trivialF x]
    exact ⟨_, flagRec_zero hd hD⟩
  · obtain ⟨k, s, -, hs, rfl⟩ := hx.simple.exists_fchain
    obtain ⟨g, m', b', t', hg⟩ :=
      k.exists_monotone _
        (fun z hz => hex z (by obtain ⟨_, rfl⟩ := (k.edge_iff_flag hs).mp hz; exact hx.reg _))
        hsup hb ht
    exact ⟨fun i => (k.map _ (m' i) (b' i) (t' i)).flag s, flagRec_flag_map hd hD hg hs.antitone⟩

end Deg
end lift

namespace Deg

variable {u : Ultrafilter ι} {C : RankCone u L M}
variable
  {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ} (h : Relax u C.Rep d D) (hd : ∀ᶠ i in u, (d i).EBase)
  (hb : Recover u C.Rep d D ⊥ ⊥) (ht : Recover u C.Rep d D ⊤ ⊤)
include h hd hb ht

lemma Relax.eBase : D.EBase :=
  ⟨h.law C.valCone.repLat (hd.mono fun _ hi => hi.toLaw) hb,ht.reg⟩

theorem Relax.flagRec {x} (hx : D.FinReg x) : ∃ xs, FlagRec C d D xs x :=
  exists_flagRec hd (h.eBase hd hb ht) (fun _ hz => h.upper hz)
    (fun _ _ _ _ h₁ h₂ le =>
      (h.recover_inf_sup C.valCone.repLat (hd.mono fun _ hi => hi.toLaw) h₁ h₂ le).2)
    hb ht hx

end Deg

end OAI.NumberTheory.BSD.RADCOM
