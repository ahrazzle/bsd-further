/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.LEX.Enlarge
public import OAI.NumberTheory.EllipticRank.LEX.Seat

/-! Assigning roots to a raw product context. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)

namespace Env
variable {E : Env}

/-- Physical deployment of an arbitrary ordinary price context. -/
abbrev Roster (E : Env) (c : Ctx E.flow) := E.Batch (XKit.item c)

namespace Roster

variable {c : Ctx E.flow} (x : E.Roster c)

/-- Root chart. -/
abbrev chart := Chart.roots x.roots

/-- Vector of allocated symbols assembled in context form. -/
def vec := c.symbols.symm ∘ x.sym

@[simp] lemma sym_vec (i) : c.sym i ∘ x.vec = (x.seat i).sym :=
  funext fun ω => congrFun (c.symbols.apply_symm_apply (x.sym ω)) i

lemma uses_vec : Uses x.chart x.vec := x.uses.map _
lemma on_vec : On x.roots x.vec := x.on_roots.map _

/-- Context desk i placed at this spot of the chart. -/
def idx : c.I ≃ ↥x.chart :=
  Equiv.ofBijective (fun i => ⟨Spot.root (x.root i),Chart.mem_roots.mpr (x.mem i)⟩)
    (by
      constructor
      · exact fun _ _ e => x.inj (Spot.root.inj (congrArg Subtype.val e))
      · rintro ⟨p,m⟩
        obtain ⟨r,l,rfl⟩ := Finset.mem_map.mp m
        change r ∈ (x.roots : Set E.Root) at l
        rw [Batch.coe_roots] at l
        obtain ⟨i,rfl⟩ := l
        exact ⟨i,rfl⟩)

/-- Index this product by the original desks before transporting it to
the enumeration chosen for the chart. -/
abbrev ordered := Ctx.ofFamily (F := E.flow) fun i => (x.idx i).val.bundle

def tab : x.ordered.Rename x.chart.ctx where
  key := x.idx.trans x.chart.enum.symm
  agrees i := congrArg (fun p : x.chart => p.val.bundle)
    (x.chart.enum.apply_symm_apply (x.idx i)).symm

def toDesk : x.ordered.Ω ≃ c.Ω :=
  (Equiv.piCongrRight fun i => (x.seat i).read).trans c.symbols.symm

def symEq : x.chart.ctx.Ω ≃ c.Ω := x.tab.send.symm.trans x.toDesk

lemma toDesk_sym (i : c.I) (ω) :
    c.sym i (x.toDesk ω) = (x.seat i).read (x.ordered.sym i ω) := by
  exact congrFun (c.symbols.apply_symm_apply (fun j => (x.seat j).read (x.ordered.sym j ω))) i

lemma vec_emb : x.vec ∘ x.chart.emb = x.symEq := by
  funext ω
  apply c.symbols.injective
  funext i
  change (c.sym i ∘ x.vec) _ = c.sym i (x.toDesk (x.tab.send.symm ω))
  rw [toDesk_sym, sym_vec]
  refine congrArg (x.seat i).read (eq_of_heq ?_)
  have hi : (x.chart.enum (x.tab.key i)).val = Spot.root (x.root i) :=
    congrArg Subtype.val (x.chart.enum.apply_symm_apply (x.idx i))
  refine HEq.trans (b := (x.chart.enum (x.tab.key i)).val.sym (x.chart.emb ω)) ?_ ?_
  · rw [hi]; rfl
  · erw [Chart.emb_enum]
    exact (cast_heq ..).symm.trans (heq_of_eq (x.tab.symm_apply i ω).symm)

abbrev backing (i) :
    (XKit.item x.ordered i).Ω ≃ (XKit.item c i).Ω := (E.code _).back

def back : XKit.labels x.ordered ≃ XKit.labels c :=
  Equiv.piCongrRight x.backing

def labEq : XKit.labels x.chart.ctx ≃ XKit.labels c :=
  (XKit.indexLabel x.ordered x.chart.ctx x.tab.key x.tab.agrees).symm.trans x.back

open XCfg

lemma ordered_iso (s) :
    (XKit.rig x.ordered s).Iso (XKit.rig c s) x.toDesk x.back where
  port := by
    funext r
    apply c.symbols.injective
    funext i
    change c.sym i (x.toDesk _) = c.sym i ((XKit.rig _ _).port _)
    rw [toDesk_sym, XKit.rig_sym, XKit.rig_sym]
    exact (x.seat i).iso.comm _
  shot κ := by
    rw [XKit.rig_shot, XKit.rig_shot, map_sum]
    symm
    refine Finset.sum_congr rfl fun i _ => ?_
    have q : (XKit.item x.ordered i).reel.Iso
        (XKit.item c i).reel (x.seat i).read (x.backing i) := (x.seat i).iso
    rw [q.shot, ← XShot.pull_shift, XShot.pull_pull, XShot.pull_pull]
    rfl

lemma iso (s) :
    (XKit.rig x.chart.ctx s).Iso (XKit.rig c (s ∘ x.tab.key)) x.symEq x.labEq :=
  (x.tab.iso s).symm.trans (x.ordered_iso _)

lemma atQ (v : E.Mode) (s : E.Spot → ℝ) (T : Test (E.port v) c.Ω) :
    x.chart.atQ v s (T.pull x.vec) =
      c.Q v (fun i => E.D * s (x.idx i).val) (T.dil E.D) / E.Z := by
  rw [Chart.atQ,Test.pull_dil,Test.pull_pull,vec_emb,XKit.Q_eq,XKit.Q_eq]
  refine congrArg (· / E.Z) ?_
  have he : (fun i => E.D * s (x.chart.enum i).val) ∘ x.tab.key =
      fun i => E.D * s (x.idx i).val := by
    funext i
    exact congrArg (fun p => E.D * s p.val) (x.chart.enum.apply_symm_apply (x.idx i))
  rw [← he]
  exact XLab.pay_iso _ (x.iso _) (XKit.rig_run c _) _

lemma feed_le_reveals (t : E.Spot → ℝ) (s : c.I → ℝ)
    (e : ∀ i, t (x.idx i).val = s i) {P : Flow.Ports} :
    widen (J := P) (x.chart.feed t) ≤ (c.reveals s).pull x.vec := by
  rw [Chart.feed,map_sum,Test.sum_le]
  suffices j : ∀ p : ↥x.chart,
      Test.exact (t p.val) p.val.sym ≤ (c.reveals (P := P) s).pull x.vec by
    intro p m
    rw [widen_exact]
    exact j ⟨p,m⟩
  intro p
  obtain ⟨i,rfl⟩ := x.idx.surjective p
  rw [e]
  refine le_trans ?_ (Test.pull_mono (c.exact_sym_le s i) x.vec)
  rw [Test.exact_pull,sym_vec]
  exact Test.exact_le.mpr fun _ _ a => (x.seat i).read.injective (a.eq le_rfl)

lemma feed_value (t : E.Spot → ℝ) :
    ∑ p ∈ x.chart, t p * p.e =
      ∑ i, t (x.idx i).val * E.rate (XKit.item c i) := by
  rw [← Finset.sum_attach]
  symm
  refine Fintype.sum_equiv x.idx _ _ fun i => ?_
  exact congrArg (_ * ·) (x.seat i).e.symm

lemma exists_feed (s : c.I → ℝ) :
    ∃ t : E.Spot → ℝ, ∀ i, t (x.idx i).val = s i := by
  let f (i) := (x.idx i).val
  have h : Function.Injective f := fun _ _ e => x.idx.injective (Subtype.ext e)
  exact ⟨Function.extend f s 0,fun _ => h.extend_apply ..⟩

end Roster

namespace Trace

variable {τ : E.Trace} {v : E.Mode} {X Y : Test (E.port v) E.Ω}

lemma Valid.q_congr (V : τ.Valid v X) (l : X ≤ Y) (r : Y ≤ X) :
    τ.q v X = τ.q v Y := by
  have W := V.equivalent (Test.stamp_mono _ r) (Test.stamp_mono _ l)
  exact le_antisymm (V.mono W l) (W.mono V r)

lemma Good.p_congr {A B} (g : τ.Good A) (l : A ≤ B) (r : B ≤ A) : τ.p A = τ.p B :=
  g.cold.q_congr l r

lemma start_feed {s : Finset E.Root} (h : Scoped (Chart.roots s) X)
    (t) (l : widen ((Chart.roots s).feed t) ≤ X) :
    (start s).Valid v X ∧
    (start s).q v X = (Chart.roots s).atQ v t X + ∑ p ∈ Chart.roots s, t p * p.e := by
  have V : (start s).Valid v X :=
    valid_start h.roots_based (by simpa using Test.stamp_mono 0 l)
  exact ⟨V, (V.q_congr Test.snd_le (Test.add_le.mpr ⟨l,le_rfl⟩)).trans (start_q h t)⟩

end Trace

namespace Roster
variable {c : Ctx E.flow} (x : E.Roster c)
open Trace

lemma start_raw (v : E.Mode) (s) {T : Test (E.port v) c.Ω} (h : c.reveals s ≤ T) :
    (start x.roots).Valid v (T.pull x.vec) ∧
    (start x.roots).q v (T.pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (XKit.item c i) := by
  obtain ⟨t,e⟩ := x.exists_feed s
  obtain ⟨V,q⟩ := start_feed (Scoped.pull x.uses_vec T) t
    ((x.feed_le_reveals t s e).trans (Test.pull_mono h x.vec))
  refine ⟨V,q.trans ?_⟩
  rw [x.atQ,x.feed_value]
  simp only [e]

attribute [local instance] XKit.flow_laws

lemma start_price (v : E.Mode) (s) (T : Test (E.port v) c.Ω) :
    (start x.roots).q v ((c.reveals s + T).pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (XKit.item c i) := by
  rw [(x.start_raw v s Test.fst_le).2, Test.add_dil,
    show (c.reveals (P := E.port v) s).dil E.D = c.reveals (fun i => E.D * s i) by
      simp [Flow.Ctx.reveals],
    add_comm (c.reveals _), c.Q_add_eq _ _ Test.snd_le]

lemma feed_vec (d) : rootsTest x.roots d ≤ tap x.vec d := by
  have h : c.reveals (fun _ => d) ≤ Test.exact d (P := plain) (@id c.Ω) :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  simpa [tap] using (x.feed_le_reveals (fun _ => d) _ (fun _ => rfl)).trans (Test.pull_mono h _)

lemma good_vec (d) : (start x.roots).Good (tap x.vec d) :=
  good_start (Based.exact_iff.mpr x.on_vec) (x.feed_vec _)

lemma starts_zero (v : E.Mode) (T : Test (E.port v) c.Ω) :
    (start x.roots).q v (Test.exact 0 x.vec + T.pull x.vec) =
      c.Q v 0 (T.dil E.D) / E.Z := by
  let Y : Test (E.port v) c.Ω := Test.exact 0 id
  have l : c.reveals 0 ≤ Y :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  have q := (x.start_raw v 0 (T := Y + T) (l.trans Test.fst_le)).2
  have z : c.Q v 0 (Y + T.dil E.D) = c.Q v 0 (T.dil E.D) := by
    rw [add_comm]
    exact c.Q_add_eq _ _ ((c.exact_id_le_reveals (fun _ => le_rfl)).trans Test.snd_le)
  simpa [Y,z,show (fun _ : c.I => (0:ℝ)) = 0 from rfl] using q

lemma H_start {F : Type} (f : c.Ω → F) :
    (start x.roots).H (tap x.vec) (f ∘ x.vec) = c.ent f * (E.D / E.Z) := by
  refine (x.starts_zero none (.exact 1 f)).trans ?_
  have e : c.Q none 0 ((Test.exact 1 f).dil E.D) = E.D * c.ent f := by
    simpa only [smul_zero,Test.dil,Flow.Ctx.ent] using XKit.cold_scale c 0 (.exact 1 f) E.D_pos.le
  rw [e]; ring

end Roster
end Env
end OAI.NumberTheory.EllipticRank.LEX
