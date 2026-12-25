/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.LEX.Raw
public import OAI.NumberTheory.EllipticRank.LEX.Rename

/-! Disjoint union price formula. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)

namespace Env
variable {E : Env}

namespace Chart
variable [DecidableEq E.Spot]
variable {c d : E.Chart} (g : Disjoint c d)
include g

/-- Enumerate the disjoint union by enumerating its two charts separately. -/
def joinKey : Fin c.card ⊕ Fin d.card ≃ Fin (c ∪ d : E.Chart).card :=
  (Equiv.sumCongr c.enum d.enum).trans
    ((Equiv.Finset.union c d g).trans (enum (c ∪ d)).symm)

lemma join_spot (i : (c.ctx.prod d.ctx).I) :
    ((c ∪ d : E.Chart).enum (joinKey g i)).val =
      Sum.elim (fun j : c.ctx.I => (c.enum j).val) (fun j : d.ctx.I => (d.enum j).val) i := by
  have he := congrArg Subtype.val ((c ∪ d : E.Chart).enum.apply_symm_apply
    (Equiv.Finset.union c d g (Equiv.sumCongr c.enum d.enum i)))
  cases i <;> exact he

def join : (c.ctx.prod d.ctx).Rename (ctx (c ∪ d)) where
  key := joinKey g
  agrees := by
    intro i
    change _ = ((c ∪ d : E.Chart).enum (joinKey g i)).val.bundle
    rw [join_spot]
    cases i <;> rfl

/-- Reading a coordinate after joining retrieves the symbol at the same spot.
The two descriptions of its type agree by the reindexing above. -/
private lemma join_coord (x : (c.ctx.prod d.ctx).Ω) (i : (c.ctx.prod d.ctx).I) :
    HEq ((Sum.elim (fun j : c.ctx.I => (c.enum j).val)
      (fun j : d.ctx.I => (d.enum j).val) i).sym (emb (c ∪ d) ((join g).send x)))
      ((c.ctx.prod d.ctx).sym i x) := by
  rw [← join_spot g i, emb_enum]
  exact (heq_of_eq ((join g).apply i x).symm).trans (cast_heq ..)

lemma join_fst : c.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.fst := by
  funext x i
  exact eq_of_heq (join_coord g x (.inl i))

lemma pull_join_fst {P} {T : Test P E.Ω} (h : Scoped c T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull c.emb).pull Prod.fst := by
  rw [← join_fst g, ← Test.pull_pull (T.pull c.emb), h.emb, Test.pull_pull]

lemma join_snd : d.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.snd := by
  funext x i
  exact eq_of_heq (join_coord g x (.inr i))

lemma pull_join_snd {P} {T : Test P E.Ω} (h : Scoped d T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull d.emb).pull Prod.snd := by
  rw [← join_snd g, ← Test.pull_pull (T.pull d.emb), h.emb, Test.pull_pull]

lemma starts_join (s : E.Spot → ℝ) :
    (fun i => s ((c ∪ d : E.Chart).enum i).val) ∘ (join g).key =
    Sum.elim (fun i : c.ctx.I => s (c.enum i).val) (fun j : d.ctx.I => s (d.enum j).val) := by
  funext i
  have e := congrArg s (join_spot g i)
  cases i <;> exact e

lemma union_atQ (v : E.Mode) (s)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    atQ (c ∪ d) v s (X + Y) = c.atQ v s X + d.atQ v s Y := by
  unfold atQ
  rw [← (join g).reindex]
  erw [starts_join g (fun p => E.D * s p)]
  rw [Test.add_dil, Test.add_pull, Test.add_pull, pull_join_fst g (Scoped.dil_iff.mpr h),
    pull_join_snd g (Scoped.dil_iff.mpr j), XKit.prod_add, add_div]

lemma union_q (v : E.Mode) (u)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    q (c ∪ d) v u (X + Y) = c.q v u X + d.q v u Y :=
  union_atQ g v (fun _ => u) h j

omit g

lemma insert_q (v : E.Mode) {u} {p} (m : p ∉ c) {T : Test (E.port v) E.Ω}
    (h : Scoped c T) {b} (hu : u ≤ b) :
    q (insert p c) v u (T + .exact b p.sym) = c.q v u T + (b-u)*p.e := by
  rw [← Finset.union_singleton, union_q (by simpa) _ _ h
    (Scoped.exact_iff.mpr (Uses.spot (by simp))), single_price _ _ _ hu]

end Chart

lemma Chart.q_sub (v : E.Mode) (u) {c d : E.Chart} (l : c ⊆ d)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    d.q v u T = c.q v u T := by
  classical
  have g : Disjoint c (d \ c) := Finset.disjoint_sdiff
  simpa [Finset.union_sdiff_of_subset l] using union_q g v u h Scoped.zero

end Env
end OAI.NumberTheory.EllipticRank.LEX
