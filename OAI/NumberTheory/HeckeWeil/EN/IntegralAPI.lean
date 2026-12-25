/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws
public import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import OAI.NumberTheory.HeckeWeil.EN.Image
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps
public import OAI.NumberTheory.HeckeWeil.EN.HNState
public import OAI.NumberTheory.HeckeWeil.AR.Arith
public import OAI.NumberTheory.HeckeWeil.AR.Present
public import OAI.NumberTheory.HeckeWeil.AR.Ind

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

namespace Em
export ENProof (val_box box_le_box)
end Em

attribute [simp] ENProof.val_box ENProof.box_le_box

namespace Quasi
export ENProof
  (emit_pull le_push pull_emit emit_push pull_lower push_upper pull_upper pull_cap push_cap
    pull_anchor push_anchor pull_raise push_lowering pull_shift pull_mono pull_sup push_inf
    pull_comp pull_pair pull_neg pull_add pull_tiny gap_pull_push gap_pull len_pull_zero val_twist
    twist_cap ker_twist port_twist sup_twist)
end Quasi

export ENProof (pull_id pull_zero)
attribute [simp] ENProof.pull_id ENProof.pull_zero

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

namespace MonoMap

lemma pull_anchor {G : Geo s} {A B : Reg s} [EA G] [ProjLaw G] {i : Value A B}
    (hi : MonoMap i) {t : ℝ} (ht : 0 ≤ t) :
    pull 0 i (anchor t : Em G B) = anchor t := by
  refine (ENProof.pull_upper hi.quasi ht le_rfl).antisymm ?_
  obtain ⟨r, h⟩ := hi.decoder_exists
  rw [← Em.emit_iff, ← ENProof.emit_congr (ENProof.emBot _) (ENProof.emTop _) h,
    Em.val_anchor]
  exact ((ENProof.pull_emit hi.quasi 0 (anchor t)).trans
    ((Em.lower_iff ..).mpr le_rfl).arrow).map_val r

end MonoMap

namespace Onto

lemma len_inflate_zero {G : Geo s} {A B : Reg s} [EA G] [ProjLaw G] {p : Value A B}
    (hp : Onto p) {y : Em G B} (hy : 0 ≤ y) :
    len (pull 0 p y) = len y := by
  have key (b : ℝ) (hb : 0 ≤ b) {z : Em G B} (hz0 : 0 ≤ z) (hzb : z ≤ anchor b) :
      len (pull 0 p z) = len z := by
    have hpush0 : push b p (anchor 0 : Em G A) = anchor 0 := by
      refine (le_antisymm ?_ (ENProof.push_lower hp.quasi hb le_rfl))
      obtain ⟨r, h⟩ := hp.section_exists
      rw [← Em.emit_iff, ← ENProof.emit_congr (ENProof.emBot _) (ENProof.emTop _) h]
      exact ENProof.eqcomp hp.quasi
        (by rw [Em.val_anchor]; exact ((Em.upper_iff ..).mpr le_rfl).emit _)
        (ENProof.emit_push hp.quasi ..)
    have hgap := ENProof.gap_pull_push hp.quasi (a := 0) (b := b)
      (x := (anchor 0 : Em G A)) (y := z) le_rfl hzb
    rw [hpush0] at hgap
    simp only [anchor_zero] at hgap
    rw [gap_of_ge (by simpa using ENProof.pull_lower hp.quasi 0 z),
      gap_of_ge hz0] at hgap
    simpa only [len_zero, sub_zero] using hgap
  have hcap : Filter.Tendsto (fun b : ℝ => y ⊓ anchor b) Filter.atTop (nhds y) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨z, ⟨_, a, _, h⟩, d⟩ := Metric.mem_closure_iff.mp (BT.tight y) _ (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop a] with b hb
    have e := dist_inf_right_le y z (anchor b)
    rw [inf_of_le_left (h.trans (anchor_mono hb))] at e
    linarith [dist_triangle (y ⊓ anchor b) z y, dist_comm z y]
  have hpull : Filter.Tendsto (fun b : ℝ => pull 0 p (y ⊓ anchor b)) Filter.atTop
      (nhds (pull 0 p y)) :=
    Metric.tendsto_nhds.mpr fun ε hε => (Metric.tendsto_nhds.mp hcap ε hε).mono fun b hb =>
      (ENProof.dist_pull hp.quasi 0 _ _).trans_lt hb
  refine tendsto_nhds_unique ((continuous_len.tendsto _).comp hpull) ?_
  refine ((continuous_len.tendsto _).comp hcap).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with b hb
  exact (key b hb (le_inf hy (by simpa using anchor_mono hb)) inf_le_right).symm

end Onto

/-- Filtration presentation. -/
instance [RecognitionAPI.{1}] (G : Geo s) [ProjLaw G] [Conical G] (A : Reg s) : Flags (Em G A) :=
  recognized _

namespace Sys
export ENProof (arithmetic val_emHN)
end Sys

/-- Bundling the arithmetic structure (optional). -/
abbrev Sys.arith [RecognitionAPI.{1}] (S : Sys s ν) (A : Reg s) : Arith ν where
  X := Em S.G A
  Y v := Em (S.L v) A
  R := S.emR
  h := S.emH
  arith := S.arithmetic A

variable {G : Geo s} {A B : Reg s}

/-- Image on indicators. -/
def pullObj [ProjLaw G] [Conical G] [RecognitionAPI.{1}] (f : Value A B) (U : Obj (Em G B))
    : Obj (Em G A) :=
  cut (pull 0 f (ind U)) 1

end OAI.NumberTheory.HeckeWeil.Ent
