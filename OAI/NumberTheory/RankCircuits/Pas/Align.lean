/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Ramp
public import OAI.NumberTheory.RankCircuits.Pas.Board.Draft

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S A : NSA.Obj.{0}} [HIdx S]

open HX.Obj.Iso

variable {m n : ℕˢ}

namespace Board

variable {b : Board S V} {d : Dial S V}
variable {x : HP S (HFin m)} {p : HP S (HFin n)} {t : ℤˢ}

namespace Tuned

variable [Nonempty S] {Y : V.Flag} {z : G.R}

/-- If short motion is effectively still on 0 ≤ i < n,
then short and long motion agree on any scalar.
No composition or small-distance hypothesis on the driving dial itself. -/
theorem align
    (hd : b.Tuned d) (hy : Linen b Y)
    (hz : z ≼ₐ[G.res (Q 1000000)] 1)
    (hx : hpOrth x p) (hn : Vol n)
    (hm : (m:ℝˢ) ≺ₐ[Q 1000000] n)
    (still : ∀ i : ℤˢ, 0 ≤ i → i < n →
      Fog z (b.move d x (iconst S i) • Y) Y)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] Igneous.pencilWidth) :
    Fog z (b.move d x (iconst S t) • Y) (b.move d p (iconst S t) • Y) := by
  let k := iconst S t
  let i := hpNode p
  let f := d (drive • i)
  let R := b.wheel d x
  let E := b.shift p (-k)
  have := hp_nonempty p
  have vm : Vol m := by trop only [hm,hn]
  have hi : Ready x i := ⟨vm,hn.node p,hx.node⟩
  have hk : Ready x k := .const vm _ ht
  have hk' : Ready p k := .const hn _ ht
  -- Pack the hypothesis up to a comparison on the long node.
  have hmoves : Fog z (b.move d x i • Y) Y := by
    have := hn.test
    have r := hy.ramp_port p
    apply (r.smul (hd.route_move hi hx)).fog r hz
    intro j
    have a : atPort p i j = iconst S (hval j : ℤˢ) := by
      unfold i
      standardize
      funext; simp
    rw [a]
    exact still _ (by standardize; simp) (by standardize; simp)

  have hc {j} (hj : Ready x j) : Commute (R j) f :=
    hd.wheel_fire hd.self hj hi.loads.driven (hi.free.smul _)
  have feed : Fog z (f • Y) (R (-i) • Y) := by
    rw [move_eq, ← (hc hi).eq] at hmoves
    change Fog z _ (b.wheel d x (-i) • Y)
    rw [hy.fueled.wheel_neg d hi]
    simpa only [← mul_smul,inv_mul_cancel_left] using hmoves.smul (R i)⁻¹
  -- Slide.
  have slide : Draft E (R (-i)) (R (k + -i)) := by
    have h := hd.draft_wheel_slide (by trop only [hy.le]) hx.symm hn hm
      (t := -t) (by push_cast; trop only [ht]) (-1) (by push_cast; trop)
    rw [show iconst S (-t) = -k by unfold k; standardize; rfl, neg_one_smul,neg_one_smul,
      neg_add_rev,neg_neg] at h
    exact h
  have park : Fog z (E • Y) Y :=
    ((hy.shift hn hk'.neg.loads.raw hk'.neg.free).mono hz).fog
  have h := ((dust_mist hy.toLoft slide).mono hz).fog
  rw [mul_smul,mul_smul] at h
  replace h := ((feed.smul E).trans h).trans (park.smul (R (k + -i)))
  rw [show R (k + -i) = R k * R (-i) from hy.fueled.wheel_add d hk hi.neg,mul_smul] at h
  replace h := h.trans (feed.symm.smul (R k))
  rw [← mul_smul,← mul_smul,(hc hk).eq] at h
  replace h := h.symm.smul f⁻¹
  rw [← mul_smul,← mul_smul,inv_mul_cancel_left,← mul_assoc] at h
  rw [move_eq,move_eq,mul_smul,mul_smul]
  exact h.smul _

end Board.Tuned


variable {x : HP S (HFin m)} {p : HP S A} {k : A ⟶ᵢ fixed ℤ}

omit [HIdx S] in
lemma Ready.get (hm : Vol m) (hx : hpOrth x p) (hk : Loads k) :
    Ready x (icomp k (hpGet p)) :=
  ⟨hm, by intro s; rw [icomp_apply]; exact hk _, hx.get.map k⟩
