/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-! # When a scalar specializes to the first axis

The domain covers alongside the depth line. The scalar sends the
domain integrally to the line.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Sheet.Ob Sheet.Arr Filter Topology

variable {W : Coh} [W.Strict] {q : W.Place} {t : ℝ}

lemma le_of_down_lt {A} {U V : W.C.Cut} (a : W.Bundle A) (ht : 0 ≤ t)
    (u : U ≤ (q.red t A).full) (v : V ≤ (q.red t A).full)
    (h : ∀ s, 0 < s → s < t → (q.down t s A).map U ≤ (q.down t s A).map V) :
    U ≤ V := by
  rcases ht.eq_or_lt with rfl|p
  · rw [red_zero, full_zero] at u
    exact u.trans bot_le
  have c := (q.tor_red ht A).strict
  refine (c.gap_eq_zero u).mp (le_antisymm ?_ (c.gap_nonneg u V))
  have l : Tendsto (fun s => q.weight*t*W.r A - q.weight*s*W.r A) (𝓝[<] t) (𝓝 0) :=
    (sub_self _ : q.weight*t*W.r A - _ = 0) ▸
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul tendsto_const_nhds)
  apply ge_of_tendsto l
  filter_upwards [Ioo_mem_nhdsLT p] with s ⟨ps,st⟩
  have f := q.down_on ps.le st.le A
  have k : (q.down t s A).ker ≤ (q.red t A).full := by wt
  have sub := (map_le_iff_le_comap (by rwa [f.src] : U ≤ (q.down t s A).src.full)).mp (h s ps st)
  rw [Arr.comap_map, f.src, inf_eq_left.mpr v, sup_comm] at sub
  refine (c.gap_mono_left (sup_le v k) sub V).trans ?_
  have g := c.gap_sup_left_le v k ⊥
  rw [sup_bot_eq, Charge.gap_bot] at g
  apply g.trans
  rw [← q.d_red ht a, ← q.d_red ps.le a, W.d_epi_eq f (by wt), add_sub_cancel_left]

lemma spec_le_of_lt {A X Y} (x : q.Dom A X) (y : q.Dom A Y) (ht : 0 ≤ t)
    (h : ∀ s, 0 < s → s < t → q.spec s A X ≤ q.spec s A Y) :
    q.spec t A X ≤ q.spec t A Y :=
  le_of_down_lt x.bundle ht (x.spec_le ht) (y.spec_le ht) (fun s p l => by
    rw [x.down_spec p.le l.le, y.down_spec p.le l.le]
    exact h s p l)

lemma spec_eq_of_lt {A X Y} (x : q.Dom A X) (y : q.Dom A Y) (ht : 0 ≤ t)
    (h : ∀ s, 0 < s → s < t → q.spec s A X = q.spec s A Y) :
    q.spec t A X = q.spec t A Y :=
  le_antisymm (spec_le_of_lt x y ht fun s p l => (h s p l).le)
    (spec_le_of_lt y x ht fun s p l => (h s p l).ge)

lemma specializes_axis {f : W.G.Arr} (r : W.Rational 1 1 f) (ht : 0 ≤ t)
    (e : ∀ s, 0 < s → s < t →
      q.spec s (1 ⊞ 1) f.graph = q.spec s (1 ⊞ 1) ((1 : W.G.Ob).inl 1).im) :
    W.Integral (W.domain 1 1 f) (q.line (-t)) f ∧
    (W.incl (W.domain 1 1 f) 1).im ⊔ (W.incl (q.line (-t)) 1).im = (1 : W.C.Ob).full := by
  have ax := W.bundle_one.reg_full.map_inl W.bundle_one
  have sat := W.bundle_one.reg_full.sat_map_inl W.bundle_one
  rwₒ [W.sat_full, map_full] at sat
  rwₒ [map_full, W.η.ob_one] at ax sat
  have h := spec_eq_of_lt (r.graph.dom q) (ax.dom q) ht e
  rw [r.graph.spec_eq_reduce q ht, ax.spec_eq_reduce q ht, sat, r.sat_graph] at h
  have b : W.Below (q.line (-t)) 1 := by rw [← q.zero]; exact q.mono (neg_nonpos.mpr ht)
  rw [b.integral_iff r.integral, ← q.incoming_one]
  have k := q.ker_reduce t 1
  unfold power at k
  have := r.below
  have := r.integral
  have l : Ob.fst 1 1 :ₒ (1 : W.C.Ob) ⊞ 1 ⟶ 1 := by wt
  have r' : Ob.snd 1 1 :ₒ (1 : W.C.Ob) ⊞ 1 ⟶ 1 := by wt
  have l₁ := q.redArr_reduce t l
  have l₂ := q.redArr_reduce t r'
  rw [← im_comp, ← im_comp] at h
  -- Project the reduced graph onto each coordinate before pulling back.
  have x := congrArg (fun U => (q.redArr t (Ob.fst 1 1)).map U) h
  have y := congrArg (fun U => (q.redArr t (Ob.snd 1 1)).map U) h
  rw [← im_comp, ← im_comp, ← Arr.comp_assoc, ← Arr.comp_assoc, l₁, Arr.comp_assoc, Arr.comp_assoc,
    fst_comp_pair (by wt) (by wt), fst_inl, im_comp, im_comp, im_id] at x
  rw [← im_comp, ← im_comp, ← Arr.comp_assoc, ← Arr.comp_assoc, l₂, Arr.comp_assoc, Arr.comp_assoc,
    snd_comp_pair (by wt) (by wt) (by wt), snd_inl, im_comp, im_comp, im_zero, Arr.map_bot] at y
  rw [← k]
  constructor
  · intro z hz
    refine mem_ker.mpr ⟨by apply Cut.mem_of_le _ hz; wt, ?_⟩
    have hz' := (q.reduce t 1).mem_map_of_mem hz
    rwa [y, Cut.mem_bot] at hz'
  · have eq := congrArg (q.reduce t 1).comap x
    rw [Arr.comap_map, Arr.comap_map] at eq
    have s : (q.reduce t 1).src = 1 := by wt
    have u : (W.incl (W.domain 1 1 f) 1).im ≤ full 1 := by wt
    have v : (q.reduce t 1).ker ≤ full 1 := by wt
    rwa [s, inf_eq_left.mpr u, inf_idem, sup_eq_right.mpr v, sup_comm] at eq

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
