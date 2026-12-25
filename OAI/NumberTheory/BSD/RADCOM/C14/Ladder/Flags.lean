/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer

/-! # Normalized flags and ladders -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C14 OAI.NumberTheory.HeckeWeil.AR Filter

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob} {x : C.NFlag}
variable {F : ℝ → C.Cut} {a b : ℝ}

namespace Sheet.NFlag

theorem Simple.ladder (hx : x.Simple) (h : x.host = X) : Ladder X.full x.cut where
  step := Stepped.of_anti x.anti (simple_iff_finite.mp hx) hx.cut_left
  anti := x.anti
  full := by
    obtain ⟨a,b,cap⟩ := hx.inCap
    subst X
    exact (eventually_le_atBot a).mono fun _ => cap.cut_top
  nil := by
    obtain ⟨a,b,cap⟩ := hx.inCap
    exact (eventually_gt_atTop b).mono fun _ => cap.cut_bot

theorem InCap.floor (cap : x.InCap a b) (h : x.host = X) :
    x.cut a = X.full :=
  (cap.cut_top le_rfl).trans (congrArg _ h)

theorem InCap.ceil (cap : x.InCap a b) : Ceil x.cut b :=
  fun _ => cap.cut_bot

theorem Simple.cap (hx : x.Simple) (h : x.host = X)
    (lo : x.cut a = X.full) (hi : Ceil x.cut b) : x.InCap a b := by
  rwₒ [inCap_iff h, le_iff_cut, le_iff_cut]
  simp_rw [cut_anchor]
  exact ⟨(hx.ladder h).rung_le lo, (hx.ladder h).le_rung hi⟩

theorem Simple.pay_inf (hx : x.Simple) (h : x.host = X) {U} (hu : U ≤ X.full) :
    pay (fun t => len (x.cut t ⊓ U)) = X.rk * x.pair (X.indic U) := by
  obtain ⟨a,b,cap⟩ := hx.inCap
  have hab := le_max_right b a
  have cap' := cap.mono le_rfl (le_max_left b a)
  rw [(hx.ladder h).pay_formula (cap'.floor h) cap'.ceil (fun V => len (V ⊓ U)),
    intervalIntegral.integral_of_le hab, pair_layer h cap' hu, inf_eq_right.mpr hu]
  simp

theorem Simple.pay_len (hx : x.Simple) (h : x.host = X) :
    pay (fun t => len (x.cut t)) = X.rk * x.mean := by
  rw [← pair_full h, ← hx.pay_inf h le_rfl]
  exact pay_congr fun t => by rw [inf_eq_left.mpr ((hx.ladder h).le t)]

end Sheet.NFlag

namespace C14.Ladder

/-- The flag built from a ladder below `X.full` has the ladder as its levels.
The levels can be assembled into a flag because a ladder is antitone, locally
constant from the left, equal to `X.full` far to the left and `⊥` far to the right. -/
theorem cut_flag (f : Ladder X.full F) : (X.flag F).cut = F := by
  let g : ℝ → NC X := fun t => ⟨F t, f.le t⟩
  have hg : IsFil g := by
    obtain ⟨a, ha⟩ := eventually_atBot.mp f.full
    obtain ⟨b, hb⟩ := eventually_atTop.mp f.nil
    apply isFil_bounded (X := OAI.NumberTheory.ShaFiniteness.F (NC X)) g f.anti _ a b
    · exact fun t ht => NC.ext (ha t ht)
    · exact fun t ht => NC.ext (hb t ht.le)
    · intro t
      exact continuousWithinAt_const.congr_of_eventuallyEq
        ((f.step.left t).mono fun s hs => NC.ext hs) rfl
  apply NFlag.cut_flag
  refine ⟨⟨X, assemble _ g⟩, rfl, ?_⟩
  ext1 t
  flag_at X
  rw [cut_assemble hg]

theorem simple (f : Ladder X.full F) : (X.flag F).Simple := by
  rw [NFlag.simple_iff_finite, f.cut_flag]
  exact f.step.finite

theorem pay_len (f : Ladder X.full F) :
    pay (fun t => len (F t)) = X.rk * (X.flag F).mean := by
  rw [← f.simple.pay_len (X := X) rfl, f.cut_flag]

end C14.Ladder
end OAI.NumberTheory.BSD.RADCOM
