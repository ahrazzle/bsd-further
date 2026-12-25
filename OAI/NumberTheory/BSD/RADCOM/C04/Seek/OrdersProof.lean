/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Deck
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Upward

/-!
# The order bound

Apply the upward gap lemma with regression on the whole deck.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.C04.Join

private lemma cap {X : Type*} [Flags X] {x : X} {a b} :
    InCap a b (canonical x) ↔ InCap a b x := by
  simp only [InCap, ← canonical_anchor (X := X), canonical_le_canonical]

/-- Test estimates at restriction to the peak of a usable deck. -/
public theorem Ready.hitOrders {E : Curve} {g} {s : Play E g} (h : s.Ready)
    {todo deck z} (d : s.Usable todo deck) (hz : Window s.n z) : s.HitOrders todo deck z := by
  constructor
  · intro f x hx hf
    exact (h.pool_tail d hz f hx hf).trans (by lcash only [h.huge, h.g_le, h.N_lo, h.wp todo] unfold [Window])
  · intro f g hf hg split le
    unfold H
    rw [← canonLift_canonical, ← canonLift_canonical]
    apply le_trans (gap_upward (η := s.weight todo / N s.n ^ 2)
      (Isometry.of_dist_eq h.link.gauss.map_dist) h.link.gauss.zero ?_
      (by lcash only [h.huge, h.g_le] unfold [Window]) (cap.mpr hf) (cap.mpr hg) (canonical_le_canonical.mpr le)
      (by intro t; rw [cut_canonical]; exact split t))
    · have a : (s.n:ℝ) - -s.n ≤ N s.n := by
        have b : 2 * (s.n:ℝ) ≤ N s.n := by lcash only [h.huge, h.n_pow]
        linarith
      lcash only [a, h.Np, h.wp todo]
    intro U
    obtain ⟨a,ea⟩ := (canonicalEquiv s.A.X).surjective (ind U)
    change canonical a = _ at ea
    rw [← ea, canonLift_canonical, ← anchor_zero]
    have ha : InCap 0 1 a := cap.mp (ea.symm ▸ inCap_ind U)
    exact h.pool_tail d hz a (neg_nonpos.mpr h.np.le)
      ⟨ha.1,le_trans ha.2 (anchor_mono h.np')⟩

end OAI.NumberTheory.BSD.RADCOM.Find.Play
