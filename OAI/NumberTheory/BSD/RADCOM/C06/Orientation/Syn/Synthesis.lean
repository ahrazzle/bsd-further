/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Palette
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Compose
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Tests

namespace OAI.NumberTheory.BSD.RADCOM.Ori

open Sheet Pen Syn
open scoped Quaternion

/-! The palette contains all unit labels between any two colors.
We have all labels from M to M, and the label 1 from E to M.
Use reversal and composition. -/

public theorem tests_of_anchors
    [Pen.Laws] [WordService]
    [UPTheory]
    (T : Tower) [T.Laws]
    (C : Sheet) [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.Tag]
    [C.Length] [C.ProductLength] [C.Complete] [C.FullScale] [C.Sat]
    (anchors : Anchors T C) : ∃ Y : Tests T C, Y.Good ∧ Y.Tagged := by
  obtain ⟨a, h⟩ := live_page anchors
  refine Syn.tests h fun c d q hq => ?_
  have src (b : Color) : Has a b .M 1 := by
    cases b with
    | E => exact ⟨a.pick .E, by simp, h.val_x⟩
    | M => exact has_mm h norm_one
  have tgt : Has a .M d 1 := by simpa using has_rev h norm_one (src d)
  have half : Has a c .M q := by simpa using has_mul h hq norm_one (has_mm h hq) (src c)
  simpa using has_mul h norm_one hq tgt half

end OAI.NumberTheory.BSD.RADCOM.Ori
