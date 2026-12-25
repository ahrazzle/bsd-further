/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Pull

/-!
# Coordinate sections in the tower
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space

private abbrev w (i n : ℕ) : HMat ℕ := n • HMat.diagId {i}

private lemma valid_w (i n) : Valid 1 (w i n) :=
  ⟨Nat.one_pos, ((HMat.Standard.diagId _).nsmul _).nsmul _⟩

variable (T : Tower) [T.CoreBridge] (i : ℕ)

private lemma line_w (n : ℕ) :
    T.levelLine 1 (w i n) = (n • (T.curve i).theta KB).pull (T.E.axis KB color i) := by
  rw [w, T.levelLine_nsmul (((HMat.Standard.diagId _).nsmul _)), levelLine, one_pow,
    one_smul, Curve.width_diagId_singleton, Line.pull_nsmul]
  rfl

private def val (n : ℕ) : ((T.curve i).X KB).Fn →ₗ[KB] T.A :=
  T.ofLevel 1 (w i n) ∘ₗ (T.E.axis KB color i).comap.toLinearMap

private lemma on_axis {s} {n : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects) :
    (T.E.axis KB color i).comap s ∈ (T.levelLine 1 (w i n)).sects := by
  rw [line_w]
  exact Line.comap_mem _ _ hs

omit [T.CoreBridge] in
private lemma z_mem : (T.curve i).sz KB ∈ ((1:ℕ) • (T.curve i).theta KB).sects := by
  rw [one_smul]
  exact (T.curve i).sz_mem KB

variable [Seeds T]

private lemma vx : T.sx i = val T i 2 ((T.curve i).sx KB) := Seeds.sx i
private lemma vz : T.sz i = val T i 1 ((T.curve i).sz KB) := by
  rw [Seeds.sz, val, w, one_smul]
  rfl

public lemma sx_bpf : T.Bpf (T.sx i) (T.sz i) := by
  rw [vx, vz]
  apply (T.ofLevel_bpf Nat.one_pos (valid_w i 2).2 (valid_w i 1).2
    (on_axis T i ((T.curve i).sx_mem KB)) (on_axis T i (z_mem T i))).mpr
  intro R P
  exact (T.E.axis KB color i P).x_or_z

public lemma sx_one : T.sx i ∈ T.level 1 ((2:ℕ) • HMat.diagId {i}) ∧
    T.levelSection 1 ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
      (T.E.axis KB color i).comap ((T.curve i).sx KB) :=
  realize (valid_w i 2) (on_axis T i ((T.curve i).sx_mem KB)) (Seeds.sx i).symm

public lemma sz_one : T.sz i ∈ T.level 1 (HMat.diagId {i}) ∧
    T.levelSection 1 (HMat.diagId {i}) (T.sz i) =
      (T.E.axis KB color i).comap ((T.curve i).sz KB) := by
  have h := realize (T := T) (valid_w i 1) (on_axis T i (z_mem T i)) (vz T i).symm
  simpa only [w, one_smul] using h

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
