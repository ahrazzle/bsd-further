/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Shift
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.H.Naturality
import OAI.NumberTheory.BSD.RADCOM.EC.H.Serre

/-! Polar embeddings for cohomological shifts. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory UnaryAux Filter

variable {F : Type} [Field F] {X : Space F}

private theorem shifts {u : X ⟶ X} {T : Line X} (h : T.Polar) (hu : (T.pull u).Polar)
    : Shifts u T := by
  have := h.projective
  refine ⟨inferInstance, ?_⟩
  intro m _ _ V
  obtain ⟨a, ha⟩ := h.positive
  obtain ⟨b, hb⟩ := hu.positive
  obtain ⟨d, hd, k, f, hf, e⟩ :=
    ((eventually_ge_atTop (a + b + 1)).and (h.ample.eventually_mono V)).exists
  obtain ⟨j, W, g, hg, s⟩ := Bundle.exists_coker hf e
  have les := Bundle.les hf hg s
  exact ⟨
    d,
    by omega,
    Fin k,
    inferInstance,
    inferInstance,
    Fin j,
    inferInstance,
    inferInstance,
    W,
    ⟨{
      f := f
      g := g
      hf := hf
      hg := hg
      comp := s.zero
      exactΓ := Bundle.Γmap_exact hf hg s
      inj' := Bundle.Γmap_injective _ (s.map _).mono
      acyclic' := by
        rw [Bundle.pull_twist, Line.pull_nsmul]
        exact (hb d (by omega)).1.copies
      delta := Bundle.delta hf hg
      delta' := Bundle.delta (Bundle.comap_mem u hf) (Bundle.comap_mem u hg)
      exact := les.exact_c
      exact' := (Bundle.les _ _ (s.map _)).exact_c
      surj q := Ex.surj (les.exact_a q) ((ha d (by omega)).1.copies (q + 1) q.succ_ne_zero)
      pull _ x := (Bundle.Hpull_delta hf hg s u x).symm
    }⟩
  ⟩

/-- Cohomological input for multiplication: embedding and degree shifting. -/
public theorem shifts_pi {ι : Type} [Fintype ι] (E : ι → Curve)
    [IsAlgClosed F] [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n : F) ≠ 0) :
    Shifts (n • 𝟙 _) (box (fun i => (E i).theta F)) := by
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  apply shifts
  · exact Line.polar_pi _ (fun i => (E i).theta_polar F)
  rw [pull_box _ (fun i => n • 𝟙 ((E i).X F)) _ (fun _ => rfl)]
  apply Line.polar_pi
  intro i
  have hn2 := sq_pos_of_ne_zero hn'
  apply (((E i).theta_polar F).nsmul (show 0 < (n ^ 2).toNat by omega)).of_pic
  apply (Line.HasDiv.nsmul_theta _).pic_eq
  rw [Int.toNat_of_nonneg (sq_nonneg _)]
  simpa using (Line.HasDiv.theta (E := E i) (F := F)).pull_int n

end OAI.NumberTheory.BSD.RADCOM
