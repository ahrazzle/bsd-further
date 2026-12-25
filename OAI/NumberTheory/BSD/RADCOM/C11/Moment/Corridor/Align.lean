/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Strike
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.MonotoneLift

/-!
# Aligned optimizers at a generic strike

For increasing anchors, maximize degree plus intersection bonus minus
length charge. Choose a common strike and increasing maximizers.
The increasing choice follows by taking cumulative joins.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR Set
variable {L : Type*} [RankLat L] {d : Deg L ℝ}

structure Pinned {L : Type*} [SemilatticeInf L] [Len L] (d : Deg L ℝ) (c t : ℝ) (A U : L)
    : Prop where
  reg : d.Reg U
  le {y} (hy : d.Reg y) : d.deg y - d.deg U + c * (len (y ⊓ A) - len (U ⊓ A)) ≤ t * (len y - len U)

theorem Pinned.sup
    {A B U V : L} {c t : ℝ}
    (hd : d.Law) (hc : 0 ≤ c) (hu : Pinned d c t A U) (hv : Pinned d c t B V) (hle : A ≤ B)
    : Pinned d c t B (U ⊔ V) where
  reg := hd.sup hu.reg hv.reg
  le {y} hy := by
    have h : len (U ⊓ A) + len (V ⊓ B) ≤ len ((U ⊓ V) ⊓ A) + len ((U ⊔ V) ⊓ B) := by
      rw [← len_val]
      refine add_le_add
        (len_mono (le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)))
        (len_mono (sup_le ?_ ?_))
      · exact inf_le_inf le_sup_left hle
      · exact inf_le_inf le_sup_right le_rfl
    linarith only [hu.le (hd.inf hu.reg hv.reg), hv.le hy,
      hd.supermod hu.reg hv.reg, mul_le_mul_of_nonneg_left h hc,
      congrArg (t * ·) (len_val U V)]

theorem Strike.ae_pinned
    (h : Strike d) (hd : d.Feasible) {A : L} (ha : d.Reg A) {c : ℝ} (hc : 0 ≤ c)
    : ∀ᵐ t, ∃ U, Pinned d c t A U := by
  have hf : (d.plus fun y => c * len (y ⊓ A)).Feasible := {
    nonempty := ⟨A, ha⟩
    bdd :=
      let ⟨C, hC⟩ := hd.bdd
      ⟨
        C + c * len A,
        fun _ hy => add_le_add (hC hy) (mul_le_mul_of_nonneg_left (len_mono inf_le_right) hc)
      ⟩
  }
  filter_upwards [h A ha c hc] with t ht
  obtain ⟨U, hu, e⟩ := ht
  refine ⟨U, hu, fun {y} hy => ?_⟩
  have hv := (hf.score_le_H t (x := y) hy).trans_eq e.symm
  simp only [Deg.score, Deg.plus] at hv
  linarith only [hv]

theorem Strike.align
    (h : Strike d) (hd : d.Law) (hf : d.Feasible)
    {γ : Type*} [Preorder γ] [Finite γ]
    {A : γ → L} (ha : ∀ i, d.Reg (A i)) (hm : Monotone A)
    {c : ℝ} (hc : 0 ≤ c)
    {a b : ℝ} (hab : a < b)
    : ∃ t ∈ Ioo a b, ∃ z : γ → L, Monotone z ∧ ∀ i, Pinned d c t (A i) (z i) := by
  classical
  have hae : ∀ᵐ t, ∀ i, ∃ U, Pinned d c t (A i) U :=
    ae_all_iff.mpr fun i => h.ae_pinned hf (ha i) hc
  have hfreq : ∃ᵐ t, t ∈ Ioo a b :=
    frequently_ae_iff.mpr (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hab)).ne'
  obtain ⟨t, ht, ht'⟩ := (hfreq.and_eventually hae).exists
  obtain ⟨f, mono, pinned⟩ :=
    exists_monotone_lift (fun U X => Pinned d c t X U) (Set.finite_range A)
      (by rintro _ ⟨i, rfl⟩; exact ht' i)
      (fun {_ _ _ _} hu hv hxy => hu.sup hd hc hv hxy)
  exact ⟨t, ht, f ∘ A, mono.comp hm, fun i => pinned _ ⟨i, rfl⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
