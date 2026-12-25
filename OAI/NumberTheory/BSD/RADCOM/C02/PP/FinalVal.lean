/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.First

/-! # Revaluation by catalytic fixed point -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Obj Set


open Layout Filter

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]


/-! ## Orbit closure -/

/-- Catalytic orbit. -/
def orbit (E : Env X) [E.Laws] : Set (Value E) :=
  {v | ∃ A L, ∃ P : Obj E A L, v = spin P (firstVal E)}

/-- Membership in the orbit closure. -/
def Reach (v : Value E) := v ∈ closure (orbit E)

lemma reach_spin_first (P : Obj E A L) : Reach (spin P (firstVal E)) :=
  subset_closure (s := orbit E) ⟨_, _, P, rfl⟩

lemma reach_first (E : Env X) [E.Laws] : Reach (firstVal E) := by
  rw [← (regular_first E).spin_atom (Env.Laws.gen_o (Rows.unit ι) .empty)]
  exact reach_spin_first _

namespace Reach

variable {v : Value E}

lemma elim_closed (h : Reach v) {R : Value E → Prop} (hc : IsClosed {w | R w})
    (k : ∀ ⦃A L⦄ (P : Obj E A L), R (spin P (firstVal E))) :
    R v :=
  (closure_minimal (s := orbit E)
    (by rintro _ ⟨_,_,P,rfl⟩; exact k P) hc) h

lemma spin_reach (h : Reach v) (P : Obj E A L) : Reach (spin P v) := by
  refine h.elim_closed (R := fun w => Reach (spin P w))
    (isClosed_closure.preimage (continuous_spin P)) ?_
  intro _ _ Q
  rw [(regular_first E).spin_spin]
  exact reach_spin_first _

lemma regular (h : Reach v) : Regular v :=
  h.elim_closed closed_regular fun _ _ P => (regular_first E).regular_spin P

lemma spin_first_spot {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) :
    spin P (firstVal E) Q = firstVal E Q := by
  rw [spin_apply, first_ten s t, add_sub_cancel_left]

lemma spot_le (h : Reach v) {Q : Obj E B M} (t : Spot Q) :
    v Q ≤ firstVal E Q := by
  refine h.elim_closed (R := fun w => w Q ≤ firstVal E Q)
    (isClosed_le (continuous_value Q) continuous_const) ?_
  intro A L P
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  have k := (regular_first E).spin_ge (.std b) Y t
  rw [spin_first_spot s t, spin_first_spot (s.project _) t, mass_sum, add_mul] at k
  exact (mul_le_mul_iff_right₀ (mass_pos A)).mp (le_of_add_le_add_left k)

lemma δ_atom (h : Reach v) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    δ v (atom hx) (atom hy) ≤ δ (firstVal E) (atom hx) (atom hy) := by
  rw [δ, δ, h.regular.atom_eq, first_atom]
  exact sub_le_sub (h.spot_le (spot_sup ..)) le_rfl

end Reach

lemma reach_bound_δ (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
      mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K := by
  refine generate (fun A P => ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
    mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K) ?_ ?_ P
  · intro A x hx
    rw [← origin]
    exact ⟨_, fun _ h =>
      ⟨le_max_of_le_left (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le),
       le_max_of_le_right (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le)⟩⟩
  · rintro A B b P ⟨K,hK⟩
    constructor
    · refine ⟨K, fun _ h => ?_⟩
      rw [← proj_zero (.std b)]
      exact ⟨(h.regular.δ_proj ..).trans (hK h).1, (h.regular.δ_proj ..).trans (hK h).2⟩
    · refine ⟨K, fun _ h => ?_⟩
      rw [← ker_zero (.std b)]
      exact ⟨(h.regular.δ_ker ..).trans (hK h).1, (h.regular.δ_ker ..).trans (hK h).2⟩

lemma reach_bounded (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v → v P ∈ Icc (-K) K := by
  obtain ⟨K,hK⟩ := reach_bound_δ P
  refine ⟨K / mass A, fun v h => ?_⟩
  have r := h.regular
  constructor
  · rw [neg_le, ← zero_sub, ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).2)
  · rw [← sub_zero (v P), ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).1)

lemma reach_compact (E : Env X) [E.Laws] : IsCompact (closure (orbit E)) := by
  let K {A L} (P : Obj E A L) := (reach_bounded P).choose
  have h : IsCompact {v : Value E | ∀ A L (P : Obj E A L), v P ∈ Icc (-K P) (K P)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  exact h.of_isClosed_subset isClosed_closure fun _ hv _ _ P =>
    (reach_bounded P).choose_spec hv

/-! ## Fixed valuation -/

def Fixed (v : Value E) : Prop :=
  ∀ ⦃A L⦄ (P : Obj E A L), spin P v = v

lemma fixed_exists (E : Env X) [E.Laws] : ∃ v : Value E, Reach v ∧ Fixed v := by
  classical
  -- The condition that every spin preserves one spot is itself spin-invariant.
  let I := Σ A : Rows ι, Σ L : Layout τ, {Q : Obj E A L // Spot Q}
  let H (i : I) : Set (Value E) :=
    {v | ∀ A L (P : Obj E A L), spin P v i.2.2.val = v i.2.2.val}
  have hc (i) : IsClosed (H i) := by
    simp only [H, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_eq ((continuous_value _).comp (continuous_spin P)) (continuous_value _)
  have finite (s : Finset I) : (closure (orbit E) ∩ ⋂ i ∈ s, H i).Nonempty := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, reach_first E, mem_iInter₂.mpr fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s _ ih =>
      -- Minimize the new spot on the compact set satisfying the previous ones.
      have hk := (reach_compact E).inter_right
        (isClosed_biInter (s := (s : Set I)) (f := H) fun j _ => hc j)
      obtain ⟨v, ⟨hv, hs⟩, m⟩ := hk.exists_isMinOn ih (continuous_value i.2.2.val).continuousOn
      have r := (show Reach v from hv).regular
      have lower {A L} (P : Obj E A L) : v i.2.2.val ≤ spin P v i.2.2.val := by
        apply isMinOn_iff.mp m (spin P v)
        refine ⟨Reach.spin_reach hv P, mem_iInter₂.mpr ?_⟩
        intro j hj B M Q
        have e : ∀ A L (R : Obj E A L), spin R v j.2.2.val = v j.2.2.val := mem_iInter₂.mp hs j hj
        rw [r.spin_spin, e _ _ (ten P Q), e _ _ P]
      refine ⟨v, hv, mem_iInter₂.mpr ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with he | h
      · subst j
        intro A L P
        refine generate (fun _ P => spin P v i.2.2.val = v i.2.2.val) ?_ ?_ P
        · intro _ _ hx
          rw [r.spin_atom]
        · intro A B b P e
          have ha := mul_le_mul_of_nonneg_left (lower (proj (.std b) P)) (mass_pos A).le
          have hb := mul_le_mul_of_nonneg_left (lower (ker (.std b) P)) (mass_pos B).le
          have bound := r.spin_ge (.std b) P i.2.2.property
          rw [e, mass_sum, add_mul] at bound
          obtain ⟨ea, eb⟩ := (add_eq_add_iff_eq_and_eq ha hb).mp ((add_le_add ha hb).antisymm bound)
          exact ⟨mul_left_cancel₀ (mass_ne A) ea.symm, mul_left_cancel₀ (mass_ne B) eb.symm⟩
      · exact mem_iInter₂.mp hs j h
  obtain ⟨v, hv, h⟩ := (reach_compact E).inter_iInter_nonempty H hc finite
  have r := (show Reach v from hv).regular
  refine ⟨v, hv, fun _ _ P => (r.regular_spin P).unique r ?_⟩
  exact fun A L Q s => mem_iInter.mp h ⟨A,L,Q,s⟩ _ _ P

def finalVal (E : Env X) [E.Laws] : Value E := (fixed_exists E).choose

lemma reach_final (E : Env X) [E.Laws] : Reach (finalVal E) :=
  (fixed_exists E).choose_spec.1

lemma fixed_final (E : Env X) [E.Laws] : Fixed (finalVal E) :=
  (fixed_exists E).choose_spec.2

lemma regular_final (E : Env X) [E.Laws] : Regular (finalVal E) :=
  (reach_final E).regular

lemma final_ten (P : Obj E A L) (Q : Obj E B M) :
    finalVal E (ten P Q) = finalVal E P + finalVal E Q :=
  sub_eq_iff_eq_add'.mp (congrArg (fun v : Value E => v Q) (fixed_final E P))

/-! ## Symmetry via simultaneous upper bound -/

namespace Obj

variable {p : Mat S A} {i : Mat B S} {q : Mat T C} {j : Mat D T}

lemma move_mono (e : Iso A B) (r : L.Hom M) :
    Monotone (move (E := E) e r) :=
  fun _ _ h => Form.rel_mono _ (Form.im_mono _ h)

lemma gate_mono (g : A.Gate B) (r : L.Hom M) :
    Monotone (gate (E := E) g r) := move_mono (.gate g) r

lemma swap_spot {P : Obj E A L} {Q : Obj E C M} (s : Spot P) (t : Spot Q) :
    gate (.swap A C) (.swap L M) (ten P Q) = ten Q P := by
  obtain ⟨S, _, _, x, _, rfl⟩ := s
  obtain ⟨T, _, _, y, _, rfl⟩ := t
  rw [ten_proj_atom, ten_proj_atom]
  refine ext ?_
  rw [gate_val, proj_val, ← Form.im_comp, Mat.swap_natural, Form.im_comp, Form.rel_im,
    proj_val, atom_val, ← Iso.gate_hom, Form.im_iso_atom, Form.rel_atom, Iso.gate_hom, X.swap]
  rfl

/-- Simultaneous restriction in both row factors. -/
def bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    Obj E (B.prod D) N :=
  ker (h.prod_left B) (ker (g.prod_right T) Y)

omit [E.Laws] in
lemma bothCut_val (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    (bothCut g h Y).val = Form.pre (i ⊡ j) Y.val := by
  simp [bothCut, ← Form.pre_comp]

lemma swap_bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) L) (r : L.Hom M) :
    gate (.swap B D) r (bothCut g h Y) = bothCut h g (gate (.swap S T) r Y) := by
  refine ext ?_
  simp only [gate_val, bothCut_val, ← Iso.gate_hom, Form.im_iso_eq_pre, Form.rel_pre,
    ← Form.pre_comp]
  congr 1
  exact (Mat.swap_natural j i).symm

lemma ten_le_both (g : Grade p i) (h : Grade q j) (P : Obj E S L) (Q : Obj E T M) :
    ten (ker g P) (ker h Q) ≤ bothCut g h (ten P Q) := by
  rw [ten_ker]
  exact ker_mono _ (ker_ten_le g P Q)

lemma ker_val_eq (g : Grade p i) {P Q : Obj E S L} (h : P ≤ Q)
    (e : finalVal E P = finalVal E Q) :
    finalVal E (ker g P) = finalVal E (ker g Q) := by
  have r := regular_final E
  apply le_antisymm (r.mono (ker_mono g h))
  apply (mul_le_mul_iff_right₀ (mass_pos B)).mp
  have k := r.grade g Q
  rw [← e, r.grade g P] at k
  exact le_of_add_le_add_left ((add_le_add
    (mul_le_mul_of_nonneg_left (r.mono (proj_mono g.proj h)) (mass_pos A).le)
    le_rfl).trans k.ge)

lemma ker_ten_eq_val (g : Grade p i) (P : Obj E S L) {Q : Obj E T M} (t : Spot Q) :
    finalVal E (ten (ker g P) Q) = finalVal E (ker (g.prod_right T) (ten P Q)) := by
  have r := regular_final E
  have k := r.grade_right g T (ten P Q)
  rw [← proj_ten_spot g.proj _ t, final_ten, final_ten, mul_add, r.grade g P,
    g.mass_eq, add_mul, add_add_add_comm, ← mul_add, ← mul_add, ← final_ten (ker g P)] at k
  exact mul_left_cancel₀ (mass_ne B) (add_left_cancel k)

lemma ten_both_eq_val (g : Grade p i) (h : Grade q j) (P : Obj E S L) {Q : Obj E T M}
    (t : Spot Q) :
    finalVal E (ten (ker g P) (ker h Q)) = finalVal E (bothCut g h (ten P Q)) := by
  rw [ten_ker]
  exact ker_val_eq _ (ker_ten_le g P Q) (ker_ten_eq_val g P t)

lemma swap_bound (P : Obj E A L) (Q : Obj E B M) :
    ∃ R, gate (.swap A B) (.swap L M) (ten P Q) ≤ R ∧ ten Q P ≤ R ∧
      finalVal E (ten Q P) = finalVal E R := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨_, c, Z, t, rfl⟩ := Q.restrict
  refine ⟨_, ?_, ten_le_both .., ten_both_eq_val _ _ _ s⟩
  refine (gate_mono _ _ (ten_le_both ..)).trans ?_
  rw [swap_bothCut, swap_spot s t]

end Obj
end OAI.NumberTheory.BSD.RADCOM.PP
