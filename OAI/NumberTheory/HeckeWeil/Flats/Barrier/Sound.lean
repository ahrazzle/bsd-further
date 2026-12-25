/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Bit

/-!
# Soundness of cold payments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {k : ℕ}
variable {X Y : Type}
variable {V : View (Point k) X} {W : View (Point k) Y}

variable {H : ExactPrice (Point k) ℚ}

/-- An extension to the product of local observations, with its price bound. -/
def Trace (H : ExactPrice (Point k) ℚ) [Finite X] (V : View (Point k) X) (f : X → ℚ) (a : ℝ) : Prop :=
  ∃ g, H.val V.layout g ≤ bit a ∧ ∀ x, g (V.encode x) = f x

namespace Trace
variable [Finite X] [Finite Y] {f g : X → ℚ} {a b : ℝ}

private lemma restrict {L : Layout (Point k) X} {M : Layout (Point k) Y}
    {T : X → ℚ} {U : Y → ℚ} (h : L.Res T M U) : H.val M U ≤ H.val L T := by
  obtain ⟨F, hf, e⟩ := h
  let A : Matrix Y X ℚ := .of fun y x => F (x,y)
  have hA : IsLocal L M A := hf.pull (f := Prod.swap) (fun _ _ _ r => ⟨r.2, r.1⟩)
  rw [show U = mv A T by ext y; simp only [e y, mv, A, Matrix.of_apply, mul_comm]]
  exact H.rules.mono_mv hA (Tariff.cold_feeOp_nonpos A) _

lemma mono (h : Trace H V f a) (hab : a ≤ b) : Trace H V f b :=
  let ⟨F, c, e⟩ := h
  ⟨F, c.trans (bit_le_bit.mpr hab), e⟩

lemma zero : Trace H V (fun _ => 0) a :=
  ⟨0, (H.val_eq_bot.mpr rfl).le.trans bot_le, fun _ => rfl⟩

lemma here {p : Point k} (h : V.Has p f) : Trace H V f 0 := by
  let F : V.Space → ℚ := fun y => Quotient.lift f (fun _ _ e => h e) (y p)
  have hf : V.layout.At p F := by
    intro x y e
    unfold F
    rw [show x p = y p from e]
  refine ⟨F, ?_, fun _ => rfl⟩
  let L := Layout.subsingle (Point k) Unit
  have r : L.Res (1 : Unit → ℚ) V.layout F := by
    simpa using Layout.res_pull_mul (1 : Unit → ℚ) (V.layout.local_const L ()) hf.pure
  rw [bit_zero]
  exact (restrict (H := H) r).trans (H.rules.times.one L).le

lemma mul (h : Trace H V f a) (j : Trace H V g b) :
    Trace H V (fun x => f x * g x) (a + b) := by
  obtain ⟨F, c, e⟩ := h
  obtain ⟨G, d, t⟩ := j
  refine ⟨fun y => F y * G y, ?_, fun x => congrArg₂ (· * ·) (e x) (t x)⟩
  refine (restrict (Layout.res_pull (tmul F G) (V.layout.local_id.prod V.layout.local_id))).trans ?_
  rw [H.val_tmul, bit_add]
  exact add_le_add c d

lemma pull (h : Trace H V f a) (s : Y → X) (r : V.comap s ≤ W) :
    Trace H W (fun y => f (s y)) a := by
  obtain ⟨F, c, e⟩ := h
  let u : W.Space → V.Space := fun y i => Quotient.map s (fun _ _ h => r h) (y i)
  have l : W.layout.Local V.layout u := by
    intro i x y e
    change u x i = u y i
    unfold u
    rw [show x i = y i from e]
  exact ⟨F ∘ u, (restrict (Layout.res_pull F l)).trans c, fun y => e (s y)⟩

lemma place (h : Trace H V f a) (p : Point k) (r : ℝ) (hr : 0 < r) :
    Trace H (V.map (fun x => r • x + p)) f (r * a) := by
  obtain ⟨F, c, e⟩ := h
  let φ := fun x : Point k => r • x + p
  let u : (V.map φ).Space → V.Space := fun y i =>
    Quotient.map id (fun _ _ h => ((V.rel_map φ _ _ _).mp h) i rfl) (y (φ i))
  have l : (V.map φ).layout.Local (V.layout.map φ) u := by
    intro j x y e i hi
    subst j
    change u x i = u y i
    unfold u
    rw [show x (φ i) = y (φ i) from e]
  refine ⟨F ∘ u, (restrict (Layout.res_pull F l)).trans ?_, e⟩
  change H.val (V.layout.map ((· + p) ∘ (r • ·))) _ ≤ _
  rw [Layout.map_comp, H.transl, H.hom _ _ hr, bit_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono hr.le c

lemma mix {I : Type} [Fintype I] (g : I → X → ℚ) (h : ∀ i, Trace H V (g i) a)
    (p) (r : ℝ) (nn : 0 ≤ r) (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
    Trace H V (fun x => ∑ i, g i x) (a + 8 * k * r * Nat.clog 2 (Nat.card I)) := by
  choose t c e using h
  refine ⟨∑ i, t i, ?_, by simp [e]⟩
  let s := insert p V.finite_supp.toFinset
  apply sum_le _ (s := s) (Finset.insert_nonempty ..) _ _ t c
  · rw [V.supp_layout]
    exact fun q h => Finset.mem_insert_of_mem (by simpa)
  · have wb := width_ball (s := s) (p := p) nn (by simpa [s, nn])
    suffices width s ≤ 8 * k * r by simpa [Tariff.pad]
    refine wb.trans ?_
    gcongr; norm_num

lemma erase {Z : Type} [Fintype Z] {U : View (Point k) Z} {f : X × Z → ℚ}
    (h : Trace H (V.prod U) f a) (w : H.book.vval U 1 ≤ bit b) :
    Trace H V (fun x => ∑ z, f (x, z)) (a + b) := by
  obtain ⟨F, c, e⟩ := h
  let := Fintype.ofFinite U.Space
  let u : V.Space × U.Space → (V.prod U).Space := fun y i =>
    Quotient.map₂ Prod.mk (fun _ _ h _ _ k => ⟨h, k⟩) (y.1 i) (y.2 i)
  have l : (V.layout.prod U.layout).Local (V.prod U).layout u := by
    intro i x y h
    change x.1 i = y.1 i ∧ x.2 i = y.2 i at h
    change u x i = u y i
    unfold u
    rw [h.1, h.2]
  let T := tmul (U.expand (1 : Z → ℚ)) F
  refine ⟨fun x => ∑ z, U.expand 1 z * F (u (x,z)), ?_, fun x => ?_⟩
  · have r := Layout.res_pull_contract T ((V.layout.local_snd U.layout).prod l)
      ((V.layout.prod U.layout).pure_const 1)
    have d := (restrict (H := H) r).trans (show H.val (U.layout.prod (V.prod U).layout) T ≤ bit (a + b) by
      unfold T
      rw [H.val_tmul, add_comm a, bit_add]
      exact add_le_add w c)
    simpa only [Pi.one_apply, T, tmul, mul_one] using d
  · dsimp only
    rw [View.expand, View.sum_push_mul U.encode (1 : Z → ℚ) (fun z => F (u (V.encode x,z)))]
    simp only [Pi.one_apply, one_mul]
    exact Finset.sum_congr rfl fun z _ => e (x,z)

lemma sound (h : Paid V f a) : Trace H V f a := by
  induction h with
  | mono _ le ih => exact ih.mono le
  | zero => exact zero
  | here _ r => exact here r
  | mul _ _ i j => exact i.mul j
  | pull _ _ r i => exact i.pull _ r
  | wires _ _ _ ih =>
    apply ih.erase
    rw [pi_one, bit_sum]
    exact Finset.sum_le_sum fun _ _ => wire_le _ _ _ (by simp)
  | mix _ _ _ _ nn rad ih => exact mix _ ih _ _ nn rad
  | place _ _ _ pos ih => exact ih.place _ _ pos

end Trace

/-- A cold payment upper bounds the exact price. -/
lemma bound [Finite X] {L : Layout (Point k) X} {f : X → ℚ} {a : ℝ}
    (h : Paid L.view f a) : H.val L f ≤ bit a := by
  obtain ⟨g, c, e⟩ := Trace.sound (H := H) h
  have localize : L.Local L.view.layout L.view.encode :=
    fun i _ _ h => (L.view.rel_layout_encode i _ _).mpr h
  rw [← funext e]
  exact (Trace.restrict (Layout.res_pull g localize)).trans c

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
