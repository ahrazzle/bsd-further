/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Direct

/-!
# Algebraic slope comparison, parity-check grid, and exact probe lower bound

Decoupled from `T.Exact.Anchor`: works for any exact price satisfying placement subadditivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open Filter Topology
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

section Tilt

variable {G : Type*} [AddCommGroup G]

/-- Sublinear with positive homogeneity tested on naturals only. -/
structure Sublinear (f : G → ℝ) : Prop where
  add (x y) : f (x + y) ≤ f x + f y
  smul (n : ℕ) (x) : f (n • x) = n * f x

namespace Sublinear

variable {f : G → ℝ}

lemma zero (h : Sublinear f) : f 0 = 0 := by simpa using h.smul 0 0

lemma sum {I : Type*} (h : Sublinear f) (s : Finset I) (g : I → G) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add ..).trans (add_le_add le_rfl ih)

/-- Derivative at `v` in direction `x`, via translation to infinity. -/
def tilt (f : G → ℝ) (v x : G) := ⨅ n : ℕ, (f (x + n • v) - n * f v)

variable (h : Sublinear f)
include h

lemma lim (v x : G) :
    Tendsto (fun n : ℕ => f (x + n • v) - n * f v) atTop (𝓝 (tilt f v x)) := by
  apply tendsto_atTop_ciInf
  · refine antitone_nat_of_succ_le fun n => ?_
    rw [succ_nsmul, ← add_assoc, Nat.cast_add, Nat.cast_one]
    linarith only [h.add (x + n • v) v]
  · refine ⟨-f (-x), Set.forall_mem_range.mpr fun n => ?_⟩
    have g := h.add (-x) (x + n • v)
    rw [neg_add_cancel_left, h.smul] at g
    linarith only [g]

lemma tilt_zero (v : G) : tilt f v 0 = 0 := by simp [tilt, h.smul]

lemma tilt_sublinear (v : G) : Sublinear (tilt f v) where
  add x y := by
    refine le_of_tendsto_of_tendsto' ((h.lim v (x + y)).comp (tendsto_atTop_mono
      (g := fun n => n + n) (f := id) (fun _ => Nat.le_add_right ..) tendsto_id))
      ((h.lim v x).add (h.lim v y)) fun n => ?_
    dsimp
    rw [add_nsmul, add_add_add_comm, Nat.cast_add]
    linarith only [h.add (x + n • v) (y + n • v)]
  smul m x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h.tilt_zero]
    refine tendsto_nhds_unique ((h.lim v (m • x)).comp (tendsto_atTop_mono
      (g := fun n => m * n) (f := id) (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id))
      (((h.lim v x).const_mul (m : ℝ)).congr (fun n => ?_))
    simp only [Function.comp_apply, Nat.cast_mul, mul_smul, ← smul_add, h.smul]
    ring

lemma tilt_add (v z : G) : tilt f v (z + v) = tilt f v z + f v := by
  refine tendsto_nhds_unique (h.lim _ _) ((((h.lim v z).comp (tendsto_add_atTop_nat 1)).add
    (tendsto_const_nhds (x := f v))).congr (fun n => ?_))
  simp only [Function.comp_apply, succ_nsmul', add_assoc, Nat.cast_add, Nat.cast_one]
  ring

lemma tilt_twice (v w : G) : tilt (tilt f v) w v = f v := by
  have g (n : ℕ) := h.tilt_add v (n • w)
  rw [tilt]
  simp [add_comm v, g, (h.tilt_sublinear v).smul]

variable {I : Type*} {s : Finset I} {x : I → G} {b : ℝ}

lemma tilt_slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) (v z) :
    ∑ i ∈ s, (tilt f v z - tilt f v (z - x i)) ≤ b := by
  refine le_of_tendsto' (tendsto_finsetSum s (fun i _ => (h.lim v z).sub (h.lim v _))) fun n => ?_
  simp only [sub_sub_sub_cancel_right, sub_add_eq_add_sub]
  exact hf _

/-- A discrete difference inequality in several directions bounds already the slope at
the sum of directions. -/
lemma slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) :
    f (∑ i ∈ s, x i) ≤ b := by
  induction s using Finset.induction_on generalizing f b with
  | empty => simpa [h.zero] using hf 0
  | insert i s hi ih =>
    let y := ∑ j ∈ insert i s, x j
    rw [← h.tilt_twice _ (x i)]
    change tilt (tilt f y) (x i) (∑ j ∈ insert i s, x j) ≤ _
    rw [Finset.sum_insert hi, add_comm (x i), (h.tilt_sublinear y).tilt_add, ← le_sub_iff_add_le]
    refine ih ((h.tilt_sublinear y).tilt_sublinear _) fun z => ?_
    have g := (h.tilt_sublinear y).tilt_slope (h.tilt_slope hf y) (x i) z
    have k := (h.tilt_sublinear y).tilt_add (x i) (z - x i)
    rw [sub_add_cancel] at k
    rw [Finset.sum_insert hi] at g
    linarith only [g, k]

end Sublinear

variable {I : Type*} [Finite I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Fix all groups at base points `z`, perturb wires just in group `i`. -/
def focus (x : ∀ i, J i → G) (z : I → G) (i : I) : ∀ b, J b → G := fun b j =>
  if b = i then z b - x b j else z b

/-- Lower bound assuming single-group perturbations recover sums of values of `δ`. -/
lemma sublinear_groups {f : (∀ i, J i → G) → ℝ} {δ : (I → G) → ℝ}
    (hf : Sublinear f) (hd : Sublinear δ)
    (rot : ∀ (x : ∀ i, J i → G) (z : I → G) (i : I),
      f (focus x z i) = ∑ j, δ (z - Pi.single i (x i j))) (x : ∀ i, J i → G) :
    δ (fun i => ∑ j, x i j) ≤ f x := by
  let := Fintype.ofFinite I
  let g (p : Sigma J) : I → G := Pi.single p.1 (x p.1 p.2)
  have eq : ∑ p, g p = (fun i => ∑ j, x i j) := by
    rw [Fintype.sum_sigma]
    funext i
    simp [g, Pi.single_apply]
  rw [← eq]
  refine hd.slope (fun z => ?_)
  let t : ∀ i, J i → G := fun i _ => z i
  have e (i : I) : (∑ _ : J i, δ z) = f t := by
    rw [show t = focus (0 : ∀ i, J i → G) z i by funext; simp [focus, t], rot]
    simp
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_sub_distrib, g, e, ← rot, Finset.sum_const, nsmul_eq_mul, ← hf.smul]
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl (hf.sum _ _))
  refine le_trans ?_ (hf.add ..)
  refine (congrArg f ?_).le
  funext i j
  have q (k : I) : focus x z k i j = z i - if i = k then x i j else 0 := by
    by_cases h : i = k <;> simp [focus, h]
  simp [t, q, Finset.sum_sub_distrib]

end Tilt

namespace ExactPrice

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]
variable (H : ExactPrice E K) {I X : Type} [Finite X]

/-- Sparse exact quote (with 0 default). -/
def heightReal (V : View E X) (T : X → K) := (H.book.vval V T).unbotD 0

lemma coe_heightReal {V : View E X} (hv : V.Separates) {T : X → K} (hT : T ≠ 0) :
    ↑(H.heightReal V T) = H.book.vval V T := by
  rw [heightReal]
  generalize hh : H.book.vval V T = b
  cases b with
  | bot => exact (H.rules.vval_ne hv hT hh).elim
  | coe => rfl

lemma transl_height (V : View E X) (T : X → K) (e : E) :
    H.heightReal (V.map (· + e)) T = H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  exact congrArg (WithBot.unbotD 0) (H.transl _ _ e)

lemma hom_height (V : View E X) (T : X → K) {r : ℝ} (hr : 0 < r) :
    H.heightReal (V.map (r • ·)) T = r * H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  change (H.val (V.layout.map _) (V.expand T)).unbotD 0 =
    r * (H.val V.layout (V.expand T)).unbotD 0
  rw [H.hom _ _ hr]
  cases H.val V.layout (V.expand T) <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

lemma height_ghz [Nonempty X] {s : Finset E} (hs : s.Nonempty) :
    H.heightReal (ghzView s X) 1 = width s * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  rw [heightReal, (H.split hs).ghz H.rules]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

end ExactPrice

namespace Parity

section Sublinear

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]
variable {I B Z : Type} [Fintype I] [Finite B] [Finite Z]
variable {J : I → Type} [∀ i, Fintype (J i)]
variable (H : ExactPrice E K) (r : ∀ i, Z ≃ (J i → B))

/-- Read independent bit coordinates within each of I coordinate systems. -/
def wires : View (Sigma J) Z where
  rel a x y := r a.1 x a.2 = r a.1 y a.2
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

/-- Wires in all systems, placed. -/
def wired (x : ∀ i, J i → E) : View E Z := (wires r).map (fun a => x a.1 a.2)

omit [Finite B] [Finite Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma rel_wired (x : ∀ i, J i → E) (a z z') :
    (wired r x).rel a z z' ↔ ∀ i j, x i j = a → r i z j = r i z' j := by
  simp [wired, wires, Sigma.forall]

/-- One tag known everywhere. -/
def tags (I B : Type) [Fintype I] : View I B where
  rel _ := Eq
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

omit [Finite B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma tags_map [DecidableEq E] (x : I → E) :
    (tags I B).map x = ghzView (Finset.univ.image x) B := by
  ext
  simp [tags, ghzView]

def PlacementAdd : Prop :=
  ∀ {I X : Type} [Finite X] (L : Layout I X) (T : X → K) (f g : I → E),
    H.real (L.map (f + g)) T ≤ H.real (L.map f) T + H.real (L.map g) T

lemma w_sublinear {I X : Type} [Finite X] (ha : PlacementAdd H) (V : View I X) (T : X → K) :
    Sublinear (fun x => H.heightReal (V.map x) T) where
  add x y := by
    simp only [ExactPrice.heightReal, H.rules.vval_map]
    exact ha _ _ x y
  smul n x := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have h := H.hom_height (V.map 0) T (r := 2) (by norm_num)
      rw [View.map_map, show (fun x : E => (2 : ℝ) • x) ∘ (0 : I → E) = 0 by ext; simp] at h
      simp; linarith
    rw [← H.hom_height _ _ (by positivity), View.map_map]
    congr 2; ext; simp [Nat.cast_smul_eq_nsmul]

variable [Nonempty I] [Nonempty B]

lemma rotation (x : ∀ i, J i → E) (z : I → E) (i : I) :
    H.heightReal (wired r (focus x z i)) 1 =
      ∑ j, H.heightReal ((tags I B).map (z - Pi.single i (x i j))) 1 := by
  let V (j : J i) := (tags I B).map (z - Pi.single i (x i j))
  have rel (a b c) :
      (wired r (focus x z i)).rel a b c ↔ (View.pi V).rel a (r i b) (r i c) := by
    rw [rel_wired]
    simp only [View.rel_pi, V, View.rel_map, tags, Pi.sub_apply]
    constructor
    · intro h j k hk
      by_cases he : k = i
      · subst k
        apply h
        simpa [focus] using hk
      · have bc : b = c := (r k).injective (funext fun j => h k j (by simpa [focus, he] using hk))
        exact bc ▸ rfl
    · intro h k j hj
      by_cases he : k = i
      · subst k
        exact h j i (by simpa [focus] using hj)
      · have bc : b = c := (r i).injective (funext fun j => h j k (by simpa [focus, he] using hj))
        exact bc ▸ rfl
  have sep (j) : (V j).Separates := by
    rw [show V j = _ from tags_map _]
    exact ghz_sep (Finset.univ_nonempty.image _)
  rw [ExactPrice.heightReal, H.rules.vval_iso (U := tpi fun _ => 1) (r i) rel (by simp),
    H.rules.vval_pi]
  simp_rw [← H.coe_heightReal (sep _) one_ne_zero]
  rw [← WithBot.coe_sum]
  rfl

omit [Finite B] [Nonempty B] [Finite Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] in
lemma wired_sep (x : ∀ i, J i → E) : (wired r x).Separates := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro b c h
  exact (r i).injective (funext fun j => (rel_wired ..).mp (h _) i j rfl)

lemma w_readout (ha : PlacementAdd H) (x : ∀ i, J i → E) :
    H.heightReal ((tags I B).map (fun i => ∑ j, x i j)) 1 ≤
      H.heightReal (wired r x) 1 := by
  refine sublinear_groups (f := fun y => H.heightReal (wired r y) 1) ?_
    (w_sublinear H ha (tags I B) 1) (rotation H r) x
  let g (x : ∀ i, J i → E) (a : Sigma J) := x a.1 a.2
  have k := w_sublinear H ha (wires r) 1
  exact ⟨fun x y => k.add (g x) (g y), fun n x => k.smul n (g x)⟩

lemma w_wired_bound (ha : PlacementAdd H) [DecidableEq E] (z : I → E)
    (x : ∀ i, J i → E) (m : ℕ) (v : E) (hx : ∀ i, ∑ j, x i j = m • z i + v) :
    ↑(m * (width (Finset.univ.image z) * Real.log (Nat.card B))) ≤
      H.book.vval (wired r x) 1 := by
  have : Nonempty Z := (r Classical.ofNonempty).nonempty
  rw [← H.coe_heightReal (wired_sep r x) one_ne_zero, WithBot.coe_le_coe]
  refine le_trans ?_ (w_readout H r ha x)
  rw [show (fun i => ∑ j, x i j) = (· + v) ∘ (m • z) by ext; exact hx _,
    ← View.map_map, H.transl_height, (w_sublinear H ha (tags I B) 1).smul m z,
    tags_map, H.height_ghz (Finset.univ_nonempty.image _)]

end Sublinear

section Grid

variable {I : Type} [Fintype I] {n : ℕ}

/-- Points of a box. -/
abbrev Cell (I : Type) (n : ℕ) := I → Fin n

/-- Origin touching check y via bit i. -/
def touch (i : I) (y : Cell I n) (j : I) : Fin (n + 1) :=
  if j = i then (y j).castSucc else (y j).succ

/-- Origins not touching checks (in direction `i`). -/
abbrev Free (n : ℕ) (i : I) : Type := ↥ (Set.range (touch (n := n) i))ᶜ

/-- Binary field. -/
abbrev Bit := ZMod 2

/-- One bit per direction at each origin. -/
abbrev Grid (I : Type) (n : ℕ) := Cell I (n + 1) → I → Bit

/-- One bit per origin. -/
abbrev Word (I : Type) (n : ℕ) := Cell I (n + 1) → Bit

/-- One bit per check. -/
abbrev Syndrome (I : Type) (n : ℕ) := Cell I n → Bit

/-- Evaluate checks. -/
def checks (g : Grid I n) (y : Cell I n) : Bit := ∑ i, g (touch i y) i

/-- Repeat a word in every direction. -/
def repeatBit (b : Word I n) : Grid I n := fun o _ => b o

/-- Syndrome on words. -/
def parity (b : Word I n) := checks (repeatBit b)

/-- Words with zero syndrome. -/
abbrev Code (I : Type) [Fintype I] (n : ℕ) := {b : Word I n // parity b = 0}

/-- Grids with zero checks. -/
abbrev Board (I : Type) [Fintype I] (n : ℕ) := {g : Grid I n // checks g = 0}

lemma checks_zero : checks (0 : Grid I n) = 0 := by ext; simp [checks]

lemma checks_add (g h : Grid I n) : checks (g + h) = checks g + checks h := by
  ext; simp [checks, Finset.sum_add_distrib]

omit [Fintype I] in
lemma touch_inj (i : I) : Function.Injective (touch (n := n) i) := by
  intro a b h
  funext j
  by_cases e : j = i <;> simpa [touch, e] using congrFun h j

/-- Partition into checked and free. -/
def freeSplit (i : I) : Cell I n ⊕ Free n i ≃ Cell I (n + 1) :=
  (Equiv.sumCongr (Equiv.ofInjective _ (touch_inj i)) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

lemma word_ext (i : I) {b c : Word I n} (hp : parity b = parity c)
    (hf : ∀ o : Free n i, b o = c o) : b = c := by
  funext o
  induction k : n - (o i).val using Nat.strong_induction_on generalizing o with
  | h k ih =>
    by_cases h : o ∈ Set.range (touch i)
    · obtain ⟨y, rfl⟩ := h
      have e := congrFun hp y
      simp only [parity, checks, repeatBit] at e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => c (touch j y)) (Finset.mem_univ i)] at e
      refine add_right_cancel (e.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)))
      symm
      refine ih _ ?_ _ rfl
      have hj := (Finset.mem_erase.mp hj).1.symm
      simp [touch, hj] at *
      omega
    · exact hf ⟨o, h⟩

lemma word_bij (i : I) : Function.Bijective
    (fun b : Word I n => (parity b, fun o : Free n i => b o)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b c h => word_ext i (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2), ?_⟩
  simp only [Word, Fintype.card_prod, Fintype.card_fun,
    ← Fintype.card_congr (freeSplit (n := n) i), Fintype.card_sum, pow_add]

/-- Free bit readout parametrizes code. -/
def free (i : I) : Code I n ≃ (Free n i → Bit) :=
  Equiv.ofBijective (fun b o => b.val o) (by
    constructor
    · intro b c h
      exact Subtype.ext (word_ext i (b.property.trans c.property.symm) (congrFun h))
    · intro f
      obtain ⟨b, h⟩ := (word_bij i).surjective (0, f)
      exact ⟨⟨b, (Prod.mk.inj h).1⟩, (Prod.mk.inj h).2⟩)

lemma parity_surj [Nonempty I] :
    Function.Surjective (parity : Word I n → Syndrome I n) := by
  intro y
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b, h⟩ := (word_bij i).surjective (y, 0)
  exact ⟨b, (Prod.mk.inj h).1⟩

variable {E : Type} [AddCommGroup E] (x : I → E)

/-- Position offset of an origin. -/
def loc (o : Cell I (n + 1)) : E := ∑ i, (o i).val • x i

/-- Position of check. -/
def checkLoc (y : Cell I n) := loc x (fun i => (y i).succ)

lemma loc_touch (i : I) (y : Cell I n) :
    x i + loc x (touch i y) = checkLoc x y := by
  rw [checkLoc, loc, loc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (y j).succ.val • x j) (Finset.mem_univ i),
    ← add_assoc]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · simp [touch, succ_nsmul']
  · simp [touch, (Finset.mem_erase.mp hj).1]

lemma sum_free (i : I) :
    ∑ o : Free n i, (x i + loc x o.val) = Nat.card (Cell I (n + 1)) • x i +
      ((∑ o : Cell I (n + 1), loc x o) - ∑ y : Cell I n, checkLoc x y) := by
  rw [← add_sub_assoc, eq_sub_iff_add_eq', Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib, ← (freeSplit (n := n) i).sum_comp,
    Fintype.sum_sum_type]
  simp_rw [← loc_touch x i]
  rfl

/-- All origins. -/
def raw (n : ℕ) : Layout E (Grid I n) :=
  Layout.pi (fun o => (Layout.pi (fun i => Layout.atom (x i) Bit)).map (· + loc x o))

lemma rel_raw (a : E) (g h : Grid I n) :
    (raw x n).rel a g h ↔ ∀ o i, x i + loc x o = a → g o i = h o i := by
  simp [raw]
  simp only [eq_comm]

/-- Restrict to the board, still rectangular since checks are local. -/
def test (n : ℕ) : Layout E (Board I n) where
  rel a g h := (raw x n).rel a g h
  equivalence a := ((raw x n).equivalence a).comap _
  separate h := Subtype.ext ((raw x n).separate h)
  glue d f := by
    obtain ⟨g, h⟩ := (raw x n).glue d (fun a => (f a).val)
    refine ⟨⟨g, ?_⟩, h⟩
    funext y
    have e := (rel_raw ..).mp (h (checkLoc x y))
    refine Eq.trans ?_ (congrFun (f (checkLoc x y)).property y)
    exact Finset.sum_congr rfl fun i _ => e _ i (loc_touch x i y)

variable {K : Type} [Field K]

/-- Equality tensor. -/
def delta (g : I → Bit) : K := if ∀ i j, g i = g j then 1 else 0

/-- Repeat at all origins. -/
def sync (g : Grid I n) : K := if ∀ o i j, g o i = g o j then 1 else 0

lemma sync_as : sync = (tpi (fun _ => delta) : Grid I n → K) := by
  ext g
  simp [sync, delta, Finset.prod_ite_zero]

/-- Synchronization on the board: our arithmetic probe. -/
def probe (g : Board I n) : K := sync g.val

lemma probe_ne : (probe : Board I n → K) ≠ 0 := by
  intro h
  simpa [probe, sync] using congrFun h ⟨0, checks_zero⟩

lemma probe_int (g : Board I n) : IsIntegral ℤ (probe g : K) := by
  unfold probe sync; split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [Nonempty I]

/-- Translate from zero syndrome; embeds probe as subtensor of sync. -/
def mask (s : Syndrome I n) (g : Board I n) : Grid I n := g.val + repeatBit (parity_surj s).choose

lemma mask_local (s : Syndrome I n) : (test x n).Local (raw x n) (mask s) := by
  intro a g h r
  refine (rel_raw ..).mpr fun o i hi => ?_
  simp [mask, (rel_raw ..).mp r o i hi]

lemma checks_mask (s : Syndrome I n) (g : Board I n) : checks (mask s g) = s := by
  rw [mask, checks_add, g.property, zero_add]
  exact (parity_surj s).choose_spec

lemma mask_inj : Function.Injective (Function.uncurry (mask (I := I) (n := n))) := by
  rintro ⟨s, g⟩ ⟨t, h⟩ (e : mask s g = mask t h)
  have st : s = t := by rw [← checks_mask s g, e, checks_mask]
  subst t
  exact Prod.ext rfl (Subtype.ext (add_right_cancel e))

lemma mask_sync (s : Syndrome I n) (g : Board I n) :
    (sync (mask s g) : K) = probe g := by simp [mask, sync, probe, repeatBit]

/-- From codewords to grid indices. -/
def writeCode (b : Code I n) : Board I n := ⟨repeatBit b.val, b.property⟩

lemma write_inj : Function.Injective (writeCode (I := I) (n := n)) :=
  fun _ _ h => Subtype.ext (funext fun o =>
    congrFun (congrFun (congrArg Subtype.val h) o) Classical.ofNonempty)

lemma probe_push : View.push writeCode 1 = (probe : Board I n → K) := by
  ext g
  by_cases h : g ∈ Set.range writeCode
  · obtain ⟨b, rfl⟩ := h
    rw [View.push_injective _ write_inj]
    simp [probe, sync, writeCode, repeatBit]
  · rw [View.push_of_notMem _ _ h, probe, sync, ite_eq_right]
    intro e
    let b : Word I n := fun o => g.val o Classical.ofNonempty
    have eq : repeatBit b = g.val := funext fun o => funext fun i => e o _ i
    exact h ⟨⟨b, by rw [parity, eq]; exact g.property⟩, Subtype.ext eq⟩

end Grid

lemma lowerProbe {E K I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] [Fintype I] [Nonempty I] [DecidableEq E]
    {H : ExactPrice E K} (ha : PlacementAdd H) (x : I → E) (n : ℕ) :
    Nat.card (Cell I (n + 1)) * (width (Finset.univ.image x) * Real.log 2) ≤
      H.real (test x n) probe := by
  let y (i : I) (o : Free n i) := x i + loc x o.val
  have h := w_wired_bound H free ha x y _ _ (sum_free x)
  rw [show (Nat.card Bit : ℝ) = 2 by simp [Bit, Nat.card_eq_fintype_card, ZMod.card]] at h
  rw [← WithBot.coe_le_coe, ← Price.book_real, H.rules.coe_real _ probe_ne]
  rw [← H.rules.vval_view, ← probe_push, ← H.rules.vval_comap]
  refine h.trans (H.rules.vmono ?_ 1)
  intro a b c hr
  refine (rel_wired ..).mpr fun i o hi => ?_
  change (raw x n).rel a (repeatBit b.val) (repeatBit c.val) at hr
  exact (rel_raw ..).mp hr o.val i hi

end Parity

end OAI.NumberTheory.HeckeWeil.T
