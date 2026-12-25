/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Web
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Pi
import OAI.NumberTheory.HeckeWeil.AR.WBT
import Mathlib.Tactic.NormNum
import Mathlib.Order.Hom.Lattice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

/-- Copy slots for equal-width blocks. -/
structure Slots where
  idx : Type
  [fin : Fintype idx]
  [ne : Nonempty idx]

attribute [instance] Slots.fin Slots.ne
instance : CoeSort Slots Type := ⟨Slots.idx⟩

namespace Slots

abbrev of (I : Type) [Fintype I] [Nonempty I] : Slots := ⟨I⟩
abbrev prod (I J : Slots) := of (I × J)
abbrev two := of Bool

/-- General linear action on copy coordinates. -/
abbrev GLQ (I : Slots) := (I → ℚ) ≃ₗ[ℚ] (I → ℚ)

def boolShear : two.GLQ where
  toFun x
    | false => x false
    | true => x false + x true
  invFun x
    | false => x false
    | true => x true - x false
  left_inv x := by funext b; cases b <;> simp
  right_inv x := by funext b; cases b <;> simp
  map_add' x y := by funext b; cases b <;> simp; ring
  map_smul' c x := by funext b; cases b <;> simp [mul_add]

end Slots

/-- Availability of copy coordinates, as registers in their own right. -/
class Copies (F : Frame) where
  copy : Slots → F
  write (I : Slots) (ω : F.Ω) : I ≃ F.L (copy I) ω

  perm (I J : Slots) (e : I ≃ J) : copy I ⟶ᵍ copy J
  eval_perm (I J : Slots) (e : I ≃ J) (ω i) :
    F.eval (perm I J e) ω (write I ω i) = write J ω (e i)

  fuse (I J : Slots) : copy I ▣ copy J ⟶ᵍ copy (I.prod J)
  eval_fuse (I J : Slots) (ω i j) :
    F.eval (fuse I J) ω (F.pack (write I ω i, write J ω j)) =
      write (I.prod J) ω (i, j)

  ctrl (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) :
    copy I ▣ A ⟶ᵍ copy I ▣ B
  eval_ctrl (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) (ω i a) :
    F.eval (ctrl I g) ω (F.pack (write I ω i, a)) =
      F.pack (write I ω i, F.eval (g i) ω a)

namespace Frame
export OAI.NumberTheory.HeckeWeil.G.Copies (copy write perm fuse ctrl eval_perm eval_fuse eval_ctrl)
end Frame

attribute [simp] Copies.eval_perm Copies.eval_fuse Copies.eval_ctrl

variable {F : Frame} [Copies F]

/-- Single-coordinate block entry (classical equality on slots). -/
def Slots.only (I : Slots) {X : Sort*} (i : I) (x u : X) : I → X := by
  classical
  exact fun j => if j = i then x else u

/-- A column supported at a single slot. -/
def Slots.Single (I : Slots) (g : I.GLQ) (i j : I) : Prop :=
  ∃ c : ℚ, g (I.only i 1 0) = I.only j c 0

class BlockData (W : Web F) where
  stack (I : Slots) {A : F} : (I → W A) → W (F.copy I ▣ A)
  mix (I : Slots) {A : F} : I.GLQ → W (F.copy I ▣ A) → W (F.copy I ▣ A)

export BlockData (stack mix)

section
variable {W : Web F} [BlockData W] {A : F}

abbrev pairStack (x y : W A) : W (F.copy Slots.two ▣ A) :=
  stack .two fun | false => x | true => y

scoped infixr:72 " ⊕ᵍ " => pairStack

abbrev shear (x y : W A) : W (F.copy Slots.two ▣ A) :=
  mix .two Slots.boolShear (x ⊕ᵍ y)
end

namespace Slots

private def boolUnmix : two.GLQ :=
  let swap := LinearEquiv.piCongrLeft' ℚ (fun _ : Bool => ℚ) (Equiv.swap false true)
  swap.trans (boolShear.symm.trans swap)

private lemma unmix_left : two.Single boolUnmix false false := by
  refine ⟨1, ?_⟩
  funext z
  cases z <;> norm_num [only, boolUnmix, boolShear, Equiv.swap_apply_def]

private lemma unmix_shear_left : two.Single (boolShear.trans boolUnmix) false true := by
  refine ⟨1, ?_⟩
  funext z
  cases z <;> norm_num [only, boolUnmix, boolShear, Equiv.swap_apply_def]

private lemma shear_right : two.Single boolShear true true := by
  refine ⟨1, ?_⟩
  funext z
  cases z <;> norm_num [only, boolShear]

end Slots

private theorem shearLattice {A B : Type*} [Lattice A] [Lattice B]
    (p : A → A → B) (s t : B ≃o B)
    (hi : ∀ a b c d, p a b ⊓ p c d = p (a ⊓ c) (b ⊓ d))
    (hj : ∀ a b c d, p a b ⊔ p c d = p (a ⊔ c) (b ⊔ d))
    (fixed : ∀ {a b}, a ≤ b → s (p a b) = p a b)
    (unmix : ∀ {a b}, b ≤ a → t (p a b) = p a b)
    (unmixShear : ∀ {a b}, b ≤ a → t (s (p a b)) = p b a)
    {x y u v : A} (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    s (p x y) ⊓ p v u = p (x ⊓ y) u ∧
    s (p x y) ⊔ p v u = p v (x ⊔ y) := by
  have huv := h₁.trans h₃
  -- Split off a pair fixed by the shear. Unmixing swaps the remaining
  -- sheared pair and fixes both the test pair and the result.
  constructor
  · have meet : s (p v y) ⊓ p v u = p y u := by
      apply t.injective
      rw [map_inf, unmixShear h₄, unmix huv, unmix h₂, hi,
        inf_eq_left.mpr h₄, inf_eq_right.mpr huv]
    have split : p x y = p x v ⊓ p v y := by
      rw [hi, inf_eq_left.mpr h₃, inf_eq_right.mpr h₄]
    rw [split, map_inf, fixed h₃, inf_assoc, meet, hi, inf_eq_right.mpr huv]
  · have join : s (p x u) ⊔ p v u = p v x := by
      apply t.injective
      rw [map_sup, unmixShear h₁, unmix huv, unmix h₃, hj,
        sup_eq_right.mpr huv, sup_eq_left.mpr h₁]
    have split : p x y = p u y ⊔ p x u := by
      rw [hj, sup_eq_right.mpr h₁, sup_eq_left.mpr h₂]
    rw [split, map_sup, fixed h₂, sup_assoc, join, hj, sup_eq_right.mpr huv, sup_comm y x]

/-- The shear elimination law follows from the stack and mixing laws on arbitrary lattices. -/
theorem deriveShear {X Y : Type*} [Lattice X] [Lattice Y]
    (stk : (Slots.two → X) → Y) (M : Slots.two.GLQ → Y → Y)
    (stackInf : ∀ (f g : Slots.two → X), stk (fun i => f i ⊓ g i) = stk f ⊓ stk g)
    (stackSup : ∀ (f g : Slots.two → X), stk (fun i => f i ⊔ g i) = stk f ⊔ stk g)
    (mixId : ∀ z, M (.refl ..) z = z)
    (mixTrans : ∀ g h z, M (g.trans h) z = M h (M g z))
    (mixInf : ∀ g z w, M g (z ⊓ w) = M g z ⊓ M g w)
    (mixOnly : ∀ (g : Slots.two.GLQ) (i j : Slots.two), Slots.two.Single g i j →
      ∀ (x u : X), u ≤ x → M g (stk (Slots.two.only i x u)) = stk (Slots.two.only j x u))
    (x y u v : X) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    let p (a b : X) := stk (fun | false => a | true => b)
    M Slots.boolShear (p x y) ⊓ p v u = p (x ⊓ y) u ∧
    M Slots.boolShear (p x y) ⊔ p v u = p v (x ⊔ y) := by
  dsimp only
  let p (a b : X) := stk (fun | false => a | true => b)
  have hmInv (g : Slots.two.GLQ) (a : Y) : M g.symm (M g a) = a := by
    rw [← mixTrans, LinearEquiv.self_trans_symm, mixId]
  let ord (g : Slots.two.GLQ) : Y ≃o Y :=
    { toFun := M g
      invFun := M g.symm
      left_inv := hmInv g
      right_inv := hmInv g.symm
      map_rel_iff' := by
        intro a b
        change M g a ≤ M g b ↔ a ≤ b
        rw [← inf_eq_left, ← mixInf,
          (Function.LeftInverse.injective (hmInv g)).eq_iff, inf_eq_left] }
  have hi (a b c d : X) : p a b ⊓ p c d = p (a ⊓ c) (b ⊓ d) := by
    dsimp [p]
    rw [← stackInf]
    congr 1
    funext j
    cases j <;> rfl
  have hj (a b c d : X) : p a b ⊔ p c d = p (a ⊔ c) (b ⊔ d) := by
    dsimp [p]
    rw [← stackSup]
    congr 1
    funext j
    cases j <;> rfl
  have hl (z w : X) : stk (Slots.two.only false z w) = p z w := by
    dsimp [p]
    congr 1
    funext i
    cases i <;> simp [Slots.only]
  have hr (z w : X) : stk (Slots.two.only true z w) = p w z := by
    dsimp [p]
    congr 1
    funext i
    cases i <;> simp [Slots.only]
  have hfix {a b : X} (h : a ≤ b) : ord Slots.boolShear (p a b) = p a b := by
    change M Slots.boolShear (p a b) = _
    simpa only [hr] using mixOnly Slots.boolShear true true Slots.shear_right b a h
  have hunL {z w : X} (h : w ≤ z) : ord Slots.boolUnmix (p z w) = p z w := by
    change M Slots.boolUnmix (p z w) = _
    simpa only [hl] using mixOnly Slots.boolUnmix false false Slots.unmix_left z w h
  have hunS {z w : X} (h : w ≤ z) :
      ord Slots.boolUnmix (ord Slots.boolShear (p z w)) = p w z := by
    change M Slots.boolUnmix (M Slots.boolShear (p z w)) = _
    rw [← mixTrans]
    simpa only [hl, hr] using mixOnly (Slots.boolShear.trans Slots.boolUnmix) false true
      Slots.unmix_shear_left z w h
  exact shearLattice p (ord Slots.boolShear) (ord Slots.boolUnmix) hi hj
    hfix hunL hunS h₁ h₂ h₃ h₄

/-- Array operations on equal blocks. -/
class Blocks (W : Web F) [Lat W] extends BlockData W where
  stack_inf (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y
  dist_stack (I : Slots) {A : F} (x y : I → W A) :
    dist (stack I x) (stack I y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / Fintype.card I
  stack_sup (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y :=
    map_sup_of_map_inf_of_average (stack I) (stack_inf I) (dist_stack I) x y
  stack_const (I : Slots) {A : F} (x : W A) :
    stack I (fun _ => x) = 0 ⊗ᵍ x
  stack_shift (I : Slots) {A : F} (x : I → W A) (s : ℝ) :
    stack I (fun i => shift (x i) s) = shift (stack I x) s :=
    map_shift_of_average (stack I) (by rw [Lat.rate_one, Lat.rate_one])
      (by rw [stack_const, Web.ten_zero])
      (by rw [stack_const, zero_ten_anchor]) (dist_stack I) x s
  stack_ten (I : Slots) {A B : F} (x : I → W A) (y : W B) :
    F.assoc _ _ _ ▷ᵍ (stack I x ⊗ᵍ y) = stack I (fun i => x i ⊗ᵍ y)
  ctrl_stack (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) (x : I → W A) :
    F.ctrl I g ▷ᵍ stack I x = stack I (fun i => g i ▷ᵍ x i)
  perm_stack (I J : Slots) {A : F} (e : I ≃ J) (x : I → W A) :
    (F.perm I J e ⊠ᵍ F.id A) ▷ᵍ stack I x = stack J (fun j => x (e.symm j))
  fuse_stack (I J : Slots) {A : F} (x : I → J → W A) :
    ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A) ▷ᵍ stack I (fun i => stack J (x i)) =
      stack (I.prod J) (fun ij => x ij.1 ij.2)

  mix_id (I : Slots) {A : F} (x : W (F.copy I ▣ A)) :
    mix I (.refl ..) x = x
  mix_trans (I : Slots) {A : F} (g h : I.GLQ) (x : W (F.copy I ▣ A)) :
    mix I (g.trans h) x = mix I h (mix I g x)
  mix_inf (I : Slots) {A : F} (g : I.GLQ) (x y : W (F.copy I ▣ A)) :
    mix I g (x ⊓ y) = mix I g x ⊓ mix I g y
  dist_mix (I : Slots) {A : F} (g : I.GLQ) (x y : W (F.copy I ▣ A)) :
    dist (mix I g x) (mix I g y) = dist x y
  mix_act (I : Slots) {A B : F} (g : I.GLQ) (e : A ⟶ᵍ B) (x : W (F.copy I ▣ A)) :
    mix I g ((F.id _ ⊠ᵍ e) ▷ᵍ x) = (F.id _ ⊠ᵍ e) ▷ᵍ mix I g x
  mix_ten (I : Slots) {A B : F} (g : I.GLQ) (x : W (F.copy I ▣ A)) (y : W B) :
    mix I g (F.assoc _ _ _ ▷ᵍ (x ⊗ᵍ y)) =
      F.assoc _ _ _ ▷ᵍ (mix I g x ⊗ᵍ y)
  mix_const (I : Slots) {A : F} (g : I.GLQ) (x : W A) :
    mix I g (stack I (fun _ => x)) = stack I (fun _ => x)
  mix_shift (I : Slots) {A : F} (g : I.GLQ) (x : W (F.copy I ▣ A)) (s : ℝ) :
    mix I g (shift x s) = shift (mix I g x) s :=
    map_shift_of_isometry (mix I g) (Isometry.of_dist_eq (dist_mix I g)) rfl
      (by simpa only [stack_const, Web.ten_zero] using mix_const I g (0 : W A))
      (by simpa only [stack_const, zero_ten_anchor] using mix_const I g (anchor 1 : W A)) x s
  mix_only (I : Slots) {A : F} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
      (x u : W A) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u)

  shear_elim {A : F} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
      (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ (v ⊕ᵍ u) = ((x ⊓ y) ⊕ᵍ u) ∧
    shear x y ⊔ (v ⊕ᵍ u) = (v ⊕ᵍ (x ⊔ y)) :=
    deriveShear (stack .two) (mix .two) (stack_inf .two) (stack_sup .two) (mix_id .two)
      (mix_trans .two) (mix_inf .two) (mix_only .two) x y u v h₁ h₂ h₃ h₄

end OAI.NumberTheory.HeckeWeil.G
