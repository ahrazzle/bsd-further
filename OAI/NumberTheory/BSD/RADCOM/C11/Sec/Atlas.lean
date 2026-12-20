/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Energy AG AG.Space

/-- Data of line widths. -/
@[ext]
structure Atlas (I Λ : Type) [Fintype I] where
  L : Λ → Line (mp I)
  T : Λ → Matrix I I ℤ
  isMat i : IsMat (L i) (T i)

namespace Atlas

variable {I Λ I₁ Λ₁ I₂ Λ₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂]
  (A B : Atlas I Λ) (i : Λ) (x : I → ℤ)

lemma symm : (A.T i).IsSymm := (A.isMat i).symm

def l : SymMat I where
  mat := (A.T i).map (↑)
  isSymm := A.symm i |>.map _

def width : ℤ := qval (A.T i) x

lemma l_mat : (A.l i).mat = (A.T i).map (↑) := rfl

lemma l_ev : (A.l i).ev (fun j ↦ x j) (fun j ↦ x j) = A.width i x := by
  simp [SymMat.ev_eq, l_mat, width, qval, Matrix.mulVec, dotProduct]

lemma width_zsmul (n : ℤ) : A.width i (n • x) = n^2 * A.width i x := qval_smul _ _ _

lemma width_nsmul (n : ℕ) : A.width i (n • x) = (n : ℤ)^2 * A.width i x := by
  simpa only [natCast_zsmul] using A.width_zsmul i x n

instance : Zero (Atlas I Λ) := ⟨⟨0, 0, fun _ ↦ .zero⟩⟩
instance : Add (Atlas I Λ) :=
  ⟨fun A B ↦ ⟨A.L + B.L, A.T + B.T, fun i ↦ (A.isMat i).add (B.isMat i)⟩⟩
instance : Neg (Atlas I Λ) := ⟨fun A ↦ ⟨-A.L, -A.T, fun i ↦ (A.isMat i).neg⟩⟩
instance : Sub (Atlas I Λ) :=
  ⟨fun A B ↦ ⟨A.L - B.L, A.T - B.T, fun i ↦ (A.isMat i).sub (B.isMat i)⟩⟩
instance : SMul ℕ (Atlas I Λ) := ⟨fun n A ↦ ⟨n • A.L, n • A.T, fun i ↦ (A.isMat i).nsmul _⟩⟩
instance : SMul ℤ (Atlas I Λ) := ⟨fun n A ↦ ⟨n • A.L, n • A.T, fun i ↦ (A.isMat i).zsmul _⟩⟩

instance : AddCommGroup (Atlas I Λ) := fast_instance%
  Function.Injective.addCommGroup (fun A : Atlas I Λ ↦ (A.L, A.T))
    (fun _ _ h ↦ Atlas.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def lHom (i : Λ) : Atlas I Λ →+ SymMat I where
  toFun A := A.l i
  map_zero' := SymMat.ext (Matrix.ext fun _ _ ↦ Int.cast_zero)
  map_add' A B := by
    ext j k
    exact Int.cast_add _ _

def widthHom (i : Λ) (x : I → ℤ) : Atlas I Λ →+ ℤ where
  toFun A := A.width i x
  map_zero' := zero_qval _
  map_add' _ _ := add_qval _ _ _

def LHom (i : Λ) : Atlas I Λ →+ Line (mp I) where
  toFun A := A.L i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma zero_L : (0 : Atlas I Λ).L i = 0 :=
  map_zero (LHom (I := I) i)

@[simp] lemma add_L : (A + B).L i = A.L i + B.L i :=
  map_add (LHom i) A B

@[simp] lemma sub_L : (A - B).L i = A.L i - B.L i :=
  map_sub (LHom i) A B

@[simp] lemma zero_l : (0 : Atlas I Λ).l i = 0 :=
  map_zero (lHom (I := I) i)

@[simp] lemma zero_width : (0 : Atlas I Λ).width i x = 0 :=
  map_zero (widthHom i x)

@[simp] lemma add_width : (A + B).width i x = A.width i x + B.width i x :=
  map_add (widthHom i x) A B

@[simp] lemma sub_width : (A - B).width i x = A.width i x - B.width i x :=
  map_sub (widthHom i x) A B

section reindex
variable (A₁ : Atlas I₁ Λ₁) (e : I₁ ≃ I) (s : Λ → Λ₁)

end reindex

section prod
variable (A₁ : Atlas I₁ Λ₁) (A₂ : Atlas I₂ Λ₂) (e : I₁ ⊕ I₂ ≃ I) (s : Λ → Λ₁ × Λ₂)

def prod : Atlas I Λ where
  L i := (A₁.L (s i).1).pull (rename (e ∘ Sum.inl)) +
    (A₂.L (s i).2).pull (rename (e ∘ Sum.inr))
  T i := (Matrix.fromBlocks (A₁.T (s i).1) 0 0 (A₂.T (s i).2)).submatrix e.symm e.symm
  isMat i := isMat_outer_sum_block (A₁.isMat _) (A₂.isMat _) e (by ext; simp)

lemma prod_L (i : Λ) :
    (A₁.prod A₂ e s).L i =
      (A₁.L (s i).1).pull (rename (e ∘ Sum.inl)) +
        (A₂.L (s i).2).pull (rename (e ∘ Sum.inr)) := rfl

lemma prod_T (i : Λ) :
    ((A₁.prod A₂ e s).T i).submatrix e e =
      Matrix.fromBlocks (A₁.T (s i).1) 0 0 (A₂.T (s i).2) := by
  ext; simp [prod]

lemma prod_l (i : Λ) :
    ((A₁.prod A₂ e s).l i).mat.submatrix e e =
      Matrix.fromBlocks (A₁.l (s i).1).mat 0 0 (A₂.l (s i).2).mat := by
  ext j k; cases j <;> cases k <;> simp [prod, l]

lemma prod_width (i : Λ) (x : I → ℤ) :
    (A₁.prod A₂ e s).width i x =
      A₁.width (s i).1 (x ∘ e ∘ Sum.inl) + A₂.width (s i).2 (x ∘ e ∘ Sum.inr) :=
  qval_blocks e (prod_T _ _ _ _ _) x

end prod
end Atlas
end OAI.NumberTheory.BSD.RADCOM.C11
