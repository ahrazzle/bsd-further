/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PinProducts

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet
open scoped Function Classical

variable (s : Kit) [s.PlugLaw]
variable {I I₁ I₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂]

variable {A : Atom I} {A₁ : Atom I₁} {A₂ : Atom I₂} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}

section
variable (A) (d : A.K ↪ ℕ) (l r l' r' : A.K → ℝ)

lemma commuteTray : Pairwise (Commute on fun k =>
    s.window (A.ind k) (A.ink k) (l k) (r k)) := by
  intro i j h
  apply Ob.Apart.commute
  kit_apart
  exact A.ink.injective.ne h

lemma commuteTrayExit : Pairwise (Commute on fun k =>
    s.between (A.ind k) (A.ink k) (l k) (r k) (l' k) (r' k)) := by
  intro i j h
  apply Arr.commute_of_apart
  · simp only [src_between]
    kit_apart
    exact A.ink.injective.ne h
  · simp only [tgt_between]
    kit_apart
    exact A.ink.injective.ne h

lemma commuteTrayRetag : Pairwise (Commute on fun k =>
    s.retag (.ind (A.ink k)) (.ind (d k)) (s.indPlug (A.ind k) (l k) (r k))) := by
  intro i j h
  apply Arr.commute_of_apart
  · simp only [src_retag]
    kit_apart
    exact A.ink.injective.ne h
  · simp only [tgt_retag]
    kit_apart
    exact d.injective.ne h

lemma commuteTrayFull : Pairwise (Commute on fun k =>
    s.full (A.ind k) (A.ink k)) :=
  s.commuteTray A 0 (fun k => (A.ind k).h)

lemma commuteTrayProject : Pairwise (Commute on fun k =>
    s.project (A.ind k) (A.ink k) (l k) (r k)) :=
  s.commuteTrayExit A 0 (fun k => (A.ind k).h) l r

end

section
omit [s.PlugLaw]
variable (v : Ind I₁) (f : I₁ ↪ I) (k : ℕ) (l r l' r' : ℝ)

lemma window_map :
    s.window (v.map f) k l r = s.window v k l r := by
  unfold window
  rw [Fees.indPlug_map]

lemma full_map : s.full (v.map f) k = s.full v k :=
  s.window_map ..

lemma between_map :
    s.between (v.map f) k l r l' r' = s.between v k l r l' r' := by
  unfold between
  rw [Fees.indPlug_map, Fees.indPlug_map]

lemma project_map : s.project (v.map f) k l r = s.project v k l r :=
  s.between_map ..

end

lemma tray_emb (e : AtomEmb f₁ A₁ A)
    (h : ∀ k, A.ink (e.ind k) = A₁.ink k) :
    s.tray A = s.tray A₁ * s.trayOn A (offRange e.ind) := by
  unfold tray
  refine ten_offRange e.ind ?_ ?_
  · exact s.commuteTray A 0 (fun k => (A.ind k).h)
  · intro k
    rw [e.verts, h, full_map]

section
variable (A) (d : A.K ↪ ℕ) (l r l' r' : A.K → ℝ) [IsEmpty A.K]

omit [s.PlugLaw] in
lemma tray_empty : s.tray A = 1 := by
  rw [tray, Finset.univ_eq_empty, Finset.ten_empty]

omit [s.PlugLaw] in
lemma trayRetag_empty : s.trayRetag A d = 1 := by
  rw [trayRetag, Finset.univ_eq_empty, Finset.ten_empty]

end

section
variable (A) (d : A.K ↪ ℕ) (l r l' r' : A.K → ℝ) [Subsingleton A.K]

omit [s.PlugLaw] in
lemma tray_subsingleton (k : A.K) :
    s.tray A = s.full (A.ind k) (A.ink k) := Finset.ten_univ_unique _ _

omit [s.PlugLaw] in
lemma trayProject_subsingleton (k : A.K) :
    s.trayProject A l r = s.project (A.ind k) (A.ink k) (l k) (r k) :=
  Finset.ten_univ_unique _ _

end

section
variable (d : A.K ↪ ℕ) (l r l' r' : A.K → ℝ)
  (e₁ : AtomEmb f₁ A₁ A)
  (h : Function.Surjective e₁.ind)
  (h₁ : ∀ k, A.ink (e₁.ind k) = A₁.ink k)
include h h₁

lemma tray_surj :
    s.tray A =
      s.tray A₁ := by
  unfold tray
  refine Finset.ten_univ_pull e₁.ind h (s.commuteTrayFull A) ?_
  · intro k
    rw [e₁.verts, h₁, full_map]

lemma trayProject_surj :
    s.trayProject A l r =
      s.trayProject A₁ (l ∘ e₁.ind) (r ∘ e₁.ind) := by
  unfold trayProject
  refine Finset.ten_univ_pull e₁.ind h (s.commuteTrayProject A l r) ?_
  · intro k
    rw [e₁.verts, h₁, project_map]
    rfl

end

section
variable (d : A.K ↪ ℕ) (l r l' r' : A.K → ℝ)
  (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A)
  (h : Split e₁.ind e₂.ind)
  (h₁ : ∀ k, A.ink (e₁.ind k) = A₁.ink k)
  (h₂ : ∀ k, A.ink (e₂.ind k) = A₂.ink k)
include h h₁ h₂

lemma trayProject_split :
    s.trayProject A l r =
      s.trayProject A₁ (l ∘ e₁.ind) (r ∘ e₁.ind) *
      s.trayProject A₂ (l ∘ e₂.ind) (r ∘ e₂.ind) := by
  unfold trayProject
  refine Finset.ten_univ_split e₁.ind e₂.ind h.disj h.cover (s.commuteTrayProject A l r) ?_ ?_
  · intro k
    rw [e₁.verts, h₁, project_map]
    rfl
  · intro k
    rw [e₂.verts, h₂, project_map]
    rfl

lemma trayRetag_split :
    s.trayRetag A d =
      s.trayRetag A₁ (e₁.ind.trans d) *
      s.trayRetag A₂ (e₂.ind.trans d) := by
  unfold trayRetag
  refine Finset.ten_univ_split e₁.ind e₂.ind h.disj h.cover (s.commuteTrayRetag A d 0 (fun k => (A.ind k).h)) ?_ ?_
  · intro k
    rw [h₁, e₁.verts, Fees.indPlug_map]
    rfl
  · intro k
    rw [h₂, e₂.verts, Fees.indPlug_map]
    rfl

end

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
