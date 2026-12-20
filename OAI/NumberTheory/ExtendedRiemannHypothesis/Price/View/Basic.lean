/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h

theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)

theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left

theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right

theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k

theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)

theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  ext s
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  ext; simp

/-! ## Label changes and site changes -/

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  ext; simp

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  ext t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  ext; simp [forall_and]

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  ext
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩

theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p

/-! ## Products -/

theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _

section
variable {J : Type} [Finite J] {D : J → Type}

end

/-! ## Separation -/

theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h

theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

@[gcongr]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩

theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)

theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..

theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl

theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
