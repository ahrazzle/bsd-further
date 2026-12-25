/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/-- A subset of the laws for a fixed field. -/
class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) : IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch
    {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S)
    (i : S → T) (f g : T → S) (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    : ∃ q : Price K T, q.pull i = p ∧ ∀ x, q x ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch

lemma pull_id (p : Price K S) : p.pull id = p := by
  ext; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b

lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]

lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩

variable [Geometry K]

/-- The distance matrix depends properly on price, even on infinite site sets. -/
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P
      simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ :=
      (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
        |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨
    ⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))
  ⟩

/-- Stretch, with incidence conclusion. -/
theorem stretch
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S)
    (i : S → T) (f g : T → S) (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    : ∃ q : Price K T,
      q.pull i = p ∧ (∀ x, q x ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x))
        ∧ ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1 - t) * p.d (f x) (f y) + t * p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]

theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    : ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩

def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p

lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3

/-! ### Compactness construction of geodesic hulls -/

variable [Laws]

omit [Geometry K] in
private lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g

lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)

/-- Geodesic hull for a finite price. No completeness asserted. -/
theorem realize [Finite S] [Nonempty S] (p : Price K S)
    : ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X) (p' : Price K X) (f : S → X),
      p'.d = dist ∧ p'.pull f = p := by
  let := Fintype.ofFinite S
  obtain ⟨X, _, π, q, _, _, he, hsurj, hiso, hbet⟩ :=
    realize_hull (p₀ := p)
      (P := fun A => Price K A)
      Price.pull pull_id
      (fun _ _ _ => (Price.pull_comp ..).symm)
      Price.d dist_pull
      (fun _ => True)
      (fun M => {q | ∀ x y, q.d x y ≤ M})
      (fun M => Geometry.compact fun _ _ => M)
      (fun _ _ => Price.continuous_d ..)
      (Price.continuous_pull Term.leaf)
      (fun _ => Geometry.wirelaws _)
      (fun _ _ => (Geometry.wirelaws _).toIsPseudo)
      (fun _ hle f x y => (Price.d_pull ..).le.trans (hle ..))
      (fun _ a b t => let ⟨q, e, h⟩ := addSite _ a b t.2; ⟨q, trivial, e, h⟩)
      trivial
  choose g hg using hsurj
  have e : (q.pull g).d = dist :=
    funext fun x => funext fun y => by rw [Price.d_pull, ← hiso, hg, hg]
  refine ⟨X, inferInstance, space_of_segments _ e hbet, q.pull g, π ∘ Term.leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  exact pull_eq _ _ _ fun i => by rw [← hiso, Function.comp_apply, hg]; exact dist_self _

/-! ### Joint convexity of price -/

private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h

theorem joint
    (p : Price K T) (a b c : S → T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hb : ∀ i, Between p.d (a i) (b i) (c i) t)
    (x : Obj K S)
    : p.pull c x ≤ (1 - t) * p.pull a x + t * p.pull b x := by
  rcases isEmpty_or_nonempty S with he | hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h :=
    joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) ht
      (fun i => by simp only [Between, Price.d_pull]; exact hb (e i))
      y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

theorem chord
    [MetricSpace T] [CAT.Space T]
    (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S)
    : p.pull (fun i => CAT.chord (a i) (b i) t) x
      ≤ (1 - (t : ℝ)) * p.pull a x + t * p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
