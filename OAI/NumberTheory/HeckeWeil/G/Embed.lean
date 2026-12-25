/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Subweb
public import OAI.NumberTheory.HeckeWeil.G.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web

/-! # Embeddings of webs -/

variable {F : Frame}

/-- Isometric embedding preserving operations on a fixed frame.
For recodings use in conjunction with `Web.pull`. -/
structure Emb (W V : Web F) where
  map : ∀ {A}, W A → V A
  zero (A) : map (0 : W A) = 0
  dist {A} (x y : W A) : dist (map x) (map y) = dist x y
  ten {A B} (x : W A) (y : W B) : map (x ⊗ᵍ y) = map x ⊗ᵍ map y
  act {A B} (g : A ⟶ᵍ B) (x : W A) : map (g ▷ᵍ x) = g ▷ᵍ map x

attribute [simp] Emb.zero Emb.dist

namespace Emb

variable {W V U : Web F} {A B : F} (e : Emb W V)

instance : CoeFun (Emb W V) (fun _ => ∀ {A}, W A → V A) := ⟨fun e => @e.map⟩

lemma isometry : Isometry (fun x : W A => e x) :=
  Isometry.of_dist_eq e.dist

@[fun_prop] lemma continuous : Continuous (fun x : W A => e x) := e.isometry.continuous

@[simp] lemma eq_iff (x y : W A) : e x = e y ↔ x = y := e.isometry.injective.eq_iff

@[simp] lemma size_map (x : W A) : size (e x) = size x := by
  rw [size, ← e.zero A, e.dist]; rfl

@[simp] lemma pair_map (x y : W A) : pair (e x) (e y) = pair x y := by simp [pair]

@[simp] lemma center (x : W A) : Center (e x) ↔ Center x := by
  simp [Center, ← e.ten]

lemma chord [CompleteCat W] [CompleteCat V] (x y : W A) (t) :
    e (chord x y t) = chord (e x) (e y) t :=
  e.isometry.map_chord x y t

lemma dil [Lat W] [Lat V] [Conic W] [Conic V] (t : ℝ) (x : W A) :
    e (dil t x) = dil t (e x) := by
  refine radial_extends AR.dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (fun x => e x) ?_ t x
  intro t z
  rw [← chord_zero_left, e.chord, e.zero, chord_zero_left]

abbrev refl (W : Web F) : Emb W W where
  map x := x
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

/-- Canonical embedding of a subweb. -/
abbrev sub (W : Web F) (s : ∀ A, Set (W A)) [∀ A, Region.Pointed (s A)] [Subweb s] :
    Emb (W.sub s) W where
  map x := x.val
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

/-- Lattice compatibility. -/
structure Law [Lat W] [Lat V] (e : Emb W V) : Prop where
  inf {A : F} (x y : W A) : e (x ⊓ y) = e x ⊓ e y
  sup {A : F} (x y : W A) : e (x ⊔ y) = e x ⊔ e y
  shift {A : F} (x : W A) (t) : e (shift x t) = shift (e x) t

namespace Law

variable [Lat W] [Lat V] {e : Emb W V} (h : Law e)
include h

lemma anchor (t) : e (anchor t : W A) = anchor t := by simp [AR.anchor, h.shift]

lemma len (x : W A) : len (e x) = len x := by
  simpa [h.anchor] using e.pair_map x (AR.anchor 1)

lemma gap (x y : W A) : gap (e x) (e y) = gap x y := by
  rw [gap_eq, ← h.inf, h.len, h.len, gap_eq]

lemma call (x y : W A) (t) : call (e x) (e y) t = call x y t := by
  rw [AR.call, ← h.shift, h.gap]; rfl

end OAI.NumberTheory.HeckeWeil.G.Emb.Law
