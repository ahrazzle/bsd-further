/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Tap
public import OAI.NumberTheory.RankCircuits.Virtual.Yard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

/-- One fence, guarding the halfspace ⟪u,k⟫ < b. -/
@[ext] structure Fence (F : Frame S) where
  u : F.M
  b : ℝ
  ne : u ≠ 0

variable {F : Frame S}

namespace Fence

def flip (f : Fence F) : Fence F := ⟨-f.u, -f.b, neg_ne_zero.mpr f.ne⟩

@[simp] lemma flip_flip (f : Fence F) : f.flip.flip = f := by simp [flip]

def side (f : Fence F) := half f.u f.b

lemma zero_mem (f : Fence F) : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

end Fence

/-- Horizontal fences. -/
def east (F : Frame S) (r : ℝ) : Fence F := ⟨F.H, r, F.H_ne_zero⟩
abbrev west (F : Frame S) (r : ℝ) := (east F r).flip

lemma east_side (r) (k : F.M) : k ∈ (east F r).side ↔ k.fst < r := by
  simp only [east,Fence.side,mem_half, Frame.inner_H]
lemma west_side (r) (k : F.M) : k ∈ (west F r).side ↔ r < k.fst := by
  simp only [west,east,Fence.side,Fence.flip,mem_half,inner_neg_left, Frame.inner_H, neg_lt_neg_iff]

abbrev Gates (F : Frame S) := Finset (Fence F)

/-- Region allowed. -/
def region (s : Gates F) : Set F.M := {k | ∀ f ∈ s, k ∈ f.side}

@[simp] lemma region_empty : region (∅ : Gates F) = univ := by simp [region]

@[simp] lemma region_insert (s : Gates F) (f) :
    region (insert f s) = region s ∩ f.side := by ext; simp [region,and_comm]

def Away (s : Gates F) := ∃ f ∈ s, f.b < 0

lemma Away.insert {s : Gates F} (h : Away s) (f) : Away (insert f s) :=
  let ⟨g,hg,h⟩ := h
  ⟨g, Finset.mem_insert_of_mem hg,h⟩

/-- A regular cutting path for a cell. -/
inductive Path : Set F.M → Gates F → Prop
| start : Path univ ∅
| cut {U s} (h : Path U s) (f : Fence F) (ok : IsCut U f.u f.b) :
    Path (U ∩ f.side) (insert f s)

namespace Path

variable {U : Set F.M} {s : Gates F}

lemma cell (h : Path U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

lemma eq (h : Path U s) : region s = U := by induction h <;> simp [*]

lemma dichotomy (h : Path U s) : 0 ∈ U ∨ Away s := by
  induction h with
  | start => exact .inl trivial
  | cut _ f ok ih =>
    rcases ih with h|h
    · rcases (ok.allowed h).lt_or_gt with hb|hb
      · exact .inr ⟨f,by simp,hb⟩
      · exact .inl ⟨h,f.zero_mem.mpr hb⟩
    · exact .inr (h.insert _)


lemma single (f : Fence F) (hb : f.b ≠ 0) : Path f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hb⟩

lemma append (h : Path U s) (f : Fence F) (hf : U ⊆ f.side) :
    Path U (insert f s) := by
  simpa only [inter_eq_left.mpr hf] using h.cut f
    ⟨h.cell, f.ne, fun h0 => (f.zero_mem.mp (hf h0)).ne'⟩

end Path

lemma fence_disjoint (f : Fence F) : Disjoint f.side f.flip.side := by
  rw [disjoint_left]
  simp only [Fence.side,Fence.flip,mem_half,inner_neg_left,neg_lt_neg_iff]
  exact fun _ h g => h.not_gt g

lemma path {U : Set F.M} (h : IsCell U) : ∃ s, Path U s := by
  induction h with
  | univ => exact ⟨_,.start⟩
  | empty =>
    let f := east F 1
    have g := Path.single f one_ne_zero
    have p := g.cut f.flip ⟨g.cell, f.flip.ne, fun _ => neg_ne_zero.mpr one_ne_zero⟩
    rw [(fence_disjoint f).inter_eq] at p
    exact ⟨_,p⟩
  | cut h u b hu hb ih =>
    obtain ⟨s,p⟩ := ih
    exact ⟨_,p.cut ⟨u,b,hu⟩ ⟨h,hu,hb⟩⟩

lemma core_xy (F : Frame S) (x : ℝ) :
    x • F.H = Scene.xy x 0 := by simp [Frame.H, Scene.up, Scene.xy, ← WithLp.toLp_smul]

lemma site_core (F : Frame S) (x : ℝ) : F.site (x • F.H) = S.core x := by
  rw [core_xy]; exact F.apt.site_xy_zero _

def axis (F : Frame S) (x a : ℝ) : Line F.M := rod (x • F.H) a

lemma plot_rod (F : Frame S) (v a) : plot F (rod v a) = rod (F.site v) a := rfl
lemma plot_axis (F : Frame S) (x a) : plot F (axis F x a) = rod (S.core x) a := by
  rw [axis,plot_rod,site_core]

namespace Fence

def loc (f : Fence F) (x : ℝ) (n : ℕ) := (n:ℝ) • f.u + x • F.H

def line (f : Fence F) (x a : ℝ) : Line F.M :=
  fun n => ⟨f.loc x n, a-n*f.b⟩

lemma line_profile (f : Fence F) (x a n k) :
    (f.line x a n).profile k = a+x*k.fst+n*(⟪f.u,k⟫ - f.b) := by
  simp only [line,Pair.profile,loc,inner_add_left, real_inner_smul_left, Frame.inner_H]
  ring

lemma loc_site (f : Fence F) (x n) :
    F.site (f.loc x n) = Scene.shift x ((n:ℝ) • F.site f.u) :=
  (F.apt.site_shift ..).trans (by rw [F.apt.site_smul (Nat.cast_nonneg _)])

end Fence

lemma east_loc (F : Frame S) (r x n) :
    (east F r).loc x n = ((n:ℝ)+x) • F.H := (add_smul ..).symm
lemma west_loc (F : Frame S) (r x n) :
    (west F r).loc x n = (-(n:ℝ)+x) • F.H := by
  simp [Fence.loc,west,Fence.flip,east,add_smul]

namespace World

/-- Moving the fence. -/
abbrev fence (f : Fence F) (b : ℝ) : Fence F := ⟨f.u,b,f.ne⟩

abbrev spare (f : Fence F) (x : ℝ) (b : ℕ → ℝ) : Line F.M := fun n => ⟨f.loc x n,b n⟩

end World

end OAI.NumberTheory.RankCircuits.Virtual
