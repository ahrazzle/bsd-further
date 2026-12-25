/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import Mathlib.Tactic.Linarith

/-!
# Rank monotonicity along pencils

Two commuting sections with jointly zero kernel do not decrease length,
in the sense that the sum of their images has length at least that of
the source, also after restriction to any cut. We need an infinite chain
of such sections, not merely one pair.

The proof estimates lengths successively on power kernels; it applies
in any sheet with local length, and requires no supply of scalars.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {ι : Type*}

/-- Commuting sections with jointly zero kernel, moving objects according
to an arbitrary shift of indices. -/
public structure MonoBin (X : ι → C.Ob) (σ : ι → ι) (s t : ι → C.Arr) : Prop where
  left (i) : s i :ₒ X i ⟶ X (σ i)
  right (i) : t i :ₒ X i ⟶ X (σ i)
  comm (i) : s (σ i) ⊚ t i = t (σ i) ⊚ s i
  mono (i) {x} : x ∈ (X i).full → s i x = 0 → t i x = 0 → x = 0

/-- This pair of arrows expands cuts (local length is bounded by length
of image sum, for every local length). -/
@[expose] public def Expands (X : C.Ob) (f g : C.Arr) : Prop :=
  ∀ (ℓ : C.LocLen) ⦃U⦄, ℓ.Local U → U ≤ X.full → ℓ U ≤ ℓ (f.map U ⊔ g.map U)

/-- A nonempty family of lengths bounded below cannot have a uniform
positive drop. Adding the drop to the infimum still gives a lower bound. -/
private lemma nonpos_of_descent (S : Set ℝ) {d : ℝ} (hne : S.Nonempty) (hb : BddBelow S)
    (step : ∀ x ∈ S, ∃ y ∈ S, y + d ≤ x) : d ≤ 0 := by
  apply (add_le_iff_nonpos_right (sInf S)).mp
  apply le_csInf hne
  intro x hx
  obtain ⟨y, hy, h⟩ := step x hx
  exact (add_le_add (csInf_le hb hy) le_rfl).trans h

namespace MonoBin

variable {X : ι → C.Ob} {σ : ι → ι} {s t : ι → C.Arr}

private def K (σ : ι → ι) (s : ι → C.Arr) : ℕ → ι → C.Cut
  | 0, _ => ⊥
  | n+1, i => (s i).comap (K σ s n (σ i))

variable (p : MonoBin X σ s t)
include p

private theorem comm_apply (i) (x : C.El) :
    s (σ i) (t i x) = t (σ i) (s i x) :=
  Arr.congr_apply (p.comm i) _

/-- The second section maps power kernels to power kernels. -/
private theorem action (n : ℕ) (i : ι) (x : C.El) (hx : x ∈ K σ s n i) :
    t i x ∈ K σ s n (σ i) := by
  induction n generalizing i x with
  | zero => simp only [K, Cut.mem_bot] at hx ⊢; rw [hx, map_zero]
  | succ n ih =>
    rw [K, Arr.mem_comap] at hx ⊢
    rw [(p.left _).src, p.comm_apply]
    exact ⟨(p.right i).apply_mem _, ih _ _ hx.2⟩

/-- The second section is injective on each power kernel. -/
private theorem inj (n : ℕ) (i : ι) (x : C.El) (hx : x ∈ K σ s n i) (h : t i x = 0) :
    x = 0 := by
  induction n generalizing i x with
  | zero => rwa [K, Cut.mem_bot] at hx
  | succ n ih =>
    rw [K, Arr.mem_comap, (p.left i).src] at hx
    refine p.mono i hx.1 (ih _ _ hx.2 ?_) h
    rw [← p.comm_apply, h, map_zero]

variable {ℓ : C.LocLen}

private theorem preserves {i n} (U : C.Cut) (hl : ℓ.Local U) (hU : U ≤ (X i).full) (hK : U ≤ K σ s n i) :
    ℓ ((t i).map U) = ℓ U := by
  have hbot : U ⊓ (t i).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (p.inj n i x (hK hx.1) hx.2.2)
  simpa only [hbot, LocLen.zero, add_zero] using
    ℓ.map (t i) hl (by rwa [(p.right i).src])

/-- Modulo successive power kernels, the length drops by at least the
deficit of the image sum. -/
private theorem step (n : ℕ) (i : ι) (U : C.Cut) (hl : ℓ.Local U) (hU : U ≤ (X i).full) :
    ℓ.gap U (K σ s (n + 1) i) + (ℓ U - ℓ ((s i).map U ⊔ (t i).map U)) ≤
      ℓ.gap U (K σ s n i) := by
  have ht : (t i).map (U ⊓ K σ s n i) ≤ K σ s n (σ i) :=
    Arr.map_le_iff.mpr fun x hx => p.action n i x hx.2
  have hgap : ℓ.gap U (K σ s (n + 1) i) ≤
      ℓ ((s i).map U ⊔ (t i).map U) - ℓ (U ⊓ K σ s n i) := by
    rw [K, ← ℓ.gap_map (s i) hl (by rwa [(p.left i).src])]
    refine (ℓ.gap_anti_right (hl.map _) ht).trans ?_
    rw [ℓ.gap_eq_sup (hl.map _) (hl.inf_left.map _),
      p.preserves (n := n) _ hl.inf_left (inf_le_left.trans hU) inf_le_right]
    exact sub_le_sub (ℓ.mono ((hl.map _).sup (hl.map _))
      (sup_le_sup le_rfl ((t i).map_mono inf_le_left))) le_rfl
  rw [ℓ.gap_eq U (K σ s n i)]
  linarith only [hgap]

/-- A commuting mono pencil expands every local cut. -/
public theorem expands (i : ι) : Expands (X i) (s i) (t i) := by
  intro ℓ U hl hU
  let gaps := Set.range fun n => ℓ.gap U (K σ s n i)
  apply sub_nonpos.mp
  refine nonpos_of_descent gaps (Set.range_nonempty _) ⟨0, ?_⟩ ?_
  · rintro _ ⟨n, rfl⟩
    exact ℓ.gap_nonneg hl _
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n + 1, rfl⟩, p.step n i U hl hU⟩

end MonoBin

variable {ℓ : C.LocLen}

public theorem Expands.obj_le {X Y : C.Ob} {f g : C.Arr} (p : Expands X f g)
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) :
    ℓ.Local X.full → ℓ.Local Y.full → ℓ.obj X ≤ ℓ.obj Y :=
  fun hx hy => (p ℓ hx le_rfl).trans (ℓ.mono hy (sup_le
    (hf.tgt ▸ f.map_le_full _)
    (hg.tgt ▸ g.map_le_full _)))

/-- If postcomposing expands, the pair already expands. -/
public theorem Expands.of_postcomp {X : C.Ob} {f g h : C.Arr}
    (p : Expands X (h ⊚ f) (h ⊚ g)) :
    Expands X f g := by
  intro ℓ U hl hu
  have hv := (hl.map f).sup (hl.map g)
  have hi := p ℓ hl hu
  rw [Arr.map_comp, Arr.map_comp, ← Arr.map_sup] at hi
  exact hi.trans (ℓ.map_le h hv)


section Endo

open Arr

variable {X : C.Ob} {f g : C.Arr}
variable (hf : f :ₒ X ⟶ X) (hg : g :ₒ X ⟶ X)
variable (hc : f ⊚ g = g ⊚ f)
variable [ℓ.Strict] (hl : ℓ.Local X.full)

include hf hg hc hl

private lemma chainStep (he : f.map X.full ⊔ g.map X.full = X.full)
    {K : C.Cut} (hk : K ≤ X.full) (hs : g.map K ≤ K) (hj : K ⊔ g.map X.full = X.full) :
    g.map (f.map K) ≤ f.map K ∧
    f.map K ⊔ g.map X.full = X.full ∧
    ℓ (f.map K) + ℓ (f.ker ⊓ g.ker) ≤ ℓ K := by
  have ft : ∀ U, f.map U ≤ X.full := fun U => hf.tgt ▸ f.map_le_full U
  refine ⟨?_, le_antisymm (sup_le (ft _) (hg.tgt ▸ g.map_le_full _)) ?_, ?_⟩
  · rw [← map_comp, ← hc, map_comp]; exact f.map_mono hs
  · refine he.ge.trans (sup_le ?_ le_sup_right)
    calc
      f.map X.full = f.map (K ⊔ g.map X.full) := congrArg f.map hj.symm
      _ = f.map K ⊔ g.map (f.map X.full) := by rw [Arr.map_sup, ← map_comp, hc, map_comp]
      _ ≤ _ := sup_le_sup le_rfl (g.map_mono (ft _))

  · have hK : ℓ.Local K := hl.of_le hk
    have fixed : K = g.comap K := by
      have hk' : K ≤ g.comap K := (map_le_iff_le_comap (by rwa [hg.src])).mp hs
      have hcx : g.comap K ≤ X.full := hg.src ▸ comap_le_full _ _
      have h := ℓ.gap_map g hl (hg.src ▸ le_rfl) K
      rw [ℓ.gap_eq_sup (hl.map g) hK, sup_comm, hj, ℓ.gap_eq,
        inf_eq_right.mpr hcx] at h
      exact ℓ.eq_of_le (hl.of_le hcx) hk' (sub_right_inj.mp h).symm.le
    have hker : g.ker ≤ K := by rw [fixed]; exact ker_le_comap _ _
    have hsmall : ℓ (f.ker ⊓ g.ker) ≤ ℓ (K ⊓ f.ker) :=
      ℓ.mono hK.inf_left (le_inf (inf_le_right.trans hker) inf_le_left)
    exact (add_le_add le_rfl hsmall).trans (ℓ.map f hK (by rwa [hf.src])).le

/-- For commuting endomorphisms, joint surjectivity implies joint
injectivity on objects of strict local length. Consider all g-stable
cuts K with K ⊔ im g = X. The map g induces an automorphism modulo K,
so its kernel lies in K. Passing to f(K) preserves both conditions
and loses at least the length of the joint kernel. -/
public theorem ker_inf_eq_bot_of_im_sup (h : f.im ⊔ g.im = X.full) :
    f.ker ⊓ g.ker = ⊥ := by
  unfold im at h
  rw [hf.src, hg.src] at h
  let lengths : Set ℝ := {r | ∃ K : C.Cut, K ≤ X.full ∧ g.map K ≤ K ∧
    K ⊔ g.map X.full = X.full ∧ ℓ K = r}
  have hh : ℓ.Local f.ker := hl.of_le (hf.src ▸ f.ker_le_full)
  symm
  apply ℓ.eq_of_le hh.inf_left bot_le
  rw [LocLen.zero]
  refine nonpos_of_descent lengths ?_ ⟨0, ?_⟩ ?_
  · have hx : g.map X.full ≤ X.full := hg.tgt ▸ g.map_le_full _
    exact ⟨_, X.full, le_rfl, hx, sup_eq_left.mpr hx, rfl⟩
  · rintro _ ⟨K, hk, -, -, rfl⟩
    exact ℓ.nonneg (hl.of_le hk)
  · rintro _ ⟨K, hk, hs, hj, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := chainStep hf hg hc hl h hk hs hj
    exact ⟨_, ⟨f.map K, hf.tgt ▸ f.map_le_full _, h₁, h₂, rfl⟩, h₃⟩

end Endo

end OAI.NumberTheory.BSD.RADCOM.Sheet
