/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.C12.ZSeq
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter Topology

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Strict]

/-- Vertical presentation data (validity separate). -/
structure Slide (F : W.Strong V) (L : Joint U V D) (G : QGroup) where
  host : ι → W.C.Ob
  clear : ι → W.C.Slice
  slice : ZSeq G ι → ι → W.C.Slice
  shadow : Pack F L
  link : ZSeq G ι → L.BLink

variable {F : W.Strong V} {L : Joint U V D} {G : QGroup}

/-- Placement of a family over an NL pack on a common generic object. -/
structure Placed (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop where
  nl : P.NL
  bundle (z) : D.Bundle (B z)
  eta (z) : D.η.ob (B z) = P.base

section
omit [UPTheory] [Small.{1} ι]

/-- A choice of termwise code cut and all its translates. -/
structure Dancing
    (Φ : CoreAction W G) (U : Ultrafilter ι) (A : ι → W.C.Ob) (x : ZSeq G ι → ι → W.G.Cut)
    : Prop where
  code (z) : ∀ᶠ i in U, Φ.Code (A i) (x z i)
  tr (z : ZSeq G ι) : ∀ᶠ i in U, Φ.tr (A i) (x 1 i) (z i) = x z i

/-- Which W-bundles realize the translated object. -/
def rotated (c : ι → ℝ) (z : ZSeq G ι) (A : ι → W.C.Ob) (i : ι) : W.C.Ob :=
  (W.place none).shift ((z i).R * c i) (A i)

end

namespace Slide

variable (s : Slide F L G)

abbrev pale (i : ι) : W.G.Slice := W.η.slice (s.clear i)
abbrev interval (z : ZSeq G ι) (i : ι) : W.G.Slice := W.η.slice (s.slice z i)
abbrev lo (z : ZSeq G ι) (i : ι) : W.G.Cut := (s.interval z i).lo
abbrev hi (z : ZSeq G ι) (i : ι) : W.G.Cut := (s.interval z i).hi
def terms (c : ι → ℝ) (z : ZSeq G ι) : ι → W.C.Ob := rotated c z (fun i => (s.slice z i).obj)

structure Shows (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends Placed P B where
  shadow_nl : s.shadow.NL
  shadow_same : s.shadow.Same P
  clear_host : ∀ᶠ i in U, (s.clear i).host = s.host i
  clear_sat : ∀ᶠ i in U, W.Sat (s.clear i)
  clear_obj : ∀ᶠ i in U, (s.clear i).obj = s.shadow.n i
  clear_lo : ∀ᶠ i in U, W.Clear (s.host i) (s.pale i).lo
  clear_hi : ∀ᶠ i in U, W.Clear (s.host i) (s.pale i).hi
  host (z) : ∀ᶠ i in U, (s.slice z i).host = s.host i
  sat (z) : ∀ᶠ i in U, W.Sat (s.slice z i)
  lo : Dancing Φ U s.host s.lo
  hi : Dancing Φ U s.host s.hi
  src (z) : ∀ᶠ i in U, (s.link z).src i = F.c.ob (s.terms c z i)
  tgt (z) : (s.link z).tgt = B z
  align (z)
    : Endpt.Align (s.link z).g
      (fun i => F.g.slice (s.interval z i))
      s.shadow.g
      (fun i => F.g.slice (s.pale i))

/--
Simultaneous witness representatives of a cut in this presentation.
Specifies the translated slices and relation to clear reps.
-/
structure Witness
    (Φ : CoreAction W G) (c : ι → ℝ) (x : D.G.Cut) (u : ι → W.G.Cut) (v : ZSeq G ι → ι → W.G.Cut)
    : Prop where
  clear : ∀ᶠ i in U, W.Clear (s.clear i).obj (u i)
  clear_cut : s.shadow.g.Cut (fun i => F.g.cut (u i)) x
  dancing : Dancing Φ U s.host (fun z i => (s.interval z i).pull (v z i))
  reg (z) : ∀ᶠ i in U, W.Reg (s.slice z i).obj (v z i)
  shifted (z) : ∀ᶠ i in U, W.Reg (s.terms c z i) (v z i)
  recover (z) : (s.link z).Recover (fun i => F.g.cut (v z i)) x
  dist (z) : Tendsto (fun i => dist ((s.interval z i).pull (v z i)) ((s.pale i).pull (u i))) U (𝓝 0)

instance : Add (Slide F L G) where
  add s t := {
    host i := s.host i ⊞ t.host i
    clear i := s.clear i ⊞ t.clear i
    slice z i := s.slice z i ⊞ t.slice z i
    shadow := s.shadow + t.shadow
    link z := (s.link z).plus (t.link z)
  }

end Slide

/-- Vertically witnessed with shifts c. -/
structure Bare (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends Placed P B where
  exists_slide : ∃ s, Slide.Shows s Φ c P B

abbrev System (F : W.Strong V) (L : Joint U V D) (G : QGroup) :=
  (ι → ℝ) → Pack F L → (ZSeq G ι → D.C.Ob) → Prop

structure Admissible (Φ : CoreAction W G) (S : System F L G) : Prop where
  bare {c P B} : S c P B → Bare Φ c P B
  mul {c d P Q B C} : S c P B → S d Q C → S (c + d) (P * Q) (B * C)

/-- A multiplicative system for vertical witnesses. -/
structure Rig (F : W.Strong V) (L : Joint U V D) (Φ : CoreAction W G) where
  system : System F L G
  good : Admissible Φ system

variable {Φ : CoreAction W G} {c d : ι → ℝ} {P Q : Pack F L}
variable {B C : ZSeq G ι → D.C.Ob} {s : Slide F L G}

lemma Slide.Shows.bare (h : s.Shows Φ c P B) : Bare Φ c P B :=
  ⟨h.toPlaced, _, h⟩

namespace Rig

/-- A test remains bare after any prescribed factor on the right. -/
structure Test (M : Rig F L Φ) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends Bare Φ c P B where
  pair : ∀ ⦃d Q C⦄, M.system d Q C → Bare Φ (c + d) (P * Q) (B * C)

/-- Ready factors are tests whose right multiplication preserves tests. -/
structure Ready (M : Rig F L Φ) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends M.Test c P B where
  keep : ∀ ⦃d Q C⦄, M.Test d Q C → M.Test (d + c) (Q * P) (C * B)

variable {M : Rig F L Φ}

lemma Test.right (h : M.Test c P B) (k : M.system d Q C) :
    M.Test (c+d) (P*Q) (B*C) := by
  refine ⟨h.pair k, fun ⦃_ _ _⦄ v => ?_⟩
  rw [add_assoc, mul_assoc, mul_assoc]
  exact h.pair (M.good.mul k v)

lemma Ready.mul (h : M.Ready c P B) (k : M.Ready d Q C) :
    M.Ready (c+d) (P*Q) (B*C) := by
  refine ⟨k.keep h.toTest, fun ⦃_ _ _⦄ v => ?_⟩
  rw [← add_assoc, ← mul_assoc, ← mul_assoc]
  exact k.keep (h.keep v)

lemma Ready.bare (h : M.Ready c P B) : Bare Φ c P B := h.toBare

end Rig

lemma Admissible.exists_rig {S : System F L G} (h : Admissible Φ S) :
    ∃ M : Rig F L Φ, ∀ ⦃c P B⦄, S c P B → M.Ready c P B :=
  ⟨⟨S,h⟩, fun ⦃_ _ _⦄ u => ⟨⟨h.bare u, fun ⦃_ _ _⦄ v => h.bare (h.mul u v)⟩,
    fun ⦃_ _ _⦄ r => r.right u⟩⟩

instance : Nonempty (Rig F L Φ) := ⟨⟨fun _ _ _ => False, ⟨fun h => h.elim, fun h => h.elim⟩⟩⟩

/-- Primitive presentation data for an asymptotically full subcode. -/
structure Seed (F : W.Strong V) (L : Joint U V D) (G : QGroup) where
  cut : ZSeq G ι → ι → W.G.Cut
  link : ZSeq G ι → L.BLink
-- F a phantom parameter

namespace Seed

variable (p : Seed F L G)

abbrev sub (P : Pack F L) (z : ZSeq G ι) (i : ι) : W.C.Ob := W.pre (P.n i) (p.cut z i)

abbrev incl (P : Pack F L) (z : ZSeq G ι) (i : ι) : W.G.Arr := (W.η.ob (P.n i)).incl (p.cut z i)

def terms (c : ι → ℝ) (P : Pack F L) (z : ZSeq G ι) : ι → W.C.Ob := rotated c z (p.sub P z)

structure Shows (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends Placed P B where
  dancing : Dancing Φ U P.n p.cut
  src (z) : ∀ᶠ i in U, (p.link z).src i = F.c.ob (p.terms c P z i)
  tgt (z) : (p.link z).tgt = B z
  arr (z) : (p.link z).g.Arr P.g (fun i => F.g.arr (p.incl P z i)) P.base.id

end Seed

end OAI.NumberTheory.BSD.RADCOM.Diag
