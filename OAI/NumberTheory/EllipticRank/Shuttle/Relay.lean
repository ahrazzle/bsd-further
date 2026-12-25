/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Shuttle.Run
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.EllipticRank.HX.Lucid
public import OAI.NumberTheory.RankCircuits.HX.Weight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

theorem Obj.Lucid.pow {G : Scale} {κ : Sig G} {C : HX G κ}
    (X : C.Obj) [X.Lucid] (I : NSA.Obj.{0}) [G.Small I] :
    (X.pow I).Lucid := ⟨by
  rw [Obj.pi_den, den X]
  ext
  rw [Zone.mem_pi]
  simp only [Zone.mem_bot]
  exact ⟨fun h => Pin.pi_ext fun i => by simp [h], by rintro rfl; simp⟩⟩

end OAI.NumberTheory.RankCircuits.HX

namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX

set_option allowUnsafeReducibility true
attribute [local reducible] Zoom.high Knobs.prod Knobs.pi Input.pair Input.pairShape Input.reg
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

/-- An amplified shuttle with a two-way-spelled boundary isomorphism upstairs. -/
structure Relay (c : Chute r m M) (N : NSA.Obj.{0}) [z.G.Small N] (X : M.C.Obj) (x : m.C.Obj) where
  D : M.C.Obj
  lucid : X.Lucid
  clean : D.Lucid
  e : X.pow N ≃ₕ D
  sp : Spell e.hom
  sp' : Spell e.symm.hom
  h : Shuttle c D x

namespace Relay
variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I]
variable {N : NSA.Obj.{0}} [z.G.Small N]
variable (p : Relay c N X x) (q : Relay c N Y y) (k : Relay c N Z v)

/-- Transfer cuts (in a power upstairs). -/
def send (U : (X.pow N).Sub) := p.h.send (p.e.image U)

@[legal] theorem legal_send : Legal p.send := by unfold send; legal

theorem ht_send (U : (X.pow N).Sub) :
    letI : r.high.G.Light r.high.marks := r.high.marks_light
    (M.ht U.zone).val =ₐ[z.G.v] (m.ht (p.send U).zone).val := by
  have : r.high.G.Light r.high.marks := r.high.marks_light
  have := p.lucid; have := Obj.Lucid.pow X N; have := p.clean
  have le : ∀ {A B : M.C.Obj} [B.Lucid] {f : A ⟶ₕ B}, Spell f → ∀ W : A.Sub,
      M.ht (f.image W).zone ≤ M.ht W.zone := fun a W => by
    rw [← a.hom, Descends.zone_image, Obj.Lucid.den]
    simpa using M.ht_isWeight.image_le W.zone a.val
  have eq : M.ht (p.e.image U).zone = M.ht U.zone :=
    le_antisymm (le p.sp U) (by simpa using le p.sp' (p.e.image U))
  rw [← eq]
  exact p.h.ht_send _

theorem dim_send (U : (X.pow N).Sub) :
    U.dim.val =ₐ[z.G.v] (p.send U).dim.val := by
  rw [← p.e.dim_image U]
  exact p.h.dim_send _

@[simp] theorem send_bot : p.send ⊥ = ⊥ := by simp [send]

@[simp] theorem send_inf (U V : (X.pow N).Sub) :
    p.send (U ⊓ V) = p.send U ⊓ p.send V := by
  simp [send, p.e.image_inf]

theorem send_mono : Monotone p.send :=
  fun _ _ g => p.h.send_mono (Hom.image_mono _ g)

/-- Power the map and rearrange via the chosen upstairs isomorphisms. -/
def patch (f : X ⟶ₕ Y) :=
  q.e.hom.comp ((f.pow N).comp p.e.symm.hom)

/-- Relay a map from upstairs to downstairs. -/
def run (f : X ⟶ₕ Y) := p.h.run q.h (p.patch q f)

private theorem patch_eq (f : X ⟶ₕ Y) (g : p.D ⟶ₕ q.D)
    (h : ∀ a : (X.pow N).El ⊤, q.e (f.pow N a) = g (p.e a)) : p.patch q f = g :=
  Hom.ext fun a => by simp [patch, h]

theorem send_image (f : X ⟶ₕ Y) (U : (X.pow N).Sub) :
    q.send ((f.pow N).image U) = (p.run q f).image (p.send U) := by
  unfold send run patch
  rw [← p.h.send_image, Hom.image_comp, Hom.image_comp, p.e.symm_image_image]

private theorem send_preimage (f : X ⟶ₕ Y) (V : (Y.pow N).Sub) :
    p.send ((f.pow N).preimage V) = (p.run q f).preimage (q.send V) := by
  unfold send run patch
  rw [← p.h.send_preimage, Hom.preimage_comp, Hom.preimage_comp, q.e.preimage_image]
  simp [Obj.Iso.preimage_eq]

@[simp] theorem run_id : p.run p (Hom.id X) = Hom.id x := by
  rw [run, patch_eq p p _ (Hom.id p.D) (fun _ => by simp)]
  exact p.h.run_id

theorem run_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    p.run k (g.comp f) = (q.run k g).comp (p.run q f) := by
  unfold run patch
  rw [← Shuttle.run_comp]
  congr 1; exact Hom.ext fun _ => by simp [← Hom.pow_comp]

@[simp] theorem run_add (f g : X ⟶ₕ Y) :
    p.run q (f + g) = p.run q f + p.run q g := by
  unfold run patch
  rw [← Shuttle.run_add]
  congr 1; exact Hom.ext fun _ => by simp [Hom.pow_add]

private theorem run_zero : p.run q 0 = 0 := by
  simpa using (p.run_add q 0 0).symm

@[simp] theorem run_neg (f : X ⟶ₕ Y) : p.run q (-f) = -p.run q f :=
  eq_neg_of_add_eq_zero_left (by rw [← run_add, neg_add_cancel, run_zero])

/-- Trivial rearrangement. -/
def lift [X.Lucid] (a : Shuttle c (X.pow N) x) : Relay c N X x where
  D := X.pow N
  lucid := inferInstance
  clean := Obj.Lucid.pow X N
  e := Obj.Iso.refl _
  sp := Spell.id _
  sp' := (Spell.id _).move (by simp; rfl)
  h := a

theorem lift_run [X.Lucid] [Y.Lucid] (a : Shuttle c (X.pow N) x) (b : Shuttle c (Y.pow N) y)
    (f : X ⟶ₕ Y) :
    (lift a).run (lift b) f = a.run b (f.pow N) := by
  rw [run, patch_eq _ _ _ (f.pow N) (fun _ => by simp [lift])]; rfl

def spellDouble {A B C' D' : M.C.Obj} {f : A ⟶ₕ B} {g : C' ⟶ₕ D'}
    (a : Spell f) (b : Spell g) : Spell (f.prod g) :=
  (a.comp (Spell.fst ..)).pair (b.comp (Spell.snd ..))

@[legal] theorem legal_spellDouble : Legal (@spellDouble z r M) := by unfold spellDouble; legal

def spellRaise {A B : M.C.Obj} {f : A ⟶ₕ B} (a : Spell f)
    (J : NSA.Obj.{0}) [r.high.G.Small J] : Spell (f.pow J) :=
  Spell.block (v := fun _ => f) (fun _ => a)

def swapSpell (A : M.C.Obj) (J₁ J₂ : NSA.Obj.{0})
    [r.high.G.Small J₁] [r.high.G.Small J₂] : Spell (A.powSwap J₁ J₂).hom :=
  (Spell.pi fun i => Spell.pi fun j =>
    (Spell.eval (fun _ => A) i).comp (Spell.eval (fun _ => A.pow J₁) j)).move
    (Hom.ext fun _ => Obj.El.pi_ext fun _ => Obj.El.pi_ext fun _ => by simp (disch := licit))

def isoMk {A B : M.C.Obj} (f : A ⟶ₕ B) (g : B ⟶ₕ A)
    (l : ∀ u : A.El ⊤, g (f u) = u) (rr : ∀ u : B.El ⊤, f (g u) = u) : A ≃ₕ B :=
  ⟨f, Hom.bijective_of_inverse g l rr⟩

@[simp] theorem isoMk_apply {A B : M.C.Obj} {s : Obs r.high.G} (f : A ⟶ₕ B) (g : B ⟶ₕ A)
    (l : ∀ u : A.El ⊤, g (f u) = u) (rr : ∀ u : B.El ⊤, f (g u) = u) (u : A.El s) :
    isoMk f g l rr u = f u := rfl

def spellSymm {A B : M.C.Obj} (e : A ≃ₕ B) {g : B ⟶ₕ A} (b : Spell g)
    (rr : ∀ u : B.El ⊤, e (g u) = u) : Spell e.symm.hom :=
  b.move <| Hom.ext fun y => by simpa using congrArg (fun t => e.symm t) (rr y)

@[implicit_reducible] def prod : Relay c N (X ×ₕ Y) (x ×ₕ y) := by
  have : r.high.G.Small N := inferInstance
  let pp := X.prodPow Y N
  let pp_sp : Spell pp.hom := (spellRaise (Spell.fst X Y) N).pair (spellRaise (Spell.snd X Y) N)
  let pp_sp' : Spell pp.symm.hom :=
    (Spell.pi fun i : N => spellDouble (Spell.eval (fun _ => X) i)
      (Spell.eval (fun _ => Y) i)).move
      (Hom.ext fun _ => Obj.El.pi_ext fun _ => by simp (disch := licit) [pp])
  let e₁ : X.pow N ×ₕ Y.pow N ≃ₕ p.D ×ₕ q.D :=
    isoMk (p.e.hom.prod q.e.hom) (p.e.symm.hom.prod q.e.symm.hom)
      (fun _ => by simp) (fun _ => by simp)
  exact {
    D := p.D ×ₕ q.D
    lucid := by have := p.lucid; have := q.lucid; infer_instance
    clean := by have := p.clean; have := q.clean; infer_instance
    e := pp.trans e₁
    sp := (spellDouble p.sp q.sp).comp pp_sp
    sp' := (pp_sp'.comp (spellSymm e₁ (spellDouble p.sp' q.sp') (fun _ => by simp [e₁]))).move
      (by simp; rfl)
    h := p.h.prod q.h }

/-- Powered relay; the change of boundaries absorbs a power swap. -/
@[implicit_reducible] def pow (I : NSA.Obj.{0}) [z.G.Small I] :
    Relay c N (X.pow I) (x.pow I) := by
  have : r.high.G.Small I := inferInstance
  have : r.high.G.Small N := inferInstance
  let e₁ : (X.pow N).pow I ≃ₕ p.D.pow I :=
    isoMk (p.e.hom.pow I) (p.e.symm.hom.pow I)
      (fun _ => Obj.El.pi_ext fun _ => by simp) (fun _ => Obj.El.pi_ext fun _ => by simp)
  exact {
    D := p.D.pow I
    lucid := by have := p.lucid; exact Obj.Lucid.pow X I
    clean := by have := p.clean; exact Obj.Lucid.pow p.D I
    e := (X.powSwap I N).trans e₁
    sp := (spellRaise p.sp I).comp (swapSpell X I N)
    sp' := (((swapSpell X N I).move (g := (X.powSwap I N).symm.hom) (by simp)).comp
      (spellSymm e₁ (spellRaise p.sp' I) (fun _ => Obj.El.pi_ext fun _ => by simp [e₁]))).move
      (by simp; rfl)
    h := p.h.pow I }

@[simp] theorem run_fst : (p.prod q).run p (Hom.fst X Y) = Hom.fst x y := by
  rw [run, patch_eq _ _ _ (Hom.fst p.D q.D) (fun _ => by simp [prod, Obj.prodPow])]
  exact p.h.run_fst q.h

@[simp] theorem run_snd : (p.prod q).run q (Hom.snd X Y) = Hom.snd x y := by
  rw [run, patch_eq _ _ _ (Hom.snd p.D q.D) (fun _ => by simp [prod, Obj.prodPow])]
  exact p.h.run_snd q.h

@[simp] theorem run_eval (i : I) :
    (p.pow I).run p (Hom.eval (fun _ => X) i) = Hom.eval (fun _ => x) i := by
  have : r.high.G.Small N := inferInstance
  rw [run, patch_eq _ _ _ (Hom.eval (fun _ => p.D) i) (fun _ => by
    simp [pow]; exact Obj.El.pi_ext fun _ => by simp)]
  exact p.h.run_eval i

@[simp] theorem run_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    p.run (q.prod k) (f.pair g) = (p.run q f).pair (p.run k g) := by
  have : r.high.G.Small N := inferInstance
  rw [run, patch_eq _ _ _ ((p.patch q f).pair (p.patch k g)) (fun a => by
    simp only [prod, Obj.prodPow, patch, Obj.Iso.trans_apply, Hom.pair_apply,
      isoMk_apply, Hom.prod_apply, Hom.comp_apply, Obj.Iso.symm_apply_apply]
    congr 1 <;> congr 1 <;> exact Obj.El.pi_ext fun _ => by simp)]
  exact p.h.run_pair q.h k.h _ _

/-- Pullback along a powered tube with swapped target axes. API for flux charges. -/
theorem send_probe (f : X ⟶ₕ Y.pow I) (V : (Y.pow N).Sub) :
    p.send ((((Y.powSwap I N).hom.comp (f.pow N))).preimage (V.pow I)) =
      (p.run (q.pow I) f).preimage ((q.send V).pow I) := by
  rw [Hom.preimage_comp, p.send_preimage (q.pow I)]
  congr 2
  simp only [send, pow, Obj.Iso.image_trans, Obj.Iso.image_preimage]
  change (q.h.pow I).send ((q.e.hom.pow I).image (V.pow I)) = _
  rw [Hom.pow_image, Shuttle.send_pow]

/-- Predicate for checking maps agree across systems; see constructors below. -/
def Runs (f : X ⟶ₕ Y) (g : x ⟶ₕ y) : Prop := p.run q f = g

namespace Runs

theorem id : p.Runs p (Hom.id X) (Hom.id x) := p.run_id

theorem eval (i : I) : (p.pow I).Runs p (Hom.eval (fun _ => X) i) (Hom.eval (fun _ => x) i) :=
  p.run_eval i

variable {p q k} {f : X ⟶ₕ Y} {g : x ⟶ₕ y}

theorem comp {f' : Y ⟶ₕ Z} {g' : y ⟶ₕ v} (h' : q.Runs k f' g') (h : p.Runs q f g) :
    p.Runs k (f'.comp f) (g'.comp g) := by
  unfold Runs at *; rw [p.run_comp q, h', h]

theorem neg (h : p.Runs q f g) : p.Runs q (-f) (-g) := by
  unfold Runs at *; rw [run_neg, h]

theorem prod {l : Relay c N T t} {f' : Z ⟶ₕ T} {g' : v ⟶ₕ t}
    (h : p.Runs q f g) (h' : k.Runs l f' g') :
    (p.prod k).Runs (q.prod l) (f.prod f') (g.prod g') := by
  unfold Runs at *; unfold Hom.prod
  rw [run_pair, (p.prod k).run_comp p, (p.prod k).run_comp k, run_fst, run_snd, h, h']

theorem copair {f' : Z ⟶ₕ Y} {g' : v ⟶ₕ y}
    (h : p.Runs q f g) (h' : k.Runs q f' g') :
    (p.prod k).Runs q (f.copair f') (g.copair g') := by
  unfold Runs at *; unfold Hom.copair
  rw [run_add, (p.prod k).run_comp p, (p.prod k).run_comp k, run_fst, run_snd, h, h']

theorem copi {a : I → X ⟶ₕ Y} {b : I → x ⟶ₕ y}
    (h : ∀ i, p.Runs q (a i) (b i)) (ha : Legal a := by legal) (hb : Legal b := by legal) :
    (p.pow I).Runs q (Hom.copi a) (Hom.copi b) := by
  unfold Runs
  refine Hom.pi_left_ext fun i => ?_
  have hs : p.run (p.pow I) (Hom.single (fun _ => X) i) = Hom.single (fun _ => x) i := by
    refine Hom.ext fun _ => Obj.El.pi_ext fun j => ?_
    suffices (Hom.eval (fun _ => x) j).comp (p.run (p.pow I) (Hom.single (fun _ => X) i)) =
        (Hom.eval (fun _ => x) j).comp (Hom.single _ i) by
      rw [← Hom.eval_apply, ← Hom.comp_apply, this]; simp
    classical
    nth_rw 1 [← run_eval p j]
    rw [← run_comp]
    have hh : (Hom.eval (fun _ => X) j).comp (Hom.single _ i) = if j = i then Hom.id X else 0 := by
      split
      · subst j; exact Hom.ext fun _ => by simp (disch := licit)
      · next hne => exact Hom.ext fun _ => by simp; rw [Hom.eval_single_of_ne hne]
    rw [hh]; split
    · subst j; exact Hom.ext fun _ => by simp (disch := licit)
    · next hne => exact Hom.ext fun _ => by simp [run_zero]; rw [Hom.eval_single_of_ne hne]
  rw [Hom.copi_comp_single, ← hs, ← run_comp, Hom.copi_comp_single]
  exact h i

theorem inverse {f' : Y ⟶ₕ X} {g' : y ⟶ₕ x}
    (h : p.Runs q f g) (f_inv : f.comp f' = Hom.id Y) (g_inv : g'.comp g = Hom.id x) :
    q.Runs p f' g' := by
  unfold Runs at *
  have eq : g.comp (q.run p f') = Hom.id y := by rw [← h, ← run_comp, f_inv, run_id]
  calc
    _ = (g'.comp g).comp (q.run p f') := by rw [g_inv]; exact Hom.ext fun _ => by simp
    _ = g'.comp (g.comp (q.run p f')) := Hom.ext fun _ => by simp
    _ = _ := by rw [eq]; exact Hom.ext fun _ => by simp

end Runs
end Relay
end OAI.NumberTheory.EllipticRank.FQ
