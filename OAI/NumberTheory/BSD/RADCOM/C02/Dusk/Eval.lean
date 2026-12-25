/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Sat
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Guard
public import OAI.NumberTheory.RankCircuits.Virtual.Yard

/-! # Saturation evaluations and guarded splitting -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

/- First section adapted from RankCircuits.Virtual.Evaluation. -/
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
namespace Sat
variable (s : Sat u)

section
def yard (x : S.Site) : Yard (Cp p) s.R where
  High z a := s.Tapped (flat x a) z
  scalar r _ h := s.tapped_const _ r (.of_forall fun _ => h)
  weaken h g := h.flat_le g
  sub h g := h.sub g
  mul h g := h.flat_mul g
  root _ hn h g := h.root hn g

/-- Evaluable at x (finite height tap). -/
abbrev Eval (x : S.Site) (z : s.R) : Prop := (s.yard x).Bound z

abbrev D (x : S.Site) := (s.yard x).Fiber

variable {s} {z : s.R} {x : S.Site} {a : ℝ}

lemma Tapped.eval (h : s.Tapped (flat x a) z) : s.Eval x z := ⟨a, h⟩

lemma Tapped.norm_le (h : s.Tapped (flat x a) z) : ‖(s.yard x).value z‖ ≤ exp (-a) :=
  Yard.value_le (Y := s.yard x) (z := z) h

lemma Eval.tap (h : s.Eval x z) (g : ‖(s.yard x).value z‖ < exp (-a)) :
    s.Tapped (flat x a) z := h.high g

end

/-- Steep tap for this fence, anchored at o. -/
def Steep (c : E → S.Site) (o : E) (f : Fence E) (x : s.R) :=
  ∃ h, s.Tapped ((f.atLine o h).map c) x

def Keeps (c : E → S.Site) (o : E) (t : Gates E) (x : s.R) :=
  ∀ f ∈ t, s.Steep c o f x

def Guards (c : E → S.Site) (t : Gates E) (x : s.R) :=
  ∀ f ∈ t, ∃ o, s.Steep c o f x

/-- Predicate attainable by preserving finitely many taps. -/
def Captures (c : E → S.Site) (x : s.R) (P : s.R → Prop) :=
  ∃ L : Finset (Line E), (∀ l ∈ L, s.Tapped (l.map c) x) ∧
    ∀ y : s.R, (∀ l ∈ L, s.Tapped (l.map c) y) → P y

variable {s} {c : E → S.Site} {o : E} {t : Gates E} {x y : s.R} {P Q : s.R → Prop}

section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Captures.imp (h : s.Captures c x P) (g : ∀ y, P y → Q y) : s.Captures c x Q :=
  let ⟨_,a,b⟩ := h; ⟨_,a, fun y hy => g y (b y hy)⟩

lemma Captures.and (h : s.Captures c x P) (k : s.Captures c x Q) :
    s.Captures c x (fun y => P y ∧ Q y) := by
  obtain ⟨L,a,b⟩ := h
  obtain ⟨K,d,e⟩ := k
  refine ⟨L ∪ K, ?_, ?_⟩
  · exact fun l hl => (Finset.mem_union.mp hl).elim (a l) (d l)
  · exact fun y hy => ⟨b y (fun l hl => hy l (Finset.mem_union_left _ hl)),
      e y (fun l hl => hy l (Finset.mem_union_right _ hl))⟩

lemma captures_all {ι : Type*} (L : Finset ι) {P : ι → s.R → Prop}
    (h : ∀ i ∈ L, s.Captures c x (P i)) :
    s.Captures c x (fun y => ∀ i ∈ L, P i y) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert _ _ _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h ⊢
    exact h.1.and (ih h.2)

lemma tap_capture (l : Line E) (h : s.Tapped (l.map c) x) :
    s.Captures c x (s.Tapped (l.map c)) :=
  ⟨{l}, by simpa, by simp⟩

lemma Tapped.capture {a} (h : s.Tapped (flat (c o) a) x) :
    s.Captures c x (s.Tapped (flat (c o) a)) :=
  tap_capture (flat o a) h

lemma Eval.capture (h : s.Eval (c o) x) :
    s.Captures c x (s.Eval (c o)) := by
  obtain ⟨_, h⟩ := h; exact h.capture.imp fun _ hy => hy.eval

end

lemma Steep.capture {f} (h : s.Steep c o f x) : s.Captures c x (s.Steep c o f) :=
  let ⟨_,h⟩ := h; (tap_capture _ h).imp fun _ hy => ⟨_,hy⟩

lemma Keeps.capture (h : s.Keeps c o t x) : s.Captures c x (s.Keeps c o t) :=
  captures_all t fun f hf => (h f hf).capture

lemma Guards.capture (h : s.Guards c t x) : s.Captures c x (s.Guards c t) :=
  captures_all (P:=fun f y => ∃ o, s.Steep c o f y) t fun f hf =>
    let ⟨_,h⟩ := h f hf; h.capture.imp fun _ hy => ⟨_,hy⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma split_nneg (hc : IsChart c) (f : Fence E) (hf : 0 ≤ f.b)
    (hx : s.Eval (c o) x) (h : s.Captures c x P) :
    ∃ y z, x = y + z ∧ P y ∧ P z ∧ s.Steep c o f y ∧ s.Steep c o f.flip z := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨L,fr,cap⟩ := h
  let b := flat o a
  let L' := insert b L
  let lo := f.atLine o (a-2)
  let hi := f.flip.atLine o (a-2)
  have hlo (n) : (lo n).score + 2 ≤ (b n).score := by
    change a-2 - n*f.b + 2 ≤ a
    linarith [show 0 ≤ (n:ℝ)*f.b by positivity]
  have hmin (n q) : min ((lo n).profile q) ((hi n).profile q) ≤ (b n).profile q := by
    unfold lo hi
    rw [Fence.at_profile,Fence.at_profile,Fence.flip_u,Fence.flip_b,inner_neg_left]
    change min _ _ ≤ a + ⟪o,q⟫
    cash
  obtain ⟨t,low,cov,h⟩ := free_tool hc L' lo hi (Finset.mem_insert_self ..) hlo hmin
  have hf' : ∀ᶠ i in s.lim, Free (mask p t (s.get i x)) (s.v i).r :=
    (hx.and ((eventually_all_finset L).mpr fr)).mono fun i hh =>
      h _ _ (by simp only [L', Finset.mem_insert, forall_eq_or_imp]; exact hh)
  obtain ⟨z,hz⟩ := s.solve hf'
  have kept (l) (hl : l ∈ insert hi L') : s.Tapped (l.map c) z :=
    hz.mono fun i hz => hz.weaken ((tap_bank t.upper _ (.of_forall (cov l hl))).trans
      (le_add_of_nonneg_right (token_nn _)))
  have kz (l) (hl : l ∈ L) : s.Tapped (l.map c) z :=
    kept l (by simp [L',hl])
  refine ⟨x-z, z, (sub_add_cancel x z).symm, cap _ (fun l hl => (fr l hl).sub (kz l hl)),
    cap _ kz, ⟨a-2,?_⟩, ⟨_,kept hi (by simp)⟩⟩
  change s.Tapped (lo.map c) _
  rw [← low]
  exact hz.mono fun i hz => hz.weaken (le_add_of_nonneg_left (token_nn _))

/-- Exact splitting with steep taps, preserving any finite collection
of taps (incl other fences, or taps witnessing evaluability elsewhere). -/
lemma Captures.split (hc : IsChart c) (f : Fence E)
    (hx : s.Eval (c o) x) (h : s.Captures c x P) :
    ∃ y z, x = y + z ∧ P y ∧ P z ∧ s.Steep c o f y ∧ s.Steep c o f.flip z := by
  rcases le_total 0 f.b with hf|hf
  · exact split_nneg hc f hf hx h
  obtain ⟨y,z,e,a,b,d,g⟩ := split_nneg hc f.flip (neg_nonneg.mpr hf) hx h
  exact ⟨z,y,e.trans (add_comm ..),b,a,by simpa using g,d⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Keeps.guards (h : s.Keeps c o t x) : s.Guards c t x :=
  fun f hf => ⟨_,h f hf⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Guards.sample (h : s.Guards c t x) :
    ∀ᶠ i in s.lim, Guard c (s.v i).r t (s.get i x) :=
  (eventually_all_finset t).mpr fun f hf =>
    let ⟨_,_,h⟩ := h f hf; h.mono fun _ hi => ⟨_,_,hi⟩

namespace Guards
variable {U : Set E} {z : E} {a b : ℝ}


lemma move (h : s.Guards c t x) (hc : IsChart c) (plan : Plan U t)
    (src : s.Tapped (flat (c o) a) x)
    (old : s.Eval (c z) x)
    (dom : ∀ q ∈ U, b + ⟪z-o,q⟫ ≤ a) :
    ‖(s.yard (c z)).value x‖ ≤ exp (-b) := by
  refine exp_test (Real.exp_pos _).le fun b' hb => Tapped.norm_le ?_
  rw [Real.exp_lt_exp, neg_lt_neg_iff] at hb
  obtain ⟨k,hk⟩ := old
  exact ((h.sample.and src).and hk).mono fun i g =>
    g.1.1.move hc plan g.1.2 ⟨k,g.2⟩ (fun q hq => by linarith [dom q hq])
      (fun h0 => hb.trans_le (by simpa using dom 0 h0))

lemma zero (h : s.Guards c t x) (hc : IsChart c) (plan : Plan ∅ t)
    (hx : s.Eval (c z) x) : (s.yard (c z)).value x = 0 :=
  let ⟨_,src⟩ := hx
  norm_le_zero_iff.mp (exp_test le_rfl fun b _ => h.move hc plan src hx (by simp))

lemma transport (h : s.Guards c t x) (hc : IsChart c) (plan : Plan U t)
    (ho : s.Eval (c o) x) (hz : s.Eval (c z) x)
    {d : ℝ} (dom : ∀ q ∈ U, ⟪z-o,q⟫ ≤ d) :
    ‖(s.yard (c z)).value x‖ ≤ exp d * ‖(s.yard (c o)).value x‖ := by
  rw [← div_le_iff₀' (Real.exp_pos _)]
  refine exp_test (norm_nonneg _) fun a ha => ?_
  rw [div_le_iff₀' (Real.exp_pos _), ← Real.exp_add, show d + -a = -(a-d) by ring]
  exact h.move hc plan (ho.tap ha) hz (fun q hq => by linarith [dom q hq])

end Guards

lemma Eval.blend {z : E} (hc : IsChart c)
    (ho : s.Eval (c o) x) (hz : s.Eval (c z) x)
    {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    s.Eval (c ((1-v) • o + v • z)) x := by
  obtain ⟨_,ho⟩ := ho
  obtain ⟨_,hz⟩ := hz
  exact ⟨_,(ho.and hz).mono fun _ h => tap_flat_blend hc h.1 h.2 hv
    (sub_lt_self _ zero_lt_one)⟩

lemma Eval.steep {f : Fence E} (hc : IsChart c)
    (ho : s.Eval (c o) x) (hf : s.Steep c o f x)
    {v : ℝ} (hv : 0 ≤ v) :
    s.Eval (c (o + v • f.u)) x := by
  obtain ⟨_,ho⟩ := ho
  obtain ⟨_,hf⟩ := hf
  exact ⟨_,(ho.and hf).mono fun _ h => tap_steep_blend hc f h.1 h.2 hv
    (sub_lt_self _ zero_lt_one)⟩
