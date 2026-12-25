/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

For each shift and positive threshold b, let T be the shift divided by b.
Minimize a in [0,1] subject to q normalized and a p + T q - q in the cone,
keeping all half-tests already satisfied by p. At a = 0 we have T q ≥ q.
Otherwise minimality forces q = a p + T q, so T q ≤ q and the normalized
orbit of p tends to zero.

Requesting ≥ for a single target shift at all growth rates seen
infinitely often from a given input, then adding the tests for all
shifts, gives a common eigenvector realizing (at least) those rates.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const))
    fun p hp x _ => ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/-- A closed half-test. -/
def half (x : X) (a b : ℝ) : Set (X → ℝ) := {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop := ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  -- Minimize the source needed for a normalized subsolution of q = a p + T q.
  let T (q : X → ℝ) := b⁻¹ • (q ∘ E.act x)
  have tok {q} (h : E.ok q) : E.ok (T q) :=
    E.smul (E.shift h x) _ (by positivity)
  let K : Set (ℝ × (X → ℝ)) := (Set.Icc 0 1 ×ˢ E.slice) ∩
    {v | E.keeps p v.2 ∧ E.ok (v.1 • p + T v.2 - v.2)}
  have compact : IsCompact K := by
    apply (isCompact_Icc.prod E.compact).inter_right
    have hk : IsClosed {q | E.keeps p q} := by
      change IsClosed {q | ∀ y a c, p ∈ E.half y a c → q ∈ E.half y a c}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun a => isClosed_iInter fun c =>
        isClosed_iInter fun _ => E.closed_half y a c
    exact (hk.preimage continuous_snd).inter (E.closed.preimage
      (f := fun v : ℝ × (X → ℝ) => v.1 • p + T v.2 - v.2) (by unfold T; fun_prop))
  have init : ((1 : ℝ), p) ∈ K :=
    ⟨⟨Set.right_mem_Icc.mpr zero_le_one, hp⟩, fun _ _ _ => id, by simpa using tok hp.1⟩
  obtain ⟨⟨a, q⟩, ⟨⟨ha, hq⟩, hk, hr⟩, hmin⟩ :=
    compact.exists_isMinOn ⟨_, init⟩ continuous_fst.continuousOn
  have qe : q E.e = 1 := hq.2
  let r := a • p + T q
  change E.ok (r - q) at hr
  refine ⟨q, hq, hk, ?_⟩
  rcases (show 0 ≤ a from ha.1).eq_or_lt with h | h
  · have inc : q ∈ E.half x b 1 := by
      intro y
      simpa [r, T, ← h, sub_nonneg, le_inv_mul_iff₀ hb] using E.nonneg hr y
    exact ⟨Or.inl inc, fun _ => inc⟩
  -- One more step sends the residual to T of itself. If it is nonzero,
  -- normalization strictly decreases a, contradicting minimality.
  have eq : r = q := by
    have re : 1 ≤ r E.e := by simpa [sub_nonneg, qe] using E.nonneg hr E.e
    let c := (r E.e)⁻¹
    have cp : 0 < c := inv_pos.mpr (zero_lt_one.trans_le re)
    have ro := E.add (E.smul hp.1 a h.le) (tok hq.1)
    have rk : E.keeps p r := E.keeps_add (E.keeps_smul (fun _ _ _ => id) a h.le)
      (E.keeps_smul (E.keeps_shift hq.1 hk x) _ (by positivity))
    have next : (c * a, c • r) ∈ K := by
      refine ⟨⟨⟨(mul_pos cp h).le, (mul_le_of_le_one_left h.le
        (inv_le_one_of_one_le₀ re)).trans ha.2⟩, E.smul ro _ cp.le,
        inv_mul_cancel₀ (zero_lt_one.trans_le re).ne'⟩, E.keeps_smul rk _ cp.le, ?_⟩
      convert E.smul (tok hr) c cp.le using 1
      ext y
      simp [r, T]
      ring
    have he : r E.e = 1 := by
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le re)).mp
        ((le_mul_iff_one_le_left h).mp (show a ≤ c * a from hmin next))) re
    ext y
    obtain ⟨C, hC⟩ := E.bound y
    exact sub_eq_zero.mp (le_antisymm (by simpa [he, qe] using hC _ hr) (E.nonneg hr y))
  have rel (y) : q (E.act x y) = b * (q y - a * p y) := by
    rw [← eq_sub_of_add_eq' (show a * p y + b⁻¹ * q (E.act x y) = q y from congrFun eq y),
      mul_inv_cancel_left₀ hb.ne']
  refine ⟨Or.inr (fun y => ?_), fun hg => False.elim ?_⟩
  · rw [neg_mul, neg_one_mul, neg_le_neg_iff, rel]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg h.le (E.nonneg hp.1 y))) hb.le
  -- Growth would force infinitely many drops of size at least a.
  let s (n : ℕ) := q ((E.act x)^[n] E.e) / b ^ n
  have drop (n) : s n - s (n+1) = a * p ((E.act x)^[n] E.e) / b ^ n := by
    simp only [s, Function.iterate_succ_apply', rel, pow_succ]
    field_simp
    ring
  have lim := tendsto_atTop_ciInf (f := s)
    (antitone_nat_of_succ_le fun n => sub_nonneg.mp (by
      rw [drop]; exact div_nonneg (mul_nonneg h.le (E.nonneg hp.1 _)) (by positivity)))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (E.nonneg hq.1 _) (by positivity)⟩
  have hz := lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hz
  obtain ⟨n, hn, hn'⟩ := (hg.and_eventually (hz.eventually (gt_mem_nhds h))).exists
  apply hn'.not_ge
  rw [Function.comp_apply, drop, le_div_iff₀ (pow_pos hb _)]
  exact mul_le_mul_of_nonneg_left hn h.le

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  -- At this threshold the discrepancies at e and y sum to zero. The split
  -- forces them to have the same sign, hence both vanish.
  let b := (q x + q (E.act x y)) / (1 + q y)
  have qn := E.nonneg hq.1
  have hb : 0 ≤ b := div_nonneg (add_nonneg (qn _) (qn _)) (by linarith [qn y])
  have balance : b + b * q y = q x + q (E.act x y) := by
    simpa [mul_add] using div_mul_cancel₀ (q x + q (E.act x y))
      (show 1 + q y ≠ 0 by linarith [qn y])
  have test : q ∈ E.split x b := hb.eq_or_lt.elim
    (fun hz => Or.inl fun z => by simpa [← hz] using qn (E.act x z)) (h x b)
  have eq : b = q x := by
    rcases test with ht | ht <;>
      have he := ht E.e <;> rw [E.unit hq.1, hq.2] at he <;> linarith [ht y]
  rw [← eq]
  linarith

/-- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X)
    : ∃ q ∈ E.slice,
      (∀ y z, q (E.act y z) = q y * q z)
        ∧ ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨p, hp, by simp⟩
    let b := s.max' hne
    obtain ⟨q, hq, _, _, h⟩ := E.step hp x b.property.1
    refine ⟨q, hq, Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha) (E.nonneg hq.1 _)).trans
      (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim
    (ct.inter_iInter_nonempty
      (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1)
      (fun _ => E.closed_split ..)
      ?_)
    ?_
  swap
  · rintro q ⟨⟨hq, ht⟩, hs⟩
    refine ⟨q, hq, E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y, a, ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b, (E.nonneg hq.1 x).trans_lt hb, hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq', ht'⟩, hs'⟩ := ih
      obtain ⟨q, hq, hk, hs, _⟩ := E.step hq' a.1 a.2.2
      refine ⟨
        q,
        ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_
      ⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
