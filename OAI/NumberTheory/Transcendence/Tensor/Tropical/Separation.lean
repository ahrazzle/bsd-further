/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Zorn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop := ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
private def catalytic (R : A → A → Prop) (x y : A) : Prop := ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  simpa only [mul_comm z] using hR.mul_right z h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hR.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; exact hR.le_mul_right _ _

private lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  refine ⟨k, fun n => hR.trans (hR.le_mul_right _ c) (hR.trans ?_ (hR.mul_left _ hk))⟩
  induction n with
  | zero => simpa using hR.refl c
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]; exact hR.mul_left _ hc

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x := hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih]; push_cast; ring

private lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

private lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) :=
  ⟨fun h => mul_le_mul_of_nonneg_left (hv.mono h) hc,
    fun x y => by rw [hv.mul, mul_add],
    fun x y => by rw [hv.sup, mul_max_of_nonneg _ _ hc]⟩

end IsPrice

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

private structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

private structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

private lemma closure_cancelOrder [SupDistrib A] (hR : Compatible R)
    {S P : A → A → Prop} (hiff : ∀ x y, S x y ↔ ∃ c d, P c d ∧ R (x * c) (y * d))
    (h1 : P 1 1)
    (hmul : ∀ {c d c' d'}, P c d → P c' d' → P (c * c') (d * d'))
    (hle : ∀ {c d}, P c d → R c d)
    (hcan : ∀ {x y c d e}, P c d → R (x * e * c) (y * e * d) → S x y) :
    CancelOrder S where
  of_le h := (hiff _ _).mpr ⟨1, 1, h1, by simpa using hR.of_le h⟩
  one_le x := (hiff _ _).mpr ⟨1, 1, h1, by simpa using hR.one_le x⟩
  cancel h := let ⟨_, _, hP, g⟩ := (hiff _ _).mp h; hcan hP g
  mul_right z h :=
    let ⟨c, d, hP, g⟩ := (hiff _ _).mp h
    (hiff _ _).mpr ⟨c, d, hP, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z g⟩
  trans h g := by
    obtain ⟨c, d, hP, h⟩ := (hiff _ _).mp h
    obtain ⟨c', d', hP', g⟩ := (hiff _ _).mp g
    refine (hiff _ _).mpr ⟨c * c', d * d', hmul hP hP', ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right c' h) ?_
    rw [mul_right_comm, mul_comm d d', ← mul_assoc]
    exact hR.mul_right d g
  sup_le h g := by
    obtain ⟨c, d, hP, h⟩ := (hiff _ _).mp h
    obtain ⟨c', d', hP', g⟩ := (hiff _ _).mp g
    refine (hiff _ _).mpr ⟨c * c', d * d', hmul hP hP', ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le ?_ ?_
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul h (hle hP')
    · rw [mul_comm c c', ← mul_assoc, mul_comm d d', ← mul_assoc]
      exact hR.mul g (hle hP)

/-- Impose comparison `a ≤ b`. -/
private def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

private lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

private lemma CancelOrder.imposed [SupDistrib A] (hR : CancelOrder R) (a b) :
    CancelOrder (impose R a b) :=
  closure_cancelOrder hR.toCompatible (P := fun c d => ∃ n : ℕ, c = b ^ n ∧ d = (a ⊔ b) ^ n)
    (fun _ _ => ⟨fun ⟨n, h⟩ => ⟨_, _, ⟨n, rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨n, rfl, rfl⟩, h⟩ => ⟨n, h⟩⟩)
    ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨n, rfl, rfl⟩ ⟨m, rfl, rfl⟩; exact ⟨n + m, by simp [pow_add]⟩)
    (by rintro _ _ ⟨n, rfl, rfl⟩; exact hR.pow n (hR.of_le le_sup_right))
    (by rintro _ _ _ _ e ⟨n, rfl, rfl⟩ h
        rw [mul_right_comm, mul_right_comm _ e] at h; exact ⟨n, hR.cancel h⟩)

private lemma Compatible.sup_pow_le [SupDistrib A] (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    exact hR.sup_le
      (ih fun i j hij => by rw [mul_assoc x, ← pow_succ']; exact h _ _ (by omega))
      (ih fun i j hij => by rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']; exact h _ _ (by omega))

/-- If a comparison follows from imposing in either direction, it already holds. -/
private lemma CancelOrder.of_both [SupDistrib A] (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) (hR.sup_pow_le fun i j hij => ?_)
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

private lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop}
    (hd : ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
      ∀ S, Compatible S → (S x y ∨ S a b) → S p q)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  have hcat : CancelOrder (catalytic R) :=
    closure_cancelOrder hR (P := (· = ·))
      (fun _ _ => ⟨fun ⟨c, h⟩ => ⟨c, c, rfl, h⟩, fun ⟨_, _, rfl, h⟩ => ⟨_, h⟩⟩)
      rfl (by rintro _ _ _ _ rfl rfl; rfl) (by rintro _ _ rfl; exact hR.refl _)
      (by rintro _ _ _ _ e rfl h; exact ⟨e * _, by simpa only [mul_assoc] using h⟩)
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (fun c hc hchain t ht => by
    have hdir := hchain.directedOn
    refine ⟨fun x y => ∃ s ∈ c, s x y, ⟨{
      of_le := fun h => ⟨t, ht, (hc ht).1.of_le h⟩
      one_le := fun x => ⟨t, ht, (hc ht).1.one_le x⟩
      cancel := fun ⟨s, hsc, h⟩ => ⟨s, hsc, (hc hsc).1.cancel h⟩
      mul_right := fun z ⟨s, hsc, h⟩ => ⟨s, hsc, (hc hsc).1.mul_right z h⟩
      trans := fun ⟨s, hsc, h⟩ ⟨s', hsc', g⟩ =>
        let ⟨r, hrc, hsr, hsr'⟩ := hdir s hsc s' hsc'
        ⟨r, hrc, (hc hrc).1.trans (hsr _ _ h) (hsr' _ _ g)⟩
      sup_le := fun ⟨s, hsc, h⟩ ⟨s', hsc', g⟩ =>
        let ⟨r, hrc, hsr, hsr'⟩ := hdir s hsc s' hsc'
        ⟨r, hrc, (hc hrc).1.sup_le (hsr _ _ h) (hsr' _ _ g)⟩ },
      fun _ _ h ⟨s, hsc, g⟩ => (hc hsc).2 _ _ h g⟩, fun s h _ _ p => ⟨s, h, p⟩⟩)
    (catalytic R) ⟨hcat, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    have hself : impose S a b a b := ⟨1, by
      rw [pow_one, pow_one, mul_comm]; exact hS.mul_left _ (hS.of_le le_sup_left)⟩
    exact hn (hmax ⟨hS.imposed a b, h⟩ (fun _ _ g => ⟨0, by simpa⟩) _ _ hself)
  refine ⟨S, ⟨hS, fun a b => ?_⟩, fun _ _ g => hRS _ _ ⟨1, by simpa using g⟩, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨_, _, r, hu⟩ := hd p q
  exact hs _ _ r (hS.of_both
    (hu _ (hS.imposed a b).toCompatible (.inl f))
    (hu _ (hS.imposed b a).toCompatible (.inr g)))

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  linarith [h n hpos]

namespace TotalOrder

private lemma bracket (hR : TotalOrder R) (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero => exact ⟨0, by simpa using hR.one_le x, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih => exact (hR.total x (u ^ k)).elim ih fun h => ⟨k, h, hk⟩

private lemma normalize (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1) :
    ∃ v, IsPrice R v ∧ v u = 1 := by
  have pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
    by_contra! hnm
    have g := hR.trans (hR.pow_mono u (show n + 1 ≤ m from hnm)) h
    exact hn (hR.cancel (c := u ^ n) (by rwa [one_mul, ← pow_succ']))
  have slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
      (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
    let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n : ℝ)}
    have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n : ℝ)) ∈ upperBounds s := by
      rintro _ ⟨k, hk, i, g, rfl⟩
      refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
      norm_cast
      refine pow_reflect ?_
      rw [pow_mul, pow_mul]
      exact hR.trans (hR.pow n g) (by rw [← pow_mul, mul_comm k, pow_mul]; exact hR.pow k h)
    obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
    have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
    have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
    exact ⟨sSup s, fun n hpos m =>
      ⟨fun h => (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩),
       fun h => (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))⟩⟩
  choose v hv using slope
  have mono {x y} (h : R x y) : v x ≤ v y :=
    le_of_amortized 1 fun n hpos => by
      obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
      refine ((hv x n hpos _).2 hr).trans ?_
      rw [Nat.cast_succ]
      exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, fun x y => le_antisymm ?_ ?_, fun x y => ?_⟩, ?_⟩
  · refine le_of_amortized (1 + 1) fun n hp => ?_
    obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
    obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
    rw [mul_add]
    refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 (by rw [mul_pow, pow_add]; exact hR.mul hir hjr)).trans ?_
    rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
  · refine le_of_amortized (1 + 1) fun n hp => ?_
    obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
    obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
    rw [mul_add]
    refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
    rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
    exact add_le_add_left ((hv (x * y) n hp _).1 (by rw [pow_add, mul_pow]; exact hR.mul hil hjl)) _
  · refine le_antisymm ?_ (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    exact (hR.total x y).elim
      (fun h => le_max_of_le_right (mono (hR.sup_le h (hR.refl _))))
      (fun h => le_max_of_le_left (mono (hR.sup_le (hR.refl _) h)))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

/-! ### Comparison -/

/-- Tropical comparison principle. -/
theorem Compatible.iterates
    [SupDistrib A]
    (hR : Compatible R) (hu : IsPowerUnit R u) (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ)
    : ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  have hcat : catalytic R (x ^ (m * 2)) (y ^ (m * 2) * u) := by
    by_contra hn
    obtain ⟨S, hs, hRS, hbad⟩ :=
      hR.exists_total
        (bad := fun a b => a = x ^ (m * 2) ∧ b = y ^ (m * 2) * u)
        (by
          rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩)
        (by rintro _ _ ⟨rfl, rfl⟩; exact hn)
    have hns : ¬ S u 1 := fun he => by
      obtain ⟨k, hk⟩ := hu (x ^ (m * 2))
      have g := hs.pow k he
      rw [one_pow] at g
      exact hbad _ _ ⟨rfl, rfl⟩ (hs.trans (hRS _ _ hk) (hs.trans g (hs.one_le _)))
    obtain ⟨v, hv, hvu⟩ := hs.normalize (fun w => (hu w).imp fun _ => hRS _ _) hns
    have hle := hv.mono ((hs.total _ _).resolve_left (hbad _ _ ⟨rfl, rfl⟩))
    rw [hv.mul, hvu, hv.pow, hv.pow] at hle
    exact not_lt_of_ge hle
      (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (h v (hv.weaken hRS)) (Nat.cast_nonneg _))
        zero_lt_one)
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hcat
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-! ### Price extension -/

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

private lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact hC.mul ih h

private lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) :
    U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.upper hC.one
  | succ n ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact hC.mul_upper ih h

/-- Tropical price extension principle. -/
theorem Compatible.extend
    [SupDistrib A]
    (hR : Compatible R) (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U)
    (h : Consistent R L U)
    : ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨
      fun _ => 0,
      ⟨fun _ => le_rfl, fun _ _ => (add_zero _).symm, fun _ _ => (max_self _).symm⟩,
      fun _ _ hx => le_antisymm (hn (hC.upper hx)) (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩),
      fun _ _ => hn
    ⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, hall⟩ :=
    hR.exists_total
      (bad := fun x y => ∃ p q, L x p ∧ U y q ∧ q < p)
      (by
        rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
        refine ⟨
          x * a,
          y * a ⊔ x * b,
          ⟨
            _,
            _,
            hC.mul hx ha,
            hC.sup (hC.mul_upper hy (hC.upper ha)) (hC.mul_upper (hC.upper hx) hb),
            max_lt (by gcongr) (by gcongr)
          ⟩,
          fun S hS g =>
            g.elim
              (fun g => hS.trans (hS.mul_right _ g) (hS.of_le le_sup_left))
              (fun g => hS.trans (hS.mul_left _ g) (hS.of_le le_sup_right))
        ⟩)
      (by
        rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
        obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
        exact not_le_of_gt hqp
          (le_of_amortized (k * c) fun n _ =>
            h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)))
  have g : Consistent S L U := fun _ _ _ _ hx hy hxy =>
    le_of_not_gt fun hlt => hall _ _ ⟨_, _, hx, hy, hlt⟩ hxy
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv :=
      (hs.total u (w ^ k)).resolve_right fun huv =>
        not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    exact fun x =>
      let ⟨n, hn⟩ := hu x
      ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d :=
    let ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  have upper (x p) (hx : U x p) : v x ≤ p :=
    le_of_amortized d fun n _ => by
      obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
      rw [← hv.pow]
      refine (hv.mono hr).trans ?_
      rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨
    v,
    hv.weaken hRS,
    fun x p hx =>
      le_antisymm (upper _ _ (hC.upper hx))
        (le_of_amortized d fun n _ => by
          obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
          refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
          rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
          exact add_le_add_left (hv.mono hl) _),
    upper
  ⟩

/-! ### Special cases of extension -/

/--
If `f` preserves product, 1 and join, and reflects preorder, prices extend along `f`,
provided the image contains an order unit.
-/
theorem Compatible.extend_image
    {B : Type*} [CommMonoid B] [SemilatticeSup B]
    {S : B → B → Prop} {v : B → ℝ} [SupDistrib A]
    (hR : Compatible R) (hv : IsPrice S v)
    (f : B →* A) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u))
    : ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := fun ⟨b, hb, hvb⟩ ⟨c, hc, hvc⟩ =>
    ⟨b * c, by rw [map_mul, hb, hc], by rw [hv.mul, hvb, hvc]⟩
  have hc : Constraints L L := ⟨
    ⟨1, map_one _, hv.one⟩,
    id,
    hm,
    hm,
    by rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩; exact ⟨b ⊔ c, hf .., hv.sup ..⟩
  ⟩
  obtain ⟨w, hw, he, _⟩ :=
    hR.extend hu ⟨u, rfl, rfl⟩ hc
      (by rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g; exact hv.mono (href b c g))
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
