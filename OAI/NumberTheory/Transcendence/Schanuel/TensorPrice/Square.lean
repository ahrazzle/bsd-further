/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A line of tensor prices

The binary wire has positive price for some market. Otherwise a short list
of pure binary matrices would test a much larger identity matrix. Two row
subsets have the same sums against all row factors, so their difference on
a suitable column detects the identity and annihilates the whole list.

Scale a segment between the endpoints of this wire. Taking a limit of
longer and longer segments realizes the real line.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry Filter Topology
open scoped Classical Pointwise unitInterval

namespace Positive

/-- The unit object produces only pure binary tensors under masks. -/
def Binary (x : Obj ℚ Bool) :=
  ∃ r : Raw ℚ Bool,
    r.obj = x ∧ ∃ f : r.X → ℤ, r.lay.Pure f ∧ (∀ i, f i = 0 ∨ f i = 1) ∧ ∀ i, r.val i = f i

def alphabet : Alpha ℚ Bool := {p | Binary p.2}

lemma receives : Receives alphabet {1} := by
  intro m _ x hx
  have : x = 1 := by simpa using hx
  subst x
  refine ⟨Raw.one ℚ Bool,rfl,fun n _ s h => ?_⟩
  obtain ⟨k,p,b,e⟩ := h
  let u : Fin n → Unit := fun _ => ()
  refine ⟨s,rfl,fun y => k (u,y),p.pull (fun i _ _ h => ⟨?_,h⟩),fun _ => b _,fun y => ?_⟩
  · exact ((Raw.one ℚ Bool).power n).lay.refl i u
  · rw [e]
    change (∑ᶠ i : Fin n → Unit, (∏ _ : Fin n, (1:ℚ)) * ↑(k (i,y))) = _
    simp [finsum_eq_sum_of_fintype, Subsingleton.elim (default : Fin n → Unit) u]

lemma word {n x} (h : x ∈ Words alphabet n) : Binary x := by
  refine word_induction (p := fun _ x => Binary x) h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨Raw.one ℚ Bool,rfl,fun _ => 1,Layout.pure_const _ _,fun _ => .inr rfl,
      fun _ => (Int.cast_one).symm⟩
  rintro m x n y ⟨r,rfl,f,p,b,e⟩ ⟨s,rfl,g,q,c,d⟩
  refine ⟨r.prod s,rfl,tmul f g,p.tmul q,?_,?_⟩
  · rintro ⟨i,j⟩
    rcases b i with u|u <;> simp [tmul,u,c j]
  · rintro ⟨i,j⟩
    change r.val i * s.val j = ↑(f i * g j)
    rw [e,d,Int.cast_mul]

variable {X : Type} [Fintype X]

lemma matrix {z : X × X → ℚ} (h : Binary (Raw.of (Layout.wire false true X) z).obj) :
    ∃ (u : X → ℕ) (v : X → ℚ), (∀ i, u i ≤ 1) ∧ ∀ i j, z (i,j) = u i * v j := by
  let r := Raw.of (Layout.wire false true X) z
  by_cases zero : r.obj = 0
  · have : z = 0 := Raw.obj_zero.mp zero
    exact ⟨0,0,by simp,by simp [this]⟩
  obtain ⟨s,e,k,p,b,g⟩ := h
  obtain ⟨a,l,d⟩ := Raw.iso_of e.symm zero
  obtain ⟨f,hf,prod⟩ := (p.pull l).factor_all
  let sign : ℤ →* ℕ := {
    toFun := fun z => if z = 0 then 0 else 1
    map_one' := by simp
    map_mul' := by intro x y; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy] }
  let u (i : X) := sign (f false (i,i))
  refine ⟨u,fun j => sign (f true (j,j)),?_,fun i j => ?_⟩
  · intro i; simp [u,sign]; split <;> simp
  change r.val (i,j) = _
  rw [d,g]
  have eq : (k (a (i,j)) : ℚ) = sign (k (a (i,j))) := by
    rcases b (a (i,j)) with h|h <;> simp [sign,h]
  rw [eq,prod,Fintype.prod_bool,map_mul,Nat.cast_mul,mul_comm]
  exact congrArg₂ (· * ·)
    (congrArg (fun z => (sign z : ℚ)) (hf false _ _ (by simp [Layout.wire])))
    (congrArg (fun z => (sign z : ℚ)) (hf true _ _ (by simp [Layout.wire])))

lemma pigeon {J : Type} [Fintype J] (u : J → X → ℕ) (b : ∀ j x, u j x ≤ 1)
    (lt : (Fintype.card X + 1) ^ Fintype.card J < 2 ^ Fintype.card X) :
    ∃ s t : Finset X, s ≠ t ∧ ∀ j, ∑ i ∈ s, u j i = ∑ i ∈ t, u j i := by
  let a (s : Finset X) (j : J) : Fin (Fintype.card X + 1) :=
    ⟨∑ i ∈ s, u j i,Nat.lt_succ_of_le <| (Finset.sum_le_sum (fun i _ => b j i)).trans
      (by simpa using s.card_le_univ)⟩
  obtain ⟨s,t,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simpa using lt)
  exact ⟨s,t,n,fun j => congrArg Fin.val (congrFun e j)⟩

lemma noTest {n : ℕ} {A : Alpha ℚ Bool} (sub : A ⊆ alphabet) {a b : ℝ} (ha : 0 ≤ a)
    (h : Tests (Words A n) a b (Layout.wire false true X) (wire X ℚ))
    (lt : ∀ N : ℕ, (N:ℝ) ≤ 2^b → (Fintype.card X + 1)^N < 2^Fintype.card X) : False := by
  obtain ⟨W,w,m,test⟩ := h
  choose u v small eq using fun j : W => matrix (word (words_mono sub (m _ j.2)))
  obtain ⟨s,t,ne,e⟩ := pigeon u small (by rw [Fintype.card_coe]; exact lt _ w)
  obtain ⟨j,diff⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact ne (Finset.ext h)
  let f (x : X × X) : ℚ := if x.2 = j then
    (if x.1 ∈ s then 1 else 0) - (if x.1 ∈ t then 1 else 0) else 0
  have short (x) : ShortEntry a (f x) := by
    have g : (1:ℝ) ≤ 2^a := Real.one_le_rpow (by norm_num) ha
    dsimp only [f]
    split_ifs <;> norm_num <;>
      first | exact ShortEntry.zero _ | simpa using (ShortEntry.int (K:=ℚ) 1 (by simpa)) |
        simpa using (ShortEntry.int (K:=ℚ) (-1) (by simpa))
  have dot (z : X × X → ℚ) : ∑ i, f i * z i = (∑ i ∈ s, z (i,j)) - ∑ i ∈ t, z (i,j) := by
    rw [Fintype.sum_prod_type]
    simp [f,ite_mul,sub_mul,Finset.sum_sub_distrib]
  have ann (z) (hz : z ∈ W) : ∑ i, f i * z i = 0 := by
    let l : W := ⟨z,hz⟩
    rw [dot]
    have g (i) : z (i,j) = (u l i : ℚ) * v l j := eq l i j
    simp_rw [g, ← Finset.sum_mul, ← Nat.cast_sum,e]
    exact sub_self _
  have z := test f short ann
  rw [dot] at z
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [wire,hs,ht] at diff z

lemma grow (k : ℕ) (hk : 3 ≤ k) : 2*k+1 < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

lemma positive [Laws] : ∃ p : Price ℚ Bool, 0 < p.d false true := by
  by_contra! h
  have live : Live ({1} : Set (Obj ℚ Bool)) := ⟨_,rfl,one_ne_zero⟩
  have buy := buy_of_prices (Raw.edge ℚ false true (Fin 2)).obj {1}
    (Set.finite_singleton _) live fun p => ⟨1,rfl,(h p).trans_eq p.one.symm⟩
  obtain ⟨A,-,sub,g⟩ := buy.mask live receives 1 one_pos (1/2) (by norm_num)
  obtain ⟨k,hk,tests⟩ := ((Filter.eventually_ge_atTop 3).and
    (show ∀ᶠ k : ℕ in Filter.atTop, _ from (Filter.tendsto_atTop_mono
      (fun k => show k ≤ 2*k by omega) Filter.tendsto_id).eventually g)).exists
  rw [one_mul,one_mul,zero_add,Raw.edge_pow] at tests
  let X := Fin (2*k) → Fin 2
  apply noTest (X:=X) sub (by positivity)
    (tests _ (Layout.wire false true X) (wire X ℚ) rfl)
  intro N hn
  have hN : N ≤ 2^k := by
    rw [show (1/2:ℝ)*↑(2*k) = ↑k by push_cast; ring,Real.rpow_natCast] at hn
    exact_mod_cast hn
  have c : Fintype.card X = 2^(2*k) := by simp [X]
  rw [c]
  have base : 2^(2*k)+1 ≤ 2^(2*k+1) := by
    rw [pow_succ]
    have : 0 < 2^(2*k) := by positivity
    omega
  refine lt_of_le_of_lt (Nat.pow_le_pow_left base N) ?_
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 2^(2*k) = 2^k * 2^k by rw [←pow_add,two_mul]]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hN)
    ((Nat.mul_lt_mul_right (by positivity : 0 < 2^k)).mpr (grow k hk))

end Positive

/-- Restrict expanding geodesic segments to successively larger intervals. -/
lemma longLine {X : Type} [MetricSpace X] [CAT.Space X] (p : Price ℚ X)
    (e : p.d = dist) (a b : X) (d : 0 < dist a b) [Cube.Geodesic.Geometry ℚ] :
    ∃ q : Price ℚ ℝ, q.d = dist := by
  let t (r x : ℝ) : I :=
    if h : (x+r)/(2*r) ∈ Set.Icc (0:ℝ) 1 then ⟨_,h⟩ else 0
  have exact_t (x : ℝ) : ∀ᶠ r in atTop, (t r x : ℝ) = (x+r)/(2*r) := by
    filter_upwards [eventually_gt_atTop |x|] with r h
    have hr := lt_of_le_of_lt (abs_nonneg x) h
    rw [abs_lt] at h
    have m : (x+r)/(2*r) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
    exact congrArg Subtype.val (dite_eq_left m)
  let q (r : ℝ) := (p.scale (2*|r|/dist a b) (by positivity)).pull
    (fun x => CAT.chord a b (t r x))
  have l : Tendsto (fun r => (q r).d) atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ),exact_t x, exact_t y] with r hr hx hy
    dsimp [q]
    rw [Price.d_pull,Price.d_scale,e,CAT.dist_chord_time,Subtype.dist_eq,Real.dist_eq,
      Real.dist_eq,hx,hy,← sub_div,add_sub_add_right_eq_sub,abs_div,
      abs_of_pos (show 0 < 2*r by positivity),abs_of_pos hr]
    field_simp
  exact (Cube.Geodesic.proper (K:=ℚ)).isClosed_range.mem_of_tendsto l
    (Eventually.of_forall fun r => Set.mem_range_self _)

public theorem Laws.line [Laws] : ∃ p : Price ℚ (EuclideanSpace ℝ (Fin 1)), p.d = dist := by
  let : Cube.Geodesic.Geometry ℚ := Cube.Geodesic.geometry (Rat.castHom ℂ)
  obtain ⟨p, h⟩ := Positive.positive
  obtain ⟨X, _, _, q, f, e, rfl⟩ := Cube.Geodesic.realize p
  rw [Price.d_pull, e] at h
  obtain ⟨w, g⟩ := longLine q e _ _ h
  refine ⟨w.pull (fun x => x 0), ?_⟩
  funext x y
  rw [Price.d_pull, g]
  simp [EuclideanSpace.dist_eq]

public theorem of_estimates
    (laws : ∀ {K S : Type} [Field K], (K →+* ℂ) → ∀ p : Price K S, WireLaws p.d)
    : Laws where
  compare := AsymptoticOrder.of_prices
  wirelaws := laws
  stretch := stretch
  compact := Price.compact
  summation p := p.summation
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
