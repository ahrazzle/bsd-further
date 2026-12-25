/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Good

/-!
# Batch invariant for concatenating near-maximizers

Batches are not necessarily good themselves. But each stays close to
the canonical response at its load. Key to recursive (independent
block) concatenation: keep an auxiliary dual witness whose pairings
against the entire good set provide a robust lower bound; this is what
adds exactly despite only approximate extremality at the base load.
-/

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
open scoped unitInterval
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
universe u

variable {ι : Type} {L : Type u} [RankLat L] {T : Arena ι L}
variable {π : Equiv.Perm ℕ} {e : RIso L L} {A B : Set ℕ}
variable {c d : Load} {x y : F L} {p : Param} {η t : ℝ}

lemma tol_pos (p : Param) : 0 < tol p := one_div_pos.mpr (pow_pos p.P_pos _)

/-- `temp p = 1 - 2 / P^3000` is at least `1/2`, since `4 / P^3000 ≤ 1`. -/
lemma temp_half (p : Param) : 1 / 2 ≤ temp p := by
  have h : 4 / p.P ^ 3000 ≤ 1 / p.P ^ 0 := p.div_P_pow_le (by norm_num) (by norm_num)
  unfold temp
  linear_combination (1 / 2 : ℝ) * h

lemma temp_le (p : Param) : temp p ≤ 1 := by
  unfold temp
  linarith [one_div_pos.mpr (pow_pos p.P_pos 3000)]

lemma temp_pos (p : Param) : 0 < temp p := lt_of_lt_of_le (by norm_num) (temp_half p)

/-- For `k ≤ 10 ^ 40`, `dust p = exp (-P^5000)` is at most `1 / P^k` because
`exp (-P^5000) ≤ exp (-P) = 1 / exp P ≤ 1 / P^k`. -/
lemma dust_le (p : Param) {k : ℕ} (hk : k ≤ 10 ^ 40) : dust p ≤ 1 / p.P ^ k := by
  have hP : p.P ≤ p.P ^ 5000 := le_self_pow₀ p.one_lt_P.le (by norm_num)
  calc dust p ≤ Real.exp (-p.P) := Real.exp_le_exp.mpr (neg_le_neg hP)
    _ = 1 / Real.exp p.P := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / p.P ^ k := one_div_le_one_div_of_le (pow_pos p.P_pos _) (p.P_pow_le_exp hk)

/-- Array of root and endpoints. -/
@[expose] noncomputable def row (T : Arena ι L) (c : Load) (x : F L) :
    Option ι → F L
  | none => T.root c x
  | some k => T.endpoint c x k

lemma Switch.row (h : T.Switch π e) (c x l) :
    T.row (c.perm π) (run e x) l = run e (T.row c x l) := by
  cases l
  · exact h.root ..
  · exact h.endpoint ..

lemma Sound.scale_row (hs : T.Sound) (ht : 0 < t) (c x l) :
    T.row (c.scale t) (dil t x) l = dil t (T.row c x l) := by
  cases l
  · exact hs.scale_root ht ..
  · exact T.scale_endpoint ..

lemma dist_root_le (T : Arena ι L) (c x y) : dist (T.root c x) (T.root c y) ≤ dist x y := by
  simpa [root] using dist_cadd_le x (T.gen c) y (T.gen c)

@[simp] lemma dist_endpoint (T : Arena ι L) (c x y k) :
    dist (T.endpoint c x k) (T.endpoint c y k) = dist x y := dist_run ..

lemma Sound.gen_eq_zero (hs : T.Sound) (hc : c.v = 0) : T.gen c = 0 :=
  size_eq_zero.mp (sq_eq_zero_iff.mp ((hs.gen_size c).trans hc))

lemma Sound.row_zero (hs : T.Sound) (l) : T.row 0 0 l = 0 := by
  cases l
  · rw [row, root, hs.gen_eq_zero Load.v_zero, zero_cadd]
  · exact run_zero _

lemma Sound.hit_empty (hs : T.Sound) (k) : T.hit ∅ k = 1 := by
  apply mul_left_cancel (a := T.hit ∅ k)
  rw [← hs.hit_union (Finset.disjoint_empty_left _), Finset.empty_union, mul_one]

lemma Sound.hit_cadd (hs : T.Sound) (hd : Disjoint A B)
    {s t : Finset ℕ} (ha : ↑s ⊆ A) (hb : ↑t ⊆ B)
    (hx : T.blk.On (zone A) x) (hy : T.blk.On (zone B) y) (k) :
    run (T.hit (s∪t) k) (cadd x y) = cadd (run (T.hit s k) x) (run (T.hit t k) y) := by
  rw [hs.hit_union (Finset.disjoint_coe.mp (hd.mono ha hb)),
    run_mul, run_cadd, run_cadd, hs.hit_fix (zone_disj (hd.symm.mono_left hb)) hx,
    hs.hit_fix (zone_disj (hd.mono_left ha)) ((hs.hit_on (zone_mono hb)).mpr hy)]

variable [Fintype ι] [Nonempty ι]

namespace Context
variable (g : T.Context p η)

structure Batch (A : Set ℕ) (c : Load) (x : F L) : Prop where
  finite : A.Finite
  sub : ↑c.s ⊆ A
  on : T.blk.On (zone A) x
  capped : Capped x
  centered : len x = 0
  dual : ∃ k : F L, len k = 0 ∧ size k ^ 2 = g.rate * c.v ∧
    dist x k ^ 2 ≤ dust p ^ 2 * c.v ∧
    (∀ C : Set ℕ, C.Infinite → A ⊆ C → T.blk.On (zone C) k) ∧
    (∀ z, T.Good p η c z → g.rate * c.v ≤ pair k z)

lemma zero_batch : g.Batch ∅ 0 0 where
  finite := Set.finite_empty
  sub := by simp
  on := T.blk.on_zero _
  capped := by simp
  centered := by simp
  dual := ⟨0, by simp [T.blk.on_zero]⟩

lemma exists_batch : ∃ A c x, c.v = 1 ∧ g.Batch A c x := by
  obtain ⟨x,hx,h⟩ := g.approx g.best (dust_pos p)
  obtain ⟨s,hs⟩ := hx.support
  refine ⟨↑g.best.s ∪ ↑s, g.best, x, g.best_v,
    g.best.s.finite_toSet.union s.finite_toSet, Set.subset_union_left,
    hs.mono (Set.sdiff_subset.trans (zone_mono Set.subset_union_right)),
    hx.capped, hx.centered, g.K g.best, g.K_centered _, ?_⟩
  rw [g.best_v,mul_one,mul_one, ← g.best_size]
  exact ⟨rfl, pow_le_pow_left₀ dist_nonneg h _, fun _ hi hs =>
    g.K_on hi (Set.subset_union_left.trans hs), fun _ hz =>
    (g.pair_K hz).trans_eq (pair_comm ..)⟩

namespace Batch

variable {g}

lemma perm (hx : g.Batch A c x) (hp : Swap π) (h : T.Switch π e) :
    g.Batch (π '' A) (c.perm π) (run e x) where
  finite := hx.finite.image _
  sub := by rw [Load.perm_s,Finset.coe_map]; exact Set.image_mono hx.sub
  on := h.on_zone hx.on
  capped := hx.capped.run _
  centered := by rw [len_run,hx.centered]
  dual := by
    obtain ⟨k,hl,hs,hd,ho,hv⟩ := hx.dual
    refine ⟨run e k, ?_⟩
    rw [len_run,size_run,dist_run,Load.v_perm]
    refine ⟨hl,hs,hd,fun C hi hc => ?_, fun z hz => ?_⟩
    · have hk := ho _ (hi.preimage (fun j _ => π.surjective j))
        (Set.image_subset_iff.mp hc)
      simpa using h.on_zone hk
    rw [← h.inv z, pair_run]
    exact hv _ (hp.perm_perm c ▸ hz.perm hp h)

lemma scale (hx : g.Batch A c x) (ht : 0 < t) :
    g.Batch A (c.scale t) (dil t x) where
  finite := hx.finite
  sub := hx.sub
  on := hx.on.dil _
  capped := hx.capped.dil _
  centered := by rw [len_dil ht.le,hx.centered,mul_zero]
  dual := by
    obtain ⟨k,hl,hs,hd,ho,hv⟩ := hx.dual
    refine ⟨dil t k, ?_⟩
    rw [len_dil ht.le,size_dil ht.le,dist_dil ht.le,hl,mul_zero,
      mul_pow,mul_pow,hs,Load.v_scale _ ht]
    refine ⟨rfl,by ring,(mul_le_mul_of_nonneg_left hd (sq_nonneg t)).trans_eq (by ring),
      fun C hi hc => (ho _ hi hc).dil _, fun z hz => ?_⟩
    have hz' := hz.scale g.sound (inv_pos.mpr ht)
    rw [Load.scale_inv _ ht] at hz'
    rw [← dil_inv_dil ht z, pair_dil ht.le]
    exact (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (hv _ hz') (sq_nonneg t))

lemma disj (hx : g.Batch A c x) (hy : g.Batch B d y) (h : Disjoint A B) : Disjoint c.s d.s :=
  Finset.disjoint_coe.mp (h.mono hx.sub hy.sub)

lemma add (hx : g.Batch A c x) (hy : g.Batch B d y) (h : Disjoint A B) :
    g.Batch (A ∪ B) (c+d) (cadd x y) where
  finite := hx.finite.union hy.finite
  sub := by rw [Load.add_s,Finset.coe_union]; exact Set.union_subset_union hx.sub hy.sub
  on := (hx.on.mono (zone_mono Set.subset_union_left)).cadd
    (hy.on.mono (zone_mono Set.subset_union_right))
  capped := hx.capped.cadd hy.capped
  centered := by rw [len_cadd,hx.centered,hy.centered,add_zero]
  dual := by
    obtain ⟨k,kl,ks,kd,ko,kv⟩ := hx.dual
    obtain ⟨m,ml,ms,md,mo,mv⟩ := hy.dual
    obtain ⟨U,V,ha,hb,hu,hv,hd⟩ := disjoint_enlarge h hx.finite hy.finite
    have ku := ko U hu ha
    have mvo := mo V hv hb
    refine ⟨cadd k m, ?_⟩
    have hs := hx.disj hy h
    rw [len_cadd,size_sq_cadd,T.blk.pair_eq (zone_disj hd) ku mvo,kl,ml,ks,ms,Load.v_add hs,
      T.blk.dist_sq_add (zone_disj hd) (hx.on.mono (zone_mono ha)) (hy.on.mono (zone_mono hb))
        ku mvo (hx.centered.trans kl.symm),mul_add,mul_add]
    exact ⟨add_zero _,by ring,add_le_add kd md, fun C hi hc =>
      (ko C hi (Set.subset_union_left.trans hc)).cadd
        (mo C hi (Set.subset_union_right.trans hc)),
      fun z hz =>
        (add_le_add (kv z (hz.sub (.left hs))) (mv z (hz.sub (.right hs)))).trans
          (pair_cadd ..)⟩

lemma gen_on (hx : g.Batch A c x) : T.blk.On (zone A) (T.gen c) :=
  (g.sound.gen_on _).mono ((fresh_sub _).trans (zone_mono hx.sub))

lemma row_on (hx : g.Batch A c x) (l) : T.blk.On (zone A) (T.row c x l) := by
  cases l
  · exact hx.on.cadd hx.gen_on
  · exact (g.sound.hit_on (zone_mono hx.sub)).mpr hx.on

lemma row_cap (hx : g.Batch A c x) (l) : Capped (T.row c x l) := by
  cases l
  · exact hx.capped.cadd (g.sound.gen_cap c)
  · exact hx.capped.run _

lemma row_len (hx : g.Batch A c x) (l) : len (T.row c x l) = 0 := by
  cases l
  · rw [row,root,len_cadd,hx.centered,g.sound.gen_center,add_zero]
  · rw [row,endpoint,len_run,hx.centered]

lemma row_add (hx : g.Batch A c x) (hy : g.Batch B d y) (h : Disjoint A B) (l) :
    T.row (c+d) (cadd x y) l = cadd (T.row c x l) (T.row d y l) := by
  cases l
  · rw [row,root,g.sound.gen_add (hx.disj hy h)]
    exact T.blk.interchange (zone_disj h) hx.on hy.on hx.gen_on hy.gen_on
  · exact g.sound.hit_cadd h hx.sub hy.sub hx.on hy.on _

lemma near (hx : g.Batch A c x) {R : ℝ} (hr : 0 < R) (hv : c.v ≤ R^2) :
    dist x (g.K c) ≤ 2 * dust p * R := by
  obtain ⟨k,-,ks,kd,-,kv⟩ := hx.dual
  have hp := g.of_closed c (isClosed_le continuous_const (continuous_const.pair continuous_id)) kv
  change g.rate * c.v ≤ pair k (g.K c) at hp
  have hd : dist k (g.K c)^2 ≤ dust p ^ 2 * c.v := by
    rw [dist_sq_eq,ks]
    linear_combination g.sup_bound c + 2 * hp
  have b := mul_le_mul_of_nonneg_left hv (sq_nonneg (dust p))
  rw [← mul_pow] at b
  have n := (mul_pos (dust_pos p) hr).le
  exact (dist_triangle x k (g.K c)).trans ((add_le_add
    (le_of_sq_le_sq (kd.trans b) n)
    (le_of_sq_le_sq (hd.trans b) n)).trans_eq (by ring))

lemma approx (hx : g.Batch A c x) {R : ℝ} (hr : 0 < R) (hv : c.v ≤ R^2) :
    ∃ y, T.Good p η c y ∧ dist x y ≤ 3 * dust p * R := by
  obtain ⟨y,hy,hd⟩ := g.approx c (mul_pos (dust_pos p) hr)
  rw [dist_comm] at hd
  exact ⟨y,hy,(dist_triangle ..).trans ((add_le_add (hx.near hr hv) hd).trans_eq (by ring))⟩

lemma approx_unit (hx : g.Batch A c x) (hv : c.v = 1) :
    ∃ y, T.Good p η c y ∧ dist x y ≤ 3 * dust p := by
  simpa using hx.approx zero_lt_one (by simp [hv])

lemma size_gen_unit (g : T.Context p η) (hv : c.v = 1) : size (T.gen c) = 1 :=
  (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp (by rw [g.sound.gen_size,hv,one_pow])

lemma radius (hx : g.Batch A c x) (hv : c.v = 1) (k) :
    |dist (T.row c x none) (T.row c x (some k)) - 1| ≤ 2 * tol p := by
  rw [row,row]
  obtain ⟨y,hy,hd⟩ := hx.approx_unit hv
  have hm := (hy.pass c (.refl c) (Load.nonempty_of_pos (hv ▸ zero_lt_one))).motion k
  rw [hv,mul_one] at hm
  have he : dist (run (T.hit c.s k) (T.root c y)) (T.endpoint c y k) = 1 := by
    rw [endpoint,dist_run,root,dist_cadd_left,size_gen_unit g hv]
  rw [← he]
  have abs_sub (a b c d : F L) : |dist a b - dist c d| ≤ dist a c + dist b d := by
    apply (abs_sub_le _ (dist c b) _).trans
    exact add_le_add (abs_dist_sub_le ..) (by rw [dist_comm c b, dist_comm c d]; exact abs_dist_sub_le ..)
  refine (abs_sub ..).trans ?_
  rw [dist_endpoint]
  refine (add_le_add ((dist_triangle _ (T.root c y) _).trans (add_le_add
    ((T.dist_root_le ..).trans hd) (le_of_sq_le_sq hm (tol_pos p).le))) hd).trans ?_
  -- `6 · dust ≤ 6 / P^12001 ≤ 1 / P^12000 = tol`
  have : 6 * dust p ≤ tol p := by
    have h₁ := dust_le p (k := 12001) (by norm_num)
    have h₂ : 6 / p.P ^ 12001 ≤ 1 / p.P ^ 12000 := p.div_P_pow_le (by norm_num) (by norm_num)
    unfold tol
    linear_combination 6 * h₁ + h₂
  linarith only [this]

lemma small (hx : g.Batch A c x) (hv : c.v = 1) (l) :
    size (T.row c x l)^2 < p.P := by
  have hk : size (g.K c) ≤ p.X^10 := by
    apply le_of_sq_le_sq _ (pow_nonneg p.X_pos.le _)
    rw [← pow_mul]
    simpa [hv] using g.K_bound c
  have hz := hx.near zero_lt_one (by simp [hv])
  rw [mul_one] at hz
  have h : size (T.row c x l) ≤ size x + 1 := by
    cases l
    · simpa [row,root,size_gen_unit g hv] using size_cadd_le x (T.gen c)
    · rw [row,endpoint,size_run]; linarith only
  have sx : size x ≤ 2 * dust p + p.X^10 :=
    (dist_triangle x (g.K c) 0).trans (add_le_add hz hk)
  have sy : size (T.row c x l) ≤ p.X^20 := by
    refine h.trans ((add_le_add sx le_rfl).trans ?_)
    -- `dust ≤ 1` and `4 ≤ X^10`, so `2·dust + X^10 + 1 ≤ 4·X^10 ≤ X^10 · X^10`
    have hd : dust p ≤ 1 := by simpa using dust_le p (k := 0) (by norm_num)
    have hX : 4 ≤ p.X ^ 10 :=
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ p.t := pow_le_pow_right₀ (by norm_num) ((by norm_num : 2 ≤ 10 ^ 100).trans p.t_ge)
        _ = p.X := p.X_eq.symm
        _ ≤ p.X ^ 10 := le_self_pow₀ p.one_lt_X.le (by norm_num)
    nlinarith [hd, hX, mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ p.X ^ 10)]
  -- `(X^20)^2 = X^40 < X^100 = P`
  refine (pow_le_pow_left₀ (size_nonneg _) sy _).trans_lt ?_
  show (p.X ^ 20) ^ 2 < p.X ^ 100
  rw [← pow_mul]
  exact pow_lt_pow_right₀ p.one_lt_X (by norm_num)

end Batch
end Context

end OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
