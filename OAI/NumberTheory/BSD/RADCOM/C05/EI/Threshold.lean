/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.GradedProof

/-!
# From threshold bounds to uncharged EI on chains

* For a scaled simple flag, the optimizing calls
  at strikes inside scaled gaps recover the chain edges **with degrees**.
  Thus threshold bonuses recover the bonus term on the chain.
* Comparing charged energies as prescribed by the optimizer hypothesis
  now gives, in the limit, the EI inequality on the grading at perturbed
  probes. The asymptotics needed here follow directly by concatenation
  and offset by the scaled input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]

/-- Bonus sum of squares appearing in the threshold hypothesis. -/
def mixedSq (d : Deg L (Form v)) (Z : Form v) (c : FChain L) :=
  ∑ i, c.mass i * (Z.dot (d.means c i))^2

/-- Uncharged energy inequality on strict chains at perturbed probes. -/
def StrictBench (d : Deg L (Form v)) (e : Euler v) : Prop :=
  ∀ {c : FChain L},
    d.ChainReg c → c.Strict
      → ∀ (p q : Probe v) {ε : ℝ} (_ : 0 < ε) {Y : Form v} (_ : q.sq ≤ Y),
        let X := p.sq + ε • 1
        ((d.grade c).test X).energy + ((e X Y + p.k q * d.mixedSq (p.xy q) c : ℝ) : EReal)
          ≤ ((d.grade c).test (X + Y)).energy

variable {c : FChain L} {d : Deg L (Form v)} {e : Euler v} {X Y : Form v}

/-- Allowed comparison chains. -/
def AtThresholds (P : F L) (T : Set ℝ) (c : FChain L) : Prop :=
  ∀ i, c.hi i = ⊤ ∨ ∃ t ∈ T, c.hi i = cut P t

private def IsGap (z : F L) (w : ℝ) (A : L) (t : ℝ) : Prop :=
  ∀ U, w * dist A U ≤ (pair z (indic A) - t * len A) - (pair z (indic U) - t * len U)

private theorem gap_anti
    {z : F L} {w t t' : ℝ} (hw : 0 < w)
    {A A' : L} (hne : A ≠ A') (hle : len A ≤ len A') (h : IsGap z w A t) (h' : IsGap z w A' t')
    : t' ≤ t := by
  by_contra! hn
  have a := h A'
  have b := h' A
  rw [dist_comm] at b
  linarith only [a, b, mul_pos hw (dist_pos.mpr hne),
    mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr hle)]

private theorem exists_gap
    {s : c.ι → ℝ} (hs : Antitone s)
    {w : ℝ} (hw : 0 < w) (hsep : ∀ ⦃i j⦄, i < j → s j + 2 * (2 * w) ≤ s i)
    {T : Set ℝ} (hT : Dense T)
    {A} (hA : c.Edge A)
    : ∃ t ∈ T, IsGap (c.flag s) w A t := by
  obtain ⟨r, hr⟩ := hA.exists_gap hs hsep
  obtain ⟨t, ht, h₁, h₂⟩ := hT.exists_between (show r < r + w by linarith)
  refine ⟨t, ht, c.separate hs (fun i => ?_)⟩
  rcases hr i with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, by linarith⟩
  · exact .inr ⟨a, by linarith⟩

section EdgeMap

variable {D : Deg L ℝ}

private theorem gap_call
    (h : D.EGood) (x : F L) {A} (hA : D.Reg A) {w t : ℝ} (hg : IsGap x w A t)
    : let U := cut (D.charge x 1).opt t
      D.Reg U ∧ D.deg A + w * dist A U ≤ D.deg U := by
  intro U
  have good := h.charge x zero_le_one
  have opt := good.opt_cut t
  refine ⟨opt.1, ?_⟩
  have sc : (D.charge x 1).score t A ≤ (D.charge x 1).score t U :=
    (good.score_le_H t hA).trans_eq opt.2.symm
  simp only [score, deg_charge, smul_eq_mul, mul_one] at sc
  linarith only [sc, hg U]

private structure EdgeMap (c : FChain L) where
  f : L → L
  mono : MonotoneOn f {A | c.Edge A}
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤

private def EdgeMap.chain (g : EdgeMap c) := c.mapOn g.f g.mono g.bot g.top

private theorem gap_map
    (h : D.EGood) (hc : D.ChainReg c) (hst : c.Strict)
    {s : c.ι → ℝ} (hs : Antitone s)
    {w : ℝ} (hw : 0 < w) (hsep : ∀ ⦃i j⦄, i < j → s j + 2 * (2 * w) ≤ s i)
    {T : Set ℝ} (hT : Dense T)
    : ∃ g : EdgeMap c,
      AtThresholds (D.charge (c.flag s) 1).opt T g.chain
        ∧ ∀ A,
          c.Edge A
            → D.Reg (g.f A)
              ∧ D.deg A + w * dist A (g.f A) ≤ D.deg (g.f A) := by
  classical
  choose! t ht hg using fun (A : L) (hA : c.Edge A) => exists_gap hs hw hsep hT hA
  let P := (D.charge (c.flag s) 1).opt
  let f (A : L) := if A = ⊥ ∨ A = ⊤ then A else cut P (t A)
  have mono : MonotoneOn f {A | c.Edge A} := by
    intro A hA A' hA' hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    by_cases ha : A = ⊥
    · subst A; simp [f]
    by_cases ha' : A' = ⊤
    · subst A'; simp [f]
    simp only [f, ha, ha', (hlt.trans_le le_top).ne, (bot_le.trans_lt hlt).ne', or_self,
      ↓ reduceIte]
    exact antitone_cut P (gap_anti hw hlt.ne (len_mono hle) (hg A hA) (hg A' hA'))
  refine ⟨⟨f, mono, by simp [f], by simp [f]⟩, ?_, fun A hA => ?_⟩
  · change ∀ i, f (c.hi i) = ⊤ ∨ ∃ s ∈ T, f (c.hi i) = cut P s
    intro i
    by_cases he : c.hi i = ⊤
    · left; simp [he, f]
    right
    have hb := (bot_le.trans_lt (hst i)).ne'
    exact ⟨_, ht _ (c.edge_hi i), by simp [f, he, hb]⟩
  · have reg := hc.edge h.bot hA
    dsimp only [f]
    split
    · rw [dist_self, mul_zero, add_zero]
      exact ⟨reg, le_rfl⟩
    · exact gap_call h _ reg (hg A hA)

end EdgeMap

variable {J : Type*} {l : Ultrafilter J}

/-- Penalties at increasing scale force joint convergence. -/
theorem ESystem.tendsto_of_penalty
    (h : d.ESystem) (hX : X.PD)
    {w : J → ℝ} (hw : Tendsto w l atTop)
    {A} {u : J → L}
    (he
      : ∀ᶠ j in (l : Filter J), d.Reg (u j) ∧
        X.dot (d.deg A) + w j * dist A (u j) ≤ X.dot (d.deg (u j)))
    : Tendsto u l (𝓝 A) ∧ Tendsto (fun j => d.deg (u j)) l (𝓝 (d.deg A)) := by
  obtain ⟨C, hC⟩ := (h.testPD hX).bdd
  obtain ⟨M, hM⟩ := h.upper
  let a := X.dot (d.deg A)
  have pos := hw.eventually (eventually_gt_atTop 0)
  have hu : Tendsto u l (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_const_nhds (x := C - a)).div_atTop hw)
    filter_upwards [he,pos] with j hj hp
    have le : X.dot (d.deg (u j)) ≤ C := hC hj.1
    rw [dist_comm, le_div_iff₀' hp, le_sub_iff_add_le']
    exact hj.2.trans le
  have low : ∀ᶠ j in (l : Filter J), a ≤ X.dot (d.deg (u j)) := by
    filter_upwards [he, pos] with j hj hp
    exact (le_add_of_nonneg_right (mul_nonneg hp.le dist_nonneg)).trans hj.2
  have mem : ∀ᶠ j in (l : Filter J), d.deg (u j) ≤ M ∧ a ≤ X.dot (d.deg (u j)) :=
    (he.and low).mono fun j hj => ⟨hM hj.1.1, hj.2⟩
  obtain ⟨N, -, hN⟩ :=
    (hX.compact_cap M a).ultrafilter_le_nhds (l.map (fun j => d.deg (u j)))
      (le_principal_iff.mpr mem)
  change Tendsto (fun j => d.deg (u j)) l (𝓝 N) at hN
  have le := (h.closed.limit_pair hu hN (he.mono fun _ hj => ⟨hj.1, le_rfl⟩)).2
  have lo := ge_of_tendsto ((X.dot.continuous_of_finiteDimensional.tendsto _).comp hN) low
  exact ⟨hu, hX.eq_of_le_of_dot le lo ▸ hN⟩

theorem ESystem.recover_mixedSq
    (h : d.ESystem) (hX : X.PD) (hc : d.ChainReg c) (hst : c.Strict)
    {s : J → c.ι → ℝ} (hs : ∀ j, Antitone (s j))
    {w : J → ℝ} (hw : ∀ j, 0 < w j) (hw' : Tendsto w l atTop)
    (hsep : ∀ j, ∀ ⦃i k⦄, i < k → s j k + 2 * (2 * w j) ≤ s j i)
    {T : J → Set ℝ} (hT : ∀ j, Dense (T j))
    (Z : Form v)
    : ∃ b : J → FChain L,
      (∀ j, AtThresholds ((d.test X).charge (c.flag (s j)) 1).opt (T j) (b j))
        ∧ Tendsto (fun j => d.mixedSq Z (b j)) l (𝓝 (d.mixedSq Z c)) := by
  choose g ht hg using fun j =>
    gap_map (h.testPD hX) (hc.test X) hst (hs j) (hw j) (hsep j) (hT j)
  let b j := (g j).chain
  refine ⟨b, ht, ?_⟩
  have edge {A} (hA : c.Edge A) :=
    h.tendsto_of_penalty hX hw' (A := A)
      (u := fun j => (g j).f A)
      (.of_forall fun j => hg j A hA)
  change Tendsto
    (fun j => ∑ i : c.ι, (b j).mass i * (Z.dot (d.means (b j) i))^2)
    _ (𝓝 (∑ i, c.mass i * (Z.dot (d.means c i))^2))
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨lo, dlo⟩ := edge (c.edge_lo i)
  obtain ⟨hi, dhi⟩ := edge (c.edge_hi i)
  have mass : Tendsto (fun j => (b j).mass i) l (𝓝 (c.mass i)) :=
    ((continuous_len.tendsto _).comp hi).sub ((continuous_len.tendsto _).comp lo)
  have mean : Tendsto (fun j => d.means (b j) i) l (𝓝 (d.means c i)) := by
    simp only [means_def]
    exact (mass.inv₀ (hst.mass_pos i).ne').smul (dhi.sub dlo)
  exact mass.mul (((Z.dot.continuous_of_finiteDimensional.tendsto _).comp mean).pow 2)

theorem mixedSq_nonneg (d : Deg L (Form v)) (Z : Form v) (c : FChain L) : 0 ≤ d.mixedSq Z c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (c.mass_nonneg i) (sq_nonneg _)

private theorem widen_threshold
    {p q : Probe v} (hY : q.sq ≤ Y)
    {M : Form v} {P : F L}
    (h : ∀ r : Probe v, ∃ T,
      Dense T
        ∧ ∀ c,
          AtThresholds P T c
            → r.sq.dot M + e X r.sq + p.k r * d.mixedSq (p.xy r) c ≤ r.sq.dot (d.fd P))
    : ∃ T,
      Dense T
        ∧ ∀ c,
          AtThresholds P T c → Y.dot M + e X Y + p.k q * d.mixedSq (p.xy q) c ≤ Y.dot (d.fd P) := by
  have pure (Z : Form v) (hZ : 0 ≤ Z) : Z.dot M + e X Z ≤ Z.dot (d.fd P) := by
    induction Z, hZ using Form.psd_induction with
    | add U V _ _ hU hV =>
      simp only [map_add, LinearMap.add_apply]
      rw [add_add_add_comm]
      exact add_le_add hU hV
    | probe r =>
      obtain ⟨T, -, hr⟩ := h r
      exact (le_add_of_nonneg_right (mul_nonneg (p.k_nonneg r) (mixedSq_nonneg _ _ _))).trans
        (hr (FChain.single L) fun _ => .inl rfl)
  obtain ⟨T, hT, ht⟩ := h q
  have le := pure (Y - q.sq) (sub_nonneg.mpr hY)
  simp only [map_sub, LinearMap.sub_apply] at le
  exact ⟨T, hT, fun c hc => by linarith only [le, ht c hc]⟩

theorem ESystem.gain_test_charge (h : d.ESystem) (hX : X.PD) (hY : 0 ≤ Y) (x : F L)
    : (((d.test X).charge x 1).s + Y.dot (d.fd ((d.test X).charge x 1).opt))
      ≤ ((d.test (X + Y)).charge x 1).s := by
  let P := ((d.test X).charge x 1).opt
  have g := (h.testPD hX).charge x zero_le_one
  have adm : d.Adm P := (h.adm_testPD hX).mp ((adm_charge _ _).mp g.adm_opt)
  refine Eq.trans_le ?_
    (((h.testPD (hX.add hY)).charge x zero_le_one).obj_le ((adm_charge _ _).mpr (adm.test _)))
  rw [← g.isOpt.obj_eq]
  change ((d.test X).charge x 1).obj P + Y.dot (d.fd P) = _
  rw [obj, obj, (adm.test X).fd_charge, (adm.test (X + Y)).fd_charge, adm.fd_test, adm.fd_test,
    map_add, LinearMap.add_apply]
  abel

def atCharge (D : Deg L ℝ) (z : F L) (p : ℝ) := (D.charge z 1).s - (D.fd z + p)

theorem EFin.sandwich_atCharge
    {D : Deg L ℝ} (h : D.EFin) (hc : D.ChainReg c) {s : c.ι → ℝ} (hs : Antitone s)
    : let r := D.atCharge (c.flag s) (size (c.center s) ^ 2 / 2)
      (r : EReal) ≤ (D.grade c).energy
        ∧ ∀ x, (D.grade c).FinReg x → c.CanCatF (WProd.translate s x) → (D.grade c).obj x ≤ r := by
  let fee := D.fd (c.flag s) + size (c.center s) ^ 2 / 2
  let g := D.charge (c.flag s) 1
  have fin := h.charge (c.flag s) zero_le_one
  have reg : g.ChainReg c := ⟨hc.lo, hc.hi⟩
  have off
      : (g.grade c).energy = (D.grade c).energy + (fee : EReal)
        ∧ ∀ x,
          (D.grade c).FinReg x
            → (g.grade c).obj (WProd.translate s x) = (D.grade c).obj x + fee := by
    have fd : D.fd (c.flag s) = (D.grade c).fd (c.center s) := by rw [h.fd_flag hs, h.fd_center hc]
    unfold g fee
    rw [charge_grade, c.gradeF_flag hs, fd]
    simpa only [one_mul, one_pow, one_smul] using!
      offset_charge_central (fun _ => ⟨1, one_pos⟩) (h.eBase_layerD hc) s 1
  constructor
  · change ((g.s - fee : ℝ) : EReal) ≤ _
    apply (EReal.addLECancellable_coe fee).add_le_add_iff_right.mp
    rw [← off.1, ← EReal.coe_add, sub_add_cancel]
    exact fin.coe_s.trans_le (fin.energy_le_grade reg)
  · intro x hx cat
    have hx' := h.finReg_cat cat (hx.grade_translate s)
    change _ ≤ g.s - fee
    rw [le_sub_iff_add_le, ← off.2 x hx, ← fin.obj_cat cat]
    exact fin.obj_le_fin hx'

theorem EFin.tendsto_atCharge
    {D : Deg L ℝ} (h : D.EFin) (hc : D.ChainReg c) {s : c.ι → ℝ} (hs : StrictAnti s)
    : Tendsto
      (fun n : ℝ => (D.atCharge (c.flag (n • s)) (size (c.center (n • s)) ^ 2 / 2) : EReal))
      atTop (𝓝 (D.grade c).energy) := by
  have anti {n : ℝ} (hn : 0 ≤ n) : Antitone (n • s) := fun _ _ hij =>
    mul_le_mul_of_nonneg_left (hs.antitone hij) hn
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx, hb⟩ := lt_energy_iff.mp hb
    filter_upwards [eventually_ge_atTop 0,
      c.eventually_canCatF_translate hx.simple.capped hs] with n hn cat
    exact hb.trans_le (EReal.coe_le_coe ((h.sandwich_atCharge hc (anti hn)).2 x hx cat))
  · filter_upwards [eventually_ge_atTop 0] with n hn
    exact ((h.sandwich_atCharge hc (anti hn)).1).trans_lt hb

private theorem add_limit
    {u : J → EReal} {v : J → ℝ} {a b} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    : Tendsto (fun j => u j + (v j : EReal)) l (𝓝 (a + (b : EReal))) :=
  Tendsto.comp (EReal.continuousAt_add (p := (a, b)) (by simp) (by simp))
    (hu.prodMk_nhds ((continuous_coe_real_ereal.tendsto _).comp hv))

theorem ThresholdBound.strictBench (ht : d.ThresholdBound e) (h : d.ESystem) : d.StrictBench e := by
  intro c hc hst p q ε hε Y hq X
  have hX : X.PD := (Form.pd_one.smul hε).add' p.sq_nonneg
  have hXY := hX.add (q.sq_nonneg.trans hq)
  obtain ⟨s, hsep⟩ := c.exists_score
  have hs : StrictAnti s := fun _ _ hij => (lt_add_one _).trans_le (hsep hij)
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  let n (j : ℝ) := max 1 j
  have pos j : 0 < n j := zero_lt_one.trans_le (le_max_left _ _)
  have hn : Tendsto n l atTop :=
    (tendsto_atTop_mono (fun j => le_max_right 1 j) tendsto_id).mono_left hl
  have anti j : Antitone (n j • s) := fun _ _ hij =>
    mul_le_mul_of_nonneg_left (hs.antitone hij) (pos j).le
  have fin j := hc.finReg_flag h.bot (anti j)
  choose T hT cmp using fun j => widen_threshold (p := p) (X := X) (d := d) hq (ht p hε (fin j))
  have hw j : 0 < n j / 4 := by have := pos j; positivity
  have hw' : Tendsto (fun j => n j / 4) l atTop := hn.atTop_div_const (by norm_num)
  have sep j : ∀ ⦃i k⦄, i < k → (n j • s) k + 2 * (2 * (n j / 4)) ≤ (n j • s) i := by
    intro i k hik
    have := mul_le_mul_of_nonneg_left (hsep hik) (pos j).le
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith only [this]
  obtain ⟨b, hb, lim⟩ := h.recover_mixedSq hX hc hst anti hw hw' sep hT (p.xy q)
  let ν j := size (c.center (n j • s)) ^ 2 / 2
  let z j := c.flag (n j • s)
  have eLim {Z} (hZ : Form.PD Z) : Tendsto
      (fun j => ((d.test Z).atCharge (z j) (ν j) : EReal))
      l (𝓝 ((d.grade c).test Z).energy) := by
    rw [grade_test]
    exact ((h.testPD hZ).tendsto_atCharge (hc.test Z) hs).comp hn
  have bonus := (lim.const_mul (p.k q)).const_add (e X Y)
  refine le_of_tendsto_of_tendsto (add_limit (eLim hX) bonus) (eLim hXY) (.of_forall fun j => ?_)
  have adm : d.Adm (z j) := h.adm (fin j)
  dsimp only
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, atCharge, atCharge, adm.fd_test, adm.fd_test,
    map_add _ X Y, LinearMap.add_apply]
  have gain := h.gain_test_charge hX (q.sq_nonneg.trans hq) (z j)
  have bound := cmp j (b j) (hb j)
  dsimp only [X, z] at gain bound ⊢
  linarith only [gain, bound]

end OAI.NumberTheory.BSD.RADCOM.Deg
