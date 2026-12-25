/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.SimultaneousReturns
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Exit
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.InterferenceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ReadoutProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ResonanceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet OAI.NumberTheory.ShaFiniteness Filter OAI.NumberTheory.HeckeWeil.AR

/-! ## Parameter bounds -/

private def η : ℝ := 1e-21 / 4

private def τ (p : Param) : ℝ := 1e30 / p.L

private def err (p : Param) : ℝ := 44 / p.T + 130 * τ p + 1 / p.L

private theorem err_vanish : Tendsto err large (nhds 0) := by
  have h : Tendsto τ large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_L
  have i : Tendsto (fun p : Param => 44 / p.T) large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_T
  have j : Tendsto (fun p : Param => 1 / p.L) large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_L
  unfold err
  simpa only [mul_zero, add_zero] using (i.add (h.const_mul 130)).add j

/-- `d = X ^ 10000`, `A0 = P ^ C = X ^ (100 C)` and `D = X ^ (100 B)` as reals. -/
private theorem sizes (p : Param) :
    (p.d : ℝ) = p.X ^ 10000 ∧ (p.A0 : ℝ) = p.X ^ (100 * Param.C) ∧
      (p.D : ℝ) = p.X ^ (100 * Param.B) :=
  ⟨by rw [Param.X, p.d_eq, Nat.cast_pow], by rw [p.A0_real, Param.P, ← pow_mul],
    by rw [Param.X, p.D_eq, Nat.cast_pow]⟩

private theorem eventually_large (o : Optics) : ∀ᶠ p in large, o.Large p := by
  filter_upwards [Param.tendsto_X.eventually
    (eventually_ge_atTop (8 * (o.ω : ℝ) * (o.m : ℝ)^2))] with p hp
  obtain ⟨hd, hA, hD⟩ := sizes p
  have h1X := p.one_lt_X
  constructor
  · -- `X * d = X ^ 10001 ≤ X ^ (100 C) = A0`
    have d : p.X * p.d ≤ (p.A0 : ℝ) := by
      rw [hd, hA, ← pow_succ']
      exact pow_le_pow_right₀ h1X.le (by norm_num [Param.C])
    have h := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg p.d)).trans d
    exact_mod_cast h
  · unfold thin
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    -- `A0 / D ^ 2 < A0` since `D = X ^ (100 B) > 1`
    rw [hA, hD]
    exact div_lt_self (pow_pos p.X_pos _)
      (one_lt_pow₀ (one_lt_pow₀ h1X (by norm_num [Param.B])) two_ne_zero)
  · unfold thin
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    -- `d * A0 = X ^ (10000 + 100 C) ≤ X ^ (200 B) = D ^ 2`
    rw [hd, hA, hD, mul_div_assoc', div_le_one (pow_pos (pow_pos p.X_pos _) _), ← pow_mul,
      ← pow_add]
    exact pow_le_pow_right₀ h1X.le (by norm_num [Param.B, Param.C])

private theorem eventually_digit (o : Optics) (B : ℕ) [NeZero B] :
    ∀ᶠ p : Param in large, ∀ i : o.Arm, ∀ a : ZMod B,
      |(((a.val : ℤ) * o.ray i : ℤ) : ℝ)| ≤ Real.sqrt p.P := by
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop ((B * (o.n : ℝ)) ^ 2))]
    with p hp i a
  refine le_trans ?_ (Real.le_sqrt_of_sq_le hp)
  have h : |(a.val : ℤ) * o.ray i| ≤ (B : ℤ) * o.n := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a.val)]
    exact mul_le_mul (by exact_mod_cast (ZMod.val_lt a).le) (o.ray_le i) (abs_nonneg _) (by positivity)
  exact_mod_cast h

/-! ## Center choice

Can choose input centers after outer parameter and arbitrarily
large: `Stage.Ranges` works for all `t`. -/

private theorem binary {d : ℕ} (e : Fin d → ℤ) (digit : ∀ j, |e j| ≤ 1)
    (van : ∑ j : Fin d, e j * 2 ^ j.val = 0) : e = 0 := by
  induction d with
  | zero => ext j; exact Fin.elim0 j
  | succ d ih =>
    rw [Fin.sum_univ_succ] at van
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at van
    have z : e 0 = 0 := by
      have := abs_le.mp (digit 0)
      omega
    have q : (fun j : Fin d => e j.succ) = 0 :=
      ih _ (fun j => digit _) (by rw [z, zero_add] at van; exact (mul_eq_zero.mp van).resolve_right (by decide))
    ext j
    refine Fin.cases z ?_ j
    exact fun i => congrFun q i

private theorem far (o : Optics) (p : Param) (D : ℝ) :
    ∃ t : Fin p.d → ℚ, ∀ e : Fin p.d → ℤ, IsEdge e →
      ∃ c : ℤ, o.tune e t = c ∧ D < (c : ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max D 1)
  refine ⟨fun j => 2 ^ j.val * N, fun e he => ?_⟩
  let k : ℤ := o.m * ∑ j : Fin p.d, e j * 2 ^ j.val
  refine ⟨k * N, ?_, ?_⟩
  · simp only [Optics.tune, k, Int.cast_mul, Int.cast_sum,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ← mul_assoc,
      ← Finset.sum_mul]
  · have hk : 1 ≤ |k| := Int.one_le_abs (mul_ne_zero o.m_pos.ne'
      (fun h => he.2 (binary _ he.1 h)))
    have hp : (N : ℝ) ≤ |((k * N : ℤ) : ℝ)| := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
    rw [← sq_abs]
    obtain ⟨h,h'⟩ := max_lt_iff.mp hN
    exact (h.trans_le hp).trans_le (le_self_pow₀ (h'.le.trans hp) (by decide))

private theorem crews {a : ℕ} (last : Post a) (d : ℕ) :
    ∃ k : Fin d → Post a, Translation.PostsOK k last.lane.1 ∧
      ∀ j, last.Apart (k j) := by
  refine ⟨fun j =>
    ⟨last.idx + j.val + 1, last.lane.1, last.lane.2 + j.val + 1⟩, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro i j n
    simp [Post.apart_iff]
    omega
  · intro j
    rw [Post.apart_iff]
    refine ⟨?_, ?_⟩
    · change last.idx ≠ last.idx + j.val + 1
      omega
    · intro h
      have : last.lane.2 = last.lane.2 + j.val + 1 := congrArg Prod.snd h
      omega

/-! ## Motions and contrast -/

section

variable {W : Coh} [W.Metric] {p : Param} {G : Type} [AddCommGroup G] (g : Gadget W p G)
variable {B : ℕ} (b : g.book.Enc (ZMod B))

private def motion : Motion W G where
  B := b.box * g.sep
  X := g.probe b

variable [W.Strict] [W.TensorCompat] [BackAPI]

private theorem motion_good [Coh.Book.EncAPI]
    (sep : W.Register g.sep) (reg : W.Regular g.sep g.X) :
    (motion g b).Good := by
  let f (d : G) (i : ZMod B) := (i.val : ℤ) • d
  have r := b.register.mul sep
  refine ⟨r, ?_, ?_⟩
  · intro d
    change W.Regular (b.box * g.sep) _
    exact (b.register.bundle.regular_full.mul reg).map r.bundle
      (f := g.toPad.move b (f d)) (by wt)
  · intro d
    refine ⟨g.toPad.move b (f d), ?_, by wt, ?_⟩
    · change _ :ₒ (b.box * g.sep).back ⟶ (b.box * g.sep).back
      wt
    · intro h
      change (g.shift b (f d)).map ((g.shift b (f h)).map _) =
        (g.shift b (f (d+h))).map _
      rwₒ [← Arr.map_comp, ← Pad.shift_add]
      simp [f, smul_add]

end

private theorem visible {L : Type*} [ValLat L] {G : Type*}
    (Y : G → L) (g h : G) (F : L) {m θ : ℝ}
    (hf : len F ≤ m * (θ + 1e-21/2))
    (gain : m * (θ + 1e-21) ≤ len (Y g ⊔ Y h)) :
    ∃ u, η * m + len F ≤ len (F ⊔ Y u) := by
  have h1 : F ≤ (F ⊔ Y g) ⊓ (F ⊔ Y h) := le_inf le_sup_left le_sup_left
  have h2 : Y g ⊔ Y h ≤ (F ⊔ Y g) ⊔ (F ⊔ Y h) := sup_le_sup le_sup_right le_sup_right
  by_contra! fail
  unfold η at fail
  linarith [fail g, fail h, len_mono h1, len_mono h2, len_val (F ⊔ Y g) (F ⊔ Y h)]

section

variable {W : Coh} [BackAPI]

private theorem contrast [W.Metric] {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {B : ℕ} {b : g.book.Enc (ZMod B)}
    {L : Lens W G}
    (spark : g.Spark b) (detect : g.Detects b L.V L.patch)
    (mg : (motion g b).Good) (v : W.Register L.V) :
    Contrast L (motion g b) η (g.beam b L.patch) := by
  refine ⟨detect.affordable.toRegular, ?_, ?_⟩
  · exact fun t => Finset.le_sup (f := fun s => g.probe b s * L.patch s)
      (Finset.mem_univ t)
  · obtain ⟨t, sens⟩ := spark.sensitive
    refine visible _ 0 t _ detect.len ?_
    rw [← Cut.sup_mul_cut, Cut.len_mul (sup_le (mg.regular _).le
      (mg.regular _).le) le_rfl, Ob.len_full, Coh.rk_H, Coh.r_mul]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right sens v.pos.le

end

/-! ## One error bound for the probes and the beam -/

/-- The join gains at least one increment over a single probe, but still fits
in the ambient space. This bounds the occupied fraction on both sides. -/
private theorem occupied [BackAPI] {W : Coh} [W.Here]
    {p : Param} {G : Type} [AddCommGroup G]
    {g : Gadget W p G} {B : ℕ} {b : g.book.Enc (ZMod B)}
    (a : W.Register g.sep) (reg : W.Register (b.box * g.sep))
    (below : ∀ u, g.probe b u ≤ (W.H (b.box * g.sep)).full) (s : g.Spark b) :
    1e-21 ≤ g.theta ∧ g.theta + 1e-21 ≤ 1 := by
  obtain ⟨t, ht⟩ := s.sensitive
  have small (u : G) : len (g.probe b u) ≤ W.r (b.box * g.sep) * g.theta := by
    unfold Gadget.probe Gadget.out
    refine (Arr.len_map_le ..).trans ?_
    rw [Cut.len_mul le_rfl s.affordable.le, Ob.len_full, Coh.rk_H, Coh.r_mul,
      Gadget.theta, mul_assoc, mul_div_cancel₀ _ a.pos.ne']
  constructor
  · have h := ht.trans ((Cut.len_sup_le ..).trans (add_le_add (small 0) (small t)))
    apply le_of_mul_le_mul_left _ reg.pos
    linarith only [h]
  · have h := len_mono (sup_le (below 0) (below t))
    rw [Ob.len_full, Coh.rk_H] at h
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact ht.trans h) reg.pos

private theorem beam_bound [BackAPI] {W : Coh} [W.Here]
    {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {B : ℕ} {b : g.book.Enc (ZMod B)}
    {V : W.C.Ob} {J : G → W.G.Back.Cut}
    (a : W.Register (b.box * g.sep * V)) (x : g.Detects b V J) :
    W.fee p.T (b.box * g.sep * V) (g.beam b J) ≤ 6 * (g.theta + 1e-21 / 2) / p.T := by
  have d := x.affordable.diff a.bundle.regular_bot bot_le
  rw [W.cost_bot, sub_zero, Cut.len_bot, sub_zero] at d
  rw [Coh.fee, div_le_iff₀ (mul_pos p.T_pos a.pos), ← mul_assoc, div_mul_cancel₀ _ p.T_pos.ne']
  linarith only [d, x.len]

/-- Choose the edge once. Keep the occupied fraction when charging each probe. -/
private theorem scaled_probe [BackAPI] [Collision] [Simultaneous]
    {W : Coh} [W.Here] {pr : Nat.Primes} (n : (W.place pr).Normal)
    {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {τ : ℝ}
    {Z : Sector W (p.Labels G)}
    (esc : (g.lodge Z).Escarp p pr)
    (hτ : 1 / p.L ≤ τ) (h : g.Good τ) :
    ∃ e : Fin p.d → ℤ, IsEdge e ∧ ∀ t : ℝ, W.Affordable g.sep t g.X →
      ∀ {B : ℕ} (b : g.book.Enc (ZMod B)) (k : ℤ),
      (∀ a : ZMod B, |(((a.val : ℤ) * k : ℤ) : ℝ)| ≤ Real.sqrt p.P) →
      Z.price (W.place pr) p.T (b.box * g.sep)
        (fun r => g.probe b (k • p.dotE e r)) ≤ 22 * t * g.theta / p.T + 130 * τ + 1 / p.L := by
  have h0 : 0 ≤ τ := (div_nonneg zero_le_one p.L_pos.le).trans hτ
  obtain ⟨e, ne, win⟩ := Collision.edge n hτ h esc.toGood
    (Simultaneous.winPrice esc (by positivity))
  refine ⟨e, ne, fun t x {_} b k digit => ?_⟩
  have fee : W.fee p.T g.sep g.X ≤ 2 * t * g.theta / p.T := by
    have a : W.Register g.sep := esc.sep
    have d := x.diff a.bundle.regular_bot bot_le
    rw [W.cost_bot, sub_zero, Cut.len_bot, sub_zero] at d
    rw [Coh.fee, Gadget.theta, div_le_iff₀ (mul_pos p.T_pos a.pos)]
    have hr := a.pos
    have hp := p.T_pos
    calc
      2 * W.cost g.sep g.X ≤ 2 * (t * len g.X) := mul_le_mul_of_nonneg_left d (by norm_num)
      _ = _ := by field_simp
  have h := win b (fun a => (a.val : ℤ) * k) digit
  simp only [mul_smul] at h
  refine le_trans h ?_
  change _ + (W.fee p.T g.sep g.X + _ + _) ≤ _
  simp only [div_eq_mul_inv] at fee ⊢
  linarith only [fee]

/-! ## Final choices -/

private theorem eventual_jet_fee {T : Tower} {W : Coh} [W.Coords]
    {a : ℕ} {M : Mix T W a} {o : Optics} (ready : o.Ready M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Param in large, ∀ g, W.fee p.T (o.Y M) (o.jet M g) ≤ ε := by
  have pos : 0 < W.r (o.Y M) := (ready.good (.id T.E.dyadic)).snd.pos
  have lim : Tendsto (fun p : Param => W.fee p.T (o.Y M) (o.jet M 0)) large (nhds 0) :=
    tendsto_const_nhds.div_atTop (Param.tendsto_T.atTop_mul_const pos)
  filter_upwards [lim.eventually (ge_mem_nhds hε)] with p hp g
  rw [Coh.fee, ready.cost]
  exact hp

private theorem detect {T : Tower} {W : Coh} [W.Coords] {a : ℕ} {M : Mix T W a}
    {o : Optics} (ready : o.Ready M) {p : Param} {g : Gadget W p (T.E.grid p.D)}
    {B : ℕ} {b : g.book.Enc (ZMod B)}
    (rays : Stage.Rays T.E g b o.f o.h₀) :
    g.Detects b (o.lens M (T.E.stageLabel p)).V (o.lens M (T.E.stageLabel p)).patch := by
  simp only [Optics.lens, ready.header, ready.patch_eq, Curve.val_stageLabel]
  exact rays vIx

public theorem conclusion
    [BackAPI] [Coh.Book.EncAPI] [StageExit] [Simultaneous] [Collision]
    [Coh.BackLocal] [Mix.PacketAPI] [LitMult.Arithmetic] [Kernel] [Coh.HWallsAPI] [WallDetTheory]
    [MarkerAPI] [Coh.JetShortenAPI] [ShearAPI] : Mix.ReturnsThm := by
  constructor
  intro T _ _ _ W _ _ _ Ps _ a M _ _ _ _ _ cfg pr hp C post
  -- Fix optics, then error budget ε.
  have norm : (W.place pr).Normal := ⟨W.extended _, W.place_weight _⟩
  obtain ⟨B,f,h₀,Bpos,fpos,range,supply⟩ :=
    StageExit.exit M Ps cfg.sat cfg.book (fun _ => cfg.good) pr hp
  have : NeZero B := ⟨Bpos.ne'⟩
  obtain ⟨o,rfl,rfl,ok⟩ := Optics.exists_valid f h₀ fpos range
  have ready := ok.ready M
  obtain ⟨ε,hε,test⟩ := readout o.ray (η := η)
    (by unfold η; norm_num) ok.fraction_pos δ_pos

  have dummy : ∀ᶠ p : Param in large, ∀ i, o.dummyCost M (post i) < δ * p.T :=
    eventually_all.mpr fun i =>
      (Param.tendsto_T.const_mul_atTop δ_pos).eventually (eventually_gt_atTop _)
  have rate : Tendsto o.rate large atTop :=
    Param.tendsto_T.atTop_div_const (by exact_mod_cast ok.ω_pos)

  -- The rates tend to infinity on the same filter used for the estimates.
  apply rate.frequently
  apply Eventually.frequently
  filter_upwards [supply, eventually_large o, eventually_digit o B,
    err_vanish.eventually (ge_mem_nhds hε), eventual_jet_fee ready hε,
    dummy]
    with p stage size digit err_ok jet_fee dummy_ok
  intro i
  obtain ⟨g,b,spark,rays,ranges⟩ := stage
  obtain ⟨t,far⟩ := far o p (C * o.rate p)
  obtain ⟨k,posts,apart⟩ := crews (post i) p.d
  have esc := ranges posts t

  -- Successful signed direction.
  have ht : 1 / p.L ≤ τ p := div_le_div_of_nonneg_right (by norm_num) p.L_pos.le
  obtain ⟨e, edge, price⟩ := scaled_probe norm esc ht spark.good
  have a : W.Register g.sep := esc.sep
  have move := motion_good g b esc.sep esc.regular
  obtain ⟨low, high⟩ := occupied a move.register (fun u => (move.regular u).le) spark
  -- The lower bound absorbs the beam increment. The upper bound recovers err.
  have beam : 6 * (g.theta + 1e-21 / 2) / p.T ≤
      44 * g.theta / p.T + 130 * τ p + 1 / p.L := by
    have nn := (div_nonneg zero_le_one p.L_pos.le).trans ht
    exact (div_le_div_of_nonneg_right (by linarith only [low] :
      6 * (g.theta + 1e-21 / 2) ≤ 44 * g.theta) p.T_pos.le).trans
      ((le_add_of_nonneg_right (mul_nonneg (by norm_num) nn)).trans
        (le_add_of_nonneg_right (one_div_pos.mpr p.L_pos).le))
  have budget : 44 * g.theta / p.T + 130 * τ p + 1 / p.L ≤ ε := by
    refine le_trans ?_ err_ok
    unfold err
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right
      (by linarith only [high]) p.T_pos.le) le_rfl) le_rfl

  -- Footprint and lens.
  have detect_ok := detect ready rays
  have lens := ready.good (T.E.stageLabel p)
  have contrast_ok := contrast spark detect_ok move lens.fst
  have fee := (beam_bound (move.register.mul lens.fst) detect_ok).trans
    (beam.trans budget)

  -- Cheap echo, then transfer.
  have echo := test norm p.T_pos _ _ _ (M.stageZ p k t) (p.dotE e)
    lens move contrast_ok esc.even esc.here (fun _ => jet_fee _)
    fee (fun i => by
      have h := price 2 spark.affordable b (o.ray i) (digit i)
      rw [show (22 : ℝ) * 2 = 44 by norm_num] at h
      exact h.trans budget)
  have ret := resonance M norm ok size edge (post i) k
    posts.spread apart posts.dir (dummy_ok i) t echo
  obtain ⟨c,eq,growth⟩ := far e edge
  rw [eq] at ret
  exact ⟨c,growth,ret⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
