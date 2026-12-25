/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Berth
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.SepGap
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Wind
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Clear
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NumberField WPrism

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

lemma clean : P.Clean X.code := (P.clean_X X.j).pow X.m

variable [IsGalois ℚ K]

open Module

lemma fee_U : StepCost P.uu X.lat (X.m * finrank ℚ K * P.μ) := by
  rw [mul_comm (X.m : ℝ), ← Nat.cast_mul]
  refine P.step_of_mult X.clean P.uu_val ?_
  rw [code,mult_comm,(P.X_U _).symm.mult_pow,mult_comm,P.mult_X_U,←pow_mul]

lemma fee_P : StepCost P.pp X.lat
    (X.m * finrank ℚ K * ((p.val:ℝ)^(-(X.j:ℤ)) * Real.log p.val)) := by
  rw [← P.e_mul, ←mul_assoc, mul_assoc (X.m:ℝ) _ (P.e X.j:ℝ),
    mul_comm (X.m:ℝ),←Nat.cast_mul,←Nat.cast_mul]
  refine P.step_of_mult X.clean P.pp_val ?_
  rw [code,mult_comm,(P.X_pi _).symm.mult_pow,mult_comm,P.mult_X_pi,←pow_mul]

lemma link_rack (i) : Linked X.lat (X.rack i) := by
  have h : Linked X.lat X.sep := P.linked_sep ..
  have g := ((X.fee_P.of_link h).pow X.m).1
  have k := P.ratio_clear X.j X.m
  have t := (g.sub le_rfl (P.pp_le _ _) (shift_mono _ (P.sep_ratio ..)) k).shift (P.pp ^ X.m)⁻¹
  rw [shift_inv,shift_inv] at t
  rw [rack]
  split
  · exact Linked.refl _
  split
  · exact h
  · exact h.trans t

lemma link (a) : Linked X.lat (X.berth a) :=
  (X.link_rack _).trans (((X.fee_P.of_link (X.link_rack _)).zpow _).1.symm)

end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {z} {K L M N : z.soil p}

lemma Link.symm (h : z.Link K L) : z.Link L K := by
  standardize with h; exact fun c => (h c).symm

lemma Link.trans (h : z.Link K L) (k : z.Link L M) : z.Link K M := by
  standardize with h k; exact fun c => (h c).trans (k c)

variable (z)

/-- Signed volume. -/
@[internal] def debt (K L : z.soil p) := z.vol K L - z.vol L K
@[internal] def delta (K L : z.soil p) (c) := z.density K L c - z.density L K c

lemma debt_eval (K L : z.soil p) : z.debt K L = heval (z.cloud p) (z.delta K L) :=
  (eval_subNative _ (f := z.density K L) (g := z.density L K) (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)).symm

lemma debt_eq (h : K ≤ L) : z.debt K L = z.vol K L := by rw [debt,z.vol_zero h,sub_zero]

lemma debt_nonneg (h : K ≤ L) : 0 ≤ z.debt K L := by rw [z.debt_eq h]; exact z.vol_nonneg ..

lemma debt_self (K : z.soil p) : z.debt K K = 0 := sub_self _

lemma delta_eq (h : K ≤ L) (c) : z.delta K L c = z.density K L c := by
  standardize with h; rw [Atlas.len,Atlas.len,c.P.len_zero (h c),zero_div,zero_div,sub_zero]


lemma debt_add (h : z.Link K L) (k : z.Link L M) :
    z.debt K L + z.debt L M = z.debt K M := by
  rw [debt_eval,debt_eval,debt_eval,←eval_addNative _ (f := z.delta K L) (g := z.delta L M)
    (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)]
  congr 1; funext c
  unfold delta density
  simp only [←sub_div,←add_div]
  congr 2
  standardize with h k
  exact c.P.gap_add (h c) (k c)

lemma debt_wind (u : z.Wind p) (K L) : z.debt (u ◃ K) (u ◃ L) = z.debt K L := by
  rw [debt, u.vol,u.vol]; rfl

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma gap_lanes (I : Type) [Finite I] (X Y : P.Lattice) :
    P.gap (lanes I X) (lanes I Y) = Nat.card I * P.gap X Y := by
  rw [gap,gap,P.len_lanes,P.len_lanes,mul_sub]

attribute [lane_reduce] gap_lanes

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma link_room (s a) : z.Link (z.plain (p := p) s) (z.berth s a) := by
  astd; intro c; simp only [lane_reduce]
  exact ((c.room s).link a).lanes _

lemma link_berth (s a b) : z.Link (z.berth (p := p) s a) (z.berth s b) :=
  (z.link_room s a).symm.trans (z.link_room s b)

lemma delta_gust (s a) (d : z.Pulse p) (c) :
    z.delta (z.gust d ◃ z.berth s a) (z.berth s a) c =
      c.height (d c) * z.runs (c.panes s) := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  rw [(((c.room s).fee_U.of_link ((c.room s).link a)).pow _).2]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp


lemma delta_ballast (s a e) (c : z.Cell p) :
    z.delta (z.ballast e ◃ z.berth s a) (z.berth s a) c =
      z.fare p e * z.runs (c.panes s) / c.pitch s := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  rw [(((c.room s).fee_P.of_link ((c.room s).link a)).zpow _).2,zpow_neg,
    Atlas.Chip.freq,rho]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma delta_sep (s) (c : z.Cell p) :
    z.delta (z.plain s) (z.berth s .sep) c =
      z.k.diff p / 2 * z.runs (c.panes s) ^ 2 / c.pitch s := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  have h : c.P.gap ((c.room s).rack 0) ((c.room s).rack 1) = _ := c.P.gap_sep _ _
  rw [h,zpow_neg,Atlas.Chip.freq,rho]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp
  norm_num

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open Classical

def altitude (s : Stamp) (c : A.Chip) : ℝ :=
  if c.Lit s then (c.freq s)⁻¹ else 0

lemma altitude_clip {s : Stamp} (e : s.b ≤ b) :
    s.toBand.mu - A.measure.eval (A.altitude s) ∈ Set.Icc 0 (2 * (A.g.err / s.a)) := by
  let f (i) := (rho p (A.g.lap s.toBand i) * (A.g.cell i).b)⁻¹
  have t : A.altitude s = (fun c => if A.Fog s.a s.b c then f c.i else 0) := by
    funext c; rw [altitude,Chip.fog_lit]
    split
    · rw [Chip.freq,Chip.slot_lap ‹_› e]
    · rfl
  rw [t,A.fog_sum s.toBand f]
  convert A.g.clip_mu (Chip.slim _ s) using 3
  rename_i i _
  dsimp [f]
  field_simp [(A.g.cell i).pos'.ne']

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def altitude (s : Slot) (c : z.Cell p) := ★[A := z.atlas p](A.altitude s c)

variable {s : Slot}

lemma altitude_mass (hs : z.Live s) :
    heval (z.cloud p) (z.altitude s) =ₐ[z.G.v] (s.a⁻¹ - s.b⁻¹) := by
  obtain ⟨l,r⟩ : let d := s.a⁻¹ - s.b⁻¹ - heval (z.cloud p) (z.altitude s)
                 0 ≤ d ∧ d ≤ 2*(z.dust p / s.a) := by
    have e : s.b ≤ z.bar := by trop
    astd with e
    exact a₀.altitude_clip e
  trop


lemma altitude_total (hp : z.Has p) (hs : z.Live s)
    {d : ℝˢ} (md : z.G.Mod d) (f : z.Cell p → ℝˢ) (hf : Native f)
    (on : ∀ c : z.Cell p, c.Lit s → f c =ₐ[z.G.v] d / c.pitch s)
    (off : ∀ c : z.Cell p, ¬ c.Lit s → f c =ₐ[z.G.v] 0) :
    heval (z.cloud p) f =ₐ[z.G.v] d * (s.a⁻¹ - s.b⁻¹) := by
  have := z.mod_cloud hp
  refine (fun (h : heval (z.cloud p) f =ₐ[z.G.v] _) => h.trans) ?_ ((z.altitude_mass (p := p) hs).mul_left md)
  rw [← eval_mulNative (f := z.altitude (p := p) s) (hf := by standardize; exact ⟨_,fun _ => rfl⟩)]
  apply eval_aeqNative _ (z.G.mod_mass (z.cloud p)) hf (by standardize; exact ⟨_,fun _ => rfl⟩)
  intro (c : z.Cell p) _
  by_cases h : c.Lit s
  · rw [show z.altitude s c = (c.pitch s)⁻¹ by astd with h; exact ite_eq_left h,
      ← div_eq_mul_inv]
    exact on c h
  · rw [show z.altitude s c = 0 by astd with h; exact ite_eq_right h, mul_zero]
    exact off c h


end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

omit [PrismAPI] in
lemma runs_zero : z.runs 0 = 0 := by standardize; simp

omit [PrismAPI] in
@[trop_trigger runs] lemma runs_slot (s : Slot) : z.runs (s.m z.n) =ₐ[z.G.v] s.t := by
  unfold runs
  rw [← ratioBill, ← hintCast_hnatCast]
  trop

omit [PrismAPI] in
@[trop_trigger hintCast] lemma cast_fullBill (s) (p) :
    (z.fullBill s p : ℝˢ) =
      ((z.sepBill s p : ℤˢ) : ℝˢ) + ((z.ratioBill s : ℤˢ) : ℝˢ) := by
  rw [fullBill,hintCast_add]

include hs

lemma density_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h)
    (a) (c : z.Cell p) (hc : c.Lit s) :
    z.density (z.gust d ◃ z.berth s a) (z.berth s a) c =ₐ[z.G.v] h * s.t := by
  rw [←z.delta_eq (z.gust_le ..),delta_gust,hc.panes]
  exact (b c).mul (z.runs_slot s) (by trop [b c]) (by trop)


include hp

lemma vol_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h) (a) :
    z.vol (z.gust d ◃ z.berth s a) (z.berth s a) =ₐ[z.G.v] h * s.mu := by
  rw [Slot.mu,show s.ell = hlog (s.b / s.a) by standardize; rfl,←mul_assoc]
  refine z.integrate_shade hp s.a_pos s.lt.le ?_ (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · exact s.b_le.trans (by rw [mul_comm]; gcongr <;> trop)
  · intro c hc; exact z.density_gust hs md b a c (Cell.fog_lit.mp hc)
  · intro c hc
    rw [←z.delta_eq (z.gust_le ..),delta_gust,
      Cell.panes_off (Cell.fog_lit.not.mp hc),runs_zero,mul_zero]
    trop

lemma debt_ballast {e} (md : z.G.Mod (z.load e)) (a) :
    z.debt (z.ballast e ◃ z.berth (p := p) s a) (z.berth s a) =ₐ[z.G.v] z.fare p e * s.nu := by
  rw [Slot.nu, ←mul_assoc,debt_eval]
  refine z.altitude_total hp hs (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_ballast,hc.panes,div_eq_mul_inv,div_eq_mul_inv]
    exact (((z.runs_slot s).mul_left (by trop)).mul_right (by trop [hc.pitch hs]))
  · intro c hc
    rw [delta_ballast,Cell.panes_off hc,runs_zero,mul_zero,zero_div]
    trop

lemma debt_sep :
    z.debt (z.plain (p := p) s) (z.berth s .sep) =ₐ[z.G.v]
      s.t * s.nu * z.k.diff p / 2 := by
  rw [show s.t * s.nu * z.k.diff p / 2 =
      (z.k.diff p / 2 * s.t ^ 2) * (s.a⁻¹ - s.b⁻¹) by rw [Slot.nu]; ring,debt_eval]
  refine z.altitude_total hp hs (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_sep,hc.panes,div_eq_mul_inv _ (Cell.pitch ..),
      div_eq_mul_inv _ (Cell.pitch ..),sq,sq]
    have h := z.runs_slot s
    exact (((h.mul h (by trop) (by trop)).mul_left (by trop)).mul_right (by trop [hc.pitch hs]))
  · intro c hc
    rw [delta_sep,Cell.panes_off hc,runs_zero]
    trop


end Params
end OAI.NumberTheory.RankCircuits.Square
