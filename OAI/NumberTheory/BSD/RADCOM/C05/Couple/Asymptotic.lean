/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Runs
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Optimize
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Spectral
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.RunsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Asymptotic coupled volume law

* Choose increasingly fine rounds.
* The limiting one-pair volume is a hinge: see `Profile`.
* Extend the diagonal formula to all positive widths by density.
* Convert to the required statement on padded volumes.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology Density
section

variable {k : Kinds}

private theorem coupled_zero
    (L : Slot k) (c : ℝ) {A : HMat ℕ} (ha : L.shape.Valid false A) (hz : L.shape.cap ∅ A = 0)
    : L.width.relDelta (A + c • L.pair) = 0 := by
  by_contra h
  obtain ⟨ε, he, hle⟩ :=
    (HMat.relDelta_pos L.nonneg (ha.rowLE.add (L.pairing.rowLE.smul c))).mp
      ((HMat.relDelta_nonneg ..).lt_of_ne (Ne.symm h))
  have side (d : Bool) := HMat.onSet_mono (k ⁻¹' {d}) hle
  have both := add_le_add (side false) (side true)
  simp only [HMat.onSet_smul, HMat.onSet_add, L.pairing.onSet_eq_zero, smul_zero, add_zero,
      ← smul_add, Slot.width, L.shape.width.add_onSet_bool, ha.width.add_onSet_bool]
    at both
  exact (ha.cap_empty_pos.mpr ⟨ε, he, both⟩).ne' hz

variable {T : Tower} [T.Laws] {C : Sheet} [Ambient C] {l : Ultrafilter ℕ}

/-- Convert slot density limit to volume limit, including at non-positive widths. -/
private theorem vol_limit
    (L : Slot k) (c : ℝ) (V : ℕ → Grid T C) (hv : ∀ n, (V n).Runs L)
    (hd : ∀ S,
      L.Same S
        → Tendsto
          (fun n => (V n).dens S)
          (l : Filter ℕ) (𝓝 (S.width.relDelta (S.width + c • S.pair))))
    {A : HMat ℕ} (ha : L.shape.Valid false A)
    : Tendsto
      (fun n => (V n).vol L.shape ∅ A / (V n).massAt L)
      (l : Filter ℕ) (𝓝 (L.width.relDelta (A + c • L.pair))) := by
  rcases (L.shape.face_empty.cap_nonneg A).eq_or_lt with hz | hp
  · simp only [(hv _).toSound.vol_eq_zero L.shape.face_empty ha hz.symm, zero_div,
      coupled_zero L c ha hz.symm]
    exact tendsto_const_nhds
  obtain ⟨S, h, rfl⟩ := Slot.exists_change ha hp
  rw [h.pair]
  have he
      : L.width.relDelta (S.width + c • S.pair)
        = L.width.relDelta S.width * S.width.relDelta (S.width + c • S.pair) :=
    h.shape.relDelta _
  rw [he]
  refine ((hd S h).const_mul _).congr' (.of_forall ?_)
  intro n
  rw [(hv n).dens_ratio_change (hv n).ind h, Grid.ratio, Shape.cap_empty]
  rw [← div_div]
  exact mul_div_cancel₀ _ h.relDelta_pos.ne'

end

public theorem coupledLimit [Sheet.UPTheory]
    {T : Tower} [T.Laws] {C : Sheet} [Ambient C] {Y : World T C} [Y.Good]
    {p : Pairs} (hp : p.Valid Y.k Y.pool)
    {col : Color} (hc : ∀ i ∈ Y.pool, Y.k i = true → color i = col)
    (hz : GridOutput Y.k p Y.toPadGrid) {b : ℕ} (hb : 2 ≤ b)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    : ∃ V r c,
      Padded.CoupledLimit (T := T) V Y.k p b ⟨fun s => (Y.grid s).wall ∅, fun s t => Y.mul s t ∅ ∅⟩
        U r c := by
  have hy : Y.toPadGrid.Trailing Y.k p.pad := ⟨World.tail _ _ hp.pad_sub, hp.pad_kind⟩
  obtain ⟨r, hr⟩ := exists_refine hu
  obtain ⟨M, η, hη, get⟩ := finiteWitness hp hc hy hz hb
  choose W h hw prof flat bound away diag using fun n => get (r n)
  obtain ⟨κ, hκ, lim⟩ := tendsto_hinge hr prof flat M bound
  have κpos : 0 < κ := by
    by_contra! he
    obtain rfl : κ = 0 := he.antisymm hκ
    have := le_of_tendsto (lim 1 one_pos) (.of_forall away)
    norm_num at this
    linarith only [this, hη]
  choose V laws rk using fun n => collapse hp (hw n)
  refine ⟨V, fun n => ((W n).ground.massAt (p.run Y.k 0 b))⁻¹, Real.sqrt κ, laws,
    Real.sqrt_pos.mpr κpos, fun n => inv_pos.mpr (hw n).pos, ?_⟩
  intro s A hs hA
  simp only [rk, ← div_eq_inv_mul]
  let R := Slot.bare (Y.k.coord s)
  let L := p.run Y.k 0 b + R
  have shape : L.shape = Y.k.coord (p.axes b ∪ s) := by
    rw [Slot.shape_add, hp.run_shape, Slot.shape_bare,
      Y.k.coord_union ((hp.disjoint_axes_pad _).mono_right hs)]
  have pair : L.pair = p.form b := by rw [Slot.pair_add, hp.run_pair, Slot.pair_bare, add_zero]
  have width : L.width = HMat.diagId (p.axes b ∪ s) := congrArg Shape.I shape
  let G n := (W n).grid s
  have hv n : (G n).Runs L := (hw n).level hs
  have mass n : (G n).massAt L = (W n).ground.massAt (p.run Y.k 0 b) := (hw n).mass_level hs
  rw [← shape, ← HMat.relDelta_diagId, ← width, ← pair]
  simp_rw [← mass]
  refine vol_limit L _ G hv ?_ (shape.symm ▸ hA.coord)
  intro S he
  simp_rw [← Grid.response_zero]
  change Tendsto _ _ (𝓝 (pred (Real.sqrt κ) S))
  refine Density.extend (thick hp b) (Slot.pair_bare _) he
    (fun n => Grid.responses (G n) Y.k) hv ?_
  rintro _ hm ⟨a, t, ht, rfl⟩
  have ind := (hp.run_independent b).congr hm
  rw [pred_sum _ _ _ ind,
    Finset.prod_congr rfl
      (g := fun i => max ((t i : ℝ) - κ) 0 / t i)
      (fun i hi => by rw [atom_pred _ _ (ht i) (ind.of_mem hi), Real.sq_sqrt hκ])]
  have ha := hm.trans (Slot.Same.sum fun i _ => (a i).same (t i) 1)
  refine (tendsto_congr' (Eventually.of_forall fun n =>
    ((hw n).change hm).toSound.padding hs)).mpr ?_
  have prod := tendsto_finsetProd Finset.univ (fun i _ => lim (t i) (ht i))
  have eps := hr.err.const_mul (b : ℝ)
  rw [mul_zero] at eps
  have tests : ∀ᶠ n in (U : Filter ℕ), ∀ i, t i ∈ (r n).tests :=
    eventually_all.mpr (fun i => hr.tests (ht i))
  have sandwich := tests.mono (fun n hnt => abs_sub_le_iff.mp (diag n a ha t hnt))
  have lo := prod.sub eps
  have hi := prod.add eps
  rw [sub_zero] at lo
  rw [add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (sandwich.mono fun _ h => sub_le_comm.mp h.2)
    (sandwich.mono fun _ h => sub_le_iff_le_add'.mp h.1)

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
