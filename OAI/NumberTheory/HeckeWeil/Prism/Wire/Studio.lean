/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Deal
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire

open SaleProof
open T Filter OAI.NumberTheory.Transcendence.Tensor Real

/-- Parameters for comparing a wire endpoint against the origin over `ℚ` at unit scale. -/
structure Studio (R : Type) where
  /-- Target displacement. -/
  a : Plane

namespace Studio

variable {R : Type}
variable (v : Studio R)

/-- Two-point wire destination: `x` on the first branch, `0` on the second. -/
def dest (x : Plane) (i : Bool) : Plane := if i then 0 else x

/-- Cloud position. -/
def posn (x : Plane) (i : Bool) : Site := cloud 1 (dest x i)

/-- Common cloud. -/
def C : Finset Site := {0, cloud 1 v.a}

lemma zero : 0 ∈ v.C := by simp [C]

/-- Endpoint is either the target or the origin. -/
def Covers (x : Plane) := x = v.a ∨ x = 0

lemma posn_mem {x : Plane} (hx : v.Covers x) (i : Bool) : posn x i ∈ v.C := by
  cases i <;> rcases hx with rfl | rfl <;> simp [posn, dest, C, cloud]

lemma home : v.Covers 0 := Or.inr rfl

lemma self : v.Covers v.a := Or.inl rfl

/-- Cloud with hub. -/
def grid (J : ℝ) := insert (hub J) v.C

lemma hub_grid (J : ℝ) : hub J ∈ v.grid J := Finset.mem_insert_self ..

lemma grid_mono (J : ℝ) : v.C ⊆ v.grid J := Finset.subset_insert ..

lemma zero_grid (J : ℝ) : 0 ∈ v.grid J := v.grid_mono J v.zero

/-- Cloud width. -/
def W : ℝ := width v.C

/-- Grid width. -/
def w (J : ℝ) : ℝ := width (v.grid J)

lemma W_eq : v.W = ‖v.a‖ := by simp [W, C, width_pair, cloud]

variable [Fintype R]

/-- Branch generator. -/
@[reducible]
def strand (x : Plane) (i : Bool) := Gen.wire ℚ R (dest x i)

/-- Switch generator. -/
@[reducible]
def dial (x : Plane) : Gen ℚ R := Gen.concat ∅ (strand x)

lemma full (x : Plane) : (dial (R := R) x).Full :=
  Gen.full_concat (strand x) (i := false) (Gen.full_wire ℚ R (dest x false)) _

/-- Encode branch and wire indices. -/
def flashIx (x : Plane) (p : Bool × R) : R × (dial (R := R) x).X := ⟨p.2, p.1, p.2⟩

lemma flash_inj (x : Plane) : Function.Injective (flashIx (R := R) x) :=
  Function.LeftInverse.injective (g := fun p => (p.2.1, p.1)) (fun _ => rfl)

/-- Flash (dial stub trimmed to support). -/
@[reducible]
def flash (x : Plane) (J : ℝ) : Feat ℚ :=
  (stub 1 (dial (R := R) x) J).comap (flashIx (R := R) x) (flash_inj (R := R) x)

lemma flash_val (x : Plane) (J : ℝ) (p : Bool × R) : (flash x J).val p = 1 := by
  classical
  exact Matrix.one_apply_eq p.2

lemma flash_score (x : Plane) (J : ℝ) (p : Bool × R) : (flash x J).s p = 0 := by
  change 0 + (0 : ℝ) = _
  simp

lemma flash_branch {x : Plane} {J : ℝ} : (flash (R := R) x J).v.Has 0 (Prod.fst : Bool × R → Bool) := by
  intro p q h
  have hz : cloud (1 : ℝ) 0 = 0 := by simp [cloud]
  exact ((h.2 0 hz) (.inl rfl)).choose.symm

lemma flash_same {x : Plane} {J : ℝ} {a : Site} {i : Bool} {z y : R} :
    (flash x J).v.rel a (i, z) (i, y) ↔
    ((a = hub J → z = y) ∧ (a = posn x i → z = y)) := by
  refine and_congr Iff.rfl ⟨fun h e => ?_, fun h b eb => ?_⟩
  · exact (Gen.rel_sumView ..).mp (h (dest x i) e.symm) rfl
  · exact (Gen.rel_sumView ..).mpr fun ex => h (eb.symm.trans (congrArg _ ex))

lemma flash_away {x : Plane} {J : ℝ} {a : Site} (ne : a ≠ 0) (away : ∀ i, a ≠ posn x i)
    (p q : Bool × R) :
    (flash (R := R) x J).v.rel a p q ↔ (a = hub J → p.2 = q.2) := by
  refine and_iff_left ?_
  rintro b eb (z | t | t)
  · subst b; exact (ne (eb.symm.trans (by simp [cloud]))).elim
  · simp at t
  · obtain ⟨i, z, y, h⟩ := Set.mem_iUnion.mp t
    exact (h (fun e => (away i (eb.symm.trans (congrArg _ e))).elim)).elim

lemma flash_local {x : Plane} (hx : v.Covers x) (J : ℝ) :
    (flash (R := R) x J).Local (v.grid J) := by
  refine (Feature.local_iff ..).mpr fun a ha p q =>
    (flash_away (R := R) (a := a) (x := x) (fun h => ha (h.symm ▸ v.zero_grid J))
      (fun i h => ha (h.symm ▸ v.grid_mono J (v.posn_mem hx i))) p q).mpr
      (fun h => (ha (h.symm ▸ v.hub_grid J)).elim)

lemma flash_home (J : ℝ) (a : Site) (i j : Bool) (z y : R) :
    (flash 0 J).v.rel a (i, z) (j, y) ↔
    ((a = 0 → i = j) ∧ (a ∈ ({0, hub J} : Finset Site) → z = y)) := by
  have p (b) : posn 0 b = 0 := by cases b <;> simp [posn, dest, cloud]
  rcases eq_or_ne a 0 with rfl | ne
  · by_cases h : i = j
    · subst j; rw [flash_same, p]; simp; tauto
    · exact iff_of_false (fun e => h (flash_branch e)) (fun e => h (e.1 rfl))
  · rw [flash_away ne (fun b => by rw [p]; exact ne)]; simp [ne]

variable (P : Price Site (Tariff.cold ℚ))
variable [Nonempty R]

lemma sale_flash (x : Plane) (J : ℝ) :
    sale P (flash (R := R) x J) = (P.hubReal 1 (dial (R := R) x) J : ℝ) := by
  classical
  rw [← sale_stub P _ (full x)]
  refine sale_match P id (flashIx x)
    ⟨fun _ _ _ => Iff.rfl, fun p _ => ⟨p, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
  rintro ⟨z, i, (y : R)⟩ h
  change (1 : Matrix R R ℚ) z y ≠ 0 at h
  obtain rfl : z = y := by
    by_contra e; exact h (Matrix.one_apply_ne e)
  exact ⟨(i, z), rfl⟩

lemma baseline : P.vol 1 (dial (R := R) 0) = 0 := by
  let F := Feature.atom (0 : Site) (fun _ : Bool => (0 : ℝ)) (fun _ => (1 : ℚ))
  have f : sale P F = (0 : ℝ) := by
    have : Finite F.X := inferInstanceAs (Finite Bool)
    rw [sale_finite, Feature.score]
    change costEmb (P.score (.atom 0 Bool) 0 (fun _ => (1 : ℚ))) = _
    have h : (Tariff.cold ℚ).Fs 0 (fun _ : Bool => (1 : ℚ)) = 1 := by
      simp [Tariff.Fs, Tariff.magnitude, Tariff.cold]
    rw [Price.score_atom, h, Tariff.charge_one]
    rfl
  refine tendsto_nhds_unique_of_eventuallyEq
    (hub_limit P 1 (full 0)) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
  let u : Finset Site := {0, hub J}
  have w : width u = J := by
    rw [width_pair, dist_zero_left]
    simp [hub, hJ.le]
  let G := ghz ℚ (show u.Nonempty from Finset.insert_nonempty ..) (fun _ : R => 0)
  have g : sale P G = ((J * log (Nat.card R) : ℝ) : EReal) := by
    rw [ghz_hasSum P _ (w.symm ▸ hJ) (hasSum_fintype _), w]
    simp [Nat.card_eq_fintype_card]
  rw [sub_eq_iff_eq_add, ← EReal.coe_eq_coe_iff, ← sale_flash,
    EReal.coe_add, ← f, ← g, ← sale_mul]
  refine sale_congr P id Function.surjective_id (fun _ _ _ => flash_home ..) ?_ ?_
  · exact fun i => (flash_score ..).trans (add_zero _).symm
  · exact fun i => (flash_val ..).trans (one_mul _).symm

end Studio

end OAI.NumberTheory.HeckeWeil.Prism.Wire
