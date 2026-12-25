/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

lemma pair_eq_of_cut {X Y : Type*} [Flags X] [Flags Y] [ScoreTheory Y] {x : X} {y z : Y} {c : ℝ}
    (ht : pair (ind (⊤ : Obj Y)) z = total (Obj X) * c)
    (h : ∀ t, pair (ind (cut y t)) z = len (cut x t) * c) :
    pair y z = len x * c := by
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [layer, h, ht, tailLen, sub_mul, ite_mul, zero_mul]

section RotatesPair
variable {X : Type*} [Cone X] {x x' y y' : X}
  (hl : Rotates x x' y) (hl' : Rotates x x' y')
  (hr : Rotates y y' x) (hr' : Rotates y y' (cadd x x'))
include hl hl' hr hr'

lemma rotates_cadd : Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd hl, hr'.cycle.cycle, hl', hr.cycle.cycle]
  ring

lemma cadd_interchange : cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (rotates_cadd hl hl' hr hr').assoc, move_cadd hl, hr'.cycle.cycle.assoc]

lemma pair_cadd_cadd :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' + pair x y' + pair y x' := by
  rw [pair_comm, (rotates_cadd hl hl' hr hr').cycle,
    pair_comm x', pair_comm y', hl.swap.cycle, hr.cycle.cycle, pair_comm y x']
  ring

end RotatesPair

/-- Combine two cone-flat families whose cross pairings are linear. -/
lemma coneFlat_cadd {X : Type*} [Cone X] {S T : Set X}
    (hS : ConeFlat S) (hT : ConeFlat T)
    (hrot : ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T, Rotates x x' y)
    (hrot' : ∀ y ∈ T, ∀ y' ∈ T, ∀ x ∈ S, Rotates y y' x) :
    ∃ Z : Set X, MaxFlat Z ∧ S ⊆ Z ∧ T ⊆ Z := by
  let W := {z | ∃ x ∈ S, ∃ y ∈ T, cadd x y = z}
  suffices hw : ConeFlat W by
    obtain ⟨Z, hsub, hZ⟩ := hw.exists_max
    exact ⟨Z, hZ, fun x hx => hsub ⟨x, hx, 0, hT.zero_mem, cadd_zero _⟩,
      fun y hy => hsub ⟨0, hS.zero_mem, y, hy, zero_cadd _⟩⟩
  have hi {x x' y y'} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) (hy' : y' ∈ T) :=
    cadd_interchange (hrot _ hx _ hx' _ hy) (hrot _ hx _ hx' _ hy')
      (hrot' _ hy _ hy' _ hx) (hrot' _ hy _ hy' _ (hS.cadd_mem hx hx'))
  have hp {x x' y y'} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) (hy' : y' ∈ T) :=
    pair_cadd_cadd (hrot _ hx _ hx' _ hy) (hrot _ hx _ hx' _ hy')
      (hrot' _ hy _ hy' _ hx) (hrot' _ hy _ hy' _ (hS.cadd_mem hx hx'))
  constructor
  · exact ⟨0, hS.zero_mem, 0, hT.zero_mem, cadd_zero _⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩ t
    exact ⟨_, hS.dil_mem hx t, _, hT.dil_mem hy t, (dil_cadd ..).symm⟩
  · rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
    exact ⟨_, hS.cadd_mem hx hx', _, hT.cadd_mem hy hy', (hi hx hx' hy hy').symm⟩
  · rintro _ _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩ ⟨u, hu, v, hv, rfl⟩
    rw [hi hx hx' hy hy', hp (hS.cadd_mem hx hx') hu (hT.cadd_mem hy hy') hv,
      hp hx hu hy hv, hp hx' hu hy' hv, hS.linear hx hx' hu, hT.linear hy hy' hv,
      hrot _ hx _ hx' _ hv, hrot' _ hy _ hy' _ hu]
    ring

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y := by
  have ht (z : F L) : pair (ind (⊤ : Obj (F L))) z = total (Obj (F L)) * len z := by
    rw [ind_top, pair_comm, pair_anchor, one_mul,
      show total (Obj (F L)) = total L from rfl, S.total_eq, one_mul]
  refine pair_eq_of_cut (ht y) fun s => ?_
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_of_cut (ht _) fun t => by
    rw [pair_ind, len_ind, inf_comm, S.indep h (hx s) (hy t), mul_comm]

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd,
    add_mul]

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') :=
  cadd_interchange (S.rotates h hx hx' hy) (S.rotates h hx hx' hy')
    (S.rotates h.symm hy hy' hx) (S.rotates h.symm hy hy' (hx.cadd hx'))

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_cadd_cadd (S.rotates h hx hx' hy) (S.rotates h hx hx' hy')
      (S.rotates h.symm hy hy' hx) (S.rotates h.symm hy hy' (hx.cadd hx')),
    S.pair_eq h hx hy', S.pair_eq h.symm hy hx']

/-- Squared distances add if the two flags in the first block have the same mean.
No hypothesis on the means of the second block. -/
lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

/-- Combine two classical families supported on disjoint blocks. -/
lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  have sub {C : Set ℕ} {U : Set (F L)} (hU : ConeFlat U) :
      ConeFlat (U ∩ {x | S.On C x}) :=
    ⟨⟨hU.zero_mem, S.on_zero C⟩, fun hx t => ⟨hU.dil_mem hx.1 t, hx.2.dil t⟩,
      fun hx hy => ⟨hU.cadd_mem hx.1 hy.1, hx.2.cadd hy.2⟩,
      fun hx hy hz => hU.linear hx.1 hy.1 hz.1⟩
  obtain ⟨Z, hZ, hAZ, hBZ⟩ := coneFlat_cadd (sub (C := A) hX) (sub (C := B) hY)
    (fun _ hx _ hx' _ hy => S.rotates h hx.2 hx'.2 hy.2)
    (fun _ hy _ hy' _ hx => S.rotates h.symm hy.2 hy'.2 hx.2)
  exact ⟨Z, hZ, fun x fx hx => hAZ ⟨fx, hx⟩, fun y fy hy => hBZ ⟨fy, hy⟩⟩

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end OAI.NumberTheory.ShaFiniteness
