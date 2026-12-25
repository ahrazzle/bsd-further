/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Family
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits XCfg DeskTheory DeskTheory.Proof XKit
open Flow (Packet)
open ANG Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : XCfg.Costs S K}
variable {I : Type} [Fintype I]

lemma price_proj {Ω α : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {x : ∀ i, XReel C (Ω i) (α i)} (hx : ∀ i, (x i).Roll) (i : I)
    {T : XCfg S K (α i)} (hT : T.Good) :
    (XReel.pi x).price .cold (pull (proj i) T) = (x i).price .cold T := by
  classical
  let u : ∀ j, XCfg S K (α j) := Function.update (fun _ => 0) i T
  have at_i : u i = T := Function.update_self ..
  have off (j) (h : j ≠ i) : u j = 0 := Function.update_of_ne h ..
  have good (j) : (u j).Good := by
    obtain rfl|h := eq_or_ne j i
    · rwa [at_i]
    · rw [off j h]; exact good_zero
  have h := XReel.price_pi hx .cold good
  rw [Fintype.sum_eq_single i (by intro j t; rw [off j t,map_zero]),
      Fintype.sum_eq_single i (by intro j t; rw [off j t,(hx j).cold_zero]), at_i] at h
  exact h

lemma rig_price_proj {k : XKit C} (c : Flow.Ctx k.flow) (i : c.I)
    {T : XCfg S K (c.desk i).1} (hT : T.Good) :
    (rig c 0).price .cold (pull (c.sym i) T) = (item c i).reel.price .cold T := by
  have hx := fun j => (item c j).ready.roll
  rw [← price_proj hx i hT,
    ← (rig_zero_iso c).price (XReel.Roll.pi hx) _ ((good_pull _).mpr hT),
    pull_pull]
  rfl

lemma together_solo {A : I → Type} {k : XKit C} (x : ∀ i, Packet k.flow (A i))
    {ι : Type} [Fintype ι] (a : Chart S ι) (i : I)
    {B : Type} (f : (x i).desk.1 → B) (p) :
    solo (XKit.st (together x).desk.2) a (fun z => f (z i)) p =
      solo (XKit.st (x i).desk.2) a f p := by
  have h := rig_price_proj (company x) i (T := ANG.tap a f p) good_record
  rw [ANG.tap,pull_record] at h
  exact h

variable {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : XReel C Ω α} {y : XReel C Ω' β}

lemma left_cold (hx : x.Roll) (hy : y.Roll) {T} (hT : T.Good) :
    (x.prod y).price .cold (pull Prod.fst T) = x.price .cold T := by
  rw [hx.left_price hy _ hT,hy.cold_zero,add_zero]

lemma flight_cold (hx : x.Ready) {f : α → β} (hf : Function.Surjective f)
    {T} (hT : T.Good) {U} (hU : U.Good) :
    (x.flight f T).price .cold U ≤ x.price .cold (pull f U) := by
  have r := hx.flight hf hT
  have h := (XReel.flight_scripted x f hT).cold hx.toStock r.toStock hx.toStock
    ((good_pull Prod.fst).mpr hU)
  rw [left_cold r.roll hx.roll hU,pull_pull] at h
  rw [← left_cold hx.roll hx.roll ((good_pull f).mpr hU),pull_pull]
  exact h

lemma output_cold (hx : x.Ready) (hy : y.Ready)
    {A : Type} {f : α → A} (hf : Function.Surjective f)
    {n : ℕ} {T} (hT : T.Good) {U : XCfg S K A} (hU : U.Good) (i : Fin n) :
    (x.output f n y T).price .cold (pull (proj i) U) ≤ x.price .cold (pull f U) := by
  have l := left_cold (hx.copies n).roll hy.roll
    ((good_pull (proj i)).mpr ((good_pull f).mpr hU))
  have p := price_proj (fun _ : Fin n => hx.roll) i ((good_pull f).mpr hU)
  apply le_trans (flight_cold ((hx.copies n).prod hy) (hy.senders_onto hf) hT
    ((good_pull (proj i)).mpr hU))
  have eq := l.trans p
  rw [pull_pull, pull_pull] at eq
  rw [pull_pull]
  exact eq.le
