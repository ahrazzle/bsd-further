/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import OAI.NumberTheory.RankCircuits.Frost.Spin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
variable {L : Type}

local notation "ΣK" => Gal(K/ℚ)

abbrev Fork (K L : Type) [Field K] [NumberField K] := Gal(K/ℚ) → Matrix L L K

def Denomu (a : Fork K L) (d : ℕ) := 0 < d ∧ ∀ σ, Integral ((d : K) • a σ)

variable [Fintype L]

lemma exists_denomu (a : Fork K L) : ∃ d, Denomu a d := by
  obtain ⟨t,tn,h⟩ := exists_recast (fun i : ΣK × L × L => a i.1 i.2.1 i.2.2)
  let d := Ideal.absNorm (Ideal.span {t})
  obtain ⟨v,hv⟩ : t ∣ (d : 𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  refine ⟨d, Nat.pos_of_ne_zero ?_, ?_⟩
  · exact mt (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot).mp tn
  intro σ i j
  convert (show IsIntegral ℤ ((v * recast t (a σ i j) : 𝓞 K) : K) from
    (v * recast t (a σ i j)).property) using 1
  have hd : (d : K) = (t:K)*v := by exact_mod_cast hv
  change (d : K) * a σ i j = (v : K) * (recast t (a σ i j) : K)
  rw [show (recast t (a σ i j) : K) = (t : K)*a σ i j from h (σ,i,j),hd]
  ring

def twist (a : Fork K L) (d : ℕ) (σ : ΣK) (p : Rod K L × Rod K L) : Rod K L :=
  d • p.2 - Track.act ((d : K) • a σ) p.1

variable {a : Fork K L} {d : ℕ}

lemma twist_K (hd : Denomu a d) (σ : ΣK) (p) (i) :
    (twist a d σ p i : K) = d * maskMap a p σ i := by
  change ((d • p.2 i - _ : 𝓞 K) : K) =
    d * ((p.2 i : K) - (a σ).mulVec (fun j => p.1 j) i)
  have act := congrFun (Track.coe_act (hd.2 σ) p.1) i
  rw [Matrix.smul_mulVec] at act
  rw [mul_sub,nsmul_eq_mul]
  exact congrArg (fun t : K => (d:K)*(p.2 i:K) - t) act

variable {s : Stamp} {n : ℕ} {f : α → Rod K L × Rod K L}

lemma twist_tag [PrismAPI] [IsGalois ℚ K]
    (hd : Denomu a d) (x : Desk P α) :
    (dyeMask P n s a).check x f ↔
      ∀ σ i, x.Tagged (entry n s σ) (fun t => twist a d σ (f t) i) := by
  refine forall_congr' fun σ => forall_congr' fun i => ?_
  apply (hue P n s σ).pass_iff (d := (d : 𝓞 K))
  exact ⟨Nat.cast_ne_zero.mpr hd.1.ne', fun _ => twist_K hd _ _ _⟩

end OAI.NumberTheory.RankCircuits.Frost
