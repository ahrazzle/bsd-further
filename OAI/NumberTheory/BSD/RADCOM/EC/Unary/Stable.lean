/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank

/-! Stable evaluating sets. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Function

private lemma exists_reps {G ι : Type} [AddCommGroup G] [Infinite G]
    [Fintype ι] (K : AddSubgroup G) [Finite K] :
    ∃ x : ι → G, Injective (fun i : ι × K => x i.1 + i.2.val) := by
  let e : (G ⧸ K) × K ≃ G := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm
  have : Infinite (G ⧸ K) :=
    not_finite_iff_infinite.mp fun _ =>
      (not_finite_iff_infinite.mpr ‹Infinite G›) (Finite.of_equiv _ e)
  let f : ι ↪ (G ⧸ K) := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding _)
  choose x hx using (fun i => QuotientAddGroup.mk'_surjective K (f i))
  have hm (a : K) : QuotientAddGroup.mk' K a.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr a.property
  refine ⟨x, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change x i + a.val = x j + b.val at h
  have e := congrArg (QuotientAddGroup.mk' K) h
  rw [map_add,map_add,hx,hx,hm,hm] at e
  obtain rfl := f.injective (add_right_cancel e)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
variable {L : Line (E.X F)} {d : ℤ} {a : E.Point F}

namespace AG.Line.HasDiv

public theorem exists_eval_bijective (h : L.HasDiv d a) (hd : 0 < d)
    (K : AddSubgroup (E.Point F)) (ι : Type) (hι : (Nat.card ι : ℤ) * Nat.card K = d) :
    ∃ x : ι → E.Point F,
      Injective (fun i : ι × K => x i.1 + i.2.val) ∧ Bijective (fun s : L.sects => fun i : ι × K =>
        s.val (R := .of F F) (x i.1 + i.2.val).toProj) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
  have : Finite ι := Nat.finite_of_card_ne_zero (by intro e; simp [e] at hι; omega)
  have := E.infinite_point F
  let := Fintype.ofFinite K
  let := Fintype.ofFinite ι
  have hc : (Fintype.card (ι × K) : ℤ) = d := by simpa [Nat.card_eq_fintype_card] using hι
  obtain ⟨x, hi⟩ := exists_reps (ι := ι) K
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨t, ht⟩ := E.zsmul_surjective_algClosed F hd.ne' (b - ∑ i : ι × K, (x i.1 + i.2.val))
  have hi' : Injective (fun i : ι × K => t + x i.1 + i.2.val) := by
    simp_rw [add_assoc]
    exact fun _ _ e => hi (add_left_cancel e)
  refine ⟨fun i => t + x i, hi', h.eval_bijective _ hi' hc.symm ?_⟩
  simp_rw [add_assoc]
  beta_reduce at ht
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul, hc, ht,
    sub_add_cancel]

public lemma stable_eval
    (h : L.HasDiv d a) (hd : 0 < d) (K : AddSubgroup (E.Point F)) (hdv : (Nat.card K : ℤ) ∣ d) :
    ∃ S : Finset (E.Point F),
      (S.card : ℤ) = d ∧ (∀ x ∈ S, ∀ y ∈ K, x + y ∈ S) ∧
      Bijective (fun s : L.sects => fun x : S => s.val (R := .of F F) x.val.toProj) := by
  classical
  obtain ⟨m, e⟩ := hdv
  have hm : 0 < m := pos_of_mul_pos_right (by rwa [← e]) (Int.natCast_nonneg (Nat.card K))
  have : Finite K := Nat.finite_of_card_ne_zero (by intro eq; rw [eq] at e; simp at e; omega)
  let := Fintype.ofFinite K
  let ι := Fin m.toNat
  have c : (Nat.card ι : ℤ) * Nat.card K = d := by
    rw [Nat.card_fin, Int.toNat_of_nonneg hm.le, mul_comm, ← e]
  obtain ⟨x, hi, hb⟩ := h.exists_eval_bijective hd K ι c
  let f : ι × K ↪ E.Point F := ⟨_, hi⟩
  let S := Finset.univ.map f
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa [S, Nat.card_eq_fintype_card] using c
  · rintro _ hs y hy
    obtain ⟨⟨i,a⟩, _, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_map.mpr ⟨(i,a+⟨y,hy⟩), Finset.mem_univ _, (add_assoc ..).symm⟩
  · let g : ι × K → S := fun i => ⟨f i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hg : Bijective g := by
      refine ⟨fun _ _ heq => f.injective (congrArg Subtype.val heq), ?_⟩
      rintro ⟨_,hs⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      exact ⟨i,rfl⟩
    have hg' : Bijective (fun v : S → F => v ∘ g) := hg.comp_right
    exact (hg'.of_comp_iff' _).mp hb

end AG.Line.HasDiv

end OAI.NumberTheory.BSD.RADCOM
