/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Basic bridge API

Multiplicativity and injectivity both ways, base-point freeness,
`T.levelEquiv`. Also see `Bridge` fields for ordinary pullback and renaming.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower

open AG

variable {T : Tower} {D : ℕ} {W V : HMat ℕ} {s t : T.X.Fn} {a b : T.A}

section

variable [T.CoreBridge]

lemma levelLine_strict (h : (D ^ 2 • W).Standard True color) :
    T.Strict (T.levelLine D W) := ⟨_,T.levelLine_strictWidth h⟩

lemma levelLine_neg (h : (D ^ 2 • W).Standard True color) :
    T.levelLine D (-W) = -T.levelLine D W := by
  have h' : (D ^ 2 • -W).Standard True color := by rw [smul_neg]; exact h.neg
  rw [eq_neg_iff_add_eq_zero, ← T.levelLine_add h' h, neg_add_cancel, T.levelLine_zero]

lemma levelLine_sub (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color) :
    T.levelLine D (W - V) = T.levelLine D W - T.levelLine D V := by
  rw [sub_eq_add_neg, sub_eq_add_neg, T.levelLine_add hW, T.levelLine_neg hV]
  rw [smul_neg]; exact hV.neg

lemma levelLine_nsmul (h : (D ^ 2 • W).Standard True color) (n : ℕ) :
    T.levelLine D (n • W) = n • T.levelLine D W := by
  induction n with
  | zero => rw [zero_smul, zero_smul, T.levelLine_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, T.levelLine_add _ h, ih]
    rw [smul_comm]; exact h.nsmul n

lemma one_levelLine (D : ℕ) : 1 ∈ (T.levelLine D 0).sects := by
  rw [T.levelLine_zero]; exact Line.one_mem

lemma mul_levelLine (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    s * t ∈ (T.levelLine D (W + V)).sects := by
  rw [T.levelLine_add hW hV]
  exact Line.mul_mem hs ht

lemma ofLevel_mem (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) (s : T.X.Fn) :
    T.ofLevel D W s ∈ T.level D W :=
  CoreBridge.ofSection_level_mem hD hW s

lemma levelSection_ofLevel (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) :
    T.levelSection D W (T.ofLevel D W s) = s :=
  CoreBridge.levelSection_ofSection hD hW hs

lemma ofLevel_levelSection (ha : a ∈ T.level D W) :
    T.ofLevel D W (T.levelSection D W a) = a :=
  CoreBridge.ofSection_levelSection ha

lemma ofLevel_one (hD : 0 < D) : T.ofLevel D 0 1 = 1 := by
  rw [ofLevel, T.levelLine_zero, T.ofSection_one hD]

lemma ofLevel_mul (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.ofLevel D (W + V) (s * t) = T.ofLevel D W s * T.ofLevel D V t := by
  rw [ofLevel, T.levelLine_add hW hV]
  exact T.ofSection_mul hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma ofLevel_bpf (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.Bpf (T.ofLevel D W s) (T.ofLevel D V t) ↔ AG.Bpf s t :=
  T.ofSection_bpf hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma levelSection_one (hD : 0 < D) : T.levelSection D 0 1 = 1 := by
  nth_rw 1 [← T.ofLevel_one hD]
  exact T.levelSection_ofLevel hD (by rw [smul_zero]; exact .zero) (T.one_levelLine D)

lemma levelSection_inj : Set.InjOn (T.levelSection D W) (T.level D W) := by
  intro a ha b hb e
  exact (T.ofLevel_levelSection ha).symm.trans
    ((congrArg (T.ofLevel D W) e).trans (T.ofLevel_levelSection hb))

lemma ofLevel_eq_iff (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ha : a ∈ T.level D W) :
    T.ofLevel D W s = a ↔ s = T.levelSection D W a := by
  constructor
  · rintro rfl
    exact (T.levelSection_ofLevel hD hW hs).symm
  · rintro rfl
    exact T.ofLevel_levelSection ha

def levelEquiv (T : Tower) [T.CoreBridge] (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    : T.level D W ≃ₗ[KB] (T.levelLine D W).sects where
  toFun a := ⟨T.levelSection D W a, T.levelSection_mem _ _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun s := ⟨T.ofLevel D W s, T.ofLevel_mem hD hW s⟩
  left_inv a := Subtype.ext (T.ofLevel_levelSection a.property)
  right_inv s := Subtype.ext (T.levelSection_ofLevel hD hW s.property)

variable [T.Levels]

lemma levelSection_mul (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    T.levelSection D (W + V) (a*b) = T.levelSection D W a * T.levelSection D V b := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain rfl | hb0 := eq_or_ne b 0
  · simp
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  obtain ⟨-,hV⟩ := T.level_standard hb hb0
  have hs := T.levelSection_mem D W a
  have ht := T.levelSection_mem D V b
  apply Eq.symm
  apply (T.ofLevel_eq_iff hD (by rw [smul_add]; exact hW.add hV)
    (T.mul_levelLine hW hV hs ht) (T.mul_level ha hb)).mp
  rw [T.ofLevel_mul hD hW hV hs ht, T.ofLevel_levelSection ha, T.ofLevel_levelSection hb]

private lemma levelSection_bpf_aux {D'} (e : D' = max D 1)
    (ha : a ∈ T.level D W) :
    ∃ V, (D' ^ 2 • V).Standard True color ∧
      T.levelSection D W a ∈ (T.levelLine D' V).sects ∧
      T.ofLevel D' V (T.levelSection D W a) = a := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0, by rw [smul_zero]; exact .zero, by simp⟩
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  rw [e, max_eq_left hD]
  exact ⟨W,hW,T.levelSection_mem D W a,T.ofLevel_levelSection ha⟩

lemma levelSection_bpf (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    AG.Bpf (T.levelSection D W a) (T.levelSection D V b) ↔ T.Bpf a b := by
  obtain ⟨W',hW,hs,es⟩ := levelSection_bpf_aux rfl ha
  obtain ⟨V',hV,ht,et⟩ := levelSection_bpf_aux rfl hb
  rw [← T.ofLevel_bpf (by omega) hW hV hs ht, es, et]

end

variable [T.Bridge]

end OAI.NumberTheory.BSD.RADCOM.Tower
