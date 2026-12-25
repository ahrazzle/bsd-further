/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Masks
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation

/-!
# Phase projector laws under specialization

`(hF.local hp hd).masks B w` for a valid phase; see `Valid.local`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}

attribute [wt] src_loc tgt_loc

/-- Laws of local masks. -/
structure Local (F : PhaseRF W P G) (p : Nat.Primes) (d : ℝ) : Prop where
  masks (B w) :
    Masks ((W.place p).red d (F.fam.S B w)) (F.loc p d B w)
  ker_spec (B w) {m} (hm : MeasurableSet m) :
    (F.loc p d B w m).ker = (W.place p).spec d (F.fam.S B w) (F.proj B w m).ker
  strip (B w) : F.loc p d B w B.strip = ((W.place p).red d (F.fam.S B w)).id
  len_eval [EvalTheory] (ω : (W.place p).Ev) (B w) {m} (hm : MeasurableSet m) :
    ω.len.arr (F.loc p d B w m) = d * len (F.proj B w m)
  res (B A w) {m} (hm : MeasurableSet m) :
    F.loc p d A w m ⊚ (W.place p).redArr d (F.fam.res B A w) =
      (W.place p).redArr d (F.fam.res B A w) ⊚ F.loc p d B w m
  down {k} (hk : 0 ≤ k) (hkd : k ≤ d) (B w) {m} (hm : MeasurableSet m) :
    F.loc p k B w m ⊚ (W.place p).down d k (F.fam.S B w) =
      (W.place p).down d k (F.fam.S B w) ⊚ F.loc p d B w m
  hom {F' : PhaseRF W P G} (hF' : F'.Valid)
      {f} (hf : F.IsHom F' f) (B w) {m} (hm : MeasurableSet m) :
    F'.loc p d B w m ⊚ (W.place p).redArr d (f (.slot B w)) =
      (W.place p).redArr d (f (.slot B w)) ⊚ F.loc p d B w m

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
