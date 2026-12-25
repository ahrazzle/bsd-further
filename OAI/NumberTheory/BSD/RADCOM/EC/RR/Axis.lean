/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Coh
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Split
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofDeck
import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher

/-!
# Axial divisor steps in width RR

We specialize Euler characteristic divisor rule and pullback injectivity
for finite powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

lemma nonzero_double (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    ∃ b : pt F ⟶ E.X F, (2 : ℕ) • b ≠ 0 := by
  have := E.infinite_point F
  obtain ⟨x, hx⟩ := exists_ne (0 : E.Point F)
  obtain ⟨y, rfl⟩ := E.nsmul_surjective_algClosed F (n := 2) (by decide) x
  exact ⟨E.points F y, by rwa [← map_nsmul, Ne, EmbeddingLike.map_eq_zero_iff]⟩

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Curve.projective_powX
    (E : Curve) (A : Type) [CommRing A] {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective :=
  inferInstance

-- powX abbrev, avoid instance; use letI locally.
variable {ι : Type} (E : Curve) {F : Type} [Field F] (c : ι → Color)

abbrev coord (j : ι) : Curve := (c j).curve E
abbrev tailColor (j : ι) : {i // i ≠ j} → Color := fun i => c i

/-- Insert a constant in one coordinate. -/
def insertAxis (j : ι) (b : pt F ⟶ (coord E c j).X F) : E.powX F (tailColor c j) ⟶ E.powX F c :=
  piInsert (fun i => (coord E c i).X F) j (toPt _ ≫ b)

lemma insertAxis_self (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    insertAxis E c j b ≫ E.axis F c j = toPt _ ≫ b :=
  Hom.ext _ _ fun x => piInsert_same (fun i => (coord E c i).X F) j (toPt _ ≫ b) x

lemma insertAxis_ne (j : ι) (b : pt F ⟶ (coord E c j).X F) {i} (hi : i ≠ j) :
    insertAxis E c j b ≫ E.axis F c i = E.axis F (tailColor c j) ⟨i,hi⟩ :=
  Hom.ext _ _ fun x => piInsert_ne (fun i => (coord E c i).X F) j (toPt _ ≫ b) x hi

variable [E.Smooth F]

/-- Line of an axial divisor x_j = b. -/
def wall (j : ι) (b : pt F ⟶ (coord E c j).X F) : Line (E.powX F c) :=
  ((coord E c j).theta F).pull (E.axis F c j - toPt _ ≫ b)

lemma wall_zero (j : ι) : wall (F := F) E c j 0 = E.axisLine F c j := by
  rw [wall, Hom.comp_zero, sub_zero]; rfl

variable [Finite ι] {E c}

/-- Divisor Euler rule specialized. -/
lemma euler_axis (L : Line (E.powX F c)) (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    L.euler = (L - wall E c j b).euler + (L.pull (insertAxis E c j b)).euler := by
  have := E.projective_powX F c
  have := E.projective_powX F (tailColor c j)
  let X := fun i => (coord E c i).X F
  let t : piRest X j ⟶ X j := toPt _ ≫ b
  let s : (E.powX F c).Fn := (piDiff X j t).comap ((coord E c j).sz F)
  have hs : s ∈ (wall E c j b).sects :=
    ((coord E c j).theta F).comap_mem (piDiff X j t) ((coord E c j).sz_mem F)
  exact euler_divisor L _ hs
    (cartier_piDiff X j t (Curve.cartier_sz_fst _ _ _)) (insertAxis E c j b)
    (fun h => injective_piInsert X j t h) (piDiff_cuts X j t (fun y => Curve.Proj.z_eq_zero y))

variable [IsAlgClosed F]

/-- Concentration descent via two maps composing to a good scalar. -/
lemma concentrated_pull (L : Line (E.powX F c)) (f g : E.powX F c ⟶ E.powX F c)
    (n : ℤ) (hn : (n:F) ≠ 0) (hc : g ≫ f = n • 𝟙 _)
    {q : ℕ} (h : (L.pull f).Concentrated q) :
    L.Concentrated q := by
  have := E.projective_powX F c
  intro i hi
  exact subsingleton_of_pull L f g (hc.symm ▸ Line.injective_Hpull_zsmul_pi _ hn L i) (h i hi)

/-- Vanishing in a given degree descends under doubling. -/
lemma subsingleton_double (L : Line (E.powX F c)) {q : ℕ}
    (h : Subsingleton ((L.pull (2 • 𝟙 _)).H q)) :
    Subsingleton (L.H q) := by
  have hi := Line.injective_Hpull_zsmul_pi _ (n := Int.ofNat 2)
    (by simpa using (Curve.Smooth.two (E := E) (R := F)).ne_zero) L q
  rw [Int.ofNat_eq_natCast, natCast_zsmul] at hi
  exact hi.subsingleton

end OAI.NumberTheory.BSD.RADCOM.RRAux
