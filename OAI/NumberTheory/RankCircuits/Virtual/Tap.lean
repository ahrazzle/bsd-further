/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Pull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

def rod {X : Type} (x : X) (a : ℝ) : Line X := fun _ => ⟨x,a⟩

variable {F : Frame S}

def plot (F : Frame S) (p : Line F.M) : Line S.Site :=
  fun n => (p n).map F.site

abbrev Lines (F : Frame S) := Finset (Line F.M)

def design (F : Frame S) (s : Shape F.M) : Shape S.Site :=
  fun n => (s n).map F.site

section Data

variable {X Y : Type}

lemma fits_map {p q : Pair X} (h : p.Fits q) (f : X → Y) :
    (p.map f).Fits (q.map f) := ⟨congrArg f h.1,h.2⟩

lemma pairs_map (A : Book X) (f : X → Y) :
    (A.map f).pairs = A.pairs.image (Pair.map f) := by simp [Book.pairs, Book.map]

def Under (p : Pair X) (s : Finset (Pair X)) : Prop :=
  ∃ q ∈ s, p.Fits q

/-- Lines at level n. -/
def level (T : Finset (Line X)) (n : ℕ) := T.image (· n)

def Licensed (T : Finset (Line X)) (A : Book X) (n : ℕ) : Prop :=
  ∀ p ∈ A.pairs, Under p (level T n)

end Data

/-- A valid recipe requesting given lines as input, exposing
a row when executed. -/
structure Recipe (F : Frame S) (T : Lines F) where
  A : ℕ → Book F.M
  s : Shape F.M
  good : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ Licensed T (A n) n
  bill : AtMost (fun n => splitBill F (A n) (s n)) 0

end OAI.NumberTheory.RankCircuits.Virtual
