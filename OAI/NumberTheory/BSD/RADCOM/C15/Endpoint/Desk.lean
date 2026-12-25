/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C15.Align
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open Mix LitMult Sheet

variable {a : ℕ} {T : Tower} {W : Coh} {ι : Type}

def z (i : Fin a) := (startPost i).z

def dbl (L : HMat ℕ) := L+L

def rep (T : Tower) [T.CoreBridge] (L : HMat ℕ) (x : T.A) : LitMult T.E :=
  T.baseMult (dbl L) x

def also {X : Type*} (f : ι → X) (x : X) : Option ι → X
  | none => x
  | some i => f i

/-- Splitting data at a literal (marker) target width A. -/
structure Pair (T : Tower) [T.CoreBridge] (A L : HMat ℕ)
    [Fintype ι] (d : ι → HMat ℕ) (m : ι → LitMult T.E) (C : ℝ) where
  φ : Bool → T.A
  pen : T.Pencil (dbl L) (φ false) (φ true)
  τ : Bool → LitMult T.E
  good (i) : Good L (τ i) C

  cover (i) : ImgLE A (dbl L) (rep T L (φ i)) (also d L) (also m (τ i))
  vanish : ImgLE A (L + dbl L)
    (τ false * rep T L (φ true) - τ true * rep T L (φ false)) d m

/-- Mix width A has a quotient of small slope h. -/
structure Ticket (M : Mix T W a) (b : Frame a) (A : HMat ℕ) (h : ℝ) where
  ok : b.OK A
  B : W.C.Ob
  bundle : W.Bundle B
  pos : 0 < W.r B
  low : W.d B ≤ h * W.r B
  p : W.C.Arr
  on : p :ₒ M.obj b A ⟶ B
  epi : p.Epi

/-- Support constraint at literal test multiplier m. -/
structure Ticket.Support {M : Mix T W a} {b A h}
    (t : Ticket M b A h) (d : HMat ℕ) (m : LitMult T.E) : Prop where
  fits : b.Fits A d
  adm : Adm d m
  kill : (M.mult b A d m).im ≤ (W.η.arr t.p).ker

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
