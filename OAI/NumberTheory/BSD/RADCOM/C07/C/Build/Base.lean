/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker

/-!
# Horizontal interface, derivative formula, context
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

section
variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {v : W.Place}

/-- Engine with Gram formula on integral E rows. -/
structure Motor (d : ℝ) (ω : v.Ev) (Y : Tests T W.C) : Prop extends Engine d ω Y where
  rate {F : Pen T W.C}
    : F.Sound (v.Killed d)
      → ∀ {A},
        A ∈ F.dom
          → ∀ {r : QRow ℕ},
            r.Integral True (fun _ => .E) color → r.Cols F.supp
              → ∀ {k : ℚ},
                0 ≤ k
                  → ω.len.obj (F.obj (A + k • r.sq))
                    = ω.len.obj (F.obj A) + k * (F.gram Y ω.len.obj A).quad r.adj

end

section
variable (T : Tower) [T.CoreBridge] (W : Coh) [W.Coords] (p : Nat.Primes) (d : ℝ)

/-- Cable of horizontal markers, reduced. -/
abbrev line (z : ℕ) : Cable T W.C := Cable.fromPen {z} ((W.marker T {z}).red (W.place p) d)

abbrev hPkt (z : ℕ) (g : T.E.dyadic) (c : Widths) : W.C.Cut := W.hdyAt T.E .E p d (diag {z} c) z g 1

end

section
variable [EvalTheory] {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {p : Nat.Primes}

structure Rail.Horizontal
    (A : Rail T W.C T.E.dyadic) (d : ℝ) (ω : (W.place p).Ev) (z : ℕ)
    (site : T.E.dyadic → T.E.dyadic)
    : Prop where
  valid : A.Valid d ω z
  src : A.src = line T W p d z
  read {c} : Above 1 c → ∀ j, A.read j c = ((line T W p d z).obj c).proj (hPkt T W p d z (site j) c)

end

end OAI.NumberTheory.BSD.RADCOM.Braid
