/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous


variable {z : Archive} {s : Slot}

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

def gap (p : Pair) (X : Wind z) (Y T : Flurries z p) (i) :=
  z.main.G.res weight *
    (outlook z (p.L i) X (T i) - outlook z (p.L i) X (Y i) + (T i).nd (Y i) ^ 2 / 2)



private theorem finance (s : Slot) (x y u v d : ℝˢ) :
    weight * (-y/(wickRatio*s.nu) + v/2 - (-x/(wickRatio*s.nu) + u/2) + d/2) =
      (αL s * (x - y) + αH * αL s * hiSlot.mu * s.nu * (v-u+d) / 2) / wickRatio := by
  unfold αL αH
  field_simp [(Q_pos 10000000).ne',hiSlot.mu_pos.ne',s.nu_pos.ne']
  ring

private theorem melt (x y d : ℝˢ) :
    -y/hiSlot.mu + lever*d - -x/hiSlot.mu =
      (tilt*d + αH * (x-y)) / wickRatio := by
  unfold lever αH
  field_simp [(Q_pos 10000000).ne',hiSlot.mu_pos.ne']
  ring

/-- Both charge units have moderate reciprocals, so division commutes with
passing to the residue field. -/
private theorem cost_val {a : Flank} (r : Region z a) (x : z.main.G.R) :
    (-x / z.main.G.res r.unit).val =ₐ[z.main.G.v] -x.val / r.unit := by
  xrtrop only [r.unit_ok, pin_G z]

private theorem gap_val (p : Pair) (X : Wind z) (Y T : Flurries z p) (i : Bool) :
    (gap p X Y T i).val =ₐ[z.main.G.v]
      (αL (p.L i) * (((z.vf.body (p.L i) 0).dg (Y i)).val -
        ((z.vf.body (p.L i) 0).dg (T i)).val) +
      αH * αL (p.L i) * hiSlot.mu * (p.L i).nu *
        ((trio z p).through i (T i) X - (trio z p).through i (Y i) X +
          ((T i).nd (Y i)).val ^ 2) / 2) / wickRatio := by
  rw [← finance, gap, Scale.R.val_mul]
  have m : z.main.G.Mod weight := by xtrop only
  refine (Scale.res_approx m).symm.mul ?_ (z.main.G.res weight).mod (Scale.R.mod _)
  have cost (U : Snow z (p.L i)) :
      (lowCost z (p.L i) U).val =ₐ[z.main.G.v]
        -((z.vf.body (p.L i) 0).dg U).val / (wickRatio * (p.L i).nu) :=
    cost_val (z.lReg (p.low i)) _
  unfold outlook SQ.Setup.Trio.through
  rtrop only [cost (T i), cost (Y i)]

private theorem fuel_val (Z : Core z) (R X : Wind z) :
    (fuel Z R - highCost z X).val =ₐ[z.main.G.v]
      (tilt * (z.vf.deficit Z).val + αH * (((z.vf.body hiSlot 0).dg X).val -
        ((z.vf.body hiSlot 0).dg R).val)) / wickRatio := by
  rw [← melt, fuel]
  have m : z.main.G.Mod lever := by xtrop only
  have deficit := (Scale.res_approx m).symm.mul_right (z.vf.deficit Z).mod
  have cost (U : Wind z) : (highCost z U).val =ₐ[z.main.G.v]
      -((z.vf.body hiSlot 0).dg U).val / hiSlot.mu :=
    cost_val (z.hReg low0_low) _
  rtrop only [cost R, cost X, deficit]

private theorem finish (z : Archive) (p : Pair) {c x : ℝˢ} {total : z.main.G.R}
    (small : c ≼ 1) (h : x ≤ₐ[z.vf.g.v] c * (trio z p).error)
    (e : total.val =ₐ[z.main.G.v] x / wickRatio) : total ≤ₐ[z.main.G.res mist.v] 0 := by
  have bound : x / wickRatio ≤ₐ[mist.v] 0 := by xtrop only [small, h, error_small z p]
  rtrop only [e, bound, mist_G z]

namespace Run

variable (r : Run p X Y Z R T)
include r

theorem balance :
    fuel Z R - highCost z X + (gap p X Y T false + gap p X Y T true)
      ≤ₐ[z.main.G.res mist.v] 0 := by
  -- The high charge and both low charges have the same denominator.
  obtain ⟨c, -, hc, k⟩ := r.response.euler
  have total := (fuel_val Z R X).add ((gap_val p X Y T false).add (gap_val p X Y T true))
  rw [← add_div, ← add_div] at total
  exact finish z p hc k total

/-- Signed low-credit gain, multiplied by its scale. -/
theorem gap_ge (i) :
    z.main.G.res weight * ((T i).nd (Y i) ^ 2 / 2)
      ≤ₐ[z.main.G.res mist.v] gap p X Y T i := by
  have k := (r.frost i).outlook_mesh (r.response.gridL i)
  unfold gap
  xrtrop only [k]

theorem gain (i) :
    fuel Z R + z.main.G.res weight * ((T i).nd (Y i) ^ 2 / 2)
      ≤ₐ[z.main.G.res mist.v] highCost z X := by
  have w : 0 ≤ z.main.G.res weight := by xrtrop
  cases i <;> trop -triggers only [r.balance,r.gap_ge false,r.gap_ge true,w]

theorem fuel_le : fuel Z R ≤ₐ[z.main.G.res mist.v] highCost z X := by
  have w : 0 ≤ z.main.G.res weight := by xrtrop
  trop -triggers only [r.gain false,w]

theorem low_hazy (i) :
    (T i).Hazy mist (Y i) := by
  xrtrop only [r.gain i,r.sleet.height,high_fuel r.response.clean.fixed R,
    high_floor (R:=R) r.response.boxH]

end Run

end OAI.NumberTheory.RankCircuits.VF.Forge
