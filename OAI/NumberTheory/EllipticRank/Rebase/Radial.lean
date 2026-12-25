/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Local
public import OAI.NumberTheory.RankCircuits.Weave.Sisters
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

namespace Slot

variable {s m l r : Slot}

theorem Sisters.mu (p : m.Sisters l r) : l.mu + r.mu = m.mu := by
  rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]

theorem Sisters.nu (p : m.Sisters l r) : l.nu + r.nu = m.nu := by
  rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]

end Slot

variable {G : Scale}

/-- Superadditive deficit with quadratic lower estimate is nonnegative. -/
theorem tight_interval {a b : ℝˢ} (ha : G.Mod a) (hb : G.Mod b) (hab : a < b)
    (f : ℝˢ → ℝˢ → G.R) (C : G.R)
    (add : ∀ x y, a < x → x < y → y ≤ b → f a x + f x y ≤ f a y)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b → -(f x y) ≤ C * G.res ((y-x)^2))
    (legal_start : Legal (f a) := by legal) :
    0 ≤ f a b := by
  let u (x y : ℝˢ) := if x < y then -(f x y) else 0
  have e := telescope_quadratic (f := u) le_rfl hab.le (by trop)
    C.val (by trop)
    (fun x y i j k => by
      unfold u
      rcases i.eq_or_lt with rfl | i'
      · rw [ite_eq_right (lt_irrefl a)]
        rtrop
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl x)]
        rtrop
      rw [ite_eq_left (i'.trans j'),ite_eq_left i',ite_eq_left j']
      rtrop only [add x y i' j' k])
    (fun x y i j k => by
      unfold u
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl _),sub_self]
        rtrop
      rw [ite_eq_left j']
      rw [← Scale.res_le_iff (by trop) (by trop),Scale.res_mul (by trop) (by trop),Scale.res_val,Scale.res_val]
      exact step x y i j' k)
  unfold u at e
  rw [ite_eq_left hab] at e
  rtrop only [e]

namespace Slot

theorem split_trim (s : Slot) {x y w : ℝˢ} (h : s.a ≤ x) (i : x < y) (j : y < w) (k : w ≤ s.b) :
    (s.trim x w).Sisters (s.trim x y) (s.trim y w) :=
  let u := Cell.trim ⟨h,i.le,j.le.trans k⟩ i
  let v := Cell.trim ⟨h.trans i.le,j.le,k⟩ j
  let p := Cell.trim ⟨h,(i.trans j).le,k⟩ (i.trans j)
  ⟨u.1.trans p.1.symm,u.2.trans v.1.symm,v.2.trans p.2.symm,
    by simp [trim_t],by simp [trim_t]⟩

private theorem quad {s m : Slot} (h : m.RadSub s) :
    m.nu - m.mu / m.b ≤ (s.t / s.a^3) * (m.b - m.a)^2 := by
  have i := h.cell.mu_le
  rw [h.muOn] at i
  calc
    _ ≤ m.mu / m.a - m.mu / m.b := sub_le_sub_right m.nu_bounds.2 _
    _ = m.mu * (m.b-m.a) / (m.a*m.b) := by field_simp [m.a_pos.ne',m.b_pos.ne']
    _ ≤ (s.t/s.a * (m.b-m.a)) * (m.b-m.a) / (s.a*s.a) := by
      have d : 0 < m.b-m.a := by trop
      have e : 0 < s.a := s.a_pos
      have f : 0 < s.t := s.t_pos
      gcongr <;> trop
    _ = _ := by field_simp [s.a_pos.ne']

theorem tighten {s : Slot} (hs : s.Mod G)
    (f : Slot → G.R) {d : G.R} (hd : 0 ≤ d)
    (add : ∀ m l r, m.RadSub s → m.Sisters l r → f l + f r ≤ f m)
    (step : ∀ m, m.RadSub s → d * G.res (m.mu / m.b) ≤ f m)
    (hf : Legal f := by legal) :
    d * G.res s.nu ≤ f s := by
  rw [← sub_nonneg,← (RadSub.refl s).trim_eq_self]
  refine tight_interval (by trop) (by trop) s.lt
    (fun x y => f (s.trim x y) - d * G.res' (s.trim x y).nu (by trop [hs.trim x y]))
    (d * G.res (s.t/s.a^3)) ?_ ?_
  · intro x y i j k
    have w := s.split_trim le_rfl i j k
    unfold Scale.res'
    rw [← w.nu,Scale.res_add (by trop [hs.trim s.a x]) (by trop [hs.trim x y]),mul_add]
    linarith only [add _ _ _ (RadSub.trim ..) w]
  intro x y i j k
  have t := hs.trim x y
  have h := RadSub.trim s x y
  have q := quad h
  obtain ⟨l,r⟩ := Cell.trim ⟨i,j.le,k⟩ j
  rw [l,r] at q
  have u : G.res (s.trim x y).nu - G.res ((s.trim x y).mu / y) ≤
      G.res (s.t/s.a^3)*G.res ((y-x)^2) := by
    rw [← Scale.res_sub (by trop) (by trop),← Scale.res_mul (by trop) (by trop),
      Scale.res_le_iff (by trop) (by trop)]
    trop only [q]
  have v := step _ h
  rw [r] at v
  unfold Scale.res'
  linarith only [v,mul_le_mul_of_nonneg_left u hd]

end Slot

end OAI.NumberTheory.RankCircuits.Square
