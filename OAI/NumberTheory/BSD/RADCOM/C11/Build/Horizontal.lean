/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Build.ZeroEnergy
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Prefix

/-! # Horizontal limit: assembly -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet Diag Filter Topology

namespace Route.Landing
variable
  [UPTheory]
  {W T D D' : Coh}
  [W.Here] [T.Here] [D.Here] [D'.Here] [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable
  {β : Beta} {G : QGroup} {F : W.Strong T} {L : Joint U T D} {M : Joint u D D'}
  {b : Route β G F L M}
variable {N : Joint (jointU u U) T D'} {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}

private theorem final
    [FreeUl u] [FreeUl U]
    [FreeUl (jointU u U)]
    (s : b.Landing ν) (he : b.E = 0) (hv : Plane.Vanish u b.w)
    : s.r.Final b.v.words PProbe.translate where
  valid := s.valid
  agrees := s.agrees
  neutral := s.neutral he hv
  prefixCall p A := by
    obtain ⟨c, rfl⟩ := b.exists_pair A
    exact c.prefixCall s p

end Route.Landing

public theorem horizontal
    [UPTheory]
    {G : QGroup}
    {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here] [W.Linear KB] [T.Linear KB] [D.Linear KB]
    [D'.Linear KB] [D'.G.Linear ℂ] [D'.G.Compatible ℂ] [D'.G.Tower KB ℂ]
    {Φ : CoreAction W G} [Φ.Optimal]
    {F : W.Strong T} [F.Here] [F.Linear KB]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L] [L.Linear KB]
    {R : Rig F L Φ} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {M : Joint u D D'} [Shifted M] [M.Linear KB]
    {N : Joint (fubiniOn u (fun _ => U) Prod.mk) T D'} [Shifted N] [N.Linear KB]
    {R' : Rig F N Φ} {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}
    (hf : Rig.Flat ν (fun _ => R) R')
    {β : Beta} {l : M.g.UPLink} {X : ℕ → D.G.Ob} {w : ∀ i, Plane β (X i)} {e E}
    (hn : Plane.Net u w e E)
    {v} (hv : Plane.Vertical l w v)
    (central : Prop)
    (hrz : ∀ i, (w i).Realizable (e i) R central) (hc : central → E = 0 ∧ Plane.Vanish u w)
    : ∃ r : Realize G F N PProbe,
      r.Valid l.tgt ∧ r.Agrees v.words PProbe.translate
        ∧ (central → r.Final v.words PProbe.translate ∧ r.Padded R' l.tgt v.words.distinguish) := by
  obtain rfl := hv.src
  have : FreeUl u := FreeUl.of_nat hu
  have : FreeUl (jointU u U) := fubiniOn.free ν.inj
  choose r hsim hp using hrz
  let b : Route β G F L M := ⟨hu, _, w, e, E, hn, l, v, hv, r, hsim⟩
  obtain ⟨s⟩ := b.exists_landing ν
  refine ⟨s.r, s.valid, s.agrees, fun h => ⟨s.final (hc h).1 (hc h).2, ?_⟩⟩
  refine Realize.Pad.padded hf
    (fun i => (hsim i).valid)
    s.valid s.flat
    (fun i => hp i h)
    ?_ ?_
  · intro i I _ _ _ A
    have g := (hn.stage i).law.law (0 : I → PProbe)
    have d := g.law (A := A) trivial
    exact ⟨d.bot, g.full trivial, fun h₁ h₂ => d.inf h₁ h₂⟩
  · intro I _ _ _ m k a A y link hy
    let c : b.Pair I := ⟨a, A, k, link⟩
    obtain ⟨x, hx⟩ := c.recover m hy
    exact ⟨x, (c.bundle s m).recover_iff.mp (c.recovering s m hx), hx.ev⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build
