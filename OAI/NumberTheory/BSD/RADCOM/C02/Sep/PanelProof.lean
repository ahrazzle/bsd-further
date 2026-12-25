/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub
public import OAI.NumberTheory.HeckeWeil.T.Scored
public import OAI.NumberTheory.HeckeWeil.T.Volume
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Response

/-!
# Panel theorem

Use the constructed panel on a canonical alphabet of size D;
transport by relabeling.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil T QBox

noncomputable section

namespace Panel

variable {E F : Type}

private def rename (p : Panel E) (e : E ≃ F) : Panel F where
  i := p.i
  P := p.P.relabel e
  good := p.good.relabel _
  S := p.S
  invol := p.invol

variable {H : Hall}

private def back (s : Scene H F) (e : E ≃ F) : Scene H E where
  pt i x := s.pt i (x.relabel e)
  tax := s.tax

variable [Fintype E] [Fintype F] {p : Panel E} {e : E ≃ F} {f : Fare}

private lemma scene {s : Scene H F} (h : s.Renders f (rename p e)) :
    (back s e).Renders f p where
  mono hx hy a := h.mono (hx.relabel e) (hy.relabel e)
    (le_of_columns fun c => (column_le a c).relabel e)
  units i := h.valued.zero i ((range_units i E).relabel e)
  perm i j d _ hx := h.perm i j d (hx.relabel e)
  mix i g _ hx := h.mix i g (hx.relabel e)
  stack k i _ hx := h.stack k i (fun a => (hx a).relabel e)
  shift i u _ hx := h.shift i u (hx.relabel e)
  dominates i x hx := (f.w_iso (x.iso_relabel e)).le.trans
    (h.dominates i _ (hx.relabel e))
  contact := (f.w_iso (p.P.iso_relabel e)).trans h.contact
  apart := h.apart

private lemma works_rename {q : Request} (h : p.Works q f) (e : E ≃ F) :
    (p.rename e).Works q f where
  gain := by
    filter_upwards [h.gain] with m hm J hJ
    have hp : p.P.Iso (p.rename e).P (.refl _) e := p.P.iso_relabel e
    have hq : p.Q.Iso (p.rename e).Q (.refl _) e := p.Q.iso_relabel e
    rw [← f.w_iso hp, ← f.w_iso ((hp.power (.refl J)).concat (hq.power (.refl J)))]
    exact hm J hJ
  clipper hs := h.clipper (scene hs)

end Panel

public theorem panelAPI : PanelAPI where
  panels := by
    obtain ⟨A, h⟩ := plans
    refine ⟨A, fun q hq E _ he => ?_⟩
    obtain ⟨r, rfl⟩ := h q hq
    let e := Fintype.equivOfCardEq (r.card_E.trans he.symm)
    exact ⟨_, fun _ hf => Panel.works_rename (r.works hf) e⟩

end
end OAI.NumberTheory.BSD.RADCOM.Sep
