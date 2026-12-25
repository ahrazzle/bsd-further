/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Room
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PulseTr
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

instance kitComplete (r : Room W G a) (x) : (r.kit x).N.Complete := inferInstanceAs W.N.Complete

instance limitComplete [UPTheory] (r : Room W G a) : r.limit.N.Complete :=
  inferInstanceAs (UP NW.ul (fun _ => W.N)).Complete

class Atoms (r : Room W G a) : Prop where
  law (x) : (r.kit x).AtomLaw

attribute [instance] Atoms.law

class QueryLaw (r : Room W G a) : Prop extends Atoms r where
  toll_zero (x) : r.toll x 0 = 0
  toll_rt (x) (p : Pulse) (z : Z G) : r.toll x (p.rt z) = z.R * r.toll x p
  query_le {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p)
    : r.query x t A p ≤ W.νη.cut ((r.kit x).atom t A)
  query_zero {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
    : r.query x t A 0 = W.νη.cut ((r.kit x).atom t A)
  query_code {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p)
    : r.Φ.Code ((r.kit x).board t A).widen (r.query x t A p)
  query_tr {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p z)
    : r.Φ.tr ((r.kit x).board t A).widen (r.query x t A p) z = r.query x t A (fun i => (p i).rt z)
  query_emb
    {I I' : Type} [Fintype I] [Fintype I']
    {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (x) (t' : I' ↪ ℕ) (p)
    {e : AtomEmb f A B} (he : e.Preserving)
    : r.query x t' B p
      ≤ r.query x (f.trans t') A (p ∘ f) * (W.νη.ob ((r.kit x).boardRest t' e)).full
  query_iso
    {I I' : Type} [Fintype I] [Fintype I']
    {A : Atom I} {B : Atom I'} {f : I ↪ I'}
    (x) (t : I ↪ ℕ) (t' : I' ↪ ℕ) (p)
    {e : AtomEmb f A B}
    (hf : Function.Surjective f) (he : e.Full)
    : r.query x t' B p = (W.νη.arr ((r.kit x).boardMap t t' e)).map (r.query x t A (p ∘ f))
  query_split
    {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
    {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (x) (t : I ↪ ℕ) (p)
    {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A}
    (h : AtomSplit e₁ e₂) (h₁ : e₁.Preserving) (h₂ : e₂.Preserving)
    : r.query x t A p = r.query x (f₁.trans t) A₁ (p ∘ f₁) * r.query x (f₂.trans t) A₂ (p ∘ f₂)

export QueryLaw
  (toll_zero toll_rt query_le query_zero query_code query_tr query_emb
    query_iso query_split)

variable [UPTheory]

open scoped Quaternion in
class Secants (r : Room W G a) : Prop where
  /-- At a fixed finite system, horizontal queries recover the atom rank as
  their common offset tends to infinity. -/
  query_late {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (q : I → ℍ) :
    Tendsto (fun z => len (r.query x t A (fun i => Pulse.make (q i) z))) atTop
      (𝓝 (len ((r.kit x).atom t A)))
  /-- Queries by signals preserve rank in the limit. -/
  query_len {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal)
    : Tendsto (fun x => len (r.query x t A fun i => (σ i).val x)) NW.ul (𝓝 (len (r.limit.atom t A)))
  /--
  Liminf of shifted degree on a queried atom, bounded below by negative
  volume secant. The secant perturbs the raw spread matrix on the anchor block.
  -/
  query_secant
    {I : Type} [Fintype I]
    (t : I ↪ ℕ)
    (A : Atom I)
    (σ : I → Signal) (q : QCol I) (hq : ∀ i, q i () = (σ i).q)
    {s c : ℝ} (hs : 0 < s)
    (hc : c
      < -((r.limit.vol A.bg (A.raw a + .block (.block (s • q.cov) 0 0) 0 0)
          - r.limit.vol A.bg (A.raw a))
        / s))
    : ∀ᶠ x in (NW.ul : Filter NW),
        let p := fun i => (σ i).val x
        let U := r.query x t A p
        c < W.deg ((r.kit x).board t A).widen U + r.due x p * len U

export Secants (query_late query_len query_secant)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
