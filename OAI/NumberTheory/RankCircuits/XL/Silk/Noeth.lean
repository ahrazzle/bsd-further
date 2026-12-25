/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bridge

/-! # Noetherian modules -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

namespace Noeth

lemma fg (h : Noeth R M) : FG R M := h.small h.over le_rfl

lemma sub (h : Noeth R M) (n : Over R N) (le : N ≤ M) : Noeth R N :=
  ⟨n, fun _ o w => h.small o (w.trans le)⟩

lemma directed (h : Noeth R M) (r : Box R) {ι : Sort*} [Nonempty ι] {f : ι → Span F}
    (d : Directed (· ≤ ·) f) (o : ∀ i, Over R (f i)) (le : ∀ i, f i ≤ M) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,g⟩ := (h.small (Over.iSup o) (iSup_le le)).compact r d o le_rfl
  exact ⟨i, iSup_le_iff.mp g⟩

/-- A nonempty family of submodules of a Noetherian module has a maximal member. -/
lemma maximal (h : Noeth R M) (r : Box R) {p : Span F → Prop}
    (sub : ∀ ⦃N⦄, p N → Over R N ∧ N ≤ M) (ne : ∃ N, p N) :
    ∃ N, p N ∧ ∀ ⦃L⦄, p L → N ≤ L → L ≤ N := by
  have := (r.noetherian_module h.over).mpr h
  let f (N : Subtype p) := ((sub N.2).1.module r).comap (h.over.module r).subtype
  have reflect (N L : Subtype p) : f N ≤ f L ↔ N.val ≤ L.val := by
    refine ⟨fun w x hx => ?_, fun le _ hx => le hx⟩
    exact w (show (⟨x,(sub N.2).2 hx⟩ : h.over.module r) ∈ f N from hx)
  obtain ⟨N₀,h₀⟩ := ne
  obtain ⟨_,⟨N,rfl⟩,max⟩ := wellFounded_gt.has_min (Set.range f) ⟨_,⟨⟨N₀,h₀⟩,rfl⟩⟩
  refine ⟨N,N.2,fun L l le => ?_⟩
  apply (reflect ⟨L,l⟩ N).mp
  by_contra n
  exact max _ (Set.mem_range_self ⟨L,l⟩) (lt_of_le_not_ge ((reflect N ⟨L,l⟩).mpr le) n)

lemma zero (R : Span F) : Noeth R 0 :=
  ⟨by silk, fun _ _ le => by rw [le_bot_iff.mp le]; exact FG.zero R⟩

lemma enlarge (h : Noeth R M) (r : Box R) (s : Box S) (le : R ≤ S)
    (e : Over S M) : Noeth S M :=
  ⟨e, fun _ o v => (h.small (by silk) v).enlarge r s le o⟩

lemma mul_atom (h : Noeth R M) (x : F) : Noeth R (M * ⌜x⌝) := by
  by_cases nx : x = 0
  · rw [nx,atom_zero,mul_zero]
    exact zero R
  refine ⟨by silk, fun N _ _ => ?_⟩
  have g : FG R (N * ⌜x⁻¹⌝) := h.small (by silk) (by silk)
  rw [show N = N * ⌜x⁻¹⌝ * ⌜x⌝ by silk]
  exact g.mul_atom x

lemma den {s : Set F} (h : Noeth R M) (d : Denom R s) :
    Noeth (den R s) (den M s) := by
  refine ⟨d.over h.over, fun N n le => ?_⟩
  rw [← d.contract h.over n le]
  exact (h.small (by silk [d.le_den (M := R)]) inf_le_left).den d

lemma loc_self (h : Noeth R R) (p : PrimeAt R P) :
    Noeth (Silk.loc R P) (Silk.loc R P) :=
  h.den p.surround

lemma of_fg (h : Noeth R R) (r : Box R) (g : FG R M) : Noeth R M := by
  have := r.noetherian_ring.mpr h
  have o := g.over r
  exact (r.noetherian_module o).mp (isNoetherian_of_fg_of_noetherian _ ((r.fg_module o).mpr g))

end Noeth

end OAI.NumberTheory.RankCircuits.XL.Silk
