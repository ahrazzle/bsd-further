/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-! # Transporting tensor products and their reindexings across links -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link
open Arr Ob Cut Finset

variable {C D : Sheet} [C.Tensor] [D.Tensor]
variable {F : C.Map D} [F.Sym]
variable {ι κ ν : Type*}

@[simp, wt] theorem src_list_ten (l : List ι) (x : ι → F.Link) :
    (l.ten x).src = l.ten fun i => (x i).src := by
  induction l <;> simp [*]

@[simp, wt] theorem src_ten (s : Finset ι) (x : ι → F.Link) :
    (s.ten x).src = s.ten fun i => (x i).src :=
  src_list_ten ..

@[simp, wt] theorem tgt_list_ten (l : List ι) (x : ι → F.Link) :
    (l.ten x).tgt = l.ten fun i => (x i).tgt := by
  induction l <;> simp [*]

@[simp, wt] theorem tgt_ten (s : Finset ι) (x : ι → F.Link) :
    (s.ten x).tgt = s.ten fun i => (x i).tgt :=
  tgt_list_ten ..

variable {l k : List ι} {s : Finset ι} {x y : ι → F.Link}

theorem arr_list_ten {f : ι → C.Arr} (h : ∀ i ∈ l, f i :ₒ (x i).src ⟶ (y i).src) :
    (l.ten x).arr (l.ten y) (l.ten f) = l.ten fun i => (x i).arr (y i) (f i) := by
  induction l with
  | nil => exact arr_one F
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.ten_cons]
    rw [arr_mul _ _ _ _ h.1, ih h.2]
    rw [src_list_ten, src_list_ten]
    exact list_ten_on h.2

theorem arr_ten {f : ι → C.Arr} (h : ∀ i ∈ s, f i :ₒ (x i).src ⟶ (y i).src) :
    (s.ten x).arr (s.ten y) (s.ten f) = s.ten fun i => (x i).arr (y i) (f i) :=
  arr_list_ten (l := s.toList) (by simpa using h)

section
variable [C.Rectangle] [D.Rectangle] [F.PP] [F.Rect] {U : ι → C.Cut}

end

variable (x y)

theorem arr_route {f : C.Arr} (r : Route (fun i => (x i).src) l k f) :
    Route (fun i => (x i).tgt) l k ((l.ten x).arr (k.ten x) f) := by
  induction r with
  | id =>
    rwₒ [arr_id_of, tgt_list_ten]
    exact .id _

  | swap =>
    rwₒ [List.ten_append, List.ten_append, arr_swap_of, tgt_list_ten, tgt_list_ten]
    exact .swap ..
  | mul r s h g =>
    have := r.on
    have := s.on
    rwₒ [List.ten_append, List.ten_append, arr_mul]
    exact h.mul g
  | @comp _ m _ _ _ r s h g =>
    have := r.on
    have := s.on
    rwₒ [arr_comp _ (m.ten x)]
    exact h.comp g

theorem arr_weave (p : l.Perm k) (nd : l.Nodup) :
    (l.ten x).arr (k.ten x) (weave (fun i => (x i).src) l k) =
      weave (fun i => (x i).tgt) l k :=
  ((arr_route x (route_weave _ p nd)).weave_eq nd).symm

theorem arr_interchange (a b c d : F.Link) :
    (a*b*(c*d)).arr (a*c*(b*d)) (interchange a.src b.src c.src d.src) =
      interchange a.tgt b.tgt c.tgt d.tgt := by
  rw [← mul_assoc, mul_assoc a, ← mul_assoc (a*c), mul_assoc a c]
  unfold interchange
  rwₒ [arr_mul, arr_mul, arr_id, arr_id, arr_swap]

theorem arr_unzipWord (l : List ι) :
    (l.ten fun i => x i * y i).arr (l.ten x * l.ten y)
      (unzipWord l (fun i => (x i).src) (fun i => (y i).src)) =
      unzipWord l (fun i => (x i).tgt) (fun i => (y i).tgt) := by
  induction l with
  | nil => simp [arr_one]
  | cons i l ih =>
    simp only [List.ten_cons, unzipWord_cons]
    have h := arr_interchange (x i) (y i) (l.ten x) (l.ten y)
    simp only [src_list_ten, tgt_list_ten] at h
    rw [arr_comp _ (x i * y i * (l.ten x * l.ten y)), h, arr_mul,
      arr_id_of, ih, tgt_mul] <;> simp

theorem arr_unzipTen (s : Finset ι) :
    (s.ten fun i => x i * y i).arr (s.ten x * s.ten y)
      (unzipTen s (fun i => (x i).src) (fun i => (y i).src)) =
      unzipTen s (fun i => (x i).tgt) (fun i => (y i).tgt) :=
  arr_unzipWord ..

variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ i, Fintype (τ i)]

theorem arr_reTen (e : κ ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => x (e i)))
      (reTen (fun i => (x i).src) e) = reTen (fun i => (x i).tgt) e := by
  simpa [reTen] using arr_weave x (perm_reTen e) (nodup_toList _)

theorem arr_splitTen (e : κ ⊕ ν ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => x (e (.inl i))) * univ.ten (fun j => x (e (.inr j))))
      (splitTen (fun i => (x i).src) e) = splitTen (fun i => (x i).tgt) e := by
  simpa [splitTen] using arr_weave x (perm_splitTen e) (nodup_toList _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Arr Ob Cut Finset

variable {C D : Sheet} [C.Tensor] [D.Tensor]
variable (F : C.Map D) [F.Sym]
variable {ι κ ν : Type*} {l k : List ι} {s : Finset ι}
variable {X Y : ι → C.Ob} {f : ι → C.Arr}

@[wt] theorem dom_list_ten (h : ∀ i ∈ l, F.Dom (X i)) : F.Dom (l.ten X) := by
  induction l with
  | nil => exact F.dom_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons]
    exact F.dom_mul h.1 (ih h.2)

@[wt] theorem dom_ten (h : ∀ i ∈ s, F.Dom (X i)) : F.Dom (s.ten X) :=
  F.dom_list_ten (l := s.toList) (by simpa using h)

variable [F.StrictMul]

@[wt] theorem ob_list_ten (h : ∀ i ∈ l, F.Dom (X i)) :
    F.ob (l.ten X) = l.ten (fun i => F.ob (X i)) := by
  induction l with
  | nil => exact F.ob_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons, F.ob_mul h.1 (F.dom_list_ten h.2), ih h.2]

@[wt] theorem ob_ten (h : ∀ i ∈ s, F.Dom (X i)) :
    F.ob (s.ten X) = s.ten (fun i => F.ob (X i)) :=
  F.ob_list_ten (l := s.toList) (by simpa using h)

section
variable [C.Rectangle] [D.Rectangle] [F.PP] [F.Rect] {U : ι → C.Cut}

end

theorem arr_interchange {a b c d : C.Ob}
    (ha : F.Dom a) (hb : F.Dom b) (hc : F.Dom c) (hd : F.Dom d) :
    F.arr (interchange a b c d) = interchange (F.ob a) (F.ob b) (F.ob c) (F.ob d) := by
  rwₒ [interchange, F.arr_mul, F.arr_mul, F.arr_swap, F.arr_id, F.arr_id, interchange]

section
variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ i, Fintype (τ i)]

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
