/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Coherence identities for tensor reindexing

Laws for renaming, splitting, grouping over entire index types. Most
proofs follow this recipe, useful also for custom identities.

* Compose the basic `route_reTen`, `route_splitTen`, `route_groupTen`
  proofs, always tracking labels in a *single fixed type*. Each basic route
  may need `relabel` or `block` to express all
  slots via those fixed labels.
* Then `Route.eq_univ` proves equality of arrows from the same source, given
  just a list identity at target. (For more than two layers, intermediate
  lists may also need aligning first.)
* These list equations are routine with append, map and flatMap laws.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Finset

variable {C : Sheet} [C.Tensor]
variable {I J K L M N : Type*}

namespace Route

variable {l k : List J} {f g : C.Arr}

/-- Relabel, often more convenient than `map` for inference. -/
theorem relabel (X : I → C.Ob) (e : J → I) (r : Route (fun j => X (e j)) l k f) :
    Route X (l.map e) (k.map e) f :=
  r.map

/-- Substitute tensors indexed by K. -/
theorem block (X : I → C.Ob) [Fintype K] (e : J → K → I)
    (r : Route (fun j => univ.ten fun a => X (e j a)) l k f) :
    Route X (l.flatMap fun j => univ.toList.map (e j))
      (k.flatMap fun j => univ.toList.map (e j)) f :=
  r.substitute _ (by simp)

theorem eq_univ [Fintype J] {Y : J → C.Ob}
    (r : Route Y univ.toList l f) (s : Route Y univ.toList k g) (e : l = k) : f = g := by
  subst k
  exact r.unique s (nodup_toList _)

theorem id_relabel (X : I → C.Ob) [Fintype J] (e : J → I) :
    Route X (univ.toList.map e) (univ.toList.map e)
      (univ.ten fun j => X (e j)).id :=
  relabel X e (.id _)

end Route

namespace Ob
open Route (relabel block id_relabel)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
variable (X : I → C.Ob)

@[simp] theorem reTen_refl : reTen X (.refl _) = (univ.ten X).id :=
  (route_reTen X (.refl _)).eq_univ (.id _) (by simp)

theorem reTen_reTen (e : J ≃ I) (a : K ≃ J) :
    reTen (fun j => X (e j)) a ⊚ reTen X e = reTen X (a.trans e) :=
  ((relabel X e (route_reTen _ a)).comp (route_reTen X e)).eq_univ
    (route_reTen ..) (by simp)

attribute [local simp] Function.comp_def List.map_flatMap List.flatMap_map List.flatMap_assoc

theorem groupTen_reTen (e : J ≃ I) (a : K × L ≃ J) :
    groupTen (fun j => X (e j)) a ⊚ reTen X e = groupTen X (a.trans e) :=
  ((relabel X e (route_groupTen _ a)).comp (route_reTen X e)).eq_univ
    (route_groupTen ..) (by simp)

theorem reTen_splitTen (e : J ⊕ K ≃ I) (a : L ≃ J) (b : M ≃ K) :
    reTen (fun j => X (e (.inl j))) a * reTen (fun k => X (e (.inr k))) b ⊚ splitTen X e =
      splitTen X ((Equiv.sumCongr a b).trans e) := by
  have r := (relabel X (fun j => e (.inl j)) (route_reTen _ a)).mul
    (relabel X (fun k => e (.inr k)) (route_reTen _ b))
  exact (r.comp (route_splitTen X e)).eq_univ (route_splitTen ..) (by simp)

theorem reTen_groupTen (e : J × K ≃ I) (a : L ≃ J) :
    reTen (fun j => univ.ten fun k => X (e (j,k))) a ⊚ groupTen X e =
      groupTen X ((a.prodCongr (.refl _)).trans e) :=
  ((block X (fun j k => e (j,k)) (route_reTen _ a)).comp (route_groupTen X e)).eq_univ
    (route_groupTen ..) (by simp)

theorem swap_splitTen (e : J ⊕ K ≃ I) :
    (univ.ten fun j => X (e (.inl j))).swap (univ.ten fun k => X (e (.inr k))) ⊚
      splitTen X e =
    splitTen X ((Equiv.sumComm _ _).trans e) := by
  have r := Route.swap (X := X) (univ.toList.map fun j => e (.inl j))
    (univ.toList.map fun k => e (.inr k))
  simp only [List.ten_map, Finset.ten_toList] at r
  exact (r.comp (route_splitTen X e)).eq_univ (route_splitTen ..) rfl

theorem splitTen_assoc (e : L ⊕ K ≃ I) (a : J ⊕ M ≃ L)
    (f : J ⊕ N ≃ I) (b : M ⊕ K ≃ N)
    (hj : ∀ j, e (.inl (a (.inl j))) = f (.inl j))
    (hm : ∀ m, e (.inl (a (.inr m))) = f (.inr (b (.inl m))))
    (hk : ∀ k, e (.inr k) = f (.inr (b (.inr k)))) :
    splitTen (fun l => X (e (.inl l))) a * (univ.ten fun k => X (e (.inr k))).id ⊚
      splitTen X e =
    (univ.ten fun j => X (f (.inl j))).id * splitTen (fun n => X (f (.inr n))) b ⊚
      splitTen X f := by
  have r := (relabel X (fun l => e (.inl l)) (route_splitTen _ a)).mul
    (id_relabel X (fun k => e (.inr k)))
  have s := (id_relabel X (fun j => f (.inl j))).mul
    (relabel X (fun n => f (.inr n)) (route_splitTen _ b))

  apply (r.comp (route_splitTen X e)).eq_univ (s.comp (route_splitTen X f))
  simp [hj,hm,hk]

variable {P : Type*} [Fintype P]

theorem splitTen_groupTen (e : L × K ≃ I) (a : J ⊕ M ≃ L)
    (f : N ⊕ P ≃ I) (b : J × K ≃ N) (c : M × K ≃ P)
    (hj : ∀ j k, e (a (.inl j),k) = f (.inl (b (j,k))))
    (hm : ∀ m k, e (a (.inr m),k) = f (.inr (c (m,k)))) :
    splitTen (fun l => univ.ten fun k => X (e (l,k))) a ⊚ groupTen X e =
      groupTen (fun n => X (f (.inl n))) b * groupTen (fun p => X (f (.inr p))) c ⊚
        splitTen X f := by
  have r := block X (fun l k => e (l,k)) (route_splitTen _ a)
  have s := (relabel X (fun n => f (.inl n)) (route_groupTen _ b)).mul
    (relabel X (fun p => f (.inr p)) (route_groupTen _ c))
  apply (r.comp (route_groupTen X e)).eq_univ (s.comp (route_splitTen X f))
  simp [hj,hm]

theorem splitTen_empty_right [IsEmpty K] (e : J ⊕ K ≃ I)
    (a : J ≃ I) (h : ∀ j, e (.inl j) = a j) :
    splitTen X e = reTen X a :=
  (route_splitTen ..).eq_univ (route_reTen ..) (by simp [h])

theorem univ_toList_unique [Subsingleton J] (j : J) : univ.toList = [j] := by
  have h : univ = ({j} : Finset J) := by
    ext i; simp [show i = j from Subsingleton.elim ..]
  simp [h]

theorem groupTen_unique_left [Subsingleton J] (e : J × K ≃ I)
    (j : J) (a : K ≃ I) (h : ∀ k, e (j,k) = a k) :
    groupTen X e = reTen X a :=
  (route_groupTen ..).eq_univ (route_reTen ..) (by simp [univ_toList_unique j,h])

private theorem pairwise_univ (h : Pairwise fun i j => (X i).Apart (X j)) :
    univ.toList.Pairwise fun i j => (X i).Apart (X j) :=
  (nodup_toList _).imp (fun ne => h ne)

theorem reTen_of_apart (e : J ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    reTen X e = (univ.ten X).id :=
  (route_reTen ..).eq_id_of_apart (pairwise_univ _ h)

theorem splitTen_of_apart (e : J ⊕ K ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    splitTen X e = (univ.ten X).id :=
  (route_splitTen ..).eq_id_of_apart (pairwise_univ _ h)

end Ob

end OAI.NumberTheory.BSD.RADCOM.Sheet
