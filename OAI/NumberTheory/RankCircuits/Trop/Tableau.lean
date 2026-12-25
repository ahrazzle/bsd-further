/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public meta import Lean.Meta.Basic

/-!
Sparse integer rows for the comparison solver. Elimination uses integer
coefficients throughout and divides out the common factor.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

abbrev Row := List (Nat × Int)

namespace Row

def negate (r : Row) : Row := r.map fun (i, c) => (i, -c)

def coeff (j : Nat) : Row → Int
  | [] => 0
  | (i, c) :: r =>
    if i < j then
      coeff j r
    else if i == j then
      c
    else
      0

-- For very short input rows.
private def insert (i : Nat) (c : Int) : Row → Row
  | [] => [(i, c)]
  | (j, d) :: r =>
    if i < j then
      (i, c) :: (j, d) :: r
    else if i == j then
      let v := c + d
      if v == 0 then r else (i, v) :: r
    else
      (j, d) :: insert i c r

def tidy (r : Row) : Row := r.foldr (fun (i, c) s => if c == 0 then s else insert i c s) []

private partial def combine (a b : Int) (r s acc : Row) : Row :=
  match r, s with
  | _, [] => tail a r acc
  | [], _ => tail b s acc
  | (i, c) :: r', (j, d) :: s' =>
    if i < j then
      combine a b r' s ((i, a * c) :: acc)
    else if j < i then
      combine a b r s' ((j, b * d) :: acc)
    else
      let v := a * c + b * d
      combine a b r' s' (if v == 0 then acc else (i, v) :: acc)
where
  tail (k : Int) (r acc : Row) :=
    let t := if k == 1 then r else r.map fun (i, c) => (i, k * c)
    acc.foldl (fun l p => p :: l) t

private def gcd (g : Nat) : Row → Nat
  | [] => g
  | (_, c) :: r => if g == 1 then 1 else gcd (Nat.gcd g c.natAbs) r

def elim (r : Row) (c : Int) (s : Row) (d : Int) : Row :=
  let t := if d < 0 then combine (-d) c r s [] else combine d (-c) r s []
  let g := gcd 0 t
  if g < 2 then t else t.map fun (i, v) => (i, v.tdiv g)

end Row

end OAI.NumberTheory.RankCircuits.Tropic
