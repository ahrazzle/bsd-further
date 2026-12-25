#!/usr/bin/env bash
# Check the final deduction assuming modularity and rank equality on a short model.
set -euo pipefail
cd "$(dirname "$0")/.."

emit() {
  sed '
    /^public import Mathlib$/a\
import Lean
    /^import .*\.Join\.Part24$/d
    /^import .*\.LT\.Coda$/cimport OAI.NumberTheory.RankCircuits.XL.Modularity
    s/^theorem weakBSD :/private theorem weakBSD_of_inputs (modularity : RankCircuits.XL.Modularity)\n    (rank : BSD.RADCOM.ShortRank) :/
    s/RankCircuits.LT.modularity E/modularity E/
    s/BSD\.RADCOM\.Join\.ShortRank /rank /
  ' OAI/NumberTheory/BSD/WeakBSD.lean
  cat <<'LEAN'

open Lean in
run_cmd do
  let used ← collectAxioms ``WeierstrassCurve.Affine.Rat.weakBSD_of_inputs
  for ax in used do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

#print axioms WeierstrassCurve.Affine.Rat.weakBSD_of_inputs
LEAN
}

if [[ ${1:-} == --emit ]]; then
  emit
  exit
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
emit > "$work/Endpoint.lean"
mapfile -t imports < <(awk '$NF == "Lean" {next} $1=="import" || ($1=="public" && $2=="import"){print $NF}' "$work/Endpoint.lean")
lake build "${imports[@]}"
lake env lean -DautoImplicit=false "$work/Endpoint.lean"
