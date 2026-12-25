#!/usr/bin/env bash
# Run Mathlib's text-based style linters (`lake exe lint-style`) on every tracked OAI module.
# Pass --fix to apply the automatic fixes. Exceptions are listed in scripts/nolints-style.txt.
# In CI, LINT_STYLE_PACK names a folder with the linter that pack-lint-style.sh saved.
set -euo pipefail
cd "$(dirname "$0")/.."

# Mathlib checks only direct imports in the root's own top-level namespace.
# Keep the root inside OAI and give each invocation its own directory.
work=$(mktemp -d OAI/StyleLintXXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
root=$work/Root.lean
git -c core.quotePath=false ls-files -- 'OAI/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/import /' > "$root"
# The test index used by pack-lint-style.sh belongs only to this checkout.
unset GIT_INDEX_FILE

if [[ -z ${LINT_STYLE_PACK:-} ]]; then
  # Building lint-style needs only about 150 Mathlib modules, so skip the full cache download.
  module=${root%.lean}
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe lint-style "$@" "${module//\//.}"
  exit
fi

# Keep checkout-specific links out of the saved pack.
runtime=$(mktemp -d)
trap 'rm -rf -- "$work" "$runtime"' EXIT
pack=$(realpath "$LINT_STYLE_PACK")
ln -s "$pack"/{run,lint-style,lakefile.toml,lake-manifest.json} "$PWD/OAI" "$PWD/scripts" "$runtime"

# The linters look at one file at a time, so give each core a share of the imports.
split --number="r/$(nproc)" --numeric-suffixes --additional-suffix=.lean "$root" "${root%.lean}_"
shares=("${root%.lean}"_*.lean)
pids=()
for share in "${shares[@]}"; do
  module=${share%.lean}
  "$runtime/run" "$@" "${module//\//.}" > "$share.log" 2>&1 &
  pids+=($!)
done
status=0
for i in "${!pids[@]}"; do
  wait "${pids[i]}" || status=1
  cat "${shares[i]}.log"
done
echo "Checked $(cat "${shares[@]}" | wc -l) tracked modules in ${#shares[@]} parallel runs."
exit "$status"
