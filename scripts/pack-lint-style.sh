#!/usr/bin/env bash
# Pack the linter that lint-style.sh has built, so that CI can run it again without Lean or Mathlib.
# Usage: scripts/pack-lint-style.sh FOLDER
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p "$1"
pack=$(realpath "$1")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

strip -o "$pack/lint-style" .lake/packages/mathlib/.lake/build/bin/lint-style
# lint-style reads the options of this package, and Lake can load those from TOML without Lean.
# No dependency can change them, so leave the dependencies out.
lake translate-config toml "$work/translated.toml"
awk '/^\[/ { skip = /^\[\[require\]\]/ } !skip' "$work/translated.toml" > "$pack/lakefile.toml"
echo '{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": []}' > "$pack/lake-manifest.json"
cat > "$pack/run" <<'EOS'
#!/bin/sh
cd "$(dirname "$0")" && LEAN_SYSROOT=$PWD LAKE_HOME=$PWD LEAN_SRC_PATH=. exec ./lint-style "$@"
EOS
chmod +x "$pack/run"

# Lake and the pack must both reject a module that breaks every rule, with the same errors.
sample=$(mktemp -d OAI/StyleLintSampleXXXXXXXX)
trap 'rm -rf -- "$work" "$sample"' EXIT
bad=$sample/aux.lean
printf '%s\r\n' '-- Adaptation note: sample' 'def a := 1 ;' 'def b := 1 ' '-- ▤' > "$bad"
# List the sample in a copy of the index, so that Git does not keep it.
cp "$(git rev-parse --git-path index)" "$work/index"
export GIT_INDEX_FILE=$work/index
git add --intent-to-add "$bad"
lint() {
  if LINT_STYLE_PACK=$1 scripts/lint-style.sh > "$work/log" 2>&1; then
    echo "The style violations in $bad were not reported." >&2
    return 1
  fi
  # If the linter fails before checking the sample, show the original error.
  if ! grep -qF "error: $bad:" "$work/log"; then
    cat "$work/log" >&2
    return 1
  fi
  grep '^error' "$work/log"
}
lint '' > "$work/lake"
lint "$pack" > "$work/pack"
cat "$work/lake"
diff "$work/lake" "$work/pack"
