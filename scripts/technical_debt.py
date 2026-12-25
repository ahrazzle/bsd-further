#!/usr/bin/env python3
"""Report Lean source markers for review. With no base, show the totals at HEAD.

Inspired by https://github.com/leanprover-community/riemann-hypothesis/pull/1508
Compare complete changed files so multiline settings and block comments have context.
"""

import argparse
from collections import Counter, defaultdict
import re
import subprocess
from urllib.parse import quote

EXCEPTIONS = "scripts/nolints-style.txt"
LAKEFILE = "lakefile.lean"
# Lean permits nested block comments. Quotes and line comments inside them are inert.
SKIP = re.compile(
    r'--[^\n]*|/-|«[^»]*»|\br(?P<hash>\#*)".*?"(?P=hash)|"(?:\\.|[^"\\])*"'
    r"|(?<![\w'])'(?:\\.|[^'\\\n])'", re.DOTALL)
BLOCK = re.compile(r"/-|-/")


def source(text):
    """Hide comments, strings and quoted identifiers before matching markers."""
    start = 0
    while match := SKIP.search(text, start):
        yield text[start:match.start()]
        start = match.end()
        if match[0] == "/-":
            depth = 1
            for delimiter in BLOCK.finditer(text, start):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    start = delimiter.end()
                    break
            else:
                return
    yield text[start:]


SETTING = re.compile(r"\bset_option\s+([\w.]+)\s+(true|false|[0-9_]+)\b")
LOCAL_IN = re.compile(r"\s+in(?![\w'])")
LAKE_SETTING = re.compile(r"⟨\s*`([\w.]+)\s*,\s*(true|false|[0-9_]+)\s*⟩")
LIMITS = {"maxHeartbeats", "synthInstance.maxHeartbeats", "synthInstance.maxSize",
          "maxRecDepth", "exponentiation.threshold"}
SWITCHES = {"autoImplicit": "true", "allowUnsafeReducibility": "true", "quotPrecheck": "false",
            "synthInstance.checkSynthOrder": "false"}
# A named declaration contains ":=". Stop at the first body arrow so that
# a tactic argument or a quotation in a term macro is not counted as a tactic.
TACTIC_HEADER = r"\b(?:[^=\n]|=(?!>)|\n[ \t])*:\s*tactic\b"
RULE_KIND = r"(?:\s*\(kind\s*:=\s*[\w.]+\))?"
# Count a rules block once, using its first pattern.
TACTIC_RULE = RULE_KIND + r"\s*\|\s*`\(\s*tactic\s*\|"
PATTERNS = {
    "erw": r"\berw\s*\[",
    "nolint": r"\bnolint\b",
    "attribute [-instance]": r"\battribute\s*\[\s*-\s*instance\b",
    "tactic elaborator": (r"\belab" + TACTIC_HEADER + r"(?:\s*<=\s*[\w.]+)?\s*=>"
                          + r"|\belab_rules" + RULE_KIND + r"\s*:\s*tactic\b"
                          + r"|\belab_rules" + TACTIC_RULE),
    "tactic macro": r"\bmacro" + TACTIC_HEADER + r"\s*=>|\bmacro_rules" + TACTIC_RULE,
    "run_tac": r"\brun_tac\b",
    "dsimp +instances": r"\bdsimp\s+(?:[+-]\w+\s+)*\+instances\b",
    "open Fin.CommRing": r"\bopen\b[^\n]*\bFin\.CommRing\b(?!\.)",
    "open Fin.NatCast": r"\bopen\b[^\n]*\bFin\.NatCast\b(?!\.)",
}


def markers(path, text):
    """Yield (label, detail). A changed limit or exception is a removal and an addition."""
    if path == EXCEPTIONS:
        for line in text.splitlines():
            if line.strip() and not line.lstrip().startswith("--"):
                yield "style exception", re.sub(r": line \d+ :", ":", line.strip())
        return
    code = " ".join(source(text))
    lake = path == LAKEFILE
    for setting in (LAKE_SETTING if lake else SETTING).finditer(code):
        option, value = setting.groups()
        option = option.removeprefix("weak.")
        if (option.startswith("backward.") or option in LIMITS or SWITCHES.get(option) == value
                or (option.startswith("linter.") and value == "false")):
            # Removing "in" can extend a setting beyond the next command.
            local = not lake and LOCAL_IN.match(code, setting.end())
            detail = value.replace("_", "") + (" in" if local else "")
            yield ("Lake " if lake else "") + option, detail
    if not lake:
        for label, pattern in PATTERNS.items():
            for _ in re.finditer(pattern, code):
                yield label, ""


def git(*args):
    return subprocess.check_output(["git", *args])


def tree(ref):
    if ref is None:
        return {}
    revision = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()
    files = {}
    for entry in git("ls-tree", "-rz", "--full-tree", revision, "--", "OAI", LAKEFILE, EXCEPTIONS).split(b"\0"):
        if entry:
            meta, name = entry.split(b"\t", 1)
            path = name.decode("utf-8")
            if path.endswith(".lean") or path == EXCEPTIONS:
                files[path] = meta.split()[2]
    return files


def counts(stream, path, oid):
    if oid is None:
        return Counter()
    stream.stdin.write(oid + b"\n")
    stream.stdin.flush()
    obj, kind, size = stream.stdout.readline().split()
    if obj != oid or kind != b"blob":
        raise ValueError("Expected a Git blob")
    text = stream.stdout.read(int(size)).decode("utf-8")
    if stream.stdout.read(1) != b"\n":
        raise ValueError("Truncated Git blob")
    return Counter(markers(path, text))


def changes(old, new):
    # Cancel matching occurrences only in the same file, before combining by label.
    added, removed, examples = Counter(), Counter(), defaultdict(list)
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as stream:
        for path in sorted(old.keys() | new.keys()):
            if old.get(path) == new.get(path):
                continue
            before = counts(stream, path, old.get(path))
            after = counts(stream, path, new.get(path))
            for sign, target, delta in [("+", added, after - before), ("-", removed, before - after)]:
                for (label, detail), count in delta.items():
                    target[label] += count
                    # Only trusted labels, option values and escaped paths enter the summary.
                    suffix = f" = {detail}" if detail and path != EXCEPTIONS else ""
                    examples[label, sign].append(f"{sign}{count} `{quote(path)}{suffix}`")
        stream.stdin.close()
    if stream.returncode:
        raise RuntimeError("Reading Git objects failed")
    return added, removed, examples


def report(base, head):
    added, removed, examples = changes(tree(base), tree(head))
    print("## Lean technical debt\n")
    if base is None:
        print("| Source marker | Count |\n| --- | ---: |")
        for label, n in added.most_common():
            print(f"| `{label}` | {n} |")
        return
    if not added and not removed:
        print("No changes to tracked source markers.")
        return
    print("Review the reasons for new settings, exceptions and tactics. Counts are advisory.\n")
    print("| Source marker | Added | Removed | Examples |\n| --- | ---: | ---: | --- |")
    for label in sorted(added.keys() | removed.keys()):
        sample = examples[label, "+"][:2] + examples[label, "-"][:2]
        print(f"| `{label}` | {added[label]} | {removed[label]} | {'<br>'.join(sample)} |")
    print("\nA move between files or a change in option value appears on both sides.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="?", help="compare this exact commit to HEAD")
    parser.add_argument("--head", default="HEAD", help="use a different target commit")
    options = parser.parse_args()
    report(options.base, options.head)
