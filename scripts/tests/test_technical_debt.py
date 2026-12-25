import contextlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import technical_debt as debt


def lean(text):
    return list(debt.markers("OAI/Test.lean", text))


class SourceTests(unittest.TestCase):
    def test_comments_and_strings(self):
        self.assertEqual(lean('''
            -- set_option linter.all false
            /- outer /- erw [x] -/ set_option maxHeartbeats 42 -/
            def text := "run_tac"
            def raw := r#"a "run_tac" marker"#
            def «erw [test]» := '"'
            set_option /- reason -/ linter.unusedSectionVars
              false in
            example : True := by trivial
        '''), [("linter.unusedSectionVars", "false in")])

    def test_limits_and_switches(self):
        actual = lean("""
            set_option maxHeartbeats 1_000_000 in
            set_option synthInstance.maxSize 4096
            set_option backward.isDefEq.respectTransparency false
            set_option allowUnsafeReducibility true
            set_option autoImplicit false
            set_option linter.all true
            set_option weak.linter.deprecated false
        """)
        self.assertEqual(actual, [
            ("maxHeartbeats", "1000000 in"), ("synthInstance.maxSize", "4096"),
            ("backward.isDefEq.respectTransparency", "false"),
            ("allowUnsafeReducibility", "true"), ("linter.deprecated", "false")])

    def test_local_option_scope(self):
        option = "set_option maxHeartbeats 42"
        self.assertEqual(lean(option + " /- why -/\n  in\nexample : True := trivial"),
                         [("maxHeartbeats", "42 in")])
        for command in ("inductive X", "instance", "include h", "in'"):
            with self.subTest(command=command):
                self.assertEqual(lean(option + "\n" + command), [("maxHeartbeats", "42")])

    def test_tactics_and_rewrites(self):
        actual = lean('''
            scoped elab "finish" t:term : tactic => pure ()
            elab_rules : tactic
            run_tac do pure ()
            erw [h]; erw [k]
            attribute [-instance] inst
            dsimp +instances
        ''')
        self.assertCountEqual([key for key, _ in actual], [
            "tactic elaborator", "tactic elaborator", "run_tac", "erw", "erw",
            "attribute [-instance]", "dsimp +instances"])

    def test_project_options(self):
        text = "⟨`linter.style.header, false⟩, ⟨`linter.mathlibStandardSet, true⟩"
        self.assertEqual(list(debt.markers(debt.LAKEFILE, text)),
                         [("Lake linter.style.header", "false")])

    def test_tactic_declarations(self):
        actual = lean('''
            elab (name := skimTac) &"skim" : tactic => pure ()
            elab "using_sample" : tactic <= run => pure ()
            scoped macro &"misty" cfg:Lean.Parser.Tactic.optConfig
                "[" xs:term,* "]" : tactic => `(tactic| trivial)
            local macro "local_close" : tactic => `(tactic| trivial)
            macro_rules (kind := Demo.close)
              | `(tactic| close) => `(tactic| trivial)
              | `(tactic| close $x) => `(tactic| exact $x)
            elab_rules
              | `(tactic| next_step) => pure ()
        ''')
        self.assertCountEqual([key for key, _ in actual],
                              ["tactic elaborator"] * 3 + ["tactic macro"] * 3)

    def test_tactic_arguments_and_quotations(self):
        self.assertEqual(lean('''
            -- macro "hidden" : tactic => sorry
            /- elab (name := hidden) "hidden" : tactic => pure () -/
            def text := "macro foo : tactic => bar"
            macro "wrap " t:tactic : term => `(by $t)
            elab "quote " t:tactic : term => pure t
            macro_rules
              | `(term| sample) => `(by trivial)
            syntax "next_step" : tactic
        '''), [])

    def test_exception_location(self):
        def exception(line):
            return list(debt.markers(debt.EXCEPTIONS, f"-- note\n\nA : line {line} : ERR_UNICODE : ◉"))
        self.assertEqual(exception(1), exception(100))
        self.assertEqual(len(exception(1)), 1)


class GitTests(unittest.TestCase):
    def test_changed_files_and_total(self):
        # A caller's Git environment must never redirect the fixture to another worktree.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        with (patch.dict(os.environ, env, clear=True), tempfile.TemporaryDirectory() as directory,
              contextlib.chdir(directory)):
            def git(*args):
                subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=t@example.org",
                                "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", *args],
                               check=True)

            def report(base=None):
                summary = io.StringIO()
                with contextlib.redirect_stdout(summary):
                    debt.report(base, "HEAD")
                return summary.getvalue()

            git("init", "-q")
            Path("OAI").mkdir()
            x = Path("OAI/A.lean")
            x.write_text("set_option linter.all false\n")
            y = Path("OAI/B.lean")
            y.write_text("set_option maxHeartbeats 42\n")
            z = Path("OAI/Scope.lean")
            z.write_text("set_option linter.unusedVariables false in\nexample : True := trivial\n")
            Path("Outside.lean").write_text("run_tac\n")
            git("add", ".")
            git("commit", "-qm", "before")
            x.rename("OAI/C`|<.lean")
            y.write_text("set_option maxHeartbeats 0\n")
            z.write_text(z.read_text().replace("false in", "false"))
            git("add", "-A")
            git("commit", "-qm", "after")
            y.write_text("run_tac\n")  # Only committed bytes count.
            totals = report()
            self.assertIn("| `linter.all` | 1 |", totals)
            self.assertNotIn("run_tac", totals)
            diff = report("HEAD^1")
            self.assertIn("| `linter.all` | 1 | 1 |", diff)
            self.assertIn("| `maxHeartbeats` | 1 | 1 |", diff)
            self.assertIn("| `linter.unusedVariables` | 1 | 1 |", diff)
            self.assertIn("+1 `OAI/Scope.lean = false`", diff)
            self.assertIn("-1 `OAI/Scope.lean = false in`", diff)
            self.assertIn("C%60%7C%3C.lean", diff)
            self.assertIn(" = 0", diff)
            self.assertIn(" = 42", diff)
            self.assertIn("No changes", report("HEAD"))
