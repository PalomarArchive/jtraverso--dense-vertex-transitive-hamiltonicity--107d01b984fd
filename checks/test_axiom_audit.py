#!/usr/bin/env python3
"""Exercise the exact audit CLI with synthetic positive and negative cases.
This tests the parser, not any mathematical proof.
"""
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent
NAMES = re.findall(r"^#print axioms (\S+)\s*$",
                   (ROOT / "Audit.lean").read_text(encoding="utf-8"), re.M)

def report(name, axioms="propext, Classical.choice, Quot.sound"):
    return f"'{name}' depends on axioms: [{axioms}]"

class AuditParserTests(unittest.TestCase):
    def run_audit(self, lines):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "audit.txt"
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(ROOT / "check_axioms.py"), str(path)],
                capture_output=True, text=True, check=False)

    def setUp(self):
        self.assertEqual(len(NAMES), 13)
        self.assertEqual(len(set(NAMES)), 13)
        self.valid = [report(name) for name in NAMES]

    def test_all_standard(self):
        self.assertEqual(self.run_audit(self.valid).returncode, 0)

    def test_empty_axioms(self):
        for empty in (report(NAMES[0], ""),
                      f"'{NAMES[0]}' does not depend on any axioms"):
            self.assertEqual(self.run_audit([empty] + self.valid[1:]).returncode, 0)

    def test_missing(self):
        result = self.run_audit(self.valid[:-1])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing reports", result.stderr)

    def test_duplicate(self):
        result = self.run_audit(self.valid + self.valid[:1])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate axiom report", result.stderr)

    def test_forbidden(self):
        for bad in ("sorryAx", "Lean.ofReduceBool", "custom_axiom"):
            result = self.run_audit([report(NAMES[0], bad)] + self.valid[1:])
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unexpected axioms", result.stderr)

    def test_unrelated_reports_do_not_substitute(self):
        result = self.run_audit(self.valid[:-1] + [report("Other.decl")])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing reports", result.stderr)

if __name__ == "__main__":
    unittest.main()
