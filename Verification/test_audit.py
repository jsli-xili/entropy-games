"""Regression tests for axiom-log parsing and static trust-bypass scanning."""
import tempfile
import unittest
from pathlib import Path

from check_axioms import read_log, validate
from check_source import scan_text

SOURCE = "#print axioms EntropyGames.foo\n#print axioms EntropyGames.bar\n"
GOOD = (
    "'EntropyGames.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    "'EntropyGames.bar' does not depend on any axioms\n"
)


class AuditTests(unittest.TestCase):
    def test_allowed(self):
        self.assertEqual(validate(SOURCE, GOOD), 2)

    def test_empty_axioms(self):
        self.assertEqual(validate(SOURCE, GOOD.replace("[propext, Classical.choice, Quot.sound]", "[]")), 2)

    def test_multiline(self):
        self.assertEqual(validate(SOURCE, GOOD.replace("Classical.choice,", "Classical.choice,\n  ")), 2)

    def test_missing(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.splitlines()[0])

    def test_duplicate_log_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + GOOD)

    def test_duplicate_source_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE + SOURCE, GOOD)

    def test_extra(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + "'EntropyGames.baz' does not depend on any axioms\n")

    def test_sorry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "sorryAx"))

    def test_custom_axiom(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "EntropyGames.unproven"))

    def test_native_axiom(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "EntropyGames._native"))

    def test_encodings(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "log"
            for enc in ("utf-8", "utf-8-sig", "utf-16"):
                path.write_bytes(GOOD.encode(enc))
                self.assertEqual(validate(SOURCE, read_log(path)), 2)

    def test_ansi(self):
        self.assertEqual(validate(SOURCE, "\x1b[32m" + GOOD + "\x1b[0m"), 2)

    def test_source_scanner_ignores_comments_and_strings(self):
        clean = '-- sorry native_decide\n/- axiom foo -/\ndef s := "unsafe partial def"\n'
        self.assertIsNone(scan_text(clean))

    def test_source_scanner_catches_bypasses(self):
        for bad in (
            "theorem t : True := by sorry\n",
            "axiom bogus : False\n",
            "theorem t : 1 = 1 := by native_decide\n",
            "partial def loop : Nat := loop\n",
            "unsafe def u : Nat := 0\n",
            "set_option debug.skipKernelTC true\n",
        ):
            self.assertIsNotNone(scan_text(bad), f"Expected scanner to flag: {bad!r}")


if __name__ == "__main__":
    unittest.main()
