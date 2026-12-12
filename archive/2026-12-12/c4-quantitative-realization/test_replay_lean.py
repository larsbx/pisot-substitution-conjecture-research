"""Adversarial controls for the replay import and audit parser."""
import unittest
from replay_lean import audit_receipts, imports


class ReplayChecks(unittest.TestCase):
    def test_imports_and_nested_comments(self):
        src = b'''/- import Fake\n/- nested -/ -/\nimport A B -- C\npublic import D\n'''
        self.assertEqual(imports(src), ["A", "B", "D"])

    def test_standard_and_zero(self):
        src = b"#print axioms Psc.one\n#print axioms two\n"
        log = "'Psc.one' depends on axioms: [propext,\n Quot.sound]\n'Psc.two' does not depend on any axioms"
        self.assertEqual(len(audit_receipts(src, log)), 2)

    def test_missing(self):
        with self.assertRaises(ValueError):
            audit_receipts(b"#print axioms one\n#print axioms two\n",
                           "'Psc.one' does not depend on any axioms")

    def test_untrusted_axiom(self):
        with self.assertRaises(ValueError):
            audit_receipts(b"#print axioms one\n", "'Psc.one' depends on axioms: [sorryAx]")

    def test_unexpected_receipt(self):
        with self.assertRaises(ValueError):
            audit_receipts(b"#print axioms one\n", "'Psc.other' does not depend on any axioms")

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            audit_receipts(b"#print axioms one\n#print axioms two\n",
                           "'Psc.one' does not depend on any axioms\n'Psc.one' does not depend on any axioms")


if __name__ == "__main__":
    unittest.main()
