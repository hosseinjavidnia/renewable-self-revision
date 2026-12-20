"""Finite examples of continuity, payment and the separate readiness requirement."""

import unittest
from . import experiment


class TestMechanism(unittest.TestCase):
    def test_paid_return(self):
        for system in ("C", "X"):
            with self.subTest(system=system):
                start, short = experiment(system, 29, "none")
                paired_start, full = experiment(system, 29, "full")
                self.assertEqual(start, paired_start)
                self.assertTrue(start["ok"])
                self.assertEqual(len(short), 1)
                self.assertEqual(len(full), 5)
                before = short[0]["piece"]
                after = full[0]["piece"]
                for key in ("fresh", "update", "served", "matched", "ready", "clean"):
                    self.assertTrue(before[key] and after[key])
                self.assertEqual(before["focal"], after["focal"])
                self.assertFalse(before["funded"] or before["tag"])
                self.assertGreaterEqual(sum(t["piece"]["update"] for t in full), 2)
                for step in full:
                    b = step["piece"]
                    self.assertTrue(b["funded"] and b["tag"])
                    self.assertEqual(
                        step["entry"] + b["imported"], step["stock"] + b["exported"] + b["focal"]
                    )
                    if b["update"]:
                        self.assertTrue(b["grant"] and b["fresh"])
                        self.assertEqual(bool(b["handoff"]), system == "C")
                for previous, following in zip(full, full[1:]):
                    self.assertEqual(previous["stock"], following["entry"])
                    self.assertEqual(previous["identity"], following["identity"])
                    self.assertEqual(previous["post"], following["pre"])
                    self.assertEqual(previous["word"], following["initial_word"])


if __name__ == "__main__":
    unittest.main()
