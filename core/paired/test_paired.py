"""Small cases for the calibration, conditional means and long-run costs."""

import math
import unittest

from . import costs, prices
from .calibrate import fit
from .expectations import single, shared
import numpy as np


class PairedTests(unittest.TestCase):
    def test_population_slopes(self):
        # The independent reversal has probability 1/4 at each physical offer.
        S, C, W, influence = fit(np.array([3, 1] * 4))
        np.testing.assert_allclose(S, np.eye(2) / 2)
        np.testing.assert_allclose(C, [[0.25, 0.25, 0.125], [0.25, -0.25, 0.125]])
        np.testing.assert_allclose(W, [[0.5, 0.5, 0.25], [0.5, -0.5, 0.25]])
        np.testing.assert_allclose(influence[:, :, :2], 0.0, atol=1.0e-14)

    def test_influence(self):
        # A finite difference on each cell checks the variance calculation
        # for the projection estimated from the independent calibration sample.
        weights = np.array([3, 1] * 4, dtype=float) / 16
        *_, influence = fit(weights)
        for i in range(len(weights)):
            delta = np.eye(8)[i] * 1.0e-6
            derivative = (fit(weights + delta)[2] - fit(weights - delta)[2]) / 2.0e-6
            np.testing.assert_allclose(derivative, influence[i], atol=1.0e-9)

    def test_single_offer_from_full_stocks(self):
        # At capacity one every individual offer passes. A simultaneous
        # withdrawal fails, leaving five equal-probability shared offers.
        np.testing.assert_allclose(single(1, 1), [0.0, 0.25, 0.25, 0.0, 0.0, 0.0])
        np.testing.assert_allclose(shared(1, 1), [math.log(5 / 6), 0.4, 0.4, 0.1, -0.1])

    def test_unmarked_and_marked_costs(self):
        b = 4
        result = costs.row(b)
        ready = math.cos(math.pi / (2 * (b + 2))) ** 2
        marked = (math.cos(math.pi / (b + 3)) + math.cos(2 * math.pi / (b + 3))) / 2
        self.assertAlmostEqual(
            result["scaled_base"], -b * b * math.log(ready), places=11
        )
        self.assertAlmostEqual(
            result["extra_A"], b * b * math.log(ready / marked), places=11
        )
        self.assertAlmostEqual(result["extra_B"], 0.0, places=11)
        self.assertTrue(0 < result["extra_C"] < result["extra_A"])

    def test_correlated_finite_cost(self):
        result = prices.row(8)
        self.assertTrue(0 < result["extra_E"] < result["extra_D"])
        self.assertAlmostEqual(
            result["extra_E"], result["direct_difference_E"], places=11
        )
        self.assertLess(abs(result["dlog_D"]), 1.0e-10)
        self.assertLess(abs(result["dlog_E"]), 1.0e-10)
