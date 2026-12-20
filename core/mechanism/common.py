"""Private count and parameter services, shared with the separate operating experiment."""

import sys, hashlib, random, json, math
from pathlib import Path
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
import gmpy2 as gm
from gmpy2 import mpfr as Q, exp, log, sqrt
from . import counter, enclose as iv

assert sys.flags.optimize == 0
gm.get_context().precision = 2048
parameters = json.loads(Path(__file__).with_name("parameters.json").read_text(encoding="utf-8"))
D = parameters["model"]
P = parameters["experiment"]


def integer(key):
    return int(Fraction(str(D[key])))


N = integer("joint_n")
NS = integer("stable_n") if "stable_n" in D else N
NV = integer("V_slope_n")
NREL, M = D["release_n"], D["extra_m"]
SCREEN, FIT, VALID = D["screen_m"], D["fit_m"], D["validation_m"]
OP, T, K = map(integer, ("circuit_envelope", "T", "work_K"))
READ, PREP = OP, 100 * OP
B = 2 * K + 2
R = B + 1
WC, WX = 1000 * K - 2, 10 * K + 14
EXTRA = math.isqrt(K)


def price(plan):
    assert plan in D["programs"]
    return OP * 10**29 + EXTRA * (plan == "P")


H = Fraction(D["difference_step"])
HV = Fraction(D["V_step"])
HS = Fraction(D.get("stable_step", D["difference_step"]))
AS = Fraction(D.get("stable_tol", D["joint_tol"]))
ERR = Fraction(D["mean_width"])
ALPHA_RATIONAL = Fraction(D["alpha"])
ALPHA = Q(D["alpha"])
EPS = Q(str(D["design_epsilon"]))
PUBLIC = {
    k: D[k]
    for k in (
        "outputs",
        "beta",
        "joint_tol",
        "V_tol",
        "symbols",
        "L_raw",
        "shield_centers",
        "importance_bits",
        "wire_m",
        "records",
        "nodes",
        "signed_bits",
        "trust",
        "release_cut",
        "risk",
    )
}


class Refusal(Exception):
    pass


class Ambiguity(ArithmeticError):
    pass


def seed_for(*items):
    """Derive a deterministic random stream for the named operation."""
    return int.from_bytes(hashlib.sha256(str((P["seed"], *items)).encode()).digest()[:16], "big")


def fraction(x):
    if type(x) == Q:
        a, b = x.as_integer_ratio()
        return Fraction(int(a), int(b))
    if type(x) == float:
        return Fraction(str(x))
    return Fraction(x)


def law(x):
    if isinstance(x, iv.Box):
        return counter.enclosed(x.lo, x.hi, iv.S)
    return counter.prob(fraction(x))


def F(k, b, t):
    return -Q(k) * gm.expm1(-(Q(k) + b) * t) / (Q(k) + b)


def A(k, b, l, t):
    return exp(-Q(l) * t) * F(k, Q(b) - l, t)


def radius(n, cells=D["stat_cells"], alpha=ALPHA):
    return sqrt(2 * log(2 * Q(cells) * n * (n + 1) / alpha) / n)


class Random:
    def __init__(self, seed):
        self.seed = int(seed)
        self.r = random.Random(self.seed)
        self.bits = random.Random(seed_for("guard-stream-v2", self.seed))
        self.stats = Counter()

    def U(self):
        # Odd numerator fits without any rounding at 2048 bits.
        u = Q(2 * self.r.getrandbits(1536) + 1) / (1 << 1537)
        if not 0 < u < 1:
            raise Ambiguity("midpoint conversion")
        return u

    def sign(self):
        return 1 if self.r.getrandbits(1) else -1

    def event(self, p):
        return self.r.getrandbits(counter.PREC) < counter.prob(p).a

    def bin(self, n, p):
        if type(n) != int or n < 0:
            raise ValueError(n)
        self.stats["calls"] += 1
        return counter.count(self.r, n, counter.prob(p), self.stats)

    def split(self, n, probabilities):
        m = Fraction(1)
        out = []
        for p in probabilities:
            x = fraction(p)
            if x < 0 or x > m:
                raise ArithmeticError("partition")
            k = self.bin(n, x / m) if x and n else 0
            out.append(k)
            m -= x
            n -= k
        return out + [n]

    def rare(self, log_bound, label, chunk=256):
        # log_bound is an upper endpoint for log P(bad). The ceiling on log 2 is rational.
        k = 0
        while True:
            x = self.bits.getrandbits(chunk)
            if x:
                k += chunk - x.bit_length() + 1
                break
            k += chunk
        if type(log_bound) == int:
            ok = 10**9 * log_bound < -693147181 * k
        else:
            y = fraction(log_bound)
            ok = 10**9 * y.numerator < -693147181 * k * y.denominator
        if not ok:
            raise Ambiguity(("unresolved tail", label, k))
        self.stats[label] += 1
        self.stats["max_lead"] = max(self.stats["max_lead"], k)

    def change_clock(self, duration, count=1):
        assert 0 < duration <= 10**205 and 0 < count <= 10**205
        # The first-jump probability is at most 10^(410-10^220).
        self.rare(2 * (410 - 10**220), "clock_zero")
        return ()

    def checkpoint(self):
        return self.seed, self.r.getstate(), self.bits.getstate(), dict(self.stats)
