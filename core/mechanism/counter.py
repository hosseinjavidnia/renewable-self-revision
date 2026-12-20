"""Guarded integer count law. No floating filter. The random interval is never recentered."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt
import gmpy2 as gm
from gmpy2 import mpfr as Q

PREC = 1152
DEN = 1 << PREC
SCORE_BITS = 40
UNIT = 1 << SCORE_BITS
HEAD = 14
CHUNK = 96
START = 1 << (HEAD - 1)


def _neglogs():
    # z=normalized leading bits / 2^HEAD is exactly representable.
    with gm.context(precision=128, round=gm.RoundUp):
        lo = [int(gm.floor(-gm.log(Q(j) / 2**HEAD) * UNIT)) for j in range(START, 2 * START + 1)]
    with gm.context(precision=128, round=gm.RoundDown):
        hi = [int(gm.ceil(-gm.log(Q(j) / 2**HEAD) * UNIT)) for j in range(START, 2 * START + 1)]
    assert all(0 <= a <= b and b - a <= 1 for a, b in zip(lo, hi))
    return lo, hi


LOW, HIGH = _neglogs()


class Probability:
    """One exact dyadic probability. Enclosed inputs must determine its nearest integer."""

    __slots__ = ("a", "b", "pair", "val")

    def __init__(self, a):
        assert type(a) == int and 0 <= a <= DEN
        self.a = a
        self.b = min(a, DEN - a)
        self.pair = self.b * (DEN - self.b)
        with gm.context(precision=2048):
            self.val = Q(a) / DEN
            assert self.val * DEN == a

    def __repr__(self):
        return f"Probability({self.a})"


@lru_cache(maxsize=8192)
def compiled(a):
    return Probability(a)


def nearest(u, v):
    # Round ties toward the larger numerator. Inputs at a tie remain exact rationals.
    return (2 * DEN * u + v) // (2 * v)


def enclosed(lo, hi, scale):
    a = nearest(lo, scale)
    b = nearest(hi, scale)
    if a != b:
        raise ArithmeticError("probability interval crosses rounding boundary")
    return compiled(a)


@lru_cache(maxsize=16384)
def plain(p):
    u, v = Fraction(p).as_integer_ratio() if isinstance(p, str) else p.as_integer_ratio()
    if not 0 <= u <= v:
        raise ArithmeticError("invalid Bernoulli parameter")
    return compiled(nearest(int(u), int(v)))


def prob(p):
    return p if type(p) == Probability else plain(p)


def directed_gap(p, n, val, size):
    """Uniform in [val, val+1]/2^size. Certify the integer gap by directed logarithms."""
    if val + 1 == 1 << size:
        return None
    bits = max(PREC, size + 2, n.bit_length() + 128)
    with gm.context(precision=bits, round=gm.RoundDown):
        a = gm.log1p(-Q(val + 1) / (1 << size))
        b = gm.log1p(-Q(p) / DEN)
    with gm.context(precision=bits, round=gm.RoundUp):
        c = gm.log1p(-Q(val) / (1 << size))
        d = gm.log1p(-Q(p) / DEN)
        upper = int(gm.floor(a / d))
    with gm.context(precision=bits, round=gm.RoundDown):
        lower = int(gm.floor(c / b))
    if lower >= n:
        return n + 1
    if lower == upper:
        return lower + 1
    return None


def gaps(stream, n, p):
    k = 0
    while n:
        x = stream.getrandbits(CHUNK)
        if (x << (PREC - CHUNK)) >= n * p:
            return k
        for size in range(CHUNK, 4097, CHUNK):
            if size > CHUNK:
                x = (x << CHUNK) | stream.getrandbits(CHUNK)
            d = directed_gap(p, n, x, size)
            if d is not None:
                break
        else:
            raise ArithmeticError("geometric threshold unresolved")
        if d > n:
            return k
        n -= d
        k += 1
    return k


@lru_cache(maxsize=8192)
def log_pair(i, j, bits, direction):
    with gm.context(precision=bits, round=direction):
        return gm.lngamma(Q(i + 1)) + gm.lngamma(Q(j + 1))


@lru_cache(maxsize=8192)
def log_odds(p, bits, direction):
    with gm.context(precision=bits, round=direction):
        return gm.log(Q(p) / (DEN - p))


def exact_side(n, p, m, k, j, x, size, bits, lower):
    # k-m may be negative. Reverse the odds so every multiplication preserves bounds.
    pos, neg = (gm.RoundDown, gm.RoundUp) if lower else (gm.RoundUp, gm.RoundDown)
    denominator = log_pair(k, n - k, bits, neg)
    numerator = log_pair(m, n - m, bits, pos)
    odds = log_odds(p if k > m else DEN - p, bits, pos)
    with gm.context(precision=bits, round=neg):
        cut = gm.log(Q(x + int(lower)))
    with gm.context(precision=bits, round=pos):
        return numerator - denominator + abs(k - m) * odds + (size + j) * gm.log(Q(2)) - cut


def refine(stream, n, p, m, k, j, x):
    size = CHUNK
    for target in (CHUNK, 384, 1536, 3072):
        if target > size:
            x = (x << (target - size)) | stream.getrandbits(target - size)
            size = target
        if not x:
            continue
        bits = max(PREC, n.bit_length() + size + 64)
        if exact_side(n, p, m, k, j, x, size, bits, True) > 0:
            return True
        if exact_side(n, p, m, k, j, x, size, bits, False) < 0:
            return False
    raise ArithmeticError("acceptance interval unresolved")


def count(stream, n, law, stats):
    if n == 0 or law.a == 0:
        return 0
    if law.a == DEN:
        return n
    p = law.b
    if n * p < 8 * DEN:
        k = gaps(stream, n, p)
    else:
        m = ((n + 1) * p) >> PREC
        v = (n * law.pair) >> (2 * PREC)
        d = 5 * isqrt(v) // 4 + 6
        while True:
            x = stream.getrandbits(64)
            j = 0
            while not x:
                j += 64
                x = stream.getrandbits(64)
            j += 64 - x.bit_length()
            off = stream.randrange(2 * d)
            k = m + j * d + off if off < d else m - 1 - j * d - (off - d)
            if k < 0 or k > n:
                continue
            if k == m:
                break
            x = stream.getrandbits(CHUNK)
            width = x.bit_length()
            if v >= 10 and width >= HEAD:
                # The leading bits enclose the entire private uniform, including its unknown tail.
                a = (x >> (width - HEAD)) - START
                t = abs(k - m)
                if v > t + 1 and 2 * ((CHUNK - width + j) * LOW[0] + LOW[a + 1]) * (
                    v - t - 1
                ) > UNIT * t * (t + 1):
                    break
                if 2 * ((CHUNK - width + j) * HIGH[0] + HIGH[a]) * (v + t + 2) < UNIT * t * (t - 1):
                    continue
            stats["refine"] += 1
            if v < 10:
                stats["corner"] += 1
            if refine(stream, n, p, m, k, j, x):
                break
    return k if p == law.a else n - k
