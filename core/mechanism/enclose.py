"""Directed integer endpoints for the physical probability bounds.
The only transcendental inputs are the four displayed series below.
All error allowances here are absolute unless explicitly logarithmic.
"""

from functools import lru_cache
from fractions import Fraction
from math import isqrt
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR

S = 10**400


def floorceil(a, b):
    return a // b, -((-a) // b)


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, l, h):
        assert l <= h
        self.lo = l
        self.hi = h

    def __repr__(self):
        return f"[{self.left()}, {self.right()}]"

    def edge(self, up, digits):
        with localcontext() as c:
            c.prec = digits
            c.rounding = ROUND_CEILING if up else ROUND_FLOOR
            return str(Decimal(self.hi if up else self.lo) / S)

    def left(self, digits=16):
        return self.edge(False, digits)

    def right(self, digits=16):
        return self.edge(True, digits)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Box(0, max(-self.lo, self.hi))

    def __add__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        q = B(o)
        return Box(self.lo + q.lo, self.hi + q.hi)

    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        q = B(o)
        return Box(self.lo - q.hi, self.hi - q.lo)

    def __rsub__(self, o):
        return B(o) - self

    def __mul__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        q = B(o)
        a, b, c, d = self.lo, self.hi, q.lo, q.hi
        p = (a * c, a * d, b * c, b * d)
        return Box(min(p) // S, -((-max(p)) // S))

    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        q = B(o)
        a, b, c, d = self.lo, self.hi, q.lo, q.hi
        if d < 0:
            return (-self) / (-q)
        assert c > 0
        return Box(a * S // (d if a >= 0 else c), -((-b * S) // (c if b >= 0 else d)))

    def __rtruediv__(self, o):
        return B(o) / self

    def __pow__(self, p):
        assert type(p) == int
        if p < 0:
            return B(1) / (self ** (-p))
        if p == 0:
            return B(1)
        if p == 1:
            return self
        q = self ** (p // 2)
        return q * q * (self if p % 2 else 1)

    def __lt__(self, o):
        return self.hi < B(o).lo

    def __gt__(self, o):
        return self.lo > B(o).hi

    def __le__(self, o):
        return self.hi <= B(o).lo

    def __ge__(self, o):
        return self.lo >= B(o).hi

    def positive_part(self):
        return Box(max(0, self.lo), max(0, self.hi))

    def sqrt(self):
        assert self.lo >= 0
        return Box(isqrt(self.lo * S), isqrt(self.hi * S) + 1)


@lru_cache(maxsize=256)
def constant(x):
    assert isinstance(x, (int, str, Fraction)), repr(x)
    s = Fraction(x) * S
    return Box(*floorceil(s.numerator, s.denominator))


def B(x):
    return x if isinstance(x, Box) else constant(x)


class Jet:
    """Interval automatic differentiation along the two bias coordinates."""

    __slots__ = ("v", "x", "y")

    def __init__(self, v, x=0, y=0):
        self.v = B(v)
        self.x = B(x)
        self.y = B(y)

    def __add__(self, o):
        q = J(o)
        return Jet(self.v + q.v, self.x + q.x, self.y + q.y)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.x, -self.y)

    def __sub__(self, o):
        return self + (-J(o))

    def __rsub__(self, o):
        return J(o) - self

    def __mul__(self, o):
        q = J(o)
        return Jet(self.v * q.v, self.x * q.v + self.v * q.x, self.y * q.v + self.v * q.y)

    __rmul__ = __mul__

    def __truediv__(self, o):
        q = J(o)
        v = self.v / q.v
        return Jet(v, (self.x - v * q.x) / q.v, (self.y - v * q.y) / q.v)

    def __rtruediv__(self, o):
        return J(o) / self


def J(x):
    return x if isinstance(x, Jet) else Jet(x)


@lru_cache(maxsize=4096)
def exponent(lo, hi):
    if hi < 0:
        return 1 / exponent(-hi, -lo)
    if lo < 0:
        return Box(exponent(lo, lo).lo, exponent(hi, hi).hi)
    x = Box(lo, hi)
    shift = max(0, (128 * hi // S).bit_length())
    z = x / (1 << shift)
    assert 0 <= z.lo and 100 * z.hi <= S
    term = acc = B(1)
    for k in range(1, 600):
        term = term * z / k
        acc += term
        if term.hi <= 2:
            # Remaining ratio <= .01, so omitted sum < 1 absolute lattice unit.
            acc = Box(acc.lo, acc.hi + 1)
            break
    else:
        raise ArithmeticError
    for _ in range(shift):
        acc = acc * acc
    return acc


def exp(x):
    if isinstance(x, Jet):
        v = exp(x.v)
        return Jet(v, v * x.x, v * x.y)
    t = B(x)
    return exponent(t.lo, t.hi)


@lru_cache(maxsize=2048)
def local_log(u):
    assert 1 <= u <= 2
    z = B((u - 1) / (u + 1))
    v = z * z
    term = z
    a = B(0)
    for k in range(800):
        a += term / (2 * k + 1)
        if term.hi <= 2:
            # v <= 1/9. Omitted sum without the factor of two is at most 1/4 unit.
            return 2 * Box(a.lo, a.hi + 1)
        term *= v
    raise ArithmeticError


LN2 = local_log(Fraction(2))


def scalar_log(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(2) ** k:
        k -= 1
    return local_log(x / Fraction(2) ** k) + k * LN2


def ln(x):
    if type(x) in (str, int, Fraction):
        return scalar_log(Fraction(x))
    return Box(scalar_log(Fraction(x.lo, S)).lo, scalar_log(Fraction(x.hi, S)).hi)


def atan_small(k):
    u = term = 1 / B(k)
    a = B(0)
    for i in range(500):
        a += term / (2 * i + 1)
        if abs(term).hi <= 2:
            return Box(a.lo - 1, a.hi + 1)
        term *= -u * u
    raise ArithmeticError


PI = 16 * atan_small(5) - 4 * atan_small(239)


def erf(x):
    assert x > 0 and x < "0.1"
    term = x
    a = B(0)
    for i in range(500):
        a += term / (2 * i + 1)
        if abs(term).hi <= 2:
            return 2 * Box(a.lo - 1, a.hi + 1) / PI.sqrt()
        term *= -x * x / (i + 1)
    raise ArithmeticError


def minimum(xs):
    xs = list(xs)
    return Box(min(x.lo for x in xs), min(x.hi for x in xs))


def maximum(xs):
    xs = list(xs)
    return Box(max(x.lo for x in xs), max(x.hi for x in xs))
