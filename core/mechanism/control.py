"""Controller with finite counters and protected updates based on measured responses."""

from dataclasses import dataclass, field
from fractions import Fraction as F
import itertools
from .common import (
    PUBLIC,
    AS,
    HS,
    NV,
    NS,
    HV,
    ERR,
    H,
    SCREEN,
    FIT,
    VALID,
    M,
    NREL,
    ALPHA_RATIONAL,
    Refusal,
    iv,
    fraction,
)

POOL = tuple(
    itertools.product(range(PUBLIC["outputs"]), repeat=PUBLIC["symbols"] ** PUBLIC["L_raw"])
)
assert len(POOL) == 16


def restrictions(symbol):
    return {
        i: tuple(program for program in POOL if program[symbol] == i)
        for i in range(PUBLIC["outputs"])
    }


scale = 10**90


def word(x):
    y = x if type(x) == F else F(x)
    if max(y.numerator.bit_length(), y.denominator.bit_length()) > 8192:
        raise Refusal("counter overflow")
    return y


def exact(z):
    z = word(z)
    return F(round(z * scale), scale)


def upper(z):
    return F(-((-z.hi * 10**110) // iv.S), 10**110)


def width(n, cells=10**6):
    return upper((2 * iv.ln(2 * cells * n * (n + 1) / alpha) / n).sqrt())


# All transcendental thresholds are rounded up offline on a 10^-110 grid.
# The operating controller cross-multiplies integers.
alpha = ALPHA_RATIONAL
screen_rad = width(SCREEN, len(POOL))
risk_radius = upper((iv.ln(iv.PI**2 * VALID**2 * (1 / alpha) / 6) / (2 * VALID)).sqrt())
wire_radius = upper((iv.ln(12 / alpha) / (2 * PUBLIC["wire_m"])).sqrt())
polar_radius = upper((iv.ln(2 / alpha) / (2 * SCREEN)).sqrt())
beta = F(PUBLIC["beta"])
A1 = F(PUBLIC["joint_tol"])
AV = F(PUBLIC["V_tol"])
CUT = fraction(PUBLIC["release_cut"])
RISK = fraction(PUBLIC["risk"])


def rawmap(probes, guards, W):
    if len(probes) != 3 or len(guards) != 2:
        raise Refusal("incomplete contact sweep")
    j = []
    for z, expected in zip(probes, (F(1, 2 * (W + 2)), F(-1, 4), F(-1, 4))):
        if len(z) != 4 or z.count(0) != 3 or z.count(expected) != 1:
            raise Refusal("nonunique contrast")
        j.append(z.index(expected))
    if len(set(j)) != 3:
        raise Refusal("repeated channel")
    j.insert(1, (set(range(4)) - set(j)).pop())
    stable = {
        i for i, v in guards.items() if not v["connected"] or (v["shared"] and all(v["permits"]))
    }
    if len(stable) != 1:
        raise Refusal("missing unique dry contact")
    return tuple(j), next(iter(stable)), next(iter(set(guards) - stable))


def select_wire(cells):
    if len(cells) != 3 or any(len(c) != 2 for c in cells):
        raise Refusal("coupon evidence")
    sizes = [abs(u - v) for u, v in cells]
    a, b = sorted(range(len(sizes)), key=sizes.__getitem__)[-2:]
    if sizes[b] - sizes[a] <= 4 * wire_radius:
        raise Refusal("wire separation")
    return b, tuple(sizes)


@dataclass(frozen=True)
class Record:
    code: int
    anchor: tuple
    row: tuple
    intercept: F
    screen: F
    validation: F
    evidence: int
    winner: tuple
    activation_gap: int = 0
    marks: tuple = ()

    @property
    def signature(self):
        return tuple(int(i == self.code) for i in range(4))


def admit(code, s, constant, fetch):
    a, b = fetch("screen", SCREEN)
    lower = F(a - b, SCREEN) - screen_rad - beta
    if lower <= 0:
        return None
    u, v = fetch("fit", FIT)
    if u <= v:
        return None
    possible = restrictions(code)[0]
    n, h, tol = (NS, HS, AS) if constant else (NV, HV, AV)
    probes = []
    row = []
    for j in (0, 1):
        plus, minus = fetch(("slope", j, h), n)
        probes.extend((plus, minus))
        row.append(F(plus - minus, n) / h)
    if constant:
        if row[0] <= tol or abs(row[1]) > tol:
            return None
        row[1] = 0
    elif abs(row[1]) <= tol:
        return None
    locked = tuple(exact(z) for z in row)
    fitted = F(2 * u - FIT, FIT)
    marks = fetch("validation", VALID)
    high = F(VALID - marks, VALID) + risk_radius
    if high >= RISK:
        return None
    return Record(
        code,
        (0, s),
        locked,
        fitted,
        lower,
        high,
        VALID,
        min(possible),
        0,
        (a, b, u, v, *probes, marks),
    )


@dataclass(frozen=True)
class Obs:
    n: int
    j: int
    k: int
    sums: tuple
    tag: int = 0

    def check(self):
        if not (0 <= self.tag <= self.k <= self.j <= self.n):
            raise Refusal("bad count")
        if self.j * 250 <= self.n:
            raise Refusal("insufficient live evidence")

    def mean(self, ports):
        self.check()
        return tuple(word(F(self.sums[i]) / self.j) for i in ports)

    @property
    def survival(self):
        self.check()
        return F(self.k, self.j)

    @property
    def joint(self):
        if not self.n:
            raise Refusal("no evaluations")
        return F(self.k, self.n)


@dataclass(frozen=True)
class Slope:
    g: tuple
    weights: tuple
    jac: tuple
    error: F
    ratio: F
    fraction: F
    qsum: F


def gradient(now, readings, baseline, ports):
    for center, arm0, arm1 in readings:
        f = center.mean(ports)
        q = [max(F(0), word(o - x + ERR)) for o, x in zip(now, f)]
        scaleq = word(sum(q))
        if scaleq <= 10 * ERR:
            continue
        loss = min(F(1), 1 - baseline.survival + ERR)
        weights = tuple(exact(loss * x / scaleq) for x in q)
        J = tuple(
            tuple(exact((x - y) / (2 * H)) for x, y in zip(a.mean(ports), b.mean(ports)))
            for a, b in (arm0, arm1)
        )
        g = tuple(word(-sum(u * v for u, v in zip(weights, row))) for row in J)
        err = word(A1 + 300 * (2 * ERR + 16 * ERR / scaleq) + F(1, 10**86))
        if min(map(abs, g)) <= 100 * err or abs(g[0]) * 10 >= abs(g[1]):
            continue
        ratio = word(abs(g[0] / g[1]))
        return Slope(g, weights, J, err, ratio, word(1 / (1 + ratio**2)), scaleq)
    return None


@dataclass(frozen=True)
class Leaf:
    choice: tuple
    slope: object
    survival: F
    floors: tuple
    value: F
    tag: F
    min_direction: F
    signed_contrast: F
    lower_gap: F
    strobe_mass: F


def leaf(s, bit, forced, sl, terminal, ports):
    base = forced[(0, 0)]
    candidates = [
        key
        for key, obs in forced.items()
        if key != (0, 0)
        and obs.survival > base.survival + 2 * ERR
        and min(obs.mean(ports)) >= ERR
        and (not key[0] or (sl and s * sl.g[1] > 0 and bit))
    ]
    pick = max(sorted(candidates), key=lambda a: forced[a].survival) if candidates else (0, 0)
    best = forced[pick]
    direction = F(0)
    if bit:
        if sl is None or s * sl.g[1] <= 0:
            raise Refusal("unresolved high gradient")
        hi, lo = (u.mean(ports) for u in terminal)
        direction = min(-s * (u - v) / H for u, v in zip(hi, lo))
        if direction <= 5 * A1:
            raise Refusal("terminal direction")
    lower = min(
        (best.survival - v.survival for key, v in forced.items() if key != pick), default=F(1)
    )
    return Leaf(
        pick,
        sl,
        best.survival,
        tuple(x - ERR for x in best.mean(ports)),
        best.joint,
        F(best.tag, best.n),
        direction,
        forced[max(forced)].survival - base.survival,
        lower,
        F(best.j, best.n),
    )


@dataclass
class Cell:
    direct: F
    baseline: object
    risk: dict
    plans: dict
    pre: dict
    upper: dict
    direct_margins: tuple = ()
    selection: str = ""

    def select(self):
        valid = {}
        for name, leaves in self.plans.items():
            value = sum(l.value for l in leaves)
            if value <= self.direct + 3 * ERR or self.pre[name] <= self.pre["direct"] + 3 * ERR:
                continue
            if all(
                min(l.floors) >= 0
                and l.lower_gap > F(1, 10**14)
                and (not l.choice[0] or (i and l.slope and l.slope.fraction > F(99, 100)))
                for i, l in enumerate(leaves)
            ):
                valid[name] = value
        self.selection = max(sorted(valid), key=valid.get) if valid else "direct"
        return self.selection

    def policy(self, high):
        return self.selection if high else "direct"


@dataclass
class Library:
    ports: tuple
    stable: int
    route: int
    predictive: int
    contrast: tuple
    polarity: int
    cells: dict = field(default_factory=dict)

    def frame(self, s, bits):
        return self.cells[(s, None if bits is None else bits[self.predictive])]

    def certify(self):
        for c in self.cells.values():
            if c.upper[self.stable] >= CUT:
                return False
            if c.risk[self.route] > CUT:
                if set(c.plans) != {"M", "P"}:
                    return False
                for leaves in c.plans.values():
                    for bit, l in enumerate(leaves):
                        if not l.slope or min(l.floors) < 0 or l.lower_gap <= 0:
                            return False
                        if bit and (
                            not l.choice[0]
                            or l.min_direction <= 0
                            or l.slope.fraction <= F(99, 100)
                        ):
                            return False
            if c.select() == "direct" and min(c.direct_margins) < 0:
                return False
        return True


@dataclass
class Agent:
    lib: Library
    s: int
    records: dict = field(default_factory=dict)
    ema: tuple = (0, 0, 0)
    signed: tuple = (0, 0, 0)
    residual: dict = field(default_factory=dict)
    commits: int = 0
    updates: int = 0
    bank: bool = True
    last: dict = field(default_factory=dict)

    def fork(self):
        return Agent(
            self.lib,
            self.s,
            self.records.copy(),
            self.ema,
            self.signed,
            self.residual.copy(),
            self.commits,
            self.updates,
            self.bank,
            self.last.copy(),
        )

    def install(self, r):
        if (
            not self.bank
            or not r
            or r.code in self.records
            or len(self.records) >= PUBLIC["records"]
        ):
            return False
        if r.anchor != (0, self.s) or r.evidence != VALID or r.activation_gap:
            return False
        if r.code not in (self.lib.stable, self.lib.route):
            return False
        if any(
            sum((v - u) ** 2 for v, u in zip(x.signature, r.signature)) < F(1, 16)
            for x in self.records.values()
        ):
            return False
        if r.code == self.lib.stable:
            if r.row[1] or r.row[0] <= 0:
                return False
            self.ema = (0, 0, 0)
        else:
            if self.lib.stable not in self.records:
                return False
            a, b = self.records[self.lib.stable].row
            if a * r.row[1] == b * r.row[0]:
                return False
            self.signed = (0, 0, 0)
        self.records[r.code] = r
        self.commits += 1
        self.residual[r.code] = (0, 0)
        return True

    def forecast(self, bits):
        c = self.lib.frame(self.s, bits)
        full = self.lib.route in self.records
        kap = F(0) if full else (c.baseline.fraction if c.baseline else F(1))
        eligible = [i for i, a in c.risk.items() if a > CUT]
        bonus = F(max(0, *self.signed), 1 << PUBLIC["signed_bits"])
        eligible.sort(key=lambda i: (-c.risk[i] - (bonus if i in self.records else 0), i))
        mode = c.policy(bool(eligible) and self.bank and self.lib.stable in self.records)
        return mode, mode != "direct" and full and kap < F(98, 100), float(kap), c

    def value_at(self, index):
        centers = PUBLIC["shield_centers"]
        weights = [max(0, 1 - abs(x - centers[index])) for x in centers]
        return tuple(
            v + sum(weights[j] * r[k] for j, r in self.residual.items())
            for k, v in enumerate((0, self.s))
        )

    def transact(self, l, release, capacity=True):
        p, v = self.lib.stable, self.lib.route
        if not (self.bank and capacity and l.choice[0] and min(l.floors) >= 0 and l.slope):
            return False
        if p not in self.records or (v in self.records and not release):
            return False
        a, b = self.records[p].row
        if a <= 0 or b:
            return False
        x, y = l.slope.g
        size = max(abs(x), abs(y))
        if not size:
            return False
        target = tuple(word(-2 * z / size) for z in (x, y))
        if word(sum(z * z for z in target)) > F(9, 4) ** 2 or target[1] != -2 * self.s:
            return False
        protected = -target[1] * y
        ideal = word(protected - target[0] * x)
        if ideal <= 0 or 100 * protected <= 99 * ideal or protected < abs(y):
            return False
        old = self.value_at(p)
        draft = self.fork()
        draft.records.pop(v, None)
        draft.residual.pop(v, None)
        draft.s = -self.s
        draft.residual[p] = (old[0], old[1] - draft.s)
        draft.residual[2] = (target[0], 0)
        if len(draft.residual) > PUBLIC["nodes"] or any(
            abs(z) > 3 for r in draft.residual.values() for z in r
        ):
            return False
        if draft.value_at(p) != old or draft.value_at(3) != (0, draft.s):
            return False
        u, w = draft.value_at(2)
        drop = word(-u * x - (w - self.s) * y)
        if drop != ideal:
            return False
        chi = min(F(1), word(a * a * x * x / (1 + x * x + y * y)))
        S = 1 << PUBLIC["importance_bits"]
        draft.ema = tuple((u * (d - 1) + int(S * chi)) // d for d, u in zip((2, 4, 8), self.ema))
        if not draft.ema[0]:
            return False
        draft.last = dict(
            gain=float(protected),
            comparator=float(ideal),
            fraction=float(protected / ideal),
            frontier_loss=float(ideal - protected),
            blocked=float(1 - protected / ideal),
            chi=float(chi),
            importance=float(draft.ema[0] / S),
            rank=1,
            full_endpoint=float(drop / ideal),
            gram_error=0,
        )
        draft.updates += 1
        self.__dict__.update(draft.__dict__)
        return True

    def served(self):
        self.residual.pop(2, None)
        assert self.value_at(2) == (0, self.s)

    def ready(self):
        return (
            self.bank
            and set(self.records) == {self.lib.stable, self.lib.route}
            and 2 not in self.residual
            and self.value_at(3) == (0, self.s)
        )
