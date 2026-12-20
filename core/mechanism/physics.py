"""Event kernels for the calibration shells, compiled to dyadics from interval masses."""

from .common import (
    Counter,
    D,
    P,
    OP,
    READ,
    PREP,
    T,
    B,
    R,
    K,
    WC,
    WX,
    Q,
    Fraction,
    Refusal,
    Random,
    iv,
    law,
    lru_cache,
    seed_for,
    fraction,
    counter,
)
from itertools import product

I = iv.B


def fast_race(k, b, t):
    return k * (1 - iv.exp(-(k + b) * t)) / (k + b)


class Book(Counter):
    def shells(self, n, packets, w, debit, rep=0, t=0, h=0, l=0):
        spent = n * debit + K * rep + R * (t + h + l)
        assert 0 <= spent <= n * w and min(n, rep, t, h, l) >= 0 and w >= debit
        self["units"] += n
        self["material"] += n * packets
        self["discarded"] += n * packets
        self["preparation"] += n * PREP
        self["external"] += n * w
        self["test_prefix"] += n * debit
        self["waste"] += n * w - spent
        self["repairs"] += rep
        self["transfer"] += t
        self["high"] += h
        self["low"] += l

    def verify(self):
        cost = (
            self["test_prefix"]
            + K * self["repairs"]
            + R * (self["transfer"] + self["high"] + self["low"])
        )
        assert self["external"] == cost + self["waste"] and self["material"] == self["discarded"]
        return cost

    def total(self):
        return self.verify() + self["instructions"] + self["preparation"] + self["duty"]

    def detail(self):
        return dict(self, debit=self.total())


def loads(e, protected=False):
    return (3 * R + B, R) if protected else ((3 * R + B, 0) if e == 1 else (2 * R + B, R))


def allot(wH, wL, transfer, coupled=True):
    assert min(wH, wL) >= 0
    delivered = h = l = 0
    if transfer and coupled:
        if wH < 2 * R:
            return False, wH, wL, 0, 0, 0
        delivered = 1
        wH -= 2 * R
        wL += R
    if wH >= R:
        wH -= R
        h = 1
        if wL >= R:
            wL -= R
            l = 1
    return bool(h and l), wH, wL, delivered, h, l


class Partition:
    """Sequential conditional splits in order of increasing theoretical mass."""

    def __init__(self, states):
        assert len(states) > 0 and all(p.lo >= 0 for p in states)
        total = sum(states)
        assert total.lo <= iv.S <= total.hi
        self.states = states
        order = sorted(range(len(states)), key=lambda i: states[i].hi)
        self.last = order.pop()
        rem = I(1)
        self.nodes = []
        for i in order:
            assert rem > "0.01"
            self.nodes.append((i, law(states[i] / rem)))
            rem -= states[i]
        self.nodes = tuple(self.nodes)

    def draw(self, r, n):
        out = [0] * len(self.states)
        for i, p in self.nodes:
            if not n:
                break
            v = r.bin(n, p)
            n -= v
            out[i] = v
        out[self.last] = n
        return out


@lru_cache(maxsize=256)
def damage(rates, death, time):
    """Solve the triangular forward system for live and absorbed repair masks."""
    duration = I(time)
    d = I(death)
    k = tuple(I(x) for x in rates)
    m = len(k)
    full = 1 << m
    masks = range(full)
    hazard = [d + sum(k[i] + 1 for i in range(m) if not (a >> i) & 1) for a in masks]
    survivor = [iv.exp(-x * duration) for x in hazard]
    holding = [(1 - z) / x for z, x in zip(survivor, hazard)]
    rows = []
    for a in masks:
        row = [I(0)] * full
        for i, rate in enumerate(k):
            if not (a >> i) & 1:
                continue
            for b, coef in enumerate(rows[a ^ (1 << i)]):
                if not coef.lo and not coef.hi:
                    continue
                row[b] += rate * coef / (hazard[a] - hazard[b])
        row[a] = I(int(a == 0)) - sum(row)
        rows.append(row)
    alive = [sum(x * y for x, y in zip(row, survivor)) for row in rows]
    lost = [
        (d + m - a.bit_count()) * sum(x * y for x, y in zip(row, holding))
        for a, row in enumerate(rows)
    ]
    return Partition(tuple(alive + lost))


def config(j):
    return dict(D, **D["variations"][j])


@lru_cache(maxsize=512)
def lottery(j, x, y, prefix, off):
    c = config(j)
    z = I(2) if off else I(c["muT"]) / T * iv.exp(-I(x))
    before = iv.exp(-z * prefix)
    # Any arrival before absorption and no-death arrival have distinct probabilities.
    through = before * iv.exp(-z) * (1 - iv.exp(-I(10)))
    reached = before * fast_race(I(10), z, 1)
    choose = 1 / (1 + iv.exp(-I(y) * iv.ln(19)))
    late = reached - through
    cells = Partition(
        (through * choose, through * (1 - choose), late * choose, late * (1 - choose), 1 - reached)
    )
    return cells, through, choose, late


@lru_cache(maxsize=8)
def parameters(j):
    spec = config(j)
    gate = I(spec["load_decay"])
    alt = I(spec["loss_b"])
    macro = I(spec["muT"])
    k = tuple(I(spec[i]) for i in ("kL", "kH"))
    motion = fast_race(I(spec["slip"]), gate, 1) * iv.exp(-gate * I(spec["commit_t"]))
    ports = {
        a: law(iv.exp(-I(spec["extra_hazard_rate"]) * I(spec[z]))).val
        for a, z in (("M", "tau_m"), ("P", "tau_p"))
    }
    ports["direct"] = Q(1)
    return dict(
        eval=law(iv.exp(-I(spec["evaluation_hazard"]))).val,
        hold=law(iv.exp(-macro)).val,
        port=ports,
        A=tuple(law(iv.exp(-gate) * fast_race(t, alt - gate, 1)).val for t in k),
        V=tuple(law(fast_race(t, alt, 1)).val for t in k),
        move=law(motion).val,
    )


@lru_cache(maxsize=256)
def fixture_prob(j, wall, fixture, e, x, y, off):
    if wall:
        if off:
            return I(0)
        rate = 50 + x if fixture == 0 else 4 + e * y
        return damage((rate,), config(j)["d_C"], 2).states[1]
    _, complete, p, _ = lottery(j, x, y, 1, off)
    return complete if fixture == 0 else complete * (p if e == 1 else 1 - p)


class World:
    def __init__(self, code, seed, index=0, L=P["control_L"]):
        if code not in ("C", "X") or not 1 <= L <= 13:
            raise ValueError((code, L))
        self.seed = seed
        self.r = Random(seed)
        self.arrivals = Random(seed_for("arrivals-v2", seed))
        self.code, self.C, self.L, self.idx = code, code == "C", L, index
        self.W = WC if self.C else WX
        self.cfg = c = config(index)
        self.__dict__.update(parameters(index))
        self.d = Q(c["d_C"])
        self.mu = Q(c["muT"]) / T
        self.b, self.l, self.z, self.lo, self.hi = map(
            lambda h: Q(c[h]), ("loss_b", "load_decay", "slip", "kL", "kH")
        )
        self.raw = self.r.r.sample(range(4), 4)
        self.order = self.r.r.sample(range(2), 2)
        self.wire = self.r.r.randrange(D["wire_count"])
        self.packets = L + 8 + 4096 * (L + 2) + 5 if self.C else 6
        self.faults = {}
        self.arm = {}

    def w0(self):
        return WC if self.C else 3 * R + B

    def x_law(self, x, y, prefix, off=False):
        z = lottery(self.idx, fraction(x), fraction(y), prefix, off)
        return tuple(law(u).val for u in z[1:])

    def prob(self, fixture, e, x, y, off=False):
        return law(fixture_prob(self.idx, self.C, fixture, e, fraction(x), fraction(y), off)).val

    def calibrate_ports(self, book):
        readings = []
        for channel in (0, 2, 3):
            pair = []
            for active in (False, True):
                add = int(active and channel == 0)
                final = self.w0() - READ + add
                assert final <= self.W
                # One injected packet only after the read debit. Include it in external stock.
                book.shells(1, self.packets, self.w0(), READ)
                book["external"] += add
                book["waste"] += add
                book["contrast_injection"] += add
                score = (
                    Fraction(final + 1, self.W + 2),
                    1,
                    Fraction(2 - int(active and channel == 2), 2),
                    Fraction(2 - int(active and channel == 3), 2),
                )
                pair.append(tuple((Fraction(score[j]) + 1) / 2 for j in self.raw))
            readings.append(tuple(a - b for a, b in zip(pair[1], pair[0])))
        guards = {}
        for code, fixture in enumerate(self.order):
            if self.C:
                book.shells(4, self.packets, WC, READ)
                out = dict(connected=bool(fixture), permits=(False, False), shared=False)
            else:
                hi, lo = loads(1, not fixture)
                # Full protected dry load includes the second store.
                book.shells(4, self.packets, hi + lo, READ)
                book["dry_low_import"] += 4 * lo
                out = dict(
                    connected=True,
                    permits=tuple(allot(hi - READ, lo, t)[0] for t in (0, 1)),
                    shared=True,
                )
            guards[code] = out
        return readings, guards

    def damage_counts(self, book, n, rates, debit, time=2, partial=False):
        cells = damage(tuple(rates), self.cfg["d_C"], time)
        counts = cells.draw(self.r, n)
        size = 1 << len(rates)
        paid = sum((i % size).bit_count() * u for i, u in enumerate(counts))
        book.shells(n, self.packets, WC, debit, rep=paid)
        book["late_repairs"] += sum(i.bit_count() * u for i, u in enumerate(counts[size:]))
        return counts[:size] if partial else counts[size - 1]

    def assay(self, book, n, fixture, e, x, y, off=False, observed=None):
        if observed is not None:
            raise ValueError("preselected mark")
        if not n:
            return 0
        if self.C:
            if off:
                book.shells(n, self.packets, WC, READ)
                return 0
            rate = 50 + x if fixture == 0 else 4 + e * y
            return self.damage_counts(book, n, (fraction(rate),), READ)
        return self.x_counts(book, n, e, x, y, 1, READ, fixture == 0, off)

    def x_counts(self, book, n, e, x, y, prefix, debit, prot=False, off=False):
        cells = lottery(self.idx, fraction(x), fraction(y), prefix, off)[0]
        counts = cells.draw(self.r, n)
        high, low = loads(e, prot)
        moved, kept, late = counts[:3]
        charge = late * int(high - debit >= 2 * R)
        h = l = live = 0
        for coin, u in ((True, moved), (False, kept)):
            ok, _, _, tr, a, b = allot(high - debit, low, coin)
            live += int(ok) * u
            charge += tr * u
            h += a * u
            l += b * u
        book.shells(n, 6, high + low, debit, t=charge, h=h, l=l)
        book["late_transfers"] += late
        return live

    def complete_counts(self, b, n, e, x, y, tip, debit=READ, short=False):
        if not n:
            return 0
        if self.C:
            event = self.r.bin(n, self.V[tip == e])
            b.shells(n - event, self.packets, WC, debit)
            b["service"] += event
            return self.damage_counts(b, event, (50 + fraction(x), 4 + e * fraction(y)), debit)
        return self.x_counts(b, n, e, x, y, 1 if short else T, debit)

    def short_counts(self, b, n, e, x, y):
        return self.damage_counts(
            b, n, (50 + fraction(x), 4 + e * fraction(y)), 0, Fraction(D["short_t"]), True
        )

    def cue_frames(self, book, key, n, selected):
        if key is None:
            return
        total = D["registered_cue_frames_per_attempt"] * n
        freq = ".5" if self.wire != selected else (".9" if key else ".1")
        have = self.arrivals.bin(total, freq)
        book["observed_cues"] += total
        book["waiting_frames"] += total - min(have, n)
        book["instructions"] += total * D["wire_count"] * READ
        if have < n:
            raise Refusal("passive cue shortage")

    def assumptions(self):
        self.r.change_clock(10**200)
        self.r.rare(-250, "auxiliary")
        self.r.rare(-880, "stock_fill")
        if self.C:
            self.r.rare(-8000, "growth")
            self.r.rare(-960, "tips")

    def bit_history(self):
        b = [self.r.r.getrandbits(1) for _ in range(D["wire_count"])]
        b[self.wire] = int(self.r.event(".9"))
        return b
