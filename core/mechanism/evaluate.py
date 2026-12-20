"""Check coverage after commissioning without feeding the answer back to the controller."""

from .common import (
    D,
    Q,
    T,
    WC,
    WX,
    B,
    K,
    R,
    price,
    iv,
    fraction,
    SCREEN,
    N,
    NV,
    NS,
    HS,
    HV,
    ERR,
    FIT,
    VALID,
    AS,
)
from .control import AV, screen_rad, risk_radius, wire_radius, polar_radius, width
from functools import lru_cache

grid = 10**124
divisor = iv.S // grid
assert grid * divisor == iv.S
I = iv.B
E = iv.exp
fit_rad = width(FIT)


def endpoints(p):
    p = I(p)
    return p.lo // divisor, -((-p.hi) // divisor)


def gap(num, den, pair):
    lo, hi = pair
    a = num * grid
    # Outward rounding in integer units of 10^-124.
    return (max(a - den * lo, den * hi - a) + den - 1) // den


def bounds_ok(x, p, r):
    return abs(I(x) - p) <= r


def firing(k, b, t):
    return (1 - E(-(I(k) + b) * t)) / (1 + I(b) / k)


def setting(index):
    return dict(D, **D["variations"][index])


@lru_cache(maxsize=256)
def assay(index, C, fixture, e, x, y, off=False):
    a = setting(index)
    if C:
        if off:
            return I(0)
        return E(-2 * I(a["d_C"])) * firing(4 + e * y if fixture else 50 + x, 1, 2)
    background = I(2) if off else I(a["muT"]) / T * E(-I(x))
    den = 1 + E(-e * I(y) * iv.ln(19)) if fixture else I(1)
    return E(-2 * background) * (1 - E(-I(10))) / den


def service(a, k):
    return firing(a["kH"] if k else I(a["kL"]), a["loss_b"], 1)


@lru_cache(maxsize=32)
def orientation(index, initial, j):
    a = setting(index)
    return (
        sum(
            service(a, initial == e) * firing(50, 1, 2) * assay(index, True, 1, e, 0, j)
            for e in (-1, 1)
        )
        / 2
    )


@lru_cache(maxsize=128)
def risk(index, C, fixture, s, p):
    return 1 - (
        (1 - p) * assay(index, C, fixture, s, 0, s) + p * assay(index, C, fixture, -s, 0, s)
    )


@lru_cache(maxsize=4096)
def target(index, C, args):
    s, prior, name, change, pulse, x, dy, short, tag = args
    a = setting(index)
    t = I(a["short_t"])
    mu = I(a["muT"]) / T
    l = I(a["load_decay"])
    cost = price(name)
    motion = firing(a["slip"], l, 1) * E(-l * I(a["commit_t"]))
    port = (
        1
        if name == "direct"
        else E(-I(a["extra_hazard_rate"]) * I(a["tau_m" if name == "M" else "tau_p"]))
    )
    command = s * (1 - 2 * change)
    table = [[I(0)] * 7 for _ in range(2)]
    for e, q in ((s, 1 - prior), (-s, prior)):
        turn = e != s
        if C and name != "direct":
            k = I(a["kH" if turn else "kL"])
            contact = E(-l) * firing(k, I(a["loss_b"]) - l, 1)
        else:
            contact = I(1)
        for live, rate in ((True, contact), (False, 1 - contact)):
            j = int(turn and live and name != "direct")
            slip = motion if C and name != "direct" and live and pulse else 0
            for tip, freq in ((s, 1 - slip), (-s, slip)):
                mass = E(-I(a["muT"])) * port * q * rate * freq
                if not mass.hi:
                    continue
                if C:
                    d = I(a["d_C"])
                    k, u = 50 + x, 4 + e * (command + dy)
                    if short:
                        A, B0 = firing(k, 1, t), firing(u, 1, t)
                        H, L = E(-I(k + 1) * t), E(-I(u + 1) * t)
                        z = E(-d * t)
                        survive = z * (A + H) * (B0 + L)
                        f = (
                            survive * (WC + 1) / (WC + 2)
                            - z * (A * (B0 + L) + B0 * (A + H)) / 1000,
                            survive,
                            z * (A + H / 2) * (B0 + L),
                            z * (B0 + L / 2) * (A + H),
                        )
                    else:
                        survive = (
                            E(-2 * d) * firing(k, 1, 2) * firing(u, 1, 2) * service(a, tip == e)
                        )
                        f = (
                            survive * (WC + 1 - cost - 2 * K) / (WC + 2),
                            survive,
                            survive,
                            survive,
                        )
                else:
                    if short:
                        survive = E(-mu * t)
                        stock = 3 * R + B - cost
                    else:
                        survive = (
                            E(-(T + 1) * mu * E(-I(x)))
                            * (1 - E(-I(10)))
                            / (1 + E(-e * I(command + dy) * iv.ln(19)))
                        )
                        stock = B - cost + R * (e < 0)
                    f = (survive * (stock + 1) / (WX + 2), survive, survive, survive)
                retrievable = survive if tag and e == command and (not C or tip == e) else 0
                effect = (1, survive, retrievable, *(x0 + survive - 1 for x0 in f))
                for i, z in enumerate(effect):
                    table[j][i] += mass * z
    ev = endpoints(E(-I(a["evaluation_hazard"])))
    out = []
    for j, k, h, *u in table:
        assert j.lo > 0 or j.lo == j.hi == 0
        values = [j, k, h]
        if j.lo:
            values.extend([k / j, *(x0 / j for x0 in u)])
        out.append(tuple(map(endpoints, values)))
    return ev, out


def covered(w, p, m, lib, partial=False):
    C = w.C
    index = w.idx
    if lib.polarity != p.assigned:
        return "incorrect accepted polarity"
    if (
        w.wire != lib.predictive
        or w.order[lib.stable]
        or w.order[lib.route] != 1
        or tuple(w.raw[i] for i in lib.ports) != tuple(range(4))
    ):
        return "incorrect accepted discovery"
    if not (
        p.word == p.original
        and p.wall
        and p.clean
        and p.links == 2
        and p.agent.bank
        and p.stock == (WC if C else 0)
        and p.damage == ((1, 1) if C else (0, 0))
        and p.reservoir == D["material"]["initial_reserve"]
        and p.agent.s == p.assigned
    ):
        return "physical boundary unavailable"
    if not partial and not p.agent.ready():
        return "registry incomplete"
    if hasattr(m, "wire_rows"):
        for j, k in m.detents.items():
            if not bounds_ok(fraction(k) / SCREEN, orientation(index, p.assigned, j), polar_radius):
                return "incorrect accepted initial estimate"
        for i, row in enumerate(m.wire_rows):
            for cue, x in enumerate(row):
                q = fraction(D["precursor_laws"][cue] if i == w.wire else ".3155")
                if not bounds_ok(x, risk(index, C, 1, p.assigned, q), wire_radius):
                    return "incorrect accepted wire estimates"
    for s, cue, rows in m.rates:
        q = fraction(".5" if cue is None else D["precursor_laws"][cue])
        cell = lib.cells[s, cue]
        for j, _, _ in rows:
            truth = risk(index, C, w.order[j], s, q)
            if not cell.risk[j] <= truth <= cell.upper[j]:
                return "incorrect accepted threat"
    worst = 0
    for args, observed in m.raw_arms:
        ev, states = target(index, C, args)
        for o, v in zip(observed, states):
            if not o.n:
                return "no evaluation"
            worst = max(
                worst,
                gap(o.n, N, ev),
                gap(o.j, o.n, v[0]),
                gap(o.k, o.n, v[1]),
                gap(o.tag, o.n, v[2]),
            )
            if len(v) == 8:
                if not o.j:
                    return "no evidence"
                worst = max(worst, gap(o.k, o.j, v[3]))
                for i, u in zip(lib.ports, v[4:]):
                    a = o.sums[i]
                    worst = max(worst, gap(a.numerator, a.denominator * o.j, u))
    m.max_error = f"{worst}e-124"
    if 2 * worst > grid * ERR:
        return "incorrect accepted response"
    for i, rec in p.agent.records.items():
        f = w.order[i]
        e = m.commit_sign if f else p.assigned
        s = p.agent.s
        a, b, u, v, rx, lx, ry, ly, z = rec.marks
        pr = assay(index, C, f, e, 0, s)
        response = pr - assay(index, C, f, e, 0, -s if f else s, not f)
        if not (
            bounds_ok(fraction(a - b) / SCREEN, response, screen_rad)
            and bounds_ok(fraction(u - v) / FIT, response, fit_rad)
        ):
            return "incorrect accepted cause or fit"
        if not bounds_ok(fraction(z) / VALID, pr, risk_radius):
            return "incorrect accepted validation"
        n, h, r = (NV, HV, AV) if f else (NS, HS, AS)
        for d, (plus, minus) in enumerate(((rx, lx), (ry, ly))):
            slope = assay(index, C, f, e, h * (1 - d), s + h * d) - assay(
                index, C, f, e, -h * (1 - d), s - h * d
            )
            if not bounds_ok(fraction(plus - minus) / n, slope, h * r / 2):
                return "incorrect accepted sensitivity"
    if not partial and m.commit_sign != p.assigned:
        return "incorrect accepted initial match"
    return ""
