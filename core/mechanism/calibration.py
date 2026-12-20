"""Meter side. All discovery-facing data are paid observations, never nominal effects."""

from fractions import Fraction as F
from types import SimpleNamespace
from .common import (
    D,
    N,
    NV,
    NREL,
    M,
    H,
    HV,
    ERR,
    FIT,
    SCREEN,
    VALID,
    WC,
    WX,
    K,
    R,
    B,
    READ,
    T,
    iv,
    Q,
    gm,
    law,
    price,
    Refusal,
    fraction,
    lru_cache,
)
from .control import Obs, admit, screen_rad, risk_radius, beta, RISK, AV


def private_fit(w, b, lib, s, e, code, recorder=None):
    fixture = w.order[code]
    measurements = []

    def readings(action, n):
        if action in ("screen", "fit"):
            b["order_bits"] += n
            return (
                w.assay(b, n, fixture, e, 0, s),
                w.assay(b, n, fixture, e, 0, s if fixture == 0 else -s, fixture == 0),
            )
        if action == "validation":
            return w.assay(b, n, fixture, e, 0, s)
        _, j, h = action
        return tuple(w.assay(b, n, fixture, e, 0 if j else u, s + u if j else s) for u in (h, -h))

    def perform(action, n):
        x = readings(action, n)
        measurements.append((action, n, x))
        return x

    r = admit(code, s, code == lib.stable, perform)
    if recorder is not None:
        recorder.append((code, s, e, measurements, r is not None))
    return r


def drive(w):
    return getattr(w, "common_inputs", w.r)


def fixed_subsets(w, b, s, route):
    total, m = D["wire_frames"], D["wire_m"]
    rows = []
    for j in range(D["wire_count"]):
        cnt = drive(w).bin(total, ".9" if j == w.wire else ".5")
        b["instructions"] += total * D["wire_count"] * READ
        if min(cnt, total - cnt) < m:
            b["unused_coupons"] += total
            raise Refusal("coupon shortage")
        row = []
        for value, hits in enumerate((total - cnt, cnt)):
            for position, count in enumerate((m, hits - m)):
                hot = count * value if j == w.wire else drive(w).bin(count, ".9")
                negative = drive(w).bin(hot, ".35") + drive(w).bin(count - hot, ".005")
                alive = w.assay(b, negative, w.order[route], -s, 0, s) + w.assay(
                    b, count - negative, w.order[route], s, 0, s
                )
                if position == 0:
                    row.append(F(m - alive, m))
        rows.append(tuple(row))
    return rows


@lru_cache(maxsize=2048)
def fee(n):
    bits = max(128, n.bit_length() + 2)
    with gm.context(precision=bits, round=gm.RoundUp):
        return F(int(gm.ceil(gm.log(Q(n)) * 10**24)), 10**24)


def guard(w, blocks, n, gap, label, binary=False):
    # All comparisons form exact rational distances. Only the log of an integer needs rounding.
    b = blocks if binary else 4 * blocks
    exponent = (2 * n if binary else F(n, 2)) * gap * gap
    w.r.rare(fee(b) - exponent, label)


def signed(w, b, num, e, s, extra=False, tag=False):
    if not num:
        return False
    n = NREL * num
    change = w.assay(b, n, 1, e, 0, -s)
    stay = w.assay(b, n, 1, e, 0, s)
    high = (change - stay) * 24 >= n
    guard(w, num, NREL, F(change - stay, n) - F(1, 24), "signed")
    b["order_bits"] += n
    b["tag_pairs" if tag else "pairs"] += n
    if extra:
        n = M * num
        change = w.complete_counts(b, n, e, 0, -s, -s, short=True)
        stay = w.complete_counts(b, n, e, 0, s, s, short=True)
        guard(w, num, M, F(change - stay, n), "veto")
        high = high and change > stay
        b["order_bits"] += n
        b["extra_pairs"] += n
    return high


def fresh(w, b, num, e, s):
    if not num:
        return False
    for name, q, cut in [("screen", SCREEN, screen_rad + beta), ("fit", FIT, 0)]:
        n = q * num
        a = w.assay(b, n, 1, e, 0, s)
        v = w.assay(b, n, 1, e, 0, -s)
        b["order_bits"] += n
        d = F(a - v, n) - cut
        guard(w, num, q, d, name)
        if d <= 0:
            return False
    n = NV * num
    for j in (0, 1):
        a, b0 = (w.assay(b, n, 1, e, u if not j else 0, s + u if j else s) for u in (HV, -HV))
        if j == 1:
            d = F(abs(a - b0), n) - HV * AV
            guard(w, num, NV, d, "route_slope")
            if d <= 0:
                return False
    n = VALID * num
    live = w.assay(b, n, 1, e, 0, s)
    d = RISK - risk_radius - F(n - live, n)
    guard(w, num, VALID, d, "private_validation", True)
    if d <= 0:
        return False
    b["fresh_records"] += num
    return True


@lru_cache(maxsize=8)
def inert(j):
    spec = dict(D, **D["variations"][j])
    return law(iv.exp(-iv.B(spec["muT"]) / T * iv.B(spec["short_t"])))


def arm(w, b, s, prior, program, change=0, pulse=0, x=0, dy=0, short=False, tag=False):
    W = w.W
    debit = price(program)
    routed = program != "direct"
    bins = [[0] * 6 for _ in range(2)]
    before = 0
    b["frames"] += N
    diff = drive(w).bin(N, prior)
    for e, n in ((s, N - diff), (-s, diff)):
        if not n:
            continue
        judged = w.r.bin(n, w.eval)
        before += judged
        held = w.r.bin(judged, w.hold)
        wire = signed(w, b, held, e, s, extra=program == "P") if routed else False
        active = w.r.bin(held, w.port[program])
        b.shells(n - active, w.packets, w.w0(), debit)
        if w.C and routed:
            ready = w.r.bin(active, w.A[s != e])
            b["rear_attempts"] += held
            b["strained"] += ready
        else:
            ready = active
        for socket, total in ((False, active - ready), (True, ready)):
            if not total:
                continue
            bits = bins[int(wire and socket)]
            bits[0] += total
            selected = -s if change else s
            moved = w.r.bin(total, w.move) if w.C and pulse and socket and routed else 0
            b["moved"] += moved
            for tip, k in ((s, total - moved), (-s, moved)):
                if not k:
                    continue
                if short and w.C:
                    b["external"] += k * debit
                    b["test_prefix"] += k * debit
                    mask = w.short_counts(b, k, e, x, s + dy)
                    ok = sum(mask)
                    pos = (W + 1) * ok - K * (mask[1] + mask[2] + 2 * mask[3])
                    unpaid1 = mask[0] + mask[2]
                    unpaid2 = mask[0] + mask[1]
                else:
                    unpaid1 = unpaid2 = 0
                    if short:
                        ok = w.r.bin(k, inert(w.idx))
                        b.shells(k, w.packets, w.w0(), debit)
                        stock = w.w0() - debit
                    else:
                        ok = w.complete_counts(b, k, e, x, selected + dy, tip, debit)
                        stock = W - debit - 2 * K if w.C else B - debit + int(e < 0) * R
                        if tag:
                            valid = not change or fresh(w, b, ok if w.C else k, e, selected)
                            mismatch = signed(w, b, k, e, selected, tag=True)
                            if valid and not mismatch and (not w.C or selected == tip):
                                bits[2] += ok
                    pos = (stock + 1) * ok
                bits[1] += ok
                bits[3] += pos - (W + 2) * (k - ok)
                bits[4] += unpaid1
                bits[5] += unpaid2
    b["evaluation_loss"] += N - before
    reports = []
    for j, k, tagged, stock, d1, d2 in bins:
        y = 2 * k - j
        rows = (F(stock, W + 2), F(y), y - F(d1, 2), y - F(d2, 2))
        reports.append(Obs(before, j, k, tuple(rows[i] for i in w.raw), tagged))
    return reports, tuple(F(z.k, N) for z in reports)


def prior(key):
    return F(1, 2) if key is None else fraction(D["precursor_laws"][key])


class Meter:
    def __init__(self, w, ledger, person):
        self.w, self.ledger, self.person = w, ledger, person
        self.raw_arms = []
        self.rates = []
        self.detents = {}
        self.initial = 1 if w.C else person.assigned
        self.commit_sign = None

    def interface(self):
        names = ("inspect", "polarity", "sensors", "install", "connect", "failure_counts", "probe")
        return SimpleNamespace(**{key: getattr(self, key) for key in names})

    def inspect(self):
        from .discovery import Contacts

        w = self.w
        with self.ledger.charge("shared", "guards") as b:
            raw, guards = w.calibrate_ports(b)
            allowed = (0, 1) if w.C and self.person.wall else (0,)
            b.shells(2, w.packets, w.w0(), READ)
            readings = {}
            for name in ("direct", "M", "P"):
                cost = price(name)
                b.shells(1, w.packets, w.w0(), cost)
                stock = w.w0() - cost
                if w.C:
                    b["external"] += cost
                    b["waste"] += cost
                    stock += cost
                f = (F(stock + 1, w.W + 2), F(1), *(F(2 - u, 2) for u in self.person.damage))
                readings[name] = tuple(f[i] for i in w.raw)
            self.contacts = (raw, guards, w.W, allowed, readings)
            return Contacts(*self.contacts)

    def polarity(self, j):
        w = self.w
        with self.ledger.charge("shared", "polarity") as b:
            p = drive(w).bin(SCREEN, ".5")
            tip = 2 * (self.person.word % 2) - 1
            count = sum(
                w.complete_counts(b, n, e, 0, j, tip) for n, e in ((p, 1), (SCREEN - p, -1))
            )
            self.detents[j] = count
            return count

    def sensors(self, s, route):
        with self.ledger.charge("shared", "wires") as b:
            self.wire_rows = fixed_subsets(self.w, b, s, route)
            return self.wire_rows

    def install(self, setting):
        with self.ledger.charge("shared", "initial write") as b:
            self.learned = setting
            b["setting_writes"] += 1

    def connect(self, wire):
        self.selected = wire

    def law(self, key):
        if key is not None and self.selected != self.w.wire:
            return F(631, 2000)
        return prior(key)

    def failure_counts(self, s, key):
        w = self.w
        n = D["eligibility_risk_count"]
        with self.ledger.charge("shared", "risk") as b:
            w.cue_frames(b, key, 2 * n, self.selected)
            rows = []
            for j, fixture in enumerate(w.order):
                k = drive(w).bin(n, self.law(key))
                ok = w.assay(b, k, fixture, -s, 0, s) + w.assay(b, n - k, fixture, s, 0, s)
                rows.append((j, ok, n))
            self.rates.append((s, key, rows))
            return rows

    def probe(self, s, key, program, change=0, pulse=0, x=0, dy=0, short=False, tag=False):
        w = self.w
        with self.ledger.charge(program if program != "direct" else "shared", "forced", N) as b:
            w.cue_frames(b, key, N, self.selected)
            args = (s, self.law(key), program, change, pulse, x, dy, short, tag)
            z = arm(w, b, *args)
            self.raw_arms.append((args, z[0]))
            return z
