"""Actual instrument up to and including the strobe. No forecast or evaluation code."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from .common import D, K, R, B, READ, PREP, T, WC, NREL, M, price, fraction, iv, law
from .operation import sign
from .physics import Book


@lru_cache(maxsize=1)
def threshold():
    # 2 Φ(z) exp(z²/2)/√(1+n) ≥ 1/α. At a positive crossing Φ is between
    # 1−exp(−z²/2)/2 and 1. Integer guards below certify both adjacent totals.
    n = NREL
    assert n % 256 == 0 and 0 < F(D["alpha"]) < 1
    u = iv.ln(n + 1) - 2 * iv.ln(2 * F(D["alpha"]))
    step = isqrt((u.lo * (n + 1)) // iv.S) + 1
    assert iv.B((step - 1) ** 2) / (n + 1) < u
    assert iv.B(step**2) / (n + 1) > u + F(1, 10**18) and step**2 >= 100 * (n + 1)
    assert iv.exp(-50) < F(1, 10**20)
    return step + n // 256


def trace(old, blocks, r):
    # Reconstruct the fixed-point EMA exactly. Conditional on the two totals,
    # each order is uniform and the two orders are independent.
    scale = 1 << D["signed_bits"]
    assert scale % 256 == 0 and len(old) == 3
    assert all(abs(z) <= 2 * scale for z in old)
    suffix = []
    get = r.r.getrandbits
    for j in reversed(range(len(blocks))):
        n, u, v = blocks[j]
        size = n.bit_length()
        for start in range(0, n, 96):
            for _ in range(min(n, 96)):
                a = b = n
                while a >= n:
                    a = get(size)
                while b >= n:
                    b = get(size)
                x, y = int(a < u), int(b < v)
                suffix.append((x - y) * scale - scale // 256)
                n -= 1
                u -= x
                v -= y
            have_older = n or j
            result = []
            for shift, value in enumerate(old, 1):
                lo, hi = (-2 * scale, 2 * scale) if have_older else (value, value)
                for z in reversed(suffix):
                    lo += (z - lo) >> shift
                    hi += (z - hi) >> shift
                if lo != hi:
                    break
                result.append(lo)
            if len(result) == 3:
                return tuple(result), len(suffix)
    raise ArithmeticError("suffix reconstruction")


@lru_cache(maxsize=16)
def mismatch(L):
    return law(1 / (1 + L * iv.exp(fraction(D["material"]["j"]))))


def copied_word(r, x, L):
    pm = mismatch(L)
    for i in range(1, L):
        if r.event(pm):
            x ^= 1 << i
    return x ^ r.event(fraction(D["material"]["tip_flip"]))


def links(w, p, b, stage):
    missing = 2 - p.links
    assert p.rear is None and 0 <= missing <= 2
    if missing:
        w.r.rare(-9000, "add_links")
        count = min(missing, w.faults.get(stage, missing))
        assert count >= 0
        p.links += count
        b[stage] += count
        b["growth"] += count
    return p.links


def build(w, p, b):
    # The occupied front is never replaced during rear testing.
    assert p.rear is None and p.links == 2
    for i in range(D["activation_attempts"]):
        if p.links < 2:
            return
        w.r.rare(-9000, "copy_clock")
        b["attempts"] += 1
        length = w.L - int(w.faults.get("short", False) and i == 0)
        b["growth"] += length
        if length == w.L:
            x = copied_word(w.r, p.word, w.L)
            if w.faults.get("different"):
                x = p.word ^ 1
            if sign(x) != sign(p.word):
                p.rear = x
                return
        b["washed"] += length + p.links
        p.links = 0
        links(w, p, b, "before")


@lru_cache(maxsize=32)
def single(k, b, l="0"):
    # Full partition of one-packet loading. No event, dissipation, relaxed and stored.
    # Split by first event, its type and survival through the rest of the window.
    rate = iv.B(k) + b
    before = 1 - iv.exp(-rate)
    kept = (
        iv.exp(-iv.B(l)) * (1 - iv.exp(-(rate - l))) * rate / ((rate - l) * before)
        if l != "0"
        else iv.B(1)
    )
    return law(before), law(iv.B(k) / rate), law(kept)


def react(r, cfg, fit, hold):
    a, z, t = single(cfg["kH" if fit else "kL"], cfg["loss_b"], cfg["load_decay"] if hold else "0")
    if not r.event(a):
        return 1
    if not r.event(z):
        return 2
    return 4 if r.event(t) else 3


@dataclass
class Panel:
    mode: str
    armed: bool
    score: int = 0
    gate: int = 0
    extra: int = 0
    paid: int = 0
    prefix: int = 0
    live: int = 0
    load: int = 0
    bit: int = -1
    suffix: int = 0
    ema: tuple = (0, 0, 0)
    blocks: tuple = ()
    reversal_count: int = 0
    env: int = 0


def comparison(w, p, o, b, parts, incomplete):
    # The sensor exposes separate independent clocks for each setting. Private order
    # does not affect their common conditional law. Charge and draw its count.
    s = p.agent.s
    blocks = []
    for n, e in parts:
        if n <= 0:
            continue
        b["first_change"] += w.r.bin(n, F(1, 2))
        u = w.assay(b, n, 1, e, 0, -s)
        v = w.assay(b, n, 1, e, 0, s)
        blocks.append((n, u, v))
    o.blocks = tuple(blocks)
    b["order_bits"] += NREL
    b["pairs"] += NREL
    assert sum(a for a, _, _ in blocks) == NREL
    o.score = sum(u - v for _, u, v in blocks)
    if o.armed:
        o.ema, o.suffix = trace(p.agent.signed, blocks, w.r)
        o.gate = int(o.score >= threshold())
        b["trace_writes"] += 3 * NREL
        b["mixture"] += NREL
        b["grace"] += D["grace_ticks"]
    high = (24 * o.score >= NREL) and (o.gate or not o.armed)
    if o.mode == "P":
        before = b.verify()
        b["first_extra_change"] += w.r.bin(M, F(1, 2))
        u = w.complete_counts(b, M, o.env, 0, -s, -s, short=True)
        v = w.complete_counts(b, M, o.env, 0, s, s, short=True)
        b["additional"] = b.verify() - before
        b["order_bits"] += M
        b["extra_pairs"] += M
        o.extra = u - v
        high = high and o.extra > 0
    if o.live:
        o.bit = int(high and (not w.C or o.load == 4) and not incomplete)
        b["timeout"] = int(incomplete)


def check_envelope(w, b, debit):
    # The tax below is additional to actual shell service. PREP is debited from
    # the prepaid controller prefix. The high-precision work limits are enforced
    # cumulatively, including private probes after successful updates.
    n = b["units"]
    ticks = (b["pairs"] + b["extra_pairs"]) * D["clock_ticks_per_pair"] + n * D["slots_per_test"]
    assert ticks < T and n < 10**26 and debit < K
    assert n * PREP == b["preparation"] and n * READ == b["test_prefix"]
    assert n * w.packets == b["material"] == b["discarded"]
    assert b["order_bits"] + b["preparation"] + debit // 8 < debit
    assert b["external"] == n * (WC if w.C else 3 * R + B)
    b.verify()


def monitor(w, p, e, mode, armed, *, flips=(), incomplete=False):
    a = p.agent
    assert e in (-1, 1) and p.alive and p.clean
    assert mode in ("M", "P", "direct") and (mode != "direct" or not armed)
    assert p.links == 2 and p.rear is None
    if w.C:
        assert p.stock >= price(mode) + 2 * K and p.wall and p.damage == (1, 1)
    else:
        assert p.high >= price(mode) and p.high + p.low == 3 * R + B
    # Only diagnostic flips are imposed. The supply is selected before readout.
    r = w.r
    r.change_clock(2 * T + (8 if w.C else 1))
    r.rare(-250, "auxiliary")
    env = e
    parts = []
    last = 0
    for j in flips:
        assert last <= j <= NREL
        parts.append((j - last, env))
        last = j
        env = -env
    parts.append((NREL - last, env))
    b = Book()
    o = Panel(mode, armed, env=env, reversal_count=len(flips))
    o.paid = int(r.event(w.eval) and not w.faults.get("eval_death"))
    o.prefix = int(o.paid and r.event(w.hold) and not w.faults.get("hold_death"))
    # Independent port clock. Sample before tests to share the same quantile in
    # paired interventions. Only after paying for all attempts does it act.
    o.live = int(o.prefix and r.event(w.port[mode]) and not w.faults.get("port_death"))
    if o.prefix and mode != "direct":
        if w.C:
            build(w, p, b)
            if p.rear is not None:
                b["load_packets"] = 1
                o.load = react(r, w.cfg, sign(p.rear) == env, True)
        comparison(w, p, o, b, parts, incomplete)
    elif o.live:
        o.bit = 0
    if w.C:
        assert 0 <= p.links <= 2
        assert 2 + b["growth"] == p.links + w.L * int(p.rear is not None) + b["washed"]
    b["G"] = o.paid * int(armed) * (4 + 5 * NREL + D["grace_ticks"])
    b["prefix_price"] = price(mode)
    check_envelope(w, b, b["prefix_price"])
    return o, b
