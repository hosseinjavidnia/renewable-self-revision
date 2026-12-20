"""Exact probabilities for finite histories of the two-store model."""

import argparse
from collections import Counter
import csv
from fractions import Fraction
import json
import operator
from pathlib import Path
import sys

DESIGN = json.loads(Path(__file__).with_name("two_stores.json").read_text())
tol = DESIGN["epsilon"]


def counts(b, times, eps):
    """Emit denominator and three spill-free controls in addition to the marked walks."""
    # Deficits (u,v) from full. Work backwards from each destination to predecessors.
    # A missing lower predecessor at u=0,v=0 means no withdrawal in that coordinate.
    # A credit incoming at zero has *two* possible source stocks, zero and one deficit.
    states = [(u, s - u) for s in range(b + 1) for u in range(s + 1)]
    idx = {x: i for i, x in enumerate(states)}
    pad = len(states)
    transitions = [
        (
            idx.get((u - 1, v), pad),
            idx.get((u, v - 1), pad),
            idx.get((u + 1, v), pad),
            idx.get((u, v + 1), pad),
            idx[(u, v)] if u == 0 else pad,
            idx[(u, v)] if v == 0 else pad,
        )
        for u, v in states
    ]
    # The final component is fixed at zero. Every coefficient is <=4^T.
    a = c = free = [1] + [0] * pad
    width = 2 * max(times) + 1
    mask = (1 << width) - 1
    for t in range(1, max(times) + 1):
        a = [
            ((a[i] + a[j]) << width) + a[r] + a[s] + a[p] + a[q]
            for i, j, r, s, p, q in transitions
        ] + [0]
        c = [
            ((c[i] + c[s] + c[q]) << width) + c[j] + c[r] + c[p]
            for i, j, r, s, p, q in transitions
        ] + [0]
        free = [
            free[i] + free[j] + free[r] + free[s] for i, j, r, s, p, q in transitions
        ] + [0]
        if t not in times:
            continue
        pa, pc = sum(a), sum(c)
        ca = [(pa >> (width * i)) & mask for i in range(t + 1)]
        cc = [(pc >> (width * i)) & mask for i in range(t + 1)]
        assert sum(ca) == sum(cc) <= 4**t
        assert cc == cc[::-1]
        yield b, t, "survival", 0, sum(ca)
        yield b, t, "free", 0, sum(free)
        # With no spills, exact half means sum of deficits =0 (A) or equal deficits (B).
        yield b, t, "free_A", 0, free[0]
        yield b, t, "free_B", 0, sum(free[idx[(i, i)]] for i in range(b // 2 + 1))
        radii = sorted({int(Fraction(e) * t) for e in eps})
        for d in radii:
            assert t % 2 == 0
            for key, table in [("A", ca), ("B", cc)]:
                yield b, t, key, d, sum(table[t // 2 - d : t // 2 + d + 1])


def distribution(cap, times, signed):
    # For A track total spilled receipt count, for B track first minus second.
    # Integer vector v at time t starts at index 0 for A, at -t for B.
    states = [(x, y) for x in range(cap + 1) for y in range(cap - x, cap + 1)]
    normal = {
        s: [
            p
            for p in (
                (s[0] - 1, s[1]),
                (s[0] + 1, s[1]),
                (s[0], s[1] - 1),
                (s[0], s[1] + 1),
            )
            if p in states
        ]
        for s in states
    }
    both = (cap, cap)
    a = {s: [int(s == both)] for s in states}
    for t in range(1, max(times) + 1):
        b = {}
        for i, j in states:
            # symmetric non-spilling moves into i,j
            adj = normal[i, j]
            v = a[adj[0]]
            for u in adj[1:]:
                v = list(map(operator.add, v, a[u]))
            out = ([0] + v + [0]) if signed else (v + [0])
            if i == cap or j == cap:
                prev = a[i, j]
                if i == cap or not signed:
                    pos = 2 if signed else 1
                    out[pos:] = map(operator.add, out[pos:], prev)
                if j == cap and (i == cap or signed):
                    if signed:
                        out[:-2] = map(operator.add, out[:-2], prev)
                    else:
                        out[1:] = map(operator.add, out[1:], prev)
            b[i, j] = out
        a = b
        if t in times:
            weights = Counter()
            ns, even = 0, 0
            for (i, j), v in a.items():
                if not signed:
                    ns += v[0]
                    if i + j == 2 * cap:
                        even += v[0]
                for h, num in enumerate(v):
                    if not num:
                        continue
                    H = (j - i + t - h) if signed else (2 * cap - i - j - h)
                    assert -t <= H <= t and (H + t) % 2 == 0
                    weights[H] += num
            if signed:
                assert weights == Counter({-w: c for w, c in weights.items()})
            if not signed:
                # The equal current of B on no spills also needs stock1=stock2.
                other = sum(v[0] for (i, j), v in a.items() if i == j)
            yield t, {
                e: sum(v for k, v in weights.items() if abs(k) <= 2 * t * Fraction(e))
                for e in tol
            }, sum(weights.values()), ((ns, even, other) if not signed else None)


def rows():
    """Compare direct marks with counts inferred from spills and terminal stocks."""
    for capacity, times in DESIGN["capacities_and_times"].items():
        B = int(capacity)
        direct = list(counts(B, times, tol))
        expected = {}
        for summed, signed in zip(
            distribution(B, times, False), distribution(B, times, True), strict=True
        ):
            t, a, live, free = summed
            u, b, survived, _ = signed
            assert t == u and live == survived
            for event, total in zip(
                ("survival", "free", "free_A", "free_B"), (live, *free), strict=True
            ):
                expected[t, event, 0] = total
            for event, hist in (("A", a), ("B", b)):
                for epsilon, value in hist.items():
                    radius = int(t * Fraction(epsilon))
                    assert expected.setdefault((t, event, radius), value) == value
        for b, t, event, radius, number in direct:
            if expected.pop((t, event, radius)) != number:
                raise ArithmeticError(
                    f"Different counts at {b}, {t}, {event}, {radius}"
                )
            yield b, t, event, radius, number, 4**t
        if expected:
            raise ArithmeticError("Unmatched spill counts")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--csv", action="store_true", help="write all exact counts to standard output"
    )
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.csv:
        writer.writerow(
            ["capacity", "time", "event", "radius", "numerator", "denominator"]
        )
    n = 0
    for row in rows():
        n += 1
        if args.csv:
            writer.writerow(row)
    if not args.csv:
        print(
            f"Direct revision counts and spill reconstruction agree for all {n} finite events."
        )


if __name__ == "__main__":
    main()
