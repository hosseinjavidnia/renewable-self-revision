"""Check both forward solvers against complete enumeration on small grids."""

import math
import csv
import subprocess
import itertools


def single(B, n):
    """Enumerate short histories with all four independent C outcomes per offer."""
    m = 0
    totals = [0] * 5
    # C's independent contact has 4 equiprobable outcomes per step.
    # Average the four possible values at every selected event by linearity.
    for sequence in itertools.product(range(4), repeat=n):
        stock = [B, B]
        events = [0] * 5
        for event in sequence:
            line = event // 2
            debit = event % 2 == 0
            if debit:
                stock[line] -= 1
            elif stock[line] < B:
                stock[line] += 1
            else:
                events[line] += 1
            if min(stock) < 0 or sum(stock) < B:
                break
            events[2] += debit
            events[3] += event in (0, 3)
            events[4] += sum((bit == 0) ^ debit for bit in range(4))
        else:
            m += 1
            for k, v in enumerate(events):
                totals[k] += v
    totals[4] /= 4
    return [
        math.log(m / 4**n),
        *(B * v / (n * m) for v in totals[:2]),
        *(B * (0.5 - v / (n * m)) for v in totals[2:]),
    ]


def shared(B, n):
    """Count all short histories in deficits, with separate spill counters."""
    m = 0
    totals = [0] * 4
    for sequence in itertools.product(range(6), repeat=n):
        deficit = [0, 0]
        events = [0] * 4
        for event in sequence:
            selector = event % 3
            for line in (0, 1):
                if selector == line or selector == 2:
                    if event < 3:
                        deficit[line] += 1
                    elif deficit[line]:
                        deficit[line] -= 1
                    else:
                        events[line] += 1
            if sum(deficit) > B:
                break
            events[2] += event in (0, 2, 4)
            events[3] += event in (0, 1, 5)
        else:
            m += 1
            for k, v in enumerate(events):
                totals[k] += v
    return [
        math.log(m / 6**n),
        *(B * v / (n * m) for v in totals[:2]),
        *(B * (0.5 - v / (n * m)) for v in totals[2:]),
    ]


def forecast(binary, output, capacity_times, ensemble):
    reference, n_cases = (single, 28) if ensemble == 4 else (shared, 24)
    test = subprocess.check_output([binary, "small"], text=True)
    results = list(csv.reader(test.splitlines()))[1:]
    assert len(results) == n_cases
    for b, n, *observed in results:
        expected = reference(int(b), int(n))
        error = max(abs(float(x) - y) for x, y in zip(observed, expected, strict=True))
        assert error < 2e-13, (ensemble, b, n, error)
    with output.open("x") as out:
        subprocess.run([binary], check=True, stdout=out)
    with output.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len(capacity_times)
    assert {(int(r["B"]), int(r["n"])) for r in rows} == capacity_times
    assert all(math.isfinite(float(x)) for r in rows for x in r.values())
