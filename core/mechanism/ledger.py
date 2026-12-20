"""Independent finite controller, local shell and standing duty accounts."""

from .common import D, OP, K, R, Refusal, N, NS, NV, NREL, M, SCREEN, FIT, VALID, price
from .physics import Book
from contextlib import contextmanager

OTHER = 19 + 2 * SCREEN + 3 * D["wire_frames"] + 12 * D["eligibility_risk_count"]
PRIVATE = 2 * (SCREEN + FIT) + VALID
SV = 4 * NV + PRIVATE
SS = 4 * NS + PRIVATE
MAX_UNITS = 240 * N * (1 + SV + 2 * (NREL + M) + 2 * NREL) + OTHER + 18 * (SS + SV)
MAX_CUE = 32 * (240 * N + OTHER)
UNITS = 10 ** (137 if "stable_n" in D else 196)
FRAMES = 10 ** (76 if "stable_n" in D else 170)
RESERVE = (110 * UNITS + 10**7 + 4 * MAX_CUE + (240 * N + 1) * 10**29) * OP
assert MAX_UNITS < UNITS and MAX_CUE < FRAMES and RESERVE + 240 * N * 10**240 < K


class Ledger:
    names = ("shared", "M", "P")

    def __init__(self, budget=K):
        self.items = {i: Book() for i in self.names}
        self.budget = budget
        self.sequence = 0
        self.elapsed = 0
        self.detail = []
        self.faults = {}

    @contextmanager
    def charge(self, owner, label, units=1):
        self.elapsed += units
        self.sequence += 1
        if self.budget < RESERVE:
            raise Refusal("exhausted control reserve")
        b = self.items[owner]
        old = b.copy()
        b["instructions"] += OP
        try:
            if self.sequence == self.faults.get("timeout"):
                b["timeout"] += 1
                raise Refusal("acquisition timeout")
            yield b
        finally:
            b["instructions"] += (b["frames"] - old["frames"]) * 10**29 * OP
            increment = Book({k: x - old[k] for k, x in b.items() if old[k] != x})
            assert min(increment.values()) >= 0
            increment.verify()
            self.detail.append((owner, label, increment))
            assert self.budget_used() <= min(self.budget, RESERVE)

    def budget_used(self):
        return sum(b["instructions"] + b["preparation"] for b in self.items.values())

    def aggregate(self):
        bill = Book()
        for b in self.items.values():
            bill.update(b)
        bill.verify()
        return bill

    def summary(self):
        rows = {}
        for owner, b in self.items.items():
            entry = b.detail()
            entry["supply"] = b["external"] + b["instructions"] + b["preparation"] + b["duty"]
            assert entry["supply"] == entry["debit"] + b["waste"]
            rows[owner] = entry
        return rows

    def check(self, W):
        b = self.aggregate()
        assert b["units"] <= MAX_UNITS and b["frames"] <= 240 * N
        assert b["observed_cues"] <= MAX_CUE and self.budget_used() <= min(self.budget, RESERVE)
        assert b["instructions"] >= 0 and b["preparation"] == b["units"] * 100 * OP
        assert b.total() + b["waste"] <= UNITS * W + K + FRAMES * price("P") + 36 * R
        assert b["material"] <= 61466 * b["units"]
