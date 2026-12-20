"""Fixed calendar. All unsuccessful attempts keep their debits and physical endpoint."""

from dataclasses import dataclass, replace
from .common import D, K, R, WC, OP, Refusal, seed_for, Random, law
from .operation import State, word, sign
from .control import Agent
from .ledger import Ledger
from .discovery import discover
from .calibration import Meter, private_fit


def initial(w, assigned, ident, material=None):
    raw = (
        word(Random(seed_for("material-v2", ident)), w.L, assigned)
        if material is None
        else material
    )
    if not (0 <= raw < 1 << w.L and sign(raw) == assigned):
        raise ValueError((assigned, raw))
    return State(
        None,
        raw,
        WC if w.C else 0,
        ident,
        damage=(1, 1) if w.C else (0, 0),
        original=raw,
        assigned=assigned,
    )


@dataclass
class Start:
    state: State
    meter: Meter
    reason: str

    def record(self, full=True):
        p, m = self.state, self.meter
        b = m.ledger.aggregate()
        a = p.agent
        row = dict(
            identity=p.identity,
            original=p.original,
            assigned=p.assigned,
            word=p.word,
            learned=a.lib.polarity if a else getattr(m, "learned", None),
            setting=a.s if a else getattr(m, "learned", m.initial),
            attempts=b["initial_attempts"],
            links=p.links,
            alive=p.alive,
            ok=not self.reason,
            reason=self.reason or "covered",
            observed_error=getattr(m, "max_error", "-"),
            duration=p.clock,
            claims=len(a.records) if a else 0,
            units=b["units"],
            frames=b["frames"],
            repairs=b["repairs"],
            debit=b.total(),
            waste=b["waste"],
            max_import=b.total() + b["waste"],
            controller=m.controller,
            grade=m.grade,
            eligible=bool(a and a.ready()),
            used=m.ledger.budget_used(),
        )
        if full:
            row.update(accounts=m.ledger.summary(), details=m.ledger.detail)
        return row


def commission(w, p, m, lib, partial=False, sequence=None):
    if sequence is not None:
        assert len(sequence) == D["frames"] and set(sequence) <= {1, -1}
    p.agent = a = Agent(lib, lib.polarity)
    standby = False
    m.private = []
    for i in range(D["frames"]):
        with m.ledger.charge("shared", "private") as b:
            b["instructions"] += 10**6 * OP
            if a.ready() or standby:
                continue
            b["initial_attempts"] += 1
            e = w.r.sign() if sequence is None else sequence[i]
            m.signs.append(e)
            if lib.stable not in a.records:
                a.install(private_fit(w, b, lib, a.s, e, lib.stable, m.private))
            if lib.stable not in a.records:
                continue
            r = private_fit(w, b, lib, a.s, e, lib.route, m.private)
            if r and (partial or a.install(r)):
                m.commit_sign = e
                standby = partial
    if not (standby or a.ready()):
        raise Refusal("commitment timeout")
    if w.faults.get("bad_record"):
        z = a.records[lib.stable]
        a.records[lib.stable] = replace(z, marks=(0, 0, *z.marks[2:]))


def cold(w, assigned, ident, material=None, sequence=None, prior_table=None, partial=False):
    p = initial(w, assigned, ident, material)
    invoice = Ledger(w.faults.get("budget", K))
    invoice.faults = w.faults
    m = Meter(w, invoice, p)
    m.signs = []
    m.private = []
    m.controller = ""
    m.grade = ""
    w.assumptions()
    p.clock = 10**200
    book = invoice.items["shared"]
    book["duty"] = D["frames"] * 2 * (K if w.C else R)
    book["acquisition_ticks"] = p.clock
    book["duty_slots"] = D["frames"]
    try:
        if prior_table is None:
            with invoice.charge("shared", "setup") as b:
                b["memory_padding"] = 10**29 * OP
                b["instructions"] += b["memory_padding"] + 10000 * OP
            library = discover(m.interface(), m.initial)
        else:
            library = prior_table
            m.learned = library.polarity
        commission(w, p, m, library, partial, sequence)
    except Refusal as ex:
        m.controller = str(ex)
    p.alive = not (w.r.event(law(D["acquisition_loss"])) or w.faults.get("old_loss", False))
    if not m.controller:
        # Coverage is checked only after the controller has committed.
        from .evaluate import covered

        m.grade = covered(w, p, m, library, partial)
    reason = m.controller or ("old duty loss" if not p.alive else m.grade)
    invoice.check(w.W)
    assert (p.identity, p.word) == (ident, p.original)
    return Start(p, m, reason)
