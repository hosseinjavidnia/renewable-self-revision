"""No device inputs. Discover and certify an actuator library from meter evidence."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from .common import H, ERR, SCREEN, Refusal
from .control import rawmap, select_wire, Library, Cell, leaf, gradient, polar_radius, width, CUT


@dataclass(frozen=True)
class Contacts:
    contrasts: tuple
    guards: dict
    capacity: int
    permitted: tuple
    readings: dict


@lru_cache(maxsize=32)
def threat_width(n):
    return width(n) + ERR


def risk_interval(ok, n):
    if not (0 <= ok <= n and n):
        raise Refusal("risk exposure")
    f = F(n - ok, n)
    r = threat_width(n)
    return max(0, f - r), min(1, f + r)


def discover(bus, installed):
    packet = bus.inspect()
    order, first, second = rawmap(packet.contrasts, packet.guards, packet.capacity)
    if 1 in packet.permitted:
        d = bus.polarity(1) - bus.polarity(-1)
        if abs(d) <= 2 * polar_radius * SCREEN:
            raise Refusal("polarity unresolved")
        installed = 1 if d > 0 else -1
    bus.install(installed)
    i, row = select_wire(bus.sensors(installed, second))
    bus.connect(i)
    lib = Library(order, first, second, i, row, installed)
    for s in (-1, 1):
        for cue in (None, 0, 1):
            lib.cells[s, cue] = learn_cell(bus, packet, lib, s, cue)
    if not lib.certify():
        raise Refusal("policy table")
    return lib


def learn_cell(bus, packet, lib, s, cue):
    lower, upper = {}, {}
    for i, k, n in bus.failure_counts(s, cue):
        lower[i], upper[i] = risk_interval(k, n)

    def read(program, *a, **kw):
        return bus.probe(s, cue, program, *a, **kw)

    def scan(name, noop):
        m = 1 if name == "direct" else 2
        now = tuple(packet.readings[name][i] for i in lib.ports)
        samples = [[] for _ in range(m)]
        for short in (True, False):
            anchor = read(name, short=True)[0] if short else noop
            cols = [
                [read(name, x=x, dy=y, short=short)[0] for x, y in pair]
                for pair in (((H, 0), (-H, 0)), ((0, H), (0, -H)))
            ]
            for j in range(m):
                samples[j].append((anchor[j], *((a[j], b[j]) for a, b in cols)))
            result = [gradient(now, samples[j], noop[j], lib.ports) for j in range(m)]
            if all(result):
                break
        return result

    base, joint = read("direct")
    plan = scan("direct", base)[0] if cue is not None else None
    cell = Cell(
        base[0].joint,
        plan,
        lower,
        {},
        {"direct": joint[0]},
        upper,
        tuple(x - ERR for x in base[0].mean(lib.ports)),
    )
    if lower[lib.route] > CUT:
        for name in ("M", "P"):
            raw, prior = ({}, {}), ({}, {})
            for a in (0, 1):
                for b in packet.permitted:
                    o, p = read(name, a, b, tag=True)
                    for bit in (0, 1):
                        raw[bit][a, b], prior[bit][a, b] = o[bit], p[bit]
            j = scan(name, [state[0, 0] for state in raw])
            end = [read(name, 0, max(packet.permitted), dy=h)[0][1] for h in (H, -H)]
            cell.plans[name] = [leaf(s, i, raw[i], j[i], end, lib.ports) for i in (0, 1)]
            cell.pre[name] = sum(r[x.choice] for x, r in zip(cell.plans[name], prior))
    return cell
