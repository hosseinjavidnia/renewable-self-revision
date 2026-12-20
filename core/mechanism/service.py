"""Independent forward passage through terminal physical operation and all debits."""

from functools import lru_cache
from fractions import Fraction as F
from .common import (
    D,
    B,
    K,
    R,
    T,
    OP,
    WC,
    WX,
    M,
    READ,
    EXTRA,
    Random,
    gm,
    Q,
    fraction,
    iv,
    law,
    price,
    seed_for,
)
from .physics import loads
from .calibration import private_fit
from .monitor import monitor, links, react, single, check_envelope
from .operation import sign

UNIT = 1 << 192
ONE = (UNIT, UNIT)
TWO = (2 * UNIT, 2 * UNIT)
AFTER_T = (T * UNIT, T * UNIT)
DEADLINE = ((T + 1) * UNIT, (T + 1) * UNIT)


def clock(r, rate):
    # Enclose -log(U)/rate for the entire 192-bit prefix of a uniform variate.
    k = fraction(rate)
    v = r.r.getrandbits(192)
    if not v:
        raise ArithmeticError("clock right tail unresolved")
    a, b = k.numerator, k.denominator
    assert a > 0
    with gm.context(precision=256, round=gm.RoundUp):
        lo = -int(gm.ceil(gm.log(Q(v + 1) / UNIT) * UNIT))
    with gm.context(precision=256, round=gm.RoundDown):
        hi = -int(gm.floor(gm.log(Q(v) / UNIT) * UNIT))
    return lo * b // a, -((-hi * b) // a)


def earlier(t, u):
    if t[1] < u[0]:
        return True
    if u[1] < t[0]:
        return False
    raise ArithmeticError("undecided event order")


def impulse(r, w, p, e, b):
    # C. A new demand uses one new particle at the seated contact.
    b["wall_packet"] = 1
    v = react(r, w.cfg, sign(p.word) == e, False)
    b["reaction"] = v
    seal = v == 4 and not w.faults.get("service_loss")
    assert p.reservoir == D["material"]["initial_reserve"]
    if not seal:
        b["vented"] = p.reservoir
        p.reservoir = 0
        p.wall = False
        return False, "vented"
    m = D["material"]
    b["impulse"] = m["impulse"]
    b["draw"] = m["draw"]
    b["overflow_and_leak"] = b["impulse"] - b["draw"]
    # Leaks occupy strictly less than the clipped overflow allowance.
    assert b["overflow_and_leak"] >= p.reservoir
    death = clock(r, w.cfg["d_C"])
    charged = [clock(r, t) for t in (50, 4 + p.agent.s * e)]
    for done in charged:
        bad = clock(r, 1)
        if earlier(bad, done) and earlier(bad, death):
            death = bad
    repaired = tuple(earlier(t, TWO) and earlier(t, death) for t in charged)
    b["repair0"], b["repair1"] = map(int, repaired)
    p.damage = tuple(1 - int(a) for a in repaired)
    for paid in repaired:
        if paid:
            assert p.stock >= K
            p.stock -= K
            b["focal_repairs"] += 1
    if earlier(death, TWO):
        return False, "lost"
    return (True, "served") if all(repaired) else (False, "deadline")


def exchange(r, w, p, coupled, b):
    # X. The physical load remains fixed from entry, even under diagnostic shocks.
    death = clock(r, F(w.cfg["muT"]) / T)
    action = clock(r, 10)
    if earlier(death, AFTER_T):
        return False, "prefix_loss"
    if not earlier(action, ONE):
        return False, "late" if earlier(DEADLINE, death) else "lost"
    if earlier(death, (T * UNIT + action[0], T * UNIT + action[1])):
        return False, "lost"
    assert p.agent.s in (-1, 1)
    choose = r.event(F(10 + 9 * p.agent.s, 20))
    b["transfer_signal"] = int(choose)
    if choose and coupled:
        if p.high < 2 * R:
            return False, "transfer_refused"
        p.high -= 2 * R
        p.low += R
        b["delivery"] = 1
    if earlier(death, DEADLINE):
        return False, "late_loss"
    if p.high < R:
        return False, "high_short"
    p.high -= R
    b["maintenanceH"] = 1
    if p.low < R:
        return False, "low_short"
    p.low -= R
    b["maintenanceL"] = 1
    return True, "served"


@lru_cache(maxsize=32)
def slip_rates(slip, loss, dt):
    a, z, _ = single(slip, loss)
    return law(iv.exp(-iv.B(loss) * dt)), a, z


def process_rear(r, w, p, o, b, pulse):
    if p.rear is None:
        return
    assert sign(p.word) != sign(p.rear) and p.links == 2
    b["spent_links"] = p.links
    b["washed"] += p.links
    p.links = 0
    if pulse and o.load == 4:
        keep, early, slide = slip_rates(w.cfg["slip"], w.cfg["load_decay"], w.cfg["commit_t"])
        if r.event(keep):
            b["held_to_commit"] = 1
            if r.event(early) and r.event(slide):
                b["moved"] = 1
                b["ejected"] = w.L
                p.word = p.rear
                p.serial += 1
    b["washed"] += w.L * int(not b["moved"])
    b["strain_dissipated"] = int(o.load == 4 and not b["moved"])
    p.rear = None


def admission(w, p, b, proof):
    a = p.agent
    proposed = private_fit(w, b, a.lib, a.s, b["end_sign"], a.lib.route, proof)
    ok = a.install(proposed)
    b["fresh"] = int(ok)
    return proposed.marks if ok else ()


def one(
    w, p, e, key, variant="M", bits=None, flips=(), incomplete=False, target=None, receipt=True
):
    # Physical entry stocks are carried, never reassigned here. Every X turn has a
    # delivered entitlement for this turn. Receipt controls future replenishment only.
    a = p.agent
    was_ready = a.ready()
    orientation = a.s
    mode, armed, _, cell = a.forecast(bits)
    kap = str(
        F(0) if a.lib.route in a.records else (cell.baseline.fraction if cell.baseline else F(1))
    )
    assert e in (-1, 1) and p.alive and p.clean
    assert p.high == p.low == 0 and p.links == 2
    if w.C:
        assert sign(p.word) == orientation and p.damage == (1, 1)
    else:
        assert p.stock == 0 and p.damage == (0, 0)
    if variant in ("P", "display_plan"):
        mode = "P"
    if variant == "direct":
        mode = "direct"
        armed = False
    if variant == "transducer":
        mode = cell.selection
    if variant == "blind":
        mode = "M"
    initial = p.stock
    imported = exported = 0
    if not w.C:
        p.high, p.low = loads(e)
        imported = p.high + p.low
        assert p.high + p.low <= WX
    old = p.word
    debit = price(mode)
    w.r = Random(key)
    o, b = monitor(w, p, e, mode, bool(armed), flips=flips, incomplete=incomplete)
    if w.C:
        p.stock -= debit
    else:
        p.high -= debit
    assert min(p.stock, p.high) >= 0
    b["end_sign"] = o.env
    # Carve the refresh allocation out of the padded prefix once. Replacement
    # packets restore only the isolated node and are fully charged on receipt.
    allocation = debit // 8
    b["shunt"] = allocation * int(variant in ("shunt", "recharge"))
    b["injection"] = allocation * int(variant == "recharge")
    power = allocation - b["shunt"] + b["injection"] >= allocation and variant != "sever"
    b["bank"] = int(o.live and power)
    b["refresh_budget"] = allocation * int(power)
    b["padding"] = debit + b["injection"] - b["shunt"] - b["refresh_budget"]
    a.bank = bool(b["bank"])
    presented = -1
    update = pulse = False
    proof = []
    fresh = ()
    served = False
    event = "prefix"
    if o.live:
        if mode != "direct":
            presented = 0 if variant == "blind" else (1 - o.bit if variant == "display" else o.bit)
            guard = o.bit == 1 and o.armed
            b["grant"] = int(guard)
            leaf = cell.plans[mode][presented]
            ask, promote = leaf.choice
            if ask and power and variant != "locked":
                update = a.transact(leaf, guard)
                if update:
                    a.served()
            pulse = bool(w.C and power and promote and variant != "no_spare")
            if o.armed:
                a.signed = o.ema
        source = Random(seed_for("terminal-ops-v2", key))
        if w.C:
            process_rear(w.r, w, p, o, b, pulse)
            served, event = impulse(source, w, p, o.env, b)
            if served:
                if mode != "direct" and not (variant == "no_renew" and b["moved"]):
                    links(w, p, b, "after")
                if update and p.links == 2:
                    fresh = admission(w, p, b, proof)
                p.damage = (1, 1)
        else:
            if update and variant != "no_renew":
                fresh = admission(w, p, b, proof)
            served, event = exchange(source, w, p, variant != "isolated", b)
    b["pulse"] = int(pulse)
    b["update"] = int(update)
    b["served"] = int(served)
    b["handoff"] = int(served and b["moved"])
    b["held"] = w.L * int(p.rear is not None)
    if w.C:
        assert 0 <= p.links <= 2 and (old != p.word) == bool(b["moved"])
        assert 2 + b["growth"] == p.links + b["washed"] + b["ejected"] + b["held"]
        assert b["focal_repairs"] == b["repair0"] + b["repair1"]
    p.clean = p.links == 2 and p.rear is None and not (not w.C and variant == "no_renew" and update)
    p.alive = served
    residual = p.stock if w.C else p.high + p.low
    # Endpoint stock and usability are distinct. External refill occurs only on
    # receipt and after the service outcome. A zero target means retain the stock.
    if w.C:
        cap = WC if target is None else target
        assert 0 <= cap <= WC
        if served and receipt:
            b["received"] = max(0, cap - p.stock)
            imported += b["received"]
            p.stock += b["received"]
        funded = p.stock >= price("M") + 2 * K
    else:
        exported = p.high + p.low
        p.high = p.low = 0
        funded = bool(receipt)
    b["imported"] = imported + b["injection"]
    b["exported"] = exported
    b["focal"] = (
        debit
        + b["injection"]
        + K * b["focal_repairs"]
        + R * (b["delivery"] + b["maintenanceH"] + b["maintenanceL"])
    )
    assert initial + b["imported"] == p.stock + b["exported"] + b["focal"]
    assert b["padding"] - b["preparation"] - b["order_bits"] >= 0
    check_envelope(w, b, debit)
    assert (
        b["external"] + b["imported"] + initial
        == p.stock + exported + b["focal"] + b.verify() + b["waste"]
    )
    p.imports += b["imported"]
    p.exports += b["exported"]
    p.debits += b["focal"]
    p.material_in += b["growth"] + b["load_packets"] + b["wall_packet"]
    p.material_out += b["washed"] + b["ejected"] + b["load_packets"] + b["wall_packet"]
    if w.C:
        assert p.material_in + 2 == p.material_out + p.links + b["held"]
    p.clock += 2 * T + (8 if w.C else 1)
    p.cycle += 1
    b["matching"] = int(a.s == e and (not w.C or sign(p.word) == e))
    b["funded"] = int(funded)
    b["ready"] = int(a.ready())
    b["clean"] = int(p.clean)
    b["committed"] = len(a.records)
    b["corrected"] = int(o.bit == 1 and update and bool(fresh) and (b["moved"] or not w.C))
    b["matched"] = int(
        served and a.ready() and p.clean and b["matching"] and (e == orientation or b["corrected"])
    )
    b["tag"] = int(b["matched"] and funded)
    observations = [(u[1], u[2]) for u in proof[0][3]] if proof else []
    return dict(
        observations=observations,
        pre=orientation,
        post=a.s,
        entry_ready=int(was_ready),
        initial_word=old,
        word=p.word,
        rear=-1 if p.rear is None else p.rear,
        links=p.links,
        serial=p.serial,
        damage=p.damage,
        entry=initial,
        stock=p.stock,
        residual=residual,
        identity=p.identity,
        step=p.cycle,
        wall=p.wall,
        presentation=presented,
        source=key,
        variant=variant,
        stimulus=e,
        event=event,
        flip=int(orientation != e),
        receipt=int(receipt),
        marks=fresh,
        ema=a.ema,
        kappa=kap,
        signed=a.signed,
        report=vars(o),
        piece=dict(b),
    )
