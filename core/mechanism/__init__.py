"""Paid commissioning, role transfer and renewed readiness under five demands."""

from .acquisition import cold
from .common import K, Random, price, seed_for
from .physics import World
from .service import one


def experiment(system="C", history=29, refill="full"):
    """Run a single commissioned device until its first failed return or five demands.

    system is C for the catalytic compartment or X for the exchange pair.
    history selects one of the model's 4,000 five-demand random streams.
    refill controls replenishment of the next reserve or entitlement.
    """
    if system not in ("C", "X") or not 0 <= history < 4000:
        raise ValueError("Choose system C or X and a history from 0 to 3999.")
    if refill not in ("full", "half", "none"):
        raise ValueError("Choose full, half or none for replenishment.")

    def key(*fields):
        return seed_for("O5-v2", "reference", system, *fields)

    world = World(system, key("cold", 0))
    start = cold(world, 1, world.seed)
    commissioning = start.record(full=False)
    steps = []
    if start.reason:
        return commissioning, steps

    drive = Random(key("drive", history))
    demands = tuple(drive.sign() for _ in range(5))
    supply = Random(key("receipt", history))
    offers = tuple(supply.r.getrandbits(1) for _ in demands)
    state = start.state.fork()

    # Start C with the exact prefix charge and two possible repairs. X obtains
    # a load at each permitted demand and exports its remaining stock.
    capacity = price("M") + 2 * K if world.C else 0
    if world.C:
        state.stock = capacity

    for j, demand in enumerate(demands):
        allowed = refill == "full" or (refill == "half" and bool(offers[j]))
        step = one(
            world, state, demand, key("history", history, j), target=capacity, receipt=allowed
        )
        steps.append(step)
        if not step["piece"]["tag"]:
            break
    return commissioning, steps
