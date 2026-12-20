"""Material identity and boundary state, shared with the independent operating protocol."""

from dataclasses import dataclass
from .control import Agent


def sign(x):
    return 2 * (x & 1) - 1


def word(r, L, tip):
    return 2 * r.r.getrandbits(L - 1) + int(tip == 1)


@dataclass
class State:
    agent: Agent
    word: int
    stock: int
    identity: int
    links: int = 2
    damage: tuple = (1, 1)
    alive: bool = True
    wall: bool = True
    clean: bool = True
    reservoir: int = 2
    original: int = 0
    assigned: int = 0
    clock: int = 0
    cycle: int = 0
    imports: int = 0
    debits: int = 0
    exports: int = 0
    material_in: int = 0
    material_out: int = 0
    serial: int = 0
    high: int = 0
    low: int = 0
    rear: object = None
    rear_links: int = 0

    def fork(self):
        return State(**{**vars(self), "agent": self.agent.fork() if self.agent else None})
