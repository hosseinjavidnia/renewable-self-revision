# Paid self-revision

A successful handoff can leave the next operation unfunded. This example compares two copies of a commissioned system under the same demands and random choices. One receives a new allocation after service. The other receives none.

From the repository root, use Python 3.11 with gmpy2 2.3.2 and assertions enabled.

```sh
python3 -B -m core.mechanism
python3 -B -m core.mechanism --system X --history 29
python3 -B -m unittest core.mechanism.test_mechanism
```

**C** is a catalytic compartment. A spare is built and tested while the incumbent remains in place. A handoff transfers the physical role to the spare. The compartment starts each comparison with enough stock for the monitoring charge and two repairs. **X** is an exchange pair. It revises the allocation rule and requires a fresh entitlement for the next demand. Its physical handoff indicator stays zero.

[Commissioning](acquisition.py) learns the contacts and records the protected functions. The [controller](control.py) implements the model's AFM protection and VCM eligibility checks. The [monitor](monitor.py) tests the proposed change. The [service step](service.py) charges the actual transfers, checks service, and evaluates the successor. The [parameters](parameters.json) fix the reference design and the random streams.

Read **Ready** as controller readiness alone. **Return** also requires successful service, a clean endpoint, agreement with the demand, evidence for any required change, and funding for another attempt. The run stops at the first failed return or after five demands.

History 29 illustrates repeated updates in both designs. It was chosen for that purpose and gives no estimate of success probability. Select an index from 0 to 3999 to examine another history. In Python, `experiment(system="C", history=29, refill="half")` from `core.mechanism` also permits independent fair replenishment offers. The function returns the commissioning record and the individual steps, including exact resource accounts.
