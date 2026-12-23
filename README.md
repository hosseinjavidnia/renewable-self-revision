# A Mathematical Theory of Self-Transformation
## Survival and Renewable Self-Revision in Physical Systems

Hossein Javidnia · School of Computing, Dublin City University

A system can replace a component and keep working, yet lack the resources to replace it again. The [model](core/mechanism/README.md) follows what the system builds, tests, spends and carries into the next change. The [Lean proofs](lean/README.md) establish conditions for renewed readiness and quantify the long-run cost of remaining ready at a prescribed rate of change.

## Run the model

Use Python 3.11 from the repository root. The following commands create a virtual environment and run the catalytic example.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -m core.mechanism
```

Compare the two runs at the first successful change. Both controllers can be ready while only one has the resources to continue. The default history was selected to illustrate repeated changes. It does not estimate a success rate.

| Question | Command |
| --- | --- |
| What happens when the system revises an exchange rule? | `python -m core.mechanism --system X` |
| Do the handoffs preserve the resource accounts? | `python -m unittest core.mechanism.test_mechanism` |
| How do storage capacity, correlation and rejected deposits affect cost? | `python -m core.critical` |
| Do direct counts and counts reconstructed from rejected deposits agree? | `python -m core.windows` |

The [cost calculations](core/critical.py) use finite transition matrices and numerical optimization. The [finite-history calculation](core/windows.py) uses integer counts. Add `--csv` to the latter command to print every numerator and denominator.

To sample paths, install a C++17 compiler available as `c++`. Each command compiles the corresponding model in a temporary directory and prints one batch to standard output.

```sh
python -m core.sample one_store 4
python -m core.sample two_stores 2
```

The number is the store capacity. The [one-store](core/one_store.json) and [two-store](core/two_stores.json) parameters specify the available capacities, random streams and observation times. Use `--batch 1` for the second batch. The default is batch zero.

## Measure rejected deposits and revisions

To reproduce the paired experiment for Theorem 6.5, choose a new output directory and run the following command with the same Python environment and C++17 compiler.

```sh
python -m core.paired paired-results
```

The [paired experiment](core/paired/README.md) records rejected packets and revision counts on the same histories. It also computes the cost of requiring a revision rate of one half from separate transition matrices. The main table is `paired-results/results/primary.csv`.

## Read and build the proofs

| Mathematical result | Lean source |
| --- | --- |
| Inverse-square cost law under the stated routing and criticality conditions | [Routed inverse-square law](lean/RenewableSelfRevision/Routed/Law.lean#L46) |
| Criterion for an additional cost from rejected deposits | [Physical spill test](lean/RenewableSelfRevision/Spill/Mean.lean#L273) |
| Projected and observed revision shortfalls under rules A–E | [Paired experiment](lean/RenewableSelfRevision/Paired/Means.lean) |
| Fivefold limiting cost ratio for the two-store example | [Fivefold comparison](lean/RenewableSelfRevision/Triangle/Fivefold.lean#L78) |
| When rebuilding restores readiness | [Restoration criterion](lean/RenewableSelfRevision/Chamber/Opening.lean#L69) |

Install Git and Lean with Lake. The project pins Lean 4.24.0 and its dependencies. The first build needs internet access.

```sh
cd lean
lake exe cache get
lake build RenewableSelfRevision
```

See the [Lean guide](lean/README.md) for the full import tree and third-party licenses.
