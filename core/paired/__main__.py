"""Measure rejected deposits and revision frequencies on the same histories."""

import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

# Limit numerical libraries to one thread alongside the parallel C++ jobs.
for k in (
    "VECLIB_MAXIMUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[k] = "1"

from . import costs, prices, analyse, correlated
from .calibrate import calibrate
from .expectations import forecast

CAPACITIES = (64, 32, 16, 8, 4)
SHARED = (64, 32, 16, 8)


def compile_model(name, folder):
    binary = folder / name
    source = Path(__file__).with_name(name + ".cpp")
    subprocess.run(
        ["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True
    )
    return binary


def run(root):
    results = root / "results"
    checks = root / "checks"
    shared = root / "correlated"
    for folder in (results, checks, shared):
        folder.mkdir()

    calibrate(root)
    with TemporaryDirectory(dir=root) as work:
        binaries = {
            name: compile_model(name, Path(work))
            for name in ("sample", "shared", "finite", "forward")
        }

        def sample(b):
            subprocess.run([binaries["sample"], str(b)], cwd=root, check=True)

        def sample_shared(b):
            return subprocess.check_output(
                [binaries["shared"], str(b)], cwd=shared, text=True
            )

        with ThreadPoolExecutor(max_workers=5) as pool:
            finite = pool.submit(
                forecast,
                binaries["finite"],
                checks / "finite.csv",
                {(b, b * b * t) for b in CAPACITIES for t in (2, 8, 32, 128)},
                4,
            )
            forward = pool.submit(
                forecast,
                binaries["forward"],
                shared / "forward.csv",
                {(b, b * b * 64) for b in SHARED},
                6,
            )
            samples = [pool.submit(sample, b) for b in CAPACITIES]
            six_offers = [pool.submit(sample_shared, b) for b in SHARED]
            costs.calculate(checks / "costs.csv")
            prices.calculate(shared / "prices.csv")
            for job in [finite, forward, *samples]:
                job.result()
            with (shared / "survival.csv").open("x") as stream:
                for job in six_offers:
                    stream.write(job.result())

    totals = analyse.compare(root)
    correlated.compare(shared)
    print(f"Primary estimates: {results / 'primary.csv'}")
    print(f"Correlated offers: {shared / 'comparison.csv'}")
    print(f"Paired intervals inside the tolerance: {totals['primary']['gap_ok']} of 15")
    print(f"Mean checks within five standard errors: {totals['mean_ok']} of 125")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "output", type=Path, help="a new directory for the measurements"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python without -O so that the numerical checks are active.")
    root = args.output.resolve()
    try:
        root.mkdir(parents=True)
    except FileExistsError:
        parser.error(f"{root} already exists. Choose a new output directory.")
    run(root)


if __name__ == "__main__":
    main()
