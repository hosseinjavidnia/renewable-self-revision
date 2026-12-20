"""Compile one random-walk model and print one reproducible batch as CSV."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=("one_store", "two_stores"))
    parser.add_argument("capacity", type=int)
    parser.add_argument("--batch", type=int, default=0, help="zero-based batch index")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent / args.model
    config = json.loads(base.with_suffix(".json").read_text())
    single = args.model == "one_store"
    sizes = config["arms" if single else "trials_per_capacity"]
    key = str(args.capacity)
    if key not in sizes:
        parser.error("Available capacities for this model are " + ", ".join(sizes))
    total = sizes[key]["N"] if single else sizes[key]
    size = config["batch" if single else "max_shard_size"]
    start = args.batch * size
    if not 0 <= start < total:
        parser.error(f"Batch index must be between 0 and {(total - 1) // size}")
    count = min(total - start, size)
    if single:
        arm = sizes[key]
        options = [
            arm["seed"],
            arm["stream"],
            start,
            count,
            key,
            config["ages"][-1],
            *arm["count"],
        ]
    else:
        options = [
            "sample",
            key,
            config["key_decimal"],
            key,
            config["first_trial"] + start,
            count,
            *config["capacities_and_times"][key],
        ]

    with TemporaryDirectory() as work:
        binary = Path(work) / args.model
        subprocess.run(
            ["c++", "-O3", "-std=c++17", base.with_suffix(".cpp"), "-o", binary],
            check=True,
        )
        subprocess.run([binary, *map(str, options)], check=True)


if __name__ == "__main__":
    main()
