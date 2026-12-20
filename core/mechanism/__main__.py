"""Display a paired, finite example with identical demands and operating streams."""

import argparse
from . import experiment


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--system", choices=("C", "X"), default="C")
    parser.add_argument("--history", type=int, default=29)
    args = parser.parse_args()
    for refill in ("none", "full"):
        start, rows = experiment(args.system, args.history, refill)
        print(f"\n{args.system}   history {args.history}   replenishment {refill}")
        print(f"Commissioning {start['reason']}")
        print("Step   Demand   Update   Handoff   Served   Clean   Ready   Funded   Return")
        for index, row in enumerate(rows, 1):
            b = row["piece"]
            print(
                f"{index:4} {row['stimulus']:+8} {b['update']:8} {b['handoff']:9} "
                f"{b['served']:8} {b['clean']:7} {b['ready']:7} {b['funded']:8} {b['tag']:8}"
            )


if __name__ == "__main__":
    main()
