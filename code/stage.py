"""Build a writable run directory from the immutable artifact inputs."""
import argparse
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUITES = (
    "gpca",
    "consistency",
    "admission-scalability",
    "smt-validation",
    "rulelogic",
    "classbench",
)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=SUITES)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    sources = [
        ROOT / category / args.suite
        for category in ("code", "models", "data", "results")
    ]
    args.destination.mkdir(parents=True, exist_ok=False)
    for source in sources:
        if source.is_dir():
            shutil.copytree(source, args.destination, dirs_exist_ok=True)
    print(args.destination.resolve())

if __name__ == "__main__":
    main()
