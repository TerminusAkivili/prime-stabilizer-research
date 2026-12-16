"""Recompute every released table and run the independent arithmetic checks."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = (
    "rates", "arb_check", "gates", "program", "filters", "pauli", "catalyst",
    "certificates", "phase_orbits", "replay", "phase_replay", "coverage",
    "weyl_check", "seven_check", "seven_independent", "seven_structure",
)


def snapshots():
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (ROOT / "data").glob("*.csv")}


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run with Python assertions enabled.")
    before = snapshots()
    if not before:
        raise SystemExit("Expected data tables.")
    commands = [[ROOT / "code" / (name + ".py")] for name in CHECKS]
    commands.append([ROOT / "formal" / "script" / "rate_margins.py", ROOT])
    for command in commands:
        print("Checking", command[0].name, flush=True)
        subprocess.run([sys.executable, "-B", "-u", *command], cwd=ROOT, check=True)
    if snapshots() != before:
        raise RuntimeError("The table set changed during verification.")
    print(f"{len(commands)} programs passed. {len(before)} CSV files unchanged.")


if __name__ == "__main__":
    main()

