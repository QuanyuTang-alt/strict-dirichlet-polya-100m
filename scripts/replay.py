#!/usr/bin/env python3
"""Replay a trusted local build with the two kernels, including on macOS."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def replay(directory):
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    targets = config["theorem_names"]
    challenge = directory / "Challenge.ndjson"
    solution = directory / "Solution.ndjson"

    for key, path in [("challenge_module", challenge), ("solution_module", solution)]:
        module = config[key]
        names = targets if path == challenge else targets + ["StrictPolya.counting_bound_pairing"]
        print(f"Exporting {len(names)} theorems and their dependencies from {module}", flush=True)
        with path.open("xb") as output:
            subprocess.run(["lake", "env", "leanexport", module, "--", *names],
                           stdout=output, check=True)

    print("Comparing the exports with con-ron in verified mode", flush=True)
    subprocess.run([tools / "con-ron", "--verified", "--jobs=2", "--progress=30s",
                    "--compare", challenge, solution], check=True)
    print("Rechecking the solution export in the Lean kernel", flush=True)
    subprocess.run([tools / "leanchecker", "--from-export", solution], check=True)


if __name__ == "__main__":
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix="strict-polya-") as tmp:
        replay(Path(tmp))
