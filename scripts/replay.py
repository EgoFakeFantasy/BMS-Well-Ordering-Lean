#!/usr/bin/env python3
"""Recheck library modules, then check their theorem closures with Lean4Lean."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def modules(root):
    entry = Path(root + ".lean")
    if not entry.is_file():
        raise SystemExit(f"No library root {entry} in {Path.cwd()}")
    paths = [entry, *sorted(Path(root).rglob("*.lean"))]
    return {".".join(f.with_suffix("").parts) for f in paths}


def run(*args, stdout=None):
    subprocess.run(["lake", "env", *map(str, args)], check=True, stdout=stdout,
                   env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("REPLAY_THREADS", "2")))


def replay(root, expected):
    # The package and library can have different names. Never infer the root from Lake.
    log = Path(".lake") / f"leanchecker-{root}.log"
    print(f"Replaying {len(expected)} modules in {root} with leanchecker", flush=True)
    with log.open("wb") as output:
        run("leanchecker", "-v", root, stdout=output)
    seen = Counter()
    with log.open(encoding="utf-8") as lines:
        for line in lines:
            match = re.fullmatch(r"replaying (\S+)", line.strip())
            if match:
                seen[match[1]] += 1
    if seen != Counter(expected):
        raise SystemExit(f"leanchecker coverage mismatch in {log}\n"
                         f"Missing {sorted(expected - seen.keys())}\n"
                         f"Unexpected {sorted(seen.keys() - expected)}\n"
                         f"Repeated {sorted(m for m, n in seen.items() if n > 1)}")
    print(f"leanchecker passed for all {len(expected)} modules in {root}", flush=True)


def check_theorems(expected):
    # The bundled independent kernel reads Lean's exchange format. Direct .olean
    # loading would depend on a binary header shared by both compiler builds.
    with TemporaryDirectory(dir=".lake") as directory:
        inventory = Path(directory) / "modules.txt"
        inventory.write_text("\n".join(sorted(expected)), encoding="utf-8")
        export = Path(directory) / "theorems.ndjson"
        with export.open("wb") as out:
            run("lean", "--run", Path(__file__).with_name("ExportTheorems.lean"), inventory, stdout=out)
        print("Checking exported theorems and their dependencies with Lean4Lean", flush=True)
        run("lean4lean", "--import", export)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="+", help="Library names, from the package root")
    parser.add_argument("--build", action="store_true",
                        help="Ask Lake to build all sources, including standalone modules")
    args = parser.parse_args()
    all_modules = set()
    for root in args.roots:
        expected = modules(root)
        if args.build:
            targets = sorted(expected)
            # Keep command lines short on Windows too.
            batch = 128 if os.name == "nt" else len(targets)
            for i in range(0, len(targets), batch):
                subprocess.run(["lake", "build", *targets[i:i + batch]], check=True)
        out = Path(".lake/build/lib/lean")
        missing = sorted(m for m in expected
                         if not (out / (m.replace(".", "/") + ".olean")).is_file())
        if missing:
            raise SystemExit(f"Build all library modules first. Missing {missing}")
        replay(root, expected)
        if all_modules & expected:
            raise SystemExit(f"Duplicate modules in {root}")
        all_modules.update(expected)
    # BMSTools provides import-only entry points. Its proof declarations
    # originate in the bridge and are checked in the same exported closure.
    check_theorems(all_modules)
    print("Independent verification passed for " + " + ".join(args.roots), flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(str(error))
