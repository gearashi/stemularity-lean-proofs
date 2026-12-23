#!/usr/bin/env python3
"""Check proofs that `lake build` has already compiled.

For each library named on the command line (all of them if none is named):
  1. print the axioms behind its main theorems and compare them with Lean's three standard axioms;
  2. run Lean's separate checker `leanchecker` on every module, one at a time to save memory.

Usage, from the top folder:  python3 scripts/check.py [Library ...]
"""
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    done = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def check_axioms(entry):
    """Return True if every main theorem uses only the standard axioms."""
    folder = ROOT / ".lake" / "check"
    folder.mkdir(parents=True, exist_ok=True)
    source = folder / f"{entry['library']}.lean"
    lines = [f"import {module}" for module in entry["modules"]]
    lines += [f"#print axioms {theorem}" for theorem in entry["theorems"]]
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    code, output = run("lake", "env", "lean", str(source))
    ok = code == 0
    for theorem in entry["theorems"]:
        found = re.search(re.escape(f"'{theorem}'") + r" depends on axioms: \[([^\]]*)\]", output)
        if found:
            axioms = set(re.split(r",\s*", found.group(1).strip()))
        elif f"'{theorem}' does not depend on any axioms" in output:
            axioms = set()
        else:
            axioms = {"NOT FOUND"}
        good = axioms <= STANDARD
        ok = ok and good
        print(f"  {'ok  ' if good else 'FAIL'} {theorem}: {', '.join(sorted(axioms)) or 'no axioms'}")
    if code != 0:
        print(output)
    return ok


def check_kernel(entry):
    """Return True if leanchecker accepts every module.

    `leanchecker A` also checks every module whose name starts with `A.`, so those are not run again.
    """
    ok = True
    modules = entry["modules"]
    top = [m for m in modules if not any(m.startswith(other + ".") for other in modules)]
    for module in top:
        code, output = run("lake", "env", "leanchecker", module)
        if code != 0:
            ok = False
            reason = output or f"exit code {code}; without a message this usually means too little memory"
            print(f"  FAIL leanchecker {module}\n{reason}")
    if ok:
        print(f"  ok   leanchecker: {len(modules)} module(s)")
    return ok


def main():
    entries = json.loads((ROOT / "proofs.json").read_text(encoding="utf-8"))
    names = sys.argv[1:]
    unknown = set(names) - {entry["library"] for entry in entries}
    if unknown:
        sys.exit("Unknown library: " + ", ".join(sorted(unknown)))
    failed = []
    for entry in entries:
        if names and entry["library"] not in names:
            continue
        print(entry["library"], flush=True)
        axioms_ok = check_axioms(entry)
        kernel_ok = check_kernel(entry)
        if not (axioms_ok and kernel_ok):
            failed.append(entry["library"])
    if failed:
        sys.exit("Failed: " + ", ".join(failed))
    print("All checks passed.")


if __name__ == "__main__":
    main()
