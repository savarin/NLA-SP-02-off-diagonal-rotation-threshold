#!/usr/bin/env python3
"""Temporarily enlarge the catalog threshold; require Comparator to reject its changed type."""
from pathlib import Path
import json
import os
import signal
import subprocess

root = Path(__file__).resolve().parent.parent
challenge = root / "lean/Challenge.lean"
raw = challenge.read_text()
change = json.loads((root / "scripts/negative-control.json").read_text())
assert raw.count(change["before"]) == 1

def stop(signum, frame):
    raise SystemExit(f"Interrupted by signal {signum}; restoring Challenge")

signal.signal(signal.SIGTERM, stop)
pinned_lean = subprocess.run(["elan", "which", "lean"], cwd=root, check=True,
                             capture_output=True, text=True).stdout.strip()
child_env = os.environ.copy()
child_env["PATH"] = str(Path(pinned_lean).parent) + os.pathsep + child_env.get("PATH", "")
try:
    challenge.write_text(raw.replace(change["before"], change["after"], 1))
    proc = subprocess.run([
        "lake", "comparator", "--config", "comparator-catalog.json",
        "--inadvisably-no-sandbox", "--json",
    ], cwd=root, capture_output=True, text=True, env=child_env)
    print(proc.stderr, end="")
    print(proc.stdout, end="")
    report = json.loads(proc.stdout)
    comparison = report["report"]["compare_statements"]
    assert proc.returncode == 1 and report["judgement"] in {"failure", "rejected"}, report
    assert comparison["judgement"] == "failure", comparison
    print("PASS: enlarged catalog threshold rejected at statement comparison.")
finally:
    challenge.write_text(raw)
    print("Restored the original Challenge source.")
