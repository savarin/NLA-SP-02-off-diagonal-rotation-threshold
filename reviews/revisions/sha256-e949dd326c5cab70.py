#!/usr/bin/env python3
"""Fingerprint only the Lean and build inputs; descriptive files may be edited independently."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "lean-build-inputs-v1"


def is_input(name: str) -> bool:
    path = PurePosixPath(name)
    if ".env" in path.parts:
        return False
    return (
        name.startswith(("lean/", "scripts/", "certificates/"))
        or name in {"lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}
        or ("/" not in name and path.name.startswith("comparator") and path.suffix == ".json")
    )


def build_manifest(root: Path) -> dict:
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).split(b"\0")
    files = []
    for raw in sorted(name for name in names if name):
        name = raw.decode("utf-8")
        if not is_input(name):
            continue
        data = (root / name).read_bytes()
        files.append({"path": name, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})
    canonical = json.dumps(files, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return {"schema": SCHEMA, "algorithm": "SHA256 of canonical sorted-key compact JSON files array",
            "sha256": hashlib.sha256(canonical).hexdigest(), "files": files}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()
    for path in (args.output, args.verify):
        if path is not None and path.name == ".env":
            parser.error("the environment file is outside this tool's scope")
    current = build_manifest(ROOT)
    if args.verify:
        expected = json.loads(args.verify.read_text())
        if expected != current:
            print("FAIL: Lean/build inputs differ from the recorded manifest")
            return 1
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(current, indent=2) + "\n")
    print(f"PASS: {len(current['files'])} Lean/build inputs; SHA256 {current['sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
