"""Check the theorem and its dependencies in a fresh kernel after lake build."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGETS = (
    "FirstLimit.first_limit",
    "FirstLimit.first_limit_by_roots",
    "FirstLimit.irreducible_boyd",
    "FirstLimit.inner_integrable",
    "FirstLimit.outer_integrable",
)


def inspect_export(path):
    """Check the exported declarations, independently of the elaborator."""
    names = {0: ""}
    axioms = set()
    found = set()
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            sha.update(line)
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                part = obj.get("str", obj.get("num"))
                suffix = str(part["str"] if "str" in part else part["i"])
                prefix = names[part["pre"]]
                names[obj["in"]] = f"{prefix}.{suffix}" if prefix else suffix
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                decl = json.loads(line)["thm"]
                name = names[decl["name"]]
                if name in TARGETS and "value" in decl:
                    found.add(name)
    if found != set(TARGETS):
        raise SystemExit(f"Missing theorems in export: {set(TARGETS) - found}")
    print(f"Export SHA-256 {sha.hexdigest()}")
    print(f"Export includes {len(found)} requested theorem bodies.")
    print("Exported axioms", ", ".join(sorted(axioms)))
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axiom set in export")


def check(cross_check):
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Use lake env python scripts/check_export.py after lake build.")
    if not (ROOT / ".lake/build/lib/lean/Boyd.olean").is_file():
        raise SystemExit("Run lake build first.")
    sysroot = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True, encoding="utf-8"
    ).strip())
    suffix = ".exe" if os.name == "nt" else ""

    def tool(command):
        return sysroot / "bin" / (command + suffix)

    checkers = [("leanchecker", "--from-export")]
    if cross_check:
        checkers.extend([("leanchecker-paranoid", "--from-export"), ("lean4lean", "--import")])

    with tempfile.TemporaryDirectory(prefix="boyd-export-") as tmp:
        path = Path(tmp) / "proof.ndjson"
        print("Exporting the following targets and their transitive dependencies.")
        for name in TARGETS:
            print(name)
        with path.open("wb") as out:
            subprocess.run([tool("leanexport"), "Boyd", "--", *TARGETS],
                           cwd=ROOT, stdout=out, check=True)
        inspect_export(path)
        # Only the export and the checker are needed for replay.
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        for checker, flag in checkers:
            print(f"Checking with {checker}", flush=True)
            subprocess.run([tool(checker), flag, path], cwd=tmp, env=env, check=True)
            print(f"Accepted by {checker}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-check", action="store_true",
                        help="also check with leanchecker-paranoid and lean4lean")
    check(parser.parse_args().cross_check)
