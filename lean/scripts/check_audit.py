"""Run #print axioms on the public theorem inventory and validate the report."""
from pathlib import Path
import re
import subprocess

LEAN = Path("audit/Proofs.lean")
expected = re.findall(r"^#print axioms (.+)$", LEAN.read_text(), re.M)
if not expected or len(expected) != len(set(expected)):
    raise SystemExit("Invalid proof inventory")
result = subprocess.run(["lake", "env", "lean", str(LEAN)], text=True,
                        capture_output=True, check=True)
observed = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in result.stdout.splitlines():
    m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not m:
        raise SystemExit(f"Unexpected Lean output {line!r}")
    deps = set(m[2].split(", ")) if m[2] else set()
    if deps - allowed:
        raise SystemExit(f"Unexpected dependency in {line}")
    observed[m[1]] = deps
if set(observed) != set(expected):
    raise SystemExit("List of declarations does not match the inventory")
for cert in ["Marton.Cert.covered_small", "Marton.Cert.covered_boost"]:
    if observed[cert]:
        raise SystemExit(f"Unexpected certificate dependencies in {cert}")
print(f"Verified dependencies of {len(observed)} declarations.")
