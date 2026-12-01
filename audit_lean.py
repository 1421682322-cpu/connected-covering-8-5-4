"""Run the pinned kernel and audit the printed axioms of the release declarations."""
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
pin = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
version = subprocess.check_output(["lean", "--version"], text=True)
print(version.strip())
if f"version {pin}," not in version:
    raise SystemExit(f"Expected Lean {pin}")
result = subprocess.run(
    ["lean", "-DwarningAsError=true", "ConnectedCover.lean"], cwd=root,
    text=True, encoding="utf-8", capture_output=True,
)
print(result.stdout, end="")
print(result.stderr, end="")
result.check_returncode()
allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
for name in ("exactMinimum",):
    pattern = rf"'CC854\.{name}' depends on axioms: \[([^\]]*)\]"
    match = re.search(pattern, result.stdout)
    if not match or set(match[1].split(", ")) - allowed:
        raise SystemExit(f"Missing or unexpected axiom report for {name}")
