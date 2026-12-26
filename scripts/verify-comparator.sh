#!/usr/bin/env bash
# Run the comparison in the Lean toolchain's Linux sandbox.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -s) != Linux || $EUID = 0 ]]; then
  echo "Please run Comparator as an unprivileged user on Linux." >&2
  exit 1
fi
command -v "${COMPARATOR_BWRAP:-bwrap}" >/dev/null || {
  echo "Comparator requires bubblewrap (bwrap)." >&2
  exit 1
}
prefix=$(lean --print-prefix)
for tool in lake leanchecker leanexport con-ron; do
  [[ -x "$prefix/bin/$tool" ]] || { echo "Missing $tool in $prefix/bin." >&2; exit 1; }
done
# The submitted configuration lists mathematical targets and permitted axioms.
# The verifier chooses the external checkers. Keep the CI choice in a temporary
# file so it never enters the submitted configuration.
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json
from pathlib import Path
import sys

output, prefix = map(Path, sys.argv[1:])
cfg = json.loads(Path("comparator.json").read_text())
if "external_kernels" in cfg or "enable_nanoda" in cfg:
    sys.exit("Keep checker selection out of comparator.json")
cfg["external_kernels"] = {
    "con-ron": [str(prefix / "bin" / "con-ron"), "--verified", "--jobs=1"]
}
output.write_text(json.dumps(cfg))
PY

lake comparator --config "$config"
