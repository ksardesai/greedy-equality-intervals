#!/bin/sh
# Run from a fresh copy of this project, with Lean 4.29.0 on PATH or via elan.
set -eu
cd "$(dirname "$0")"
lean --version
if grep -En '(^|[^[:alnum:]_])(axiom|sorry|admit|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Greedy.lean Greedy/*.lean Audit.lean
then
  echo "Review the unexpected declaration or tactic above." >&2
  exit 1
fi
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Greedy
echo "Completed the build, axiom report and kernel replay."
