#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
lake build 2>&1 | tee logs/build.log
lake env lean Axioms.lean 2>&1 | tee logs/axioms.log
python3 scripts/check.py | tee logs/check.log
