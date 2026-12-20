#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build LevySHE
python3 -B scripts/audit_split.py . "$@"
lake env lean Audit.lean
