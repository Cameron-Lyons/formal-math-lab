#!/usr/bin/env bash
set -euo pipefail
PYTHONPATH="..${PYTHONPATH:+:$PYTHONPATH}" exec "${PYTHON:-python3}" -m evidence.coverage.reproduce19 "$@"
