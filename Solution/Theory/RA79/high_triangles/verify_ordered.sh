#!/usr/bin/env bash
# Requires Python 3.10+, python-sat, C++17 and enabled Python assertions.
set -euo pipefail
cd "$(dirname "$0")"
bash verify.sh
python3 -B ../high_cycles/check.py
python3 -B forward/check.py
python3 -B strict/ordered_hits.py
python3 -B strict/reverse.py
python3 -B bipartite/check.py
