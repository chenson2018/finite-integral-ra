#!/usr/bin/env bash
# Run from any directory. Use ordinary Python 3.10+ with assertions enabled.
set -eu
cd "$(dirname "$0")"
bash ../three_hits/verify.sh
python3 -B ordered.py
python3 -B ordered/combined.py
python3 -B transitive/transitive.py
python3 -B marks/marks.py
python3 -B cyclic/cyclic.py
