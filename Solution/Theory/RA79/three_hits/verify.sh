#!/usr/bin/env bash
# Verify the four-support computation and the local three-probe certificate.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra all.cpp -o "$work/check"
python3 -B high.py | "$work/check"
python3 -B three.py
