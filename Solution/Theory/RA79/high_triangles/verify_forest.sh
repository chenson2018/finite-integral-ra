#!/usr/bin/env bash
# External finite checks used in the forest argument. Python 3.10+ and GNU C++17.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'

for test in rectangle/{double_miss,hit,sign,mismatch,transfer,parallel_target} \
            parallel/{next,separated,local,turns,incoming} \
            rectangle/{unpaired_sign,unpaired_path,partner_sign,paired,forced} \
            parallel/unilateral rectangle/hidden/{partners,exclude,negative,positive} \
            parallel/{paths,cycles/check,cycles/rows} \
            rectangle/{hexagon,nohex,hexextra,hexfinish} \
            parallel/{six,nosquare,lengths,short,three,islands,island_profiles} \
            rectangle/{two_trees,paired_paths,shortpaths,pathfour,six_two} parallel/sixes
do
    echo "$test"
    python3 -B "$test.py" --stdlib
done
for size in 4 5
do
    echo "five-vertex path and $((size - 2)) isolated edges"
    g++ -std=c++17 -O3 -march=native -DORD="$size" rectangle/pathmarks.cpp -o "$tmp/marks"
    "$tmp/marks"
done
for size in 4 5 6
do
    echo "$size isolated edges"
    g++ -std=c++17 -O3 -march=native -DISOLATED="$size" parallel/large.cpp -o "$tmp/isolated"
    "$tmp/isolated"
done
