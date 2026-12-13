#!/usr/bin/env bash
# Additional checks using the ordered triangle theorem from verify_ordered.sh.
# For the complete non-representation argument run verify_forest.sh instead.
# Python 3.10+ with python-sat, enabled assertions and GNU C++17.
set -euo pipefail
cd "$(dirname "$0")"
for test in alignment/{aligned,witness,both,targets,spread,common,paths} \
            square/square matching/{octahedron,cover} strict/{forced,double} nopath/colour \
            palette/palette alignment/{crossing,components} rectangle/{check,bridge,transfer,active,silent,unpaired,limit,alternative,contact,missed,double_miss,dual,directed,either,hit,sign,late,split,crossmark,parallel_target,opposite,ambiguous,source_partner,uniform,mismatch,opposed,opposed_extra,repeated,unpaired_sign,unpaired_path,partner_sign,paired,forced,corner,hexagon,nohex,hexextra,hexfinish,shortpaths,two_trees,paired_paths,hidden/partners,hidden/exclude,hidden/negative,hidden/positive} \
            parallel/{conditional,components,neighbours,six,three,turns,unpaired,incoming,same,halves,partners,next,separated,local,unilateral,traces,paths,nosquare,lengths,short,sixes,dualmark,cycles/check,cycles/rows} three_colours/triples incident/{incident,components,four,limited} \
            alignment/{covered,nested,two,iso,staircase,residual_cover,threebad,fibres,fifteen}
do
    echo "$test"
    python3 -B "$test.py"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo parallel/four
g++ -std=c++17 -O3 -march=native parallel/four.cpp -o "$tmp/four"
"$tmp/four"
echo parallel/large-five
g++ -std=c++17 -O3 -march=native parallel/large.cpp -o "$tmp/five"
"$tmp/five"
echo parallel/large-six
g++ -std=c++17 -O3 -march=native -DSIX parallel/large.cpp -o "$tmp/six"
"$tmp/six"
for size in 2 3 4 5 6
do
    echo "parallel/extra-$size"
    g++ -std=c++17 -O3 -march=native -DSIZE="$size" parallel/extra.cpp -o "$tmp/extra"
    "$tmp/extra"
done
for size in 4 5 6
do
    echo "parallel/isolated-$size"
    g++ -std=c++17 -O3 -march=native -DISOLATED="$size" parallel/large.cpp -o "$tmp/isolated"
    "$tmp/isolated"
done
