# Three high probes suffice to hit all supports

Fix either end of a representation of 79₈₃. There are three high ultrafilters such that each high support belongs to at least one of them. In ordered comparisons, sample a hitting probe first and a probe defining the support second.

* [The four-support computation](proof.md) proves that among any four high supports, some two have a common high hitter. It uses [high.py](high.py) and [all.cpp](all.cpp).
* [The general proof](three.md) reduces a larger counterexample to four local configurations. The [certificate checker](three.py) excludes each one by unit propagation.

Run the following command from the repository root.

```sh
bash Solution/Theory/RA79/three_hits/verify.sh
```

The computation uses Bash, standard Python 3 with assertions enabled, and GNU C++17 with libstdc++. No SAT solver is needed. These computations run outside Lean. The expected output is

```text
Ordinary profiles 60
One return 60
Four returns 596 16 0
monochromatic triangle 1566 0
mixed triangle 11787 19
four-cycle 29645 59
path 20573 41
```
