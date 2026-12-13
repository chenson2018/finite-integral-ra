# Six high supports from the signed-tail rule

Assume no two high probes of distinct unsigned supports have the same red sign at any ordinary point. For the later one-sided and two-sided tests retain this hypothesis at both ends. In particular, a point hits one or two high supports. At a double hit the signs are opposite and fixed for every choice of representatives.

## All possible rows at once

Suppose there are six high supports A₀,…,A₅. Write T(x) for the indices hit by the ordinary point x. Each high probe H of class k has one generic value T of T(x). This is a singleton or pair omitting k, since the self-label is blue. For each k retain the nonempty **family** F(k) of all such unsigned rows, allowing all representatives of k.

Each support has at most one strict superset among these supports by the bound of two hits. Write p(i) for its index, or −1 if absent. No two strict inclusions can be consecutive. Thus these arrows form disjoint stars pointing to their centres, including isolated vertices. In any row, membership of i requires membership of p(i) whenever defined.

For a row T of class k let
```
R = {i outside T and {k} with p(i) ≠ k}.
```
For each i in R fix a point in A_i outside A_k. Take an ordinary sample x of the given probe with T(x)=T, above all these points. By the signed-tail lemma each A_i with i in R contains a whole sufficiently high signed tail at x. Thus a pair of high probes seeing x in opposite signs have generic rows whose union covers R. Indeed each probe concentrates on the corresponding tail, by testing the cutoff point in that signed order.

* If T={a}, both signs at x are obtained from representatives of a. Consequently some two rows of F(a), possibly identical, cover R.
* If T={a,b}, every choice of representatives of a and b gives those two opposite signs. Consequently every pair of rows in F(a) × F(b) covers R.

This argument uses no numerical assumption about the opposite end.

## Computation

The program `six_rows.py` uses only the Python standard library. The function `parents` enumerates the eleven integer partitions of six as nondecreasing lists of star sizes. The centre comes first in each star. This covers every containment pattern up to permutation. For each pattern `families` starts with every allowed row possible and none required.

1. Remove any row for which no possible pair covers R, taking both rows from the same class for a singleton.
2. For a required pair row with targets a,b, remove a possible row at a if it fails to cover R together with some required row at b. Do the same with a,b interchanged.
3. Iterate until stable, abandoning a branch if a required row is removed or a class has no possible row. Branch on including or excluding one undecided row and recurse.

When all rows have been decided the families are nonempty and meet both cover requirements. An actual family survives each deletion in the branch matching it. In order of the star sizes
```
111111  11112  1113  1122  114  123  15  222  24  33  6
```
the numbers of surviving choices are
```
540  48  0  12  0  0  0  10  0  0  0
```
In every case each F(k) consists of exactly one row, always a pair. The program checks this and compares each matrix to the simultaneous permutations of the following six matrices. Each integer is a bit mask of targets, starting at bit 0.
```
6  9 48 48  6  9
6 12 48 17 33 10
6 12 48 17 34  9
6 12 48  5  3 24
6 12 48  5  3 18
12 5 48 20  3 17
```

Changing the representative of one class therefore preserves every unsigned high row. Every other row also keeps its signs, since its two hits have fixed opposite signs independently of the choice of targets' representatives.

## Connection to the one-sided and two-sided tests

Use `six_rows.py` and `one.py` in this directory with [one.cpp](../incidences/one.cpp) and [both.py](../incidences/both.py). The [one-sided test](../incidences/six.md#the-one-sided-test) describes the C++ checks. The driver calls `six_rows.verify()` first. In the existing signed test, assign opposite signs to each pair, impose the cyclic rule for each all-red triangle on three ordered samples, and quotient by simultaneous permutations and red reversal. There are 13 matrices. In the first pass of `one.cpp`, their twelve-bit contact masks are
```
195 255 0 60 255 0 60 255 4095 60 0 972 192
```
The only complete mask occurs at zero-based index 8, giving the matrix
```
312333 233133 333312 333312 312333 233133
```
The proof of signed invariance and the fixed pass are unchanged. This reduction uses neither the earlier incidence enumeration nor the exclusion by a three-colouring of the final four matrices in that enumeration. The one-sided test still uses the incoming bound of four.

Run from this directory with assertions enabled.
```
tmp=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra ../incidences/one.cpp -o "$tmp/one"
python3 -B one.py "$tmp/one" > "$tmp/out"
python3 -B ../incidences/both.py < "$tmp/out"
```
The fixed pass gives 141 low extensions and 33 ordinary high profiles. The two-sided test returns
```
Paired tables 1620 after switches 6 after witnesses 3 after returns 0
```
