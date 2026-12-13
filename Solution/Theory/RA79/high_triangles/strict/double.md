# Comparing two ordered triangles

Fix any ordered triangle of high probes X,Y,Z and any ordered
triangle of low probes A,B,C. Such triples exist by the
[ordered triangle theorem](../ordered_triangle.md). Ordered here
means that all three comparisons in the specified order are red.
A pair is reciprocal if both ordered comparisons are red. The
signs in the two orders need not be converse.

At least one of the following holds.

* Some high probe among X,Y,Z forms a reciprocal pair with a high
  probe such that the pair has a common ordered high target.
* One of the nine mixed pairs between the specified triples is
  reciprocal.
* At least five of the six ordered entries among A,B,C are red.

The first option supplies two orders giving a red high triangle,
by swapping the first two probes. The last option supplies at least
three orders giving a red low triangle, since at most one pair is
restricted to a single order. In particular, **if neither end admits
a triangle with two orders then every pair of ordered triangles at
opposite ends has a reciprocal comparison between them**. The first
and last options switch ends when we reverse blue.

## Calculation

Run `python3 -B double.py` in this directory using `python-sat`.
The program imports the alphabets and list of illegal triangles
from [forced.py](forced.py). It uses CaDiCaL 1.9.5 directly.

    1 (4, 3) (5, 4) excluded
    1 (4, 3) (5, 3) excluded
    1 (5, 4) (5, 3) excluded
    -1 (4, 3) (5, 4) excluded
    -1 (4, 3) (5, 3) excluded
    -1 (5, 4) (5, 3) excluded

Number the high triple 0,1,2 and the low one 3,4,5. Reverse red
so [0,1] is positive. Test each sign q for [3,4]. Cyclicity determines
the other forward red entries. Suppose all three conclusions fail.
The first failure imposes the four-literal clause in the loop over
high triples when at least one of i,j is among 0,1,2. The second
failure gives nine clauses stating that at least one order is blue.
The third forces two of the comparisons from later to earlier low
probes to be blue. These two positions specify each query.

Use the [conditional companions and returns](forced.md) at both
signs of each of the six roots, with each companion taken at the
opposite end. This gives twelve more probes plus twelve return
middles. For each of the 24 coupled blue pairs on the returns,
and separately for both red signs, choose two ordinary samples
from this coupled pair with the generic row of each on all 30
probes. As in the [common-partner test](../alignment/common.md),
there is an ordinary witness receiving the chosen red sign from
both samples. There are 48 such witness rows. Only their labels
to the 30 probes are needed. These choices can be independent.

The variables give one diversity label per row and probe. Labels
±1 are red and ±2 mean < and >. Impose column and diagonal rules,
all ordered triangles and the triangles formed by each coupled
pair with a probe before or after. Use the mixed return rule for
every middle and each ordered or conditional target. An ordinary
witness may occur as the first sample in all these tests. Finally,
at each witness y compare each of the two ordinary samples against
y and a probe sampled last. The two prescribed red labels give
the two clauses at the end of the witness loop. All six queries
are unsatisfiable.
