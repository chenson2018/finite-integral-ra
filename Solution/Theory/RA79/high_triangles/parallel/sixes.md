# Two paths on six vertices

Suppose the entire [reduced graph](nosquare.md) consists of two paths
on six vertices. Start both paths high and number them 0 through 5
and 6 through 11 in path order. Reverse red to make [2,1] positive.
We will get a contradiction in two stages.

## Ordered labels of representatives

Take one arbitrary probe in each class. The only possible ordered
labels within either component and from either component to the
other are as follows. The left block uses local indices in the
same component as the row, the right block uses local indices in
the other component. Juxtaposed signs are alternatives.

    <  +-  <  >  <  >       +   >   +  >  -   >
    +- >   -  +  <  +       <   ->  <  >  <   >
    <  +   <  -  <  >       +<  >   +  >  -   >
    <  >   +  >  -  >       <   +   <  -  <   ->
    -  >   -  +  <  +-      <   >   <  >  +<  >
    <  >   <  >  +- >       <   +   <  -  <   -

In particular both paths have the same internal signs. Normalizing
at [2,1] works independently of the representatives by the
[leaf sign rule](../rectangle/leaves.md). For the diagonal entries,
even two different probes of the same class have the indicated
blue comparison by [independence](../rectangle/blocks.md).

The finite test uses the [sampling rules](turns.md) without
overlap. Append ten separators to the twelve representatives, in
path order. Impose their two marks and use both joint blue sides.
Possible witnesses receive two red signs from a joint blue side
or a missing crossing. Use blue comparisons between comparable
classes at the same end.

From either end of either path denote the first four classes by
i,j,k,l. For the separators on j,k and k,l respectively impose
the following consequences of the
[degree-two leaf argument](../rectangle/leaves.md#a-leaf-attached-to-a-vertex-of-degree-two).

* At the separator on j,k the marks of i,j are the blue directions
  of their own ends.
* At the separator on k,l the mark of j is the blue direction of
  k's end. Indeed a red mark would give a partner of j hitting k,
  impossible since this partner belongs to i or k. The other blue
  direction is excluded by the conditional companion of i in the
  leaf sign proof.
* Writing d for [k,j], we have [j,k] = [k,l] = −d and
  [l,k] = [j,l] = d.
* No row can hit both i and j.

Finally deny the displayed table by requiring at least one entry
outside its indicated set. The first part of the checker verifies a
conflict proof for these clauses.

## Profiles with four marks

Record [ordinary profiles](short.md) on the twelve classes, requiring
both signs at both ends. Apply the missing-crossing test there.
For any two labels in different coordinates require that some
allowed ordered entry from the first class to the second makes a
legal triangle, and likewise in the other order. For each terminal
pair i,j exclude hits at both classes.

Keep the four fixed separators on j,k in the order starting at
vertices 0,5,6,11. Extend the profile of x by its four marks, each
a single label. At one such separator S, let b denote the blue
direction of the end containing i,k.

* Mark b forces x to hit every probe in j, by its mark −b.
* Mark −b forces x to hit every probe in i and the chosen probe in k.
* A red mark d forbids d targets in i,j,k. Indeed such a target
  would need the blue mark opposite to its own end by the
  [return-sign rule](../rectangle/repeated.md#signs-at-a-middle).
  In k this would force a red comparison to the chosen probe
  of k, impossible.

For a generic profile of class p require that each coordinate q
contains some label allowed at [p,q]. Sample p with any fixed probe
from q as a column to see this. For a comparable class or a missing
crossing the only label is blue. On a crossing only red labels occur,
and on an internal edge the sole sign is the one displayed. These
last restrictions hold for joint comparisons and thus for actual
targets chosen conditionally at a sample, as in [short.md](short.md).
Also impose the prescribed marks of i,j at their separator on j,k.

## Elimination

Use the compatibility and witness tests of [short.md](short.md),
with the four marks as additional singleton coordinates. When
requiring a comparison from x to some generic profile of a class
q for a given label d in that coordinate, there is an additional
restriction. If d is red, at each separator where x has mark d,
the generic profile must have the blue mark opposite to the end of
q. This follows by taking a probe of q realizing d at x and applying
the return-sign rule before sampling that probe.

Repeat the generic profile test until stable, then the witness
test, and repeat. Some class loses all candidates for its generic
profile. Thus this reduced graph is impossible.

Run `python3 -B sixes.py` here. The [checker](sixes.py) prints
the number of witness rows, generated clauses, retained clauses
and deductions in the [certificate](sixes.json.gz), followed by
the successive counts of ordinary profiles.

    43 286018 2711 1823
    8585 607 477 477 77
