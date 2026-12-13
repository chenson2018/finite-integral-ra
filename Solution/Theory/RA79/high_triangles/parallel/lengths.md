# Long paths starting from a leaf

Use the [reduced crossing graph](../rectangle/blocks.md). It has no
induced path of eleven vertices starting at a leaf, and no induced path
of nine or ten vertices with both endpoints leaves.

In particular a [tree component](forest.md) other than a single
edge has longest path with at most eight vertices. The same
restriction holds after deleting the specified square vertices in
the component argument, since these deletions preserve the leaves
and give an induced subgraph.

## Proof

Select representative probes along the path, numbered from zero.
Exchange ends to put the starting leaf on the high side. By the
[leaf sign rule](../rectangle/leaves.md), reverse red if necessary
to get ordered signs + from 1 to 2 and 2 to 3, with − in reverse
order.

Use the same [sampling tests](paths.md#finite-verification)
as for induced paths. Include a separator for each successive
pair and conditional companions of both signs on the opposite
end at each initial probe. Include the mixed return of each
conditional pair. Enforce reciprocity on all mixed pairs and
separation on a conditional return when the ordered comparison
disagrees with the conditional sign. As before, use ordinary
witnesses receiving all pairs of red signs on specified blue
crossings and on the blue sides of the initial separators.

At a designated leaf x write y,z for the next two vertices
starting there. The order comparisons in both directions between
x and z must be blue by [independence](../rectangle/blocks.md)
since all partners of x are partners of z. Each conditional
companion of x is a partner by [reciprocity](../rectangle/reciprocity.md),
so belongs to the class of y. Require its mixed neighbourhood
on all sampled probes to be the same as that of y. Use these
tests at vertex zero and also at the other endpoint for the
nine- and ten-vertex cases.

### Extra tests for ten vertices

First fix the 59 initial probes. These are the ten roots, the
nine separators and the twenty conditional companions with their
twenty mixed return middles. Choose two distinct ordinary points
x,y in the generic row of vertex 4 to all these probes. This is
possible by finite intersection since the probe at vertex 4 is
nonprincipal.

Use [parallelPaths](../../Arrows.lean) to choose ordinary u,v with

    u → x → v,    u < y < v.

The chord from u to v must have label < or −. Check triangles
involving u or v, one of x,y and any **initial** probe. No generic
comparison of x,y to any later probe is assumed.

At u and v append four [targets](../../Returns.lean) each, in
the order high +, high −, low +, low −. Add conditional
companions of both signs at the last two targets of v, each with
its mixed return, as at the initial roots. Apply the ordered
triangle and return tests to the rows of u,v on every probe.
Also check the chord against every probe. The witnesses on blue
pairs described above can be chosen last with their endpoints
generic to all the probes.

### Verification

These demands are inconsistent. Run `python3 -B lengths.py` with
standard Python in this directory. The [checker](lengths.py)
replays the [proofs](lengths.json.gz) by
[reverse unit propagation](../matching/octahedron.py). Each line
gives path order, retained witness requests, generated clauses,
retained clauses and intermediate deductions.

    9 71 3052395 5513 4695
    10 61 6730429 6437 5712
    11 103 6187149 11460 9218
