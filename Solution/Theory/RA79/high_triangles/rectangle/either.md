# At least one end has no silent probe

In every nonempty representation of 79₈₃, **every probe at one end
hits some probe at the other end** in the order starting at the first
probe. Consequently a finite list of opposite supports covers an
ordinary region at that end. If no finite list and finite test worked,
an ultrafilter extending the end tests and the complements of all
opposite supports would be a silent probe there.

Suppose H and L are silent high and low probes. Use the notation and
the [comparison table](dual.md) for their conditional companions
and returns. The proof uses only the companion conclusions and the
last two columns of the table. In particular it needs no assumption
about colourings.

Choose an ordinary x from H and then y from N₊. We have y < x by
silence. Take both points with their prescribed comparisons to all
ten original columns. Choose x generically enough that **every**
low target U with [x,U] = d red satisfies

    [U,H] = [U,L] = −d.

Indeed, if this failed for generic x, choose a violating target there.
Sampling from it after x produces a conditional companion whose
comparisons to the two fixed columns violate the companion conclusion.
This uses the finite partition by the two comparisons, so works for
either sign. Choose a low target of each sign at x. These are new
columns, with no requirement that the generic rows of x and y extend
to them.

The blue pair y < x has an ordinary common red predecessor z, so
x and y both send sign − to z. The three ordinary points with their
labels to the twelve columns yield a contradiction in each of the
three cases of the last two columns of the table.

## Verification

Run `python3 -B either.py` with standard Python and assertions enabled.
The [checker](either.py) uses the [sampling rules](../alignment/crossing.md)
and checks the [certificate](either.json) by unit propagation. The
entries give [H,T₊], [H,T₋], [L,W₊], [L,W₋], followed by counts of
generated clauses, retained clauses and intermediate deductions.

    >-+< 24582 129 100
    +><- 24582 170 132
    -+-+ 24582 240 140

Use the same numbering as in the comparison table for 0 through 9.
The two low targets of x are 10 and 11 in sign order +,−. Rows
12,13,14 are x,y,z. For the final three rows, sample the coupled blue
side L,T₊ or L,T₋ with prescribed comparisons to all twelve columns.
The witness in row 15 receives signs −,+ from L,T₊, and the witnesses
in rows 16,17 receive +,+ and +,− respectively from L,T₋. These are
separate samples, unrelated to x,y,z except through the fixed columns.
The routine `last` samples each column after a prescribed pair, and
`joint` also permits a row sample before the pair.
