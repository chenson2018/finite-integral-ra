# Common neighbours of a mixed pair with converse signs

Take high H and low L with [H,L] positive and [L,H] negative.
A hit means a red comparison [P,Q] sampling P first. A common
neighbour is an end probe jointly red to H and jointly red to L,
allowing separate couplings with arbitrary signs.

**Every common neighbour is hit by H or by L.** In conjunction with
the [equal-sign result](../parallel/README.md), this holds for every
reciprocal crossing. The condition here does not require any uniform
rectangle.

Choose any mixed return H,W,L on a joint red comparison. Denote the
marks [H,W],[L,W] by the following letters, with < and > denoting
the blue directions.

| Code | [H,W] | [L,W] |
|---|---|---|
| A | < | > |
| B | < | + |
| C | − | > |
| D | − | + |

The other marks are impossible by the diagonal misses and the
return-sign rule. For example, a positive mark at H forces its
positive target L to have mark <, which requires a hit by L on itself.

For a common **high** neighbour T the following table gives necessary
conditions. It makes no claim that any listed row is realizable.

| [H,T] | [T,H] | [L,T] | [T,L] | Codes |
|---|---|---|---|---|
| − | + | + | − | ABCD |
| − | + | + | > | ABCD |
| − | + | < | − | AC |
| − | + | < | > | ABC |
| − | < | + | − | A |
| − | < | + | > | A |
| − | < | < | − | A |
| − | < | < | > | A |
| < | + | + | − | AB |
| < | < | + | − | AC |
| < | < | + | > | A |

For a low T interchange H and L, reverse blue and reverse red. In
particular if **either mark is red**, every common neighbour also
hits at least one of H,L. In cases B and D every high T hits H.
In cases C and D every low T hits L. In case D every T is hit by
both endpoints.

## Ordinary consequences

There are sets X in H and Y in L and a finite test F such that all
points high or low over F with red neighbours in both X and Y are
independent for red edges. Indeed, if a violating edge could be found
for every choice, take an ultrafilter limit over shrinking X,Y and
increasing F, including one neighbour in each set for each endpoint
of the violating edge. This gives two jointly red common neighbours.
If they are at the same end the [common-partner exclusion](common.md)
applies. At opposite ends the [square exclusion](../square/README.md)
applies.

If either mark is red, we can further require each point of this
independent set to hit H or L. In cases B and D we can require the
high points to hit H positively. In cases C and D we can require
the low points to hit L negatively. Apply the same limit argument
to a violating point, using that the label from an ordinary point
to a fixed probe tests membership in fixed ordinary sets.

If some X in H and Y in L have every arrow from X to Y positive,
all common neighbours have uniquely prescribed joint signs, positive
to H and negative to L. Indeed any point adjacent in red to one
member of each set has these signs by cyclicity. For a joint contact
to H with a different sign, the common neighbour would concentrate
on points with such an edge to X and thus no red edge to Y. This
contradicts the coupling to L. The other sign follows in the same
way. One can also start the ordinary independence argument inside
this rectangle, retaining these signs on all contacts from the
independent set to X and Y.

## Check of the table

Run `python3 -B covered.py` in this directory with the standard
library. The output gives the total number of clauses, the selected
subset and the additional clauses checked by reverse unit propagation.

    541953 851 296

The [checker](covered.py) uses the [sampling and witness
rules](crossing.md) only. It assumes neither the absence of reciprocal
crossings nor any of the path restrictions proved there. Give H,L,T
indices 0,1,2. Variables 1 and 2 select the signs of joint contacts
from L to T and from T to H respectively, with true selecting positive.
In `joint` the guard disables the clause when the sign is not selected.
Ordered labels start at variable 3.

Take middle columns 3 and 4 for the chosen return H,W,L and a return
on the selected joint contact between T and L. Take both signed
conditional companions of each original probe, with a mixed return
for each. Then use the second-generation options 8,10,11,14,17 with
the numbering in [crossing.md](crossing.md) for n = 3. For the first
eight returns apply the overlap rule and demand both ordinary common
signed red neighbours on each joint blue side.

Finally deny all combinations in the table. The entries in `profiles`
use the same order as the table. The verifier in [aligned.py](aligned.py)
checks the conflict using untrusted indices and clauses from the
compressed JSON file.
