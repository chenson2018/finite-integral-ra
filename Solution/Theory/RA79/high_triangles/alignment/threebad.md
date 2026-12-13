# At most three pairs can fail separation

Take any family of reciprocal pairs of high and low probes Hᵢ,Lᵢ.
Require [Hᵢ,Lⱼ] and [Lⱼ,Hᵢ] blue whenever i and j differ, where
[X,Y] samples X first. There are **no conditions on comparisons at
the same end**.

**Conclusion.** For all but at most three indices i, every mixed
return from Hᵢ to Lᵢ has middle W satisfying

    [Hᵢ,W] = <,    [Lᵢ,W] = >.

In particular, each of these pairs admits a rectangle of red pairs
on sets belonging to the two probes by
[`redRectangle`](../../UniformRed.lean).

## Proof

Suppose four pairs admit exceptions and retain only those pairs,
choosing one exceptional return per pair. Write Wᵢ for its middle.
The [equal-sign result](../parallel/README.md) shows that the red
signs at each pair are opposite. Write dᵢ = [Hᵢ,Lᵢ], so that
[Lᵢ,Hᵢ] = −dᵢ. After reversing red and permuting the pairs, the
list of signs consists of positive signs followed by zero, one or
two negative signs.

At each exceptional return one of the following holds.

    [Hᵢ,Wᵢ] = −dᵢ,    [Lᵢ,Wᵢ] = dᵢ.

Indeed, mark > at Hᵢ forces a diagonal hit by the joint blue side
of the return, and mark dᵢ forces Lᵢ to have mark < by the return-sign
rule and hence hit itself. The dual restrictions hold at Lᵢ. This
leaves just the indicated disjunction for an exception.

The three finite tests in [threebad.py](threebad.py) exclude all
three sign lists. They do not fix the joint signs at the chosen
returns. They also allow both endpoint marks to be red.

## Finite tests

Number Hᵢ,Lᵢ,Wᵢ as 2i, 2i+1, 8+i respectively, for i from 0 to 3.
Take a conditional low companion at each Hᵢ of sign −dᵢ and a
conditional high companion at each Lᵢ of sign dᵢ. Append each
companion and then its own return middle, in order of parent index.
This gives 28 columns and 12 returns.

Use the [sampling, witness and overlap rules](crossing.md).
Apply the ordered triangle constraints and the joint pair tests
on the conditional contacts and all blue sides of returns. Impose
the return-sign rule including conditional contacts, and apply
the overlap rule on every return. The 96 additional ordinary rows
are eligible as first samples. They arise as follows.

* On each blue side of each return take two ordinary witnesses, one
  sending + to both samples, the other sending − to both.
* For each of the twelve pairs Hᵢ,Lⱼ with i and j different, take
  four witnesses, sending any prescribed red signs to the respective
  samples. Use the ordered comparison [Hᵢ,Lⱼ], which is blue.

For each witness choose the two samples with all their generic
comparisons to the fixed columns, then take the witness and check
both triangles to each column sampled last. The tests never require
an ordinary witness to send the same signs to new samples of the two
endpoint probes. They impose no comparison between ordinary rows.

## Reproduction

Run `python3 -B threebad.py` in this directory with Python 3.10+
and python-sat. Alternatively run `python3 -B threebad.py --stdlib`
to use the slower [standard-library verifier](../matching/octahedron.py).
Both options require assertions enabled. The output lists the number
of negative signs, total generated clauses, clauses retained and
intermediate clauses checked by reverse unit propagation.

    0 1375184 22502 31383
    1 1375184 27572 44052
    2 1375184 27553 39358

The compressed JSON file contains untrusted clause indices and
deductions. The checker regenerates the formula and uses only
the indicated subset. The default check uses MiniSat's propagation
routine through PySAT. Each deduction must give a unit conflict
when negated before it is added. A final unit conflict without
assumptions is required.
