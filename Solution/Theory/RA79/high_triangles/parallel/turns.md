# Partners along two one-way crossings

A one-way crossing from A to B is a red ordered comparison
[A,B] between opposite-end probes, with [B,A] blue. Suppose
there are one-way crossings from A to B and from B to C.
Orient blue so B is high and reverse red if necessary so
[B,C] = +. A partner means a reciprocal mixed partner.

* If [A,B] = − then **B has a partner J with [J,B] = +**.
  If C has no partner one can take J with [B,J] = + as well.
* If [A,B] = + and C has no partner then **A has a partner J
  with [A,J] = − and [J,A] = +**.

These assertions do not assume that other reciprocal crossings
have equal signs. In particular there is no path of two ordered
crossings on three unpaired probes. Each crossing on such a
path would be one-way.

Suppose now that every reciprocal crossing has equal signs.
If an unpaired probe B both receives and sends ordered crossings,
all of them have the same sign and all its outgoing targets
have partners. Indeed every such incoming and outgoing combination
is a path as above. Thus every ordered crossing between unpaired
probes starts at a probe receiving no ordered crossing. These
conclusions apply in particular to the unpaired targets at
the [ordinary point](large.md) obtained under this assumption.

## Proof by finite tests

Use the [mixed sampling and witness rules](../alignment/crossing.md).
Run `python3 -B turns.py` here with standard Python. The tests
give the case, number of generated clauses and number of
intermediate clauses checked by
[reverse unit propagation](../matching/octahedron.py).

    0 134359 683
    1 115283 559
    2 108733 707

Use roots B,C,A of indices 0,1,2. Take returns on the ordered
crossings B to C and A to B, with middle indices 3 and 4.
Option 2i or 2i+1 takes a conditional opposite-end companion
in sign + or − at root i. Option 6+2i or 7+2i takes the same
choice at the companion of option i. Append each chosen companion
and the middle of its return in order of the options. Thus
index 6 is the middle at the negative companion of B in all
three cases.

Apply ordered label restrictions and triangles, coupled comparisons
with a further sample taken first or last, and the return-sign
rule for ordered and conditional targets. Case 1 also uses the
[overlap rule](../../CrossOverlap.lean) on probe rows. Each entry
(i,j,u,v) in the witness list prescribes an ordinary witness
receiving signs u and v from the ordinary endpoints of a coupled
blue side. The endpoints can first be chosen carrying all their
generic labels to the probes. The witness row can then be used
as a first sample. There are no comparisons between the witnesses.

Cases 0 and 1 take [A,B] = −. Case 0 denies the first existence
claim. Case 1 excludes partners of C and denies the stronger
claim for B. Case 2 takes [A,B] = +, excludes partners of C
and denies the specified opposite-sign partner of A. The
[certificate](turns.json.gz) yields a contradiction in each case.
