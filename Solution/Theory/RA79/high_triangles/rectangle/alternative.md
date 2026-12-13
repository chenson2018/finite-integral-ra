# Separated partners at the endpoint with a red mark

Let H high and L low be reciprocal but not separated. Take a
mixed return between them. By the [mark theorem](transfer.md),
after exchanging the ends and naming the signs suitably we have

    [H,L] = +,    [L,H] = −,    [H,W] = −,    [L,W] = >,

where W is the middle of this return.

**If either end requires at least four colours, every separated low
partner U of H satisfies**

    [H,U] = −,    [U,H] = +,    [L,U] = +,    [U,L] = −.

Thus H,L,U form a red triangle in every sampling order. If the high
end requires at least four colours then H has at least one such U
by the [red mark theorem](active.md).

Indeed suppose U is separated from H by V. Thus [H,V] = < and
[U,V] = >. These marks force both ordered comparisons between H and
U to be red. If [H,U] = −, we can take U as a negative conditional
low companion at H. The first conclusion of [transfer](transfer.md)
gives [L,U] = + and [U,L] = −. Sampling U,H,L forces [U,H] = +.

## The other sign

Suppose [H,U] = +. Take any negative conditional low companion N at
H, and any positive conditional high companion P at L. Take returns
H,S,N and P,T,L on these contacts. The following table gives
necessary ordered entries.

    [U,H] = −,    [U,L] = >,    [L,U] = >
    [H,N] = −,    [N,H] = +,    [L,N] = +,    [N,L] = −
    [H,P] = −,    [P,H] = +,    [L,P] = +,    [P,L] = −
    [P,U] = −,    [U,P] = +,    [N,P] = <,    [P,N] = >
    [H,S] = <,    [N,S] = >,    [P,T] = <,    [L,T] = >

Moreover we have the following rules.

* Each high G has [G,H] positive or blue. If blue, [G,P] is red.
* Each low J has [J,L] negative or blue. If blue, [J,N] is red.

Each end therefore admits a proper three-colouring of joint red
contacts. At the high end take the class sending + to H and split
the remaining probes by their sign to P. At the low end take the
class sending − to L and split the rest by sign to N. Each class is
independent by sampling the indicated column last. These rules give
proper three-colourings of ordinary regions at both ends, by the
[ultrafilter argument](active.md).

## Verification

Run `python3 -B alternative.py` with standard Python. The
[checker](alternative.py) rebuilds the clauses, restricts to the
indicated subset and verifies the [certificate](alternative.json.gz)
by [unit propagation](../matching/octahedron.py). The counts are
generated, retained and additional clauses.

    table 81077 804 400
    high 132848 1259 619
    low 69644 1032 441

Place H,L,W,U,V,N,S,P,T at indices 0 through 8. V may be any
nonprincipal separator of H,U. Sampling H,U,V with V last gives
the two joint blue sides of a mixed return, so the usual return
rules apply. Use the [sampling rules](../alignment/crossing.md)
with overlap on probe rows. Exclude any column separating H,L.

* The first test adds both companions at N and P, and denies the
  displayed table.
* The second test takes an arbitrary high G at 9 and adds both
  companions at G and P. It denies the rule at G.
* The third test takes an arbitrary low J at 9 and adds both
  companions at J. It denies the rule at J.

All additional companions are on the opposite end from their
parent and have their own return. Tuples (i,j,r,s) in `extra`
require an ordinary witness receiving signs or blue directions
r,s from generic samples at i,j. Except for (0,5,1,−2) these use
a joint blue side, as in the [active probe tests](active.md).
For (0,5,1,−2), sample H then N. Require h to send + to the
witness z and z < n. These requirements are compatible with
every diversity label between h and n. In all cases both samples
are taken with their generic labels to every fixed column.
