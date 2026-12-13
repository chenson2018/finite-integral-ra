# Missing one edge around an ambiguous pair

Let H,L be an [ambiguous pair](blocks.md), H high and L low.
Suppose K is a high partner of L and N a low partner of H,
but K,N are not partners. Then

    [H,N] = [L,K].

Both edges have constant red signs on rectangles belonging to
their probes. If [H,L] and [L,H] have the same sign, that is
also the common sign in the display.

## A consequence for partner sets

In fact the partner set of **every endpoint of an ambiguous pair
is inclusion-minimal** among partner sets at that end. We use
[reciprocity](reciprocity.md) throughout.

Suppose all partners of K are partners of H. Then K and H
have no joint red contact by [independence for comparable
partner sets](blocks.md).

Now if K misses any partner N of H, take a separator S for H,N.
Then [L,S] = > by inheritance at H,L. Since K misses both H and
N, the mark [K,S] is red. A conditional companion M of K in
this sign is a partner with [M,S] = <. Hence M hits L, so cannot
be a partner of H by independence at H,L. This contradiction
proves minimality.

In particular, under the hypotheses at the top, K has a partner
outside the partner set of H. Thus K,L have a constant sign by
the [difference of partner sets](blocks.md). Exchanging ends
gives the same statement for H,N.

## Verification of the signs

Normalize [H,L] = +. The [checker](corner.py) tests [L,H]
positive and negative, respectively. In the first case it denies
that [H,N] and [L,K] are both positive. In the second case it
denies that they agree.

The first seven columns are H,L,K,N,W,T,S numbered from zero.
Use separators W for H,L, T for K,L and S for H,N. Each gives
a mixed return on sampling the separator after the endpoints.
The zero sign in the two returns at T,S uses only the joint
blue sides. At W use the sign from sampling H before L.
Also require the joint negative comparison from H to L given
by ambiguity.

At each of H,L,K,N in order take positive and negative conditional
companions at the other end, each followed by its own return middle.
Use the [sampling rules](../parallel/turns.md) without overlap.
Every companion is a partner and every ordered crossing has a red
reverse comparison by reciprocity. Each witness entry (i,j,a,b)
samples a joint blue side i,j with its generic labels to all
columns. The ordinary witness receives signs a,b in that order.

Run `python3 -B corner.py` with the standard library and assertions
enabled. The checker rebuilds the clauses and verifies the
[certificate](corner.json) by [unit propagation](../matching/octahedron.py).
The counts are generated clauses, retained clauses and intermediate
deductions.

    True 158579 962 376
    False 148862 831 252
