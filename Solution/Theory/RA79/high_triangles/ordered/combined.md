# Every ordered 3-cycle hits all high supports in the absence of simultaneous high triangles

Fix one end and suppose that some high region has no red triangle. In particular if X,Y are jointly red high probes then no high probe hits both, and no high probe is hit by both. Indeed sample it before or after the joint pair to obtain the forbidden triangle. Ordered red entries imply joint red contacts.

Suppose high probes numbered 0,1,2 have ordered red entries from i to i+1 modulo 3. Then every high probe receives a red entry from exactly one of them. At most one follows from the preceding separation. Suppose some probe 6 receives none. Use the three-hitter theorem to choose three probes that together hit all high supports. Each hits at most one of 0,1,2, so label them 3,4,5 with i+3 hitting i. Rotate the cycle to have 3 hitting 6, and reverse the red signs if needed so the entry from 1 to 2 has sign 1. We do not require distinct probes.

The standard Python 3 checker is `combined.py`, first output `(None, 1) 25212 8`. Here hit(i,j) is an ordered red entry, edge(i,j,d) specifies its sign d. Add four high probes (i,d) for (1,2), (2,1), (6,1), (6,2). For every ordinary x choose a high probe in its signed d-neighbourhood. Sample x from i, then a point y of the chosen probe. The marginal of y is (i,d), jointly red with i. These choices can be made before any of the comparisons below.

Write tail(i,j,d) if for a generic x from i, the support of j contains an entire final segment of the signed d-neighbourhood of x. Then (i,d), when included, hits j. So does every ordered target of i of that sign, by the signed-tail criterion. If i misses j but some high k hits j and misses i, then some ordinary point p belongs to j and misses i. For generic x from i one has p<x and x misses j. The signed-tail lemma gives at least one sign for tail(i,j,d). This checks the first group of clauses. The second group implements separation on the jointly red pairs.

For the last group suppose i hits j with sign d, both miss k, and some a hits k missing i,j. Choose ordinary p in the support of k outside both i and j, and a return from k to p. Generic samples from i,j lie above p and miss k, so both see the middle by red. By cyclicity on the ordered edge their signs to the middle are 3−d and d respectively. By the return-sign rule both tail(i,k,3−d) and tail(j,k,d) hold. This is exactly the coordinated-return argument in the three-hitter proof. The checker uses all ordered edges, including edges involving the four extra probes. It verifies eight intermediate clauses by unit propagation under their negations, then checks for a conflict with no additional assumption.

## Every nonempty row hits exactly one whole colour

Give each high probe Q colour i if and only if the probe i−1 modulo 3 hits Q. This is a proper three-colouring of the joint red graph by separation and the first result. In particular the three cycle probes have their own indices as colours.

Let P be any high probe. Its ordered red entries to Q and to the cycle probe of Q's colour agree in being red or blue. This follows by separation when P and Q have the same colour. Otherwise rotate the cycle to give P colour 0, and let Q have colour k in {1,2}. In the remaining four checks, probes 3,4 denote P,Q. We already know that 0,1,2 hit all high probes, so use them as the three hitters. The extra probes use both signs at each of 1,3,4. Apply exactly the same rules, this time requiring the entries 3 to k and 3 to 4 to disagree in colour. The second number in the case is +1 to require the former red, or −1 to require the latter red. Each check reaches a conflict. The expected additional output is

    (1, -1) 25274 12
    (1, 1) 25274 5
    (2, -1) 25274 12
    (2, 1) 25274 6

Since P hits at most one of 0,1,2, its row therefore hits exactly one entire other colour or is empty.
