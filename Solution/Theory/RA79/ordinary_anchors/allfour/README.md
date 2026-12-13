# A fixed ordinary anchor if either end has four unsigned columns

Assume a nonempty representation and suppose one end has at most four unsigned columns. Then there are a fixed pair of ordinary points z,p, a blue direction b and red signs d,a such that for every finite test F one finds an infinite chain x₀,y₀,x₁,y₁,… extreme over F in direction b with labels d,b,d,b,… from z and label a from every chain member to p. In particular p works simultaneously for all prefixes and all tests.

This is a variant of the unsigned alternation argument for a later probe. The distinction is that only ordinary points are allowed as later probes for witnessing a collision. Accordingly **there is no injection constraint on entries at a nonprincipal probe**. Reverse blue if necessary so the high end has at most four classes.

## Columns and rows

Write 1,2 for the two red signs and 3,4 for the two blue directions. The triangle rule T(c,b,a) checks labels c from x to y, b from y to z, a from x to z. On red it requires c=b≠a, on blue it requires c≠b or c=a, and mixed triangles always pass. Every diversity edge c has all legal requests a,b for the two legs to a witness.

Use nonprincipal ultrafilters on the ordinary points as probes. The high ones concentrate on points high over every fixed finite test, the low ones on low points. For a probe P and ordinary x let C_P(x) be the eventual label from x to a member of P. Its unsigned column is the red support of this function. At a high probe every blue entry is 3, at a low probe every blue entry is 4. By extreme availability in each signed red neighbourhood, both signs occur at each x among the high probes and also among the low probes.

Assume the conclusion fails. At an ordinary point p, two probes at the same end seeing p with the same red sign must have identical unsigned columns. Indeed if z distinguishes their unsigned columns, sample the red-at-z probe and the blue-at-z probe alternately. At every step impose the labels at p,z and the extreme tests over F and the earlier points. The common sign at p gives blue comparability, and the tests force the direction. This gives the claimed sequence with p fixed once and for all.

Thus at either end each ordinary point hits a unique unsigned class with each red sign. Choose one representative per unsigned class. For a given point its row has either two red entries of opposite signs, or a singleton entry where either sign can be obtained by changing the representative. The labels on the two-entry rows cannot change. On a red arrow x→y every common red position has signs 2,1 respectively for every choice of representatives, by the triangle rule. Thus no such overlap is possible if either row is a singleton. Colouring each point by its class for sign 1 is proper. The no-three-colouring theorem forces at least four classes at each end, hence exactly four at the high end.

## One high matrix and one low extension

The verifier follows the one-sided and paired checks for unsigned alternation, with the modifications below. An ordinary profile is the vector of its labels to a fixed list of probes. Each probe i concentrates on an ordinary profile Gᵢ. For every occurring profile x the edge of label x[i] from x to Gᵢ must occur, since any fixed point of profile x can be tested in a later sample of i. For every edge of label c from x to y the triangles T(c,y[j],x[j]) must hold, by sampling j last. Generic profiles have forward blue self-edges because they occur infinitely often and all their points share a signed red neighbour on every fixed finite test by sampling some column where the profile is red.

* `diag` enumerates the four generic rows on four high columns, one or two red entries in each row, diagonal blue, imposing the red triangle and singleton overlap rules on the required generic edges. Blue is 0 here. It takes one representative per orbit under permutation and simultaneous red reversal. There are 6,444 labelled matrices and 156 orbits. Equal red signs in a column are permitted.
* `one.cpp` enumerates the possible ordinary profiles on these columns, then adds one low probe at a time, then a return middle. It iterates deletion of profiles missing required edges to generic rows or any incident label, and edges lacking a required witness in the current table. A singleton at i must admit its other sign to some profile blue at i, since an alternative representative has blue self-label and the same unsigned column. The alternative's generic profile on the original columns can differ from Gᵢ. The check on this extra row imposes no injection constraints.
* A simultaneous mixed contact is a coupled pair h,l of high and low marginals with red label d. Choosing a return h<w<l gives a nonprincipal middle marginal W. A fixed w is impossible since h can be tested over w. At any ordinary point with two red labels to h,l these must be d,3−d respectively. A label 3 to W forces red to l, and 4 forces red to h by the blue triangle rule. These rules also hold for each generic profile. Try the generic labels to W and enrich every ordinary profile with its possible labels to W. In the stronger pass try a generic row for W too and impose the simultaneous edges of the return at the three generic rows. `anchorAC` further conditions on a fixed ordinary point by labelling other profiles with an extra coordinate to it and treating the point itself separately. The same triangle, generic and edge checks apply. This optional refinement is omitted for oversized tables.
* Every red contact supplied by either independent sampling order is mandatory. For each contact take the union of projected surviving edges across its possible returns and intersect these unions, repeating after any shrinkage. Try other candidate contacts independently. For each high probe i and each sign d, choose for every h a low probe Mₕ seeing h with sign d. Its generic high profile q is constant for almost every h in i. Thus an ordinary point having profile Gᵢ sees a low probe of profile q with sign d. Sampling h from i then l from Mₕ provides a simultaneous contact with a low marginal of the same generic high profile q. Both tests for one q are required. Intersect projected high edges over the separate requirements for each i,d.

Every actual profile and edge survives these tests inductively. The four high representatives are arbitrary and the low extension is tested one probe at a time. In particular no bound on the number of low classes is used here.

## Restrictions from the one-sided calculation

Choose one representative per low class. Write I[j] for the high classes hit by generic low row j. A high class i belongs to I[j] exactly when the low ultrafilter j concentrates on its unsigned support. Thus changing high representatives leaves I unchanged. Write N[i] for the low indices j with i in I[j], and J[i] for the subset with I[j] = {i}.

The function `structure` checks three conclusions on the one-sided output. Its a,b record high generic hits at the added low column and the added low generic row on the high columns, respectively. The digit 3 in this part of Python denotes the unique blue sign of a column.

* A generic high row i can hit only low classes in N[i]. This holds for every representative of i by reapplying the calculation. Since every row has a low hit, all N[i] are nonempty.
* For j in N[i], the supports of high i and low j are disjoint. This is checked on every surviving ordinary profile in the extension.
* For each surviving high matrix the possible two-element I[j] are pairwise disjoint as sets, after duplicates are removed. If two distinct doubles are available, no extension with a double has any high row hitting its low column.

All three conclusions are invariant under permutation and red reversal. The 39 normalized surviving high matrices split as 29 with no double available, nine with one, and one with two.

## Return marks

For every j in N[i] use the contact obtained by sampling low j first, then high i. Write C for the label to its chosen return middle W. Mark 3 forces a hit at low j, mark 4 a hit at high i. Both blue marks occur, since otherwise two blocks would cover the base. Here a block has no directed red path of length two, for example any red support of a probe. We use the two-block obstruction for the representation.

If a point x hits both high i and W, its two signs are opposite. This holds for every representative of the same unsigned high class. Indeed, suppose both signs are 1, reversing red if needed. Every red successor z of x must miss high i and W by cyclicity, hence has mark 3 and hits low j. Every point y blue to x must miss low j. Otherwise choose successors z,z' of x with z→y→z' by the two legal requests on the blue pair. This gives a red path inside the low support. So y cannot have mark 3. Nor can y have mark 4, since we can choose a successor z of x with y<z, which with mark 3 at z forces mark 3 at y. Thus all points blue to x have red marks. Take one such point y and choose p→y→q with both p,q blue to x, again by two legal requests. This contradicts the block property of W. The same argument with blue reversed works for low j.

Consequently a point hitting only i on the high side misses W, since either sign to i is available. **For the contacts used here the two endpoint supports are disjoint**, so it also misses low j and has mark 4. Dually a point hitting only j on the low side has mark 3. The disjointness matters when deducing the specific blue direction.

If low generic row t has mark 4, every ordinary point x of mark 3 hits low class t. Otherwise a sufficiently late sample y of t has y<x and therefore mark 3. Thus a mark 3 point hits all of J[i] together with j, at most two positions in total. The same hit requirement holds at a generic row by applying it on ordinary points.

## The complete list of mixed supports

Fix i and use one return column for each j in N[i]. Restrict attention first to any finite list of those columns and the corresponding generic low rows. Each such row hits high i, so has no mark 3. Each column has at most two marks 4 because all those low classes are hit at any mark 3 point.

Each row has at most two red marks. Indeed take two ordinary points x,y of that low probe agreeing on the marks and their sign at high i. They are blue. A splitter y→u→x misses high i and every middle with a red mark on the row, by cyclicity. For such a column j the splitter has mark 3 so hits low j. Counting the entries gives |N[i]|≤4. This proves finiteness at the low end too.

The possible doubles form a matching on four high indices, so partition the indices into pairs respecting this matching. Within a pair i,h record a triple (a,b,d) counting low rows hitting i only, h only, or both. Order i,h so a≤b.

* When d=0 the possibilities are (1,1,0), (1,2,0), (2,2,0), by nonemptiness and the mark 3 bound.
* When d>0 the mark 3 bound on a shared column forces a,b≤1. With no singleton rows the possibilities are (0,0,d) for 1≤d≤4.
* Suppose b=1, with lone singleton row s at h. If k,t are distinct shared rows, the return for h,k has mark 4 at s. Hence at t it must be red, since mark 4 would force every mark 3 point to hit k,s,t. The splitter for t therefore hits both k,s. This rules out d≥3 by varying k. We use the same two ordinary points and the same splitter for all these finitely many returns at both high indices. If a=1 it also rules out d≥2 by applying the same argument at i with its own singleton.
* If a=0, b=1 and d=1, the generic high row i must hit the sole shared low k and no other low. It therefore has mark 3 at the return for h,k, forcing a hit at s, impossible. The remaining possibilities with singletons and shared rows are (0,1,2) and (1,1,1).

If both pairs have shared rows, the final conclusion of `structure` forces every high row to hit a singleton low row. Thus both triples must be (1,1,1). These constraints give at most eight low classes. With at least one shared row, place a pair having such a row first. Excluding totals below four, the resulting list has 18 patterns. The driver `with_double` orders the shared low rows of each pair by their two possible sign orientations, giving 59 cases.

The first pass excludes this entire list. It follows that **for every choice of representatives** each I[j] has size one. Now the four sets N[i] partition the low indices into fibers of size one or two. Every representative of high i hits its whole fiber. Indeed it hits some j in N[i], and a sole hit at j would force mark 3 at that contact, hence hits at all of J[i] = N[i]. Moreover, changing the representative of low j preserves its singleton I[j], since the hit at j by high i is unsigned and so persists. For any return of i,j a mark 3 forces a hit at the whole fiber. In particular an ordinary singleton low hit cannot lie in a two-element fiber.

For the second pass `only_singletons` fixes one of the 39 high matrices. The only choice is which of the four high indices have fibers of size two. Order each such pair of low classes by their two signs at the corresponding high generic row. The 39 × 16 choices include all four through eight class cases.

## Checking the two lists

The two passes use the same saturation test in `extensions.cpp`. In the **first** pass L is the number of low classes and H=4. For the **second** pass reverse blue, so L=4 and H is the original number of low classes. In the following description low and high refer to these working directions. The array M[i] contains the low rows hitting high i, and J[i] the subset hitting only i. In the second pass M[i] is a singleton, and two high classes with the same M[i] form one of the original fibers.

The first L profile entries give the low labels. The next H give the high labels, recording a singleton high hit as 1 regardless of sign. This loses no information required for testing ordinary red edges, since an overlap involving a singleton forbids a red edge. No ordinary profile may hit both endpoints of a tested contact. In the second pass, a singleton high hit must be in a one-element fiber.

* In the first pass only the high entries of the generic low rows are fixed. In the second pass all their entries are known with the singleton convention above. The mask `possible[j]` allows profiles for the chosen low representative j. It must miss its own position. Every ordinary profile x must have an edge of label x[j] to some such profile. At a singleton low hit the opposite sign must be available to a possibly different representative, whose profile also misses j. When the generic low rows are fixed, their blue self-edges are required.
* The mask `opt[i]` allows generic profiles of all representatives of high class i. Each misses i and can hit only low classes in M[i]. A single such hit must contain all of J[i]. In the first pass these are the restrictions proved above using `structure` and mark 3. In the second pass they follow from stability of the singleton I[j] under changing representatives, established after the first pass. When the generic low rows are fixed, every candidate must also admit the required edge from each of them, allowing either sign at a singleton high hit.
* Each ordinary profile must admit the indicated edge to some member of each `opt[i]`. At a singleton high hit both signs must be available, possibly to different members. The test deletes unsupported profiles and edges lacking witnesses for any legal request until stable. It also checks that each pair of distinct same-end classes is distinguished on some surviving profile.
* For every contact i,k with k in M[i], `extend` adds a mark coordinate to ordinary profiles. The function `domain` enforces the sign and singleton rules and requires all low positions forced by a mark 3. In the second pass mark 4 requires every high position in the corresponding fiber, by the mark 3 rule in the original directions. The second pass also enumerates the mark at each fixed generic low row, requiring all its triangles and the additional positions forced by those marks. The first pass leaves these marks free.
* Saturate again and project the surviving edges to the original positions. Take the union over choices of return marks, then intersect with the current table. Actual edges survive because one actual return works for every ordinary point. The test repeats for at most four passes through the contacts.
* If a case with fixed generic rows survives, choose one representative of working high 0. Try each possible original profile p for it, repeating the checks with the additional requirement that each ordinary profile admit the indicated edge to a generic profile of this representative projecting to p. Either sign is allowed at a singleton high hit. The actual representative supplies one such p throughout all the tests.

## Reproduction

Run with Python 3, GNU C++17 and assertions enabled. The optional argument sets the worker count.

```sh
python3 -u verify.py 4
```

The histogram uses 2r for failure of ordinary saturation in round r, starting at zero, and 2r+1 for failure on the corresponding returns. Code 8 denotes exclusion after the additional branching and 9 would mean survival, causing an assertion failure.

The paired calculation was run using the 39 matrices from the one-sided stage. The first pass rejected 26 cases on the first round of returns and 33 on the second. The second pass rejected 603 on the first round and 20 on the second. The remaining four-by-four case required branching over 18 profiles, all rejected. Counts by failure stage may depend on the chosen orbit representatives and contact order.

Thus the failure of fixed ordinary anchoring requires at least five unsigned classes at **each** end.
