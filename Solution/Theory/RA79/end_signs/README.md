# Ordinary anchors or both signs on one column

Fix either end of a nonempty representation of 79₈₃. Write < for the blue direction towards this end, and → for one of the red directions. The following alternatives are inclusive.

1. Some high probe has infinitely many old points of **each** red sign.
2. For every m, two high probes with different unsigned supports agree in one red sign at m distinct ordinary points. In this alternative, when the list of unsigned supports is finite, one fixed pair agrees at infinitely many points.

In particular the second conclusion needs no hypothesis at the opposite end. When the first conclusion fails, the second supplies fixed ordinary anchors for arbitrary binary words. Given a finite exclusion E we may require the anchors and the distinguishing point outside E in the infinite-support case. With finitely many supports only the anchors are guaranteed to avoid E. The anchors may all give the same label to the distinguishing point, by starting with 4m anchors. All these choices are made before specifying any tests or the word.

The case elimination uses two programs outside Lean. It uses the lower bound on the number of independent sets needed to cover all but finitely many points, proved in [CofiniteFour.lean](../CofiniteFour.lean) as `noOffFinite`. The two alternatives leave open whether there are always arbitrarily many common neighbours at this end.

## Reproduction

Run with assertions enabled from this directory. The first program uses the CaDiCaL 1.9.5 interface of python-sat. The second uses only the Python standard library.

```sh
python3 -m venv /tmp/ra79-signs
/tmp/ra79-signs/bin/python -m pip install python-sat==1.9.dev27
/tmp/ra79-signs/bin/python arcs.py
python3 profiles.py
```

## Preliminaries

A red triangle has to be cyclic, a blue triangle transitive, and every mixed triangle is legal. Every legal triangle on a given pair has a witness. Write + for an arrow from the named point to the sample and − for an arrow in the other direction. A block is a set in which each member lacks at least one of the two red directions to the set. An independent set has no red edges. The red neighbours of a point form a block, since any internal red arrow must complete a cycle with the point. Each one-sign neighbourhood is independent, so it is linearly ordered by <.

A high sample over a finite set F is a point h with x<h or x red to h for every x in F. Low reverses <. At any point x each one-sign neighbourhood has arbitrarily high and arbitrarily low members. For high, find in that neighbourhood a blue successor to each tested point other than x by a mixed witness. Choose a still later member of the same ordered neighbourhood. Blue triangles give the claim, since a reverse blue edge would close a cycle. The reverse argument gives low.

A high probe is an ultrafilter on ordinary points containing the high sets for all finite tests. These requirements are closed under finite intersection. Thus any property realizable arbitrarily high lies in some high probe. These ultrafilters are nonprincipal, since testing a point excludes that point. A statement about a generic sample means it holds on a member of the ultrafilter. We may intersect any finite list of such conditions. The eventual labels from each fixed x are +, − or <. The unsigned support consists of those x with red label. It is a block by simultaneous testing of three points. Every point belongs to some high support, with each sign available.

Here is the finite-exception fact used repeatedly. For a block B and finite E, only finitely many x have a whole signed neighbourhood contained in B ∪ E. Indeed, two such x,y with the same confined sign d and identical labels to E must coincide. Otherwise choose u of sign d from x with y<u. Then u is in B since it cannot be in E. Choose v of sign d from y with the sign from u missing within B. This is legal since y<u. It must be in E, hence has sign d from x too. This contradicts its red contact with u. This proves the fact by pigeonhole. It also proves that two blocks cannot cover the base off any finite E. Each point in either block would be confined to the other up to E. The base is infinite by the extreme tests.

For any high probe take an associated return. Sample h generically, choose a low red neighbour l of h over an arbitrary finite test, and take a witness h<w<l. An ultrafilter on these triples may preserve the high marginal and require low extremality over every finite test, by the finite intersection property. The middle marginal is nonprincipal since h<w excludes each fixed w once h is tested over it. Define U, D, W by the eventual labels w<x, x<w, and red contact with w, respectively. These form a partition into blocks. In fact U is contained in the given high support A, by h<w<x and highness. D is contained in the low support by the dual argument. W is a red support. The cut forbids u<d for u in U and d in D. All three parts are infinite by the two-block obstruction.

**Control.** At a point x of W fix a red direction e missing into W. An e-neighbour of x above some member of U is in U, by the cut. Such a neighbour exists by a mixed witness. Every sufficiently high e-neighbour is later in that same signed order, so also lies in U. Dually every sufficiently low e-neighbour is in D. Both statements hold simultaneously for any finite list of walls missing that sign at x.

If there are infinitely many different unsigned supports, alternative 2 follows at once. Take m disjoint finite sets outside E, each impossible to cover by two blocks. These exist by the two-block fact and compactness of two-colourings, since a block condition is checked on triples. Every support meets every such set by its return. For m anchors use 2m sets and thin to an infinite subfamily agreeing on all their labels and the labels on E. The common red contacts contain m of one sign, and two supports still differ somewhere outside E.

## Finite support families

Suppose both alternatives fail. There are finitely many supports. Each is independent off a finite set, since its chosen representative has one red sign only finitely often. Two representatives with different unsigned supports can agree in one red sign at only finitely many points. Representatives of the *same* unsigned support have no such restriction.

Write ⊆* for inclusion up to a finite set. If A ⊆* B are high supports then B ⊆* A. More precisely, take the return of A. Since U ⊆* B and B is independent off finite exceptions, a regular member of B in D has a missing sign in D whose neighbours must all lie in W up to a fixed finite set. The finite-exception fact bounds these members. The same works for a member in W interchanging W and D. Thus B ⊆* U. Taking B=A first shows U equals A up to a finite set.

Collapse supports equal modulo finite and number the resulting classes. Fix one return per class, with parts U_i,D_i,W_i. Work outside a finite exceptional set, enlarging it whenever there are finitely many specified conditions. For each i, membership in its supports now means precisely membership in U_i and U_i is independent on the remaining points. The membership set T(x) is nonempty and has size at most two. Indeed, choose one representative per class. Three hits force two selected signs to agree. We also discard the finite fibres of T. The number n of classes is at least four by `noOffFinite`, since the U_i give an independent cover outside the exceptions.

Call i isolated if it occurs in no recurrent two-element membership set. Nonisolated classes have a well-defined eventual sign. To see this, take a class j with infinitely many points in common. Any representative of i has a constant red sign off a finite part of its support. This sign must be opposite that of a fixed representative of j. This argument needs no uniform finite exceptional set for all choices of representatives. Isolated classes may have either sign on different representatives.

Draw an arc k→T when some probe of class k samples the ordinary membership set T generically. Each k starts an arc. Each i is in a target by control at a point of W_i. A sample of class k misses U_k generically. Otherwise a fixed regular point of U_k would have to be red to a regular member of U_k. For j distinct from k the sample misses D_j generically. Otherwise every fixed member of U_j would be red to the sample by highness and the cut, giving U_j ⊆* U_k, contrary to the collapse.

For arcs k→T and j→Q with j in T, we have T ∩ Q empty. Sample the first, then the second. The second must be red to the first, which excludes any common independent class. More generally, whenever j and a occur together infinitely often, no arc from j targets a. Use a fixed ordinary point belonging to both, then sample the j probe.

For an arc k→T the sample lies in W_i for every i in R = {all classes} ∖ (T ∪ {k}). At such a sample x choose one missing sign per wall. For each of the two signs d actually chosen, take an arbitrarily high d-neighbour of x. By control the neighbour belongs to every U_i whose missing sign was d. Passing to a probe, its class j belongs to T since it hits x. Here x was chosen outside the finite exceptions for membership in every unsigned support. Thus one arc starting in T covers all the indices of that sign. This gives |R| ≤ 4 and n ≤ 7. If T={a}, a is isolated. Indeed it cannot overlap k infinitely by the arc k→T. It cannot overlap any i in R infinitely since there is an arc from a targeting i. Consequently every target is either a singleton of an isolated class or a pair of nonisolated classes of opposite signs.

## Checking the arcs

Choose one probe per arc. Its eventual sign is fixed for this calculation. At a generic sample choose fixed missing signs on the walls in R, by thinning in its ultrafilter. For arcs u=(k,T), v=(j,Q) with j in T, an index i outside T ∪ Q ∪ {k} is a wall at both samples. Sample u first, outside the finite exceptions for the chosen representatives. The sign of its contact to a later sample of v is the eventual sign of v. Thus the two missing signs at i are respectively the opposite of this sign and this sign.

`arcs.py` uses a Boolean per possible arc, a sign per selected arc and the wall signs just described. With p nonisolated classes the first m are positive and the remaining p−m negative. Reversing all red arrows allows m ≤ p−m. The clauses impose start and target coverage, disjointness on consecutive arcs, the two missing signs in a common wall and coverage of each set of equal missing signs by one arc out of T. The latter arc is required only as an unsigned incidence. Its chosen representative need not realize the particular sign at x. The solver blocks each full signed diagram after counting it, ignoring auxiliary choices.

The nonzero counts (n,p,m,count) are (4,2,1,2), (4,4,2,2), (5,4,2,4), (6,6,3,12). The targets in each survivor partition the classes into groups. The checker verifies the following forms.

* Two pairs. Each class targets the opposite pair.
* Three groups of size one or two. Order the groups as 0,1,2 with singletons first. A group a sends a positive arc to a−1 and a negative arc to a+1 modulo three. In a pair these come from its two respective members. A singleton starts both arcs.

The two-pair case is impossible. Choose the positive arc from each pair and test the two probes against the exceptions E. For regular samples in the opposite groups every common red neighbour belongs to E, since the two samples together belong to all four classes. Sample in the two orders with the same individual label lists to E. Each time the earlier sample sends a red arrow to the later one. A cyclic completer in E for the first order would violate cyclicity in the second order.

## Ordinary profiles for three groups

Use six coordinates, with positive origins 0,1,2 and negative origins 3,4,5. A singleton uses the identical return partition twice. An ordinary profile records in each coordinate 0 for U, ±1 for W, ±2 for D. The sign records a fixed missing direction in that part. Use just the profiles occurring infinitely often. Discard all finite fibres and all finite exceptional sets for the selected probes.

The zero coordinates are a single coordinate in a pair, both coordinates of one group, or two coordinates of different groups aiming at the same third group. Indeed if one of two co-occurring origins targets the other's group the earlier disjointness rule fails. Singleton duplicates have identical entries.

At a wall coordinate, the group of that coordinate must be a target of an arc from one of the zero coordinates, by control. Furthermore, each selected arc from a zero coordinate aiming elsewhere has generic samples in this very wall. Its eventual sign cannot be the recorded missing sign. The origin is different from the wall class because its point has a zero coordinate there in the origin's partition. These are the restrictions used by `profiles` in `profiles.py`.

For each ordered pair of profiles allow blue precisely unless a 0 faces a lower entry, and allow a red arrow unless the two share a 0 or the signs in a common wall or lower side fail the following rule. In a common nonupper part the code requires a negative source and a positive target. These are necessary tests only. Every two recurring profiles must allow at least one label. For each nonsingleton group and either order of its coordinates some recurring profile has a zero in the first and a nonzero in the second, by incomparability.

In every coordinate a missing sign at a recurring profile has contacts of that sign in **each** other part among recurring profiles. For U use both signs. Indeed if one such part had no eligible contact the entire signed neighbourhood would lie in the remaining block up to fixed finite exceptions, contradicting the finite-exception fact applied to infinitely many points. These contacts need not be simultaneous at one point.

The final local test takes two distinct points x,y of the same recurring profile agreeing on all labels to the finite exclusions. They are blue since they share an independent class. Choose

    y → u → x,   x → v → u,   u → w → y,
    y → r → v,   w → s → x.

The second and third paths use cyclic completions. The last two use blue pairs since y,v have common target u and x,w common predecessor u. Also r,x are blue by their common target v, and s,y by their common predecessor w. None of the new vertices is exceptional. At u this follows from the opposite signs. At v, equality of the labels would give y→v and a transitive triangle with u. At w it would give w→x and a transitive triangle with u. At r it would give x→r and a transitive triangle with v. At s it would give s→y and a transitive triangle with w. Thus all the profiles are recurring.

The function `local` requires a common possible u, and for each direction separately possible profiles for the corresponding completer and second splitter. Iterating deletion until stable gives

    0 singleton groups     1203 → 369 → 138 → 63 → 0
    1 singleton group      343 → 157 → 102 → 72 → 39 → 0
    2 singleton groups      95 → 55 → 49

## Two singleton groups

Choose a generic ordinary profile G_i for each of the six selected high probes. It must have zero entries at the destination group and cannot be lower at any class other than its origin. The checker tries 729 such lists. Each recurring profile p must see a later sample of i with sign sign(i) if its ith entry is zero, and by forward blue otherwise. This uses only the chosen finite list of representatives.

Some pairs of generic profiles require further recurring witnesses. Suppose the target of i differs from the group of j but the target of j is the group of i. Sample i then j to obtain a blue pair x<y. Sample j then i to obtain a red pair with sign sign(i) from y to x. In both orders require each sample's fixed list of labels to the finite exclusions. For the blue pair all four choices of signs from x,y towards a third point are legal. Only (sign(i),−sign(i)) is legal in the red pair. Thus each of the other three choices must be realized outside the finite exclusions in the blue pair. The function `crosses` requires these three profiles.

Finally consider recurring profiles q realizable arbitrarily low. For each recurring ordinary profile p, either q can be blue below p or the pair can be red, by taking a sufficiently low realization. For each sign d at p there is a low profile q with that signed contact from p and with lower membership in all the walls of p missing d. Fix a point of p and take sufficiently low signed neighbours, applying simultaneous control. One profile occurs arbitrarily low by finite pigeonhole over finite tests.

The final recursion keeps sets of possible ordinary and low profiles and sets already required to occur. It prunes by the local tests and low contact requirements. It first branches on an unsatisfied witness requirement from `crosses`, then on a missing low contact at a required profile. When adding an ordinary profile it restricts the low set to those compatible with that profile. When adding a low profile it restricts the ordinary set to those compatible with having that low profile. Each recursive call adds a required ordinary or low profile. All 5209 calls including the initial cases fail. This excludes the remaining shape.

## From the second alternative to words

Take an arbitrary sequence of choices of the two high probes. At each step sample the prescribed probe, testing all earlier samples, the anchors, a point distinguishing the supports and any additional finite set requested at that step. The same red sign to a common anchor forces blue between any two terms, and highness gives the increasing direction. The distinguishing point reads one letter in red and one in blue. Thus all finite tests and all infinite words work in the original network with the same old anchors. The usual finite-test ultrapower construction also works for arbitrary linear orders in an extension. No variable common neighbour is used in this conclusion.
