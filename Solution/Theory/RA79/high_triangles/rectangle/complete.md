# Structure of one complete component

Consider a connected component of the [mixed incidence graph](reciprocity.md)
that is complete bipartite. Write C,D for its high and low sides,
respectively. Within either
side all comparisons are blue, including joint ones, by
[independence for equal neighbourhoods](blocks.md). Choose a
separator S at any edge of the component.

Every member of C has mark < at S and every member of D has
mark >. Indeed X in C cannot have mark > since it misses the
original high endpoint. If it has red mark d, take a conditional
low companion of X in sign d. The companion lies in D by
[reciprocity](reciprocity.md), and has mark < by the
[return-sign rule](../alignment/README.md). Thus it hits the
original low vertex, impossible. The argument for D is dual.
At its respective end each side is detected exactly by this mark,
since a probe with that mark must hit the opposite endpoint.

At a generic sample h of any H in C, low targets of both signs
exist in D. In fact generically **all** its low targets are in D.
Otherwise choose a low target outside D conditionally, fixing the
sign on a set belonging to H. Its marginal retains the failure of
the mark test at S. Yet the marginal is a partner of H and so
belongs to D, a contradiction. The dual conclusion holds at D.

No ordinary point x can hit both a member H of C and a member L
of D. Suppose it did. These two hits have opposite signs by the red
triangle law. The mark of x at S cannot be red, since the target
of that sign among H,L has its own end's blue mark, contrary to the
return-sign rule. If the mark is < then x hits every probe of D.
Take h generic in H with x to h red and both low signs available in
D. A low target in D of sign h to x forms a forbidden triangle
with h and x. The mark > is excluded dually.
