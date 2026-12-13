# Five colours suffice on some high region

Choose either blue direction as <. For a finite test F, the high region
consists of points above or red to every member of F. In any nonempty
representation of 79₈₃, **a test of at most two points suffices** to
make the high region properly five-colourable on its red edges.
[Spread.lean](Spread.lean) proves this in `upperFive` for forward
blue, with a red edge as the test. The following argument uses a
return to a single ordinary point.

Fix an ordinary point p. By [extreme](Returns.lean), for each finite
test E choose a high point h over E red to p. By the witness rule take
a return h < w < p. Take an ultrafilter on these choices containing
the tests extending each prescribed finite set. Write H and W for the
marginals of h and w. Neither is principal, since testing any fixed x
excludes h = x and h < x, hence also w = x.

Write x < W if x < w generically and use the same convention for other
labels. The points red to any one marginal admit two colours, given by
their red signs to it. Indeed two points with the same sign would
violate cyclicity of red triangles if they were red to each other.

Partition the points into A where W < x, B where x < W, and D where
x is red to W.

* Every point of A is red to H. Otherwise testing x gives x < h, so
  x < h < w < x is a blue cycle. Thus A takes at most two colours.
* After testing p, every point of B in the high region is red to p.
  Otherwise p < x < w < p is a blue cycle. Thus this part of B also
  takes at most two colours.
* D takes at most two colours by its definition.

If A is independent, the test consisting of p suffices. Otherwise
choose a red edge a,b in A and test a,b. Every point x of B in
this region is red to both a and b. Indeed a < x would give the
blue cycle a < x < w < a, and likewise for b. Cyclicity with the
fixed red edge a,b forces all these points to see a by the same
red sign. They are therefore independent. In either case one of
the three parts needs only one colour, proving the bound.
