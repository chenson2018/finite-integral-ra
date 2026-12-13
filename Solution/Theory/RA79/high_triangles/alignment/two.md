# Two reciprocal pairs and their mixed returns

Let H₀,H₁ be high and L₀,L₁ low. A hit means that the ordered
comparison [X,Y], sampling X first, is red. Assume Hᵢ,Lᵢ hit each
other in both orders and that every ordered comparison between the
two pairs is blue, including comparisons at the same end.

Then there are signs d₀,d₁ with [Hᵢ,Lᵢ] = dᵢ and [Lᵢ,Hᵢ] = −dᵢ.
For any mixed returns from Hᵢ to Lᵢ with middles Wᵢ the following
hold.

* If d₀ = d₁, then [Hᵢ,Wᵢ] = < and [Lᵢ,Wᵢ] = > for both indices.
* If d₀ ≠ d₁, at least one of these equalities holds for each i.

In particular, in the equal case each pair admits a rectangle of
red pairs on sets belonging to the respective probes, by
[`redRectangle`](../../UniformRed.lean). The two red signs are not
distinguished in that rectangle assertion.

## Proof and weaker hypotheses

Both endpoints of one pair have red marks at the other middle,
since a blue mark would force a hit on an endpoint of that return.
Sampling the middle after the two endpoints in both orders gives
the sign relation.

We prove the following local forms using two finite tests. These
start with reciprocal ordered signs dᵢ,−dᵢ as above. Reverse red so
d₀ is +. Neither test imposes the sign of the joint coupling which
gave the chosen return. A blue coupling is a joint comparison in
either blue direction and may come from either ordered comparison.

* For d₁ = + the conclusion [H₀,W₀] = < follows if
  [L₀,H₁], [L₀,L₁], [H₁,H₀], [L₁,L₀] are blue and there is
  a blue coupling of H₀,L₁.
* For d₁ = − the conclusion [H₀,W₀] = < or [L₀,W₀] = > follows
  if [H₀,H₁], [L₀,L₁], [H₁,H₀], [H₁,L₀], [L₁,H₀], [L₁,L₀]
  are blue.

In the first test it suffices to exclude [H₀,W₀] = −. The mark >
would require H₀ to hit itself by the blue side of the return.
The mark + would force [L₀,W₀] = < by the return-sign rule, and
hence L₀ would hit itself. Dually only > and + are possible at L₀.
The second test therefore excludes marks −,+ together.

The assertions under the full hypotheses follow by exchanging
indices and by reversing blue and red together to exchange the ends.

## Verification

Run `python3 -B two.py` with standard Python and assertions enabled.
The counts give the numbers of generated clauses, retained clauses
and intermediate clauses checked by reverse unit propagation.

    equal 56927 1166 516
    opposite 45386 404 164

The [checker](two.py) uses [aligned.py](aligned.py) to verify the
untrusted selection and deductions from the compressed JSON file.
It uses the [sampling and witness rules](crossing.md) with H₀,L₀,H₁,L₁
numbered 0 through 3, and W₀,W₁ numbered 4 and 5. For option u take
a conditional companion at the opposite end of root ⌊u/2⌋, in sign +
from that root for u even and − for u odd. Append the companion and
a middle for its return. The equal test takes options 1,2,5,6 and
the opposite test takes options 1,2,4,7.

Impose the column restrictions, ordered triangle rules and the
joint tests for all conditional contacts and both blue sides of
every return. Apply the return-sign and overlap rules on every
return, allowing ordinary witness rows as first samples.

An entry (x,y,r,s) in `extra` uses a blue pair with marginals
x,y sampled with their generic comparisons to all columns. Choose
an ordinary z **sending** r to the first sample and s to the second,
possible for every choice of red signs. Check both resulting
triangles at each column sampled last. Neither sign is assumed to be
the comparison of z to an independently sampled endpoint. The pairs
(0,4) and (1,4) are the joint blue sides of the first return. The
equal test also uses the stipulated blue coupling (0,3) and the
blue ordered comparison (1,2). There are no constraints between
two ordinary witnesses.
