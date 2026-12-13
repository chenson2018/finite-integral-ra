# Three reciprocal pairs force comparisons at the same end

Suppose we have high Hᵢ and low Lᵢ for i = 0,1,2. Each Hᵢ and Lᵢ
hit one another in both sampling orders. For i ≠ j both [Hᵢ,Lⱼ]
and [Lⱼ,Hᵢ] are blue. The brackets indicate sampling the first
probe before the second.

**Every pair has a same-end hit to or from another pair.** In
particular three reciprocal pairs cannot have all ordered comparisons
between distinct pairs blue.

Here is a directional refinement. Suppose for i = 1,2 both [Hᵢ,H₀]
and [Lᵢ,L₀] are blue. Then

    [Hᵢ,Lᵢ] = −[Lᵢ,Hᵢ]   for i = 1,2,
    [H₁,L₁] = −[H₂,L₂].

At least one of [H₀,Hᵢ], [L₀,Lᵢ] for i = 1,2 is red. No comparisons
between H₁,H₂ or between L₁,L₂ are assumed. In any larger family
with the same mixed comparisons, **at most two other pairs can
both miss a given pair at their respective ends**, since three
would repeat a sign.

## Proof

Use + and − for the two red directions, reversing red to make
[H₀,L₀] positive. Take a mixed return from H₀ to L₀ with middle W₀.
By hypothesis both endpoints of each other pair miss H₀ and L₀.
Each endpoint thus has a red mark at W₀, since a blue mark would
force a hit by the joint sides of the return. Sampling W₀ last
after the two endpoints in both orders forces opposite ordered
signs in each of these pairs.

Write dᵢ = [Hᵢ,Lᵢ]. Take a mixed return with middle Wᵢ for each
remaining pair. For every i, including 0, take a conditional low
companion at Hᵢ in sign −dᵢ and a conditional high companion at Lᵢ
in sign dᵢ. Include the two mixed returns from these contacts.
All columns have now been fixed.

For each i ≠ j choose ordinary samples h,l from Hᵢ,Lⱼ with a blue
comparison and the generic comparisons to **all** columns. This
is possible by ordered sampling and finite intersection. Use
the ordinary witness axiom to obtain both a path h → x → l and
a path l → y → h. These paths can be requested in either direction
because their endpoints are blue. For each column T, for example,

    x → h has sign −,   [h,T] = [Hᵢ,T],
    x → l has sign +,   [l,T] = [Lⱼ,T].

The two triangles restrict [x,T]. No identity between the edge
from x to h and the label [x,Hᵢ] is needed. The same argument
with signs reversed applies to y.

The finite checks below exclude d₁ = d₂ = + and d₁ = d₂ = −.
After exchanging indices 1,2 the only remaining case has d₁ = +,
d₂ = −. In that case the third check excludes the four additional
blue comparisons from pair 0 to the other pairs at the same end.
This proves both assertions since the distinguished pair was arbitrary.

## Verification

Run `python3 -B iso.py` in this directory. The [checker](iso.py)
regenerates the clauses and verifies the untrusted clause selections
and [proofs](iso.json.gz) by reverse unit propagation using
[aligned.py](aligned.py). The three counts give total clauses,
retained clauses and intermediate deductions.

    positive 132352 2545 1994
    negative 132352 959 554
    mixed 132356 1209 716

Hᵢ,Lᵢ,Wᵢ have indices 3i, 3i+1, 3i+2. Append each of the six
companions followed by its middle, in the order above. The twelve
ordinary witnesses give further rows only. Use the [sampling
rules](README.md) for the ordered triangles, the six joint companion
contacts and the two joint blue sides of every return. Apply the
return-sign rule to every return for ordered and conditional targets.
The only additional constraints on the ordinary witnesses are the
two triangles per column described above. In particular the test
uses neither a bound on the chromatic number nor a hypothesis on
other joint red contacts.
