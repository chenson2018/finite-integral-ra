# A local bound of two pairs

Take any collection of reciprocal pairs H,L for which every
comparison of two high members is blue, and likewise for the low
members. In a reciprocal pair the ordered entries [H,L] and [L,H]
are both red, possibly with the same sign. As usual the left probe
is sampled first.

**Two pairs suffice.** Choose a pair, then as long as possible
another pair H,L for which every earlier choice G,J satisfies

    [H,J] and [L,G] both blue.

There cannot be a third choice. Thus for each H,L in the collection,
H hits a low choice or L hits a high choice. The same bound holds
with the comparisons reversed, by reversing the index order of a
putative triple. Choosing the pairs separately for each ordered pair
of colours gives a bound of 60 in general. The [four-pair argument](fifteen.md)
instead gives 15 overall, with just one end coloured.

## Three-pair calculation

Suppose three pairs exist in the indicated order, numbered 0,1,2.
Take a mixed return at each pair. Reverse red so [H₀,L₀] is positive.
The [checker](residual_cover.py) rules out the four possible lists
of signs from Hᵢ to Lᵢ, leaving all reverse signs free.

Use the numbering, conditional companion options, sampling rules
and ordinary witness conventions from [the separated case](staircase.md).
Here the returns need no separating marks. Require both mixed
comparisons from each later pair to each earlier pair blue. Every
unmatched high and low member can thus be sampled together on a
blue edge, using the later index first. Apply the overlap rule
on all probe rows in every case.

| Signs | Options | Witnesses |
|---|---|---|
| +,−,+ | 1,2,4,7,9,10 | (6,1,−,+) |
| +,−,− | 4,7,8,11 | (6,4,+,−) |
| +,+,− | 5,6,8,11 | (3,1,−,+) |
| +,+,+ | 1,2,5,6,9,10 | (3i,3j+1,−,+) for all i ≠ j |

Run `python3 -B residual_cover.py` with standard Python to replay
the [certificate](residual_cover.json.gz). The output lists the
numbers of generated clauses, retained clauses and deductions
verified by reverse unit propagation.

    alternating 135267 1033 526
    early 71815 1098 667
    late 71815 977 567
    constant 155592 2453 1974
