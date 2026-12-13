# A joint red square between two red pairs is impossible

Use the notation and return-sign rule of [alignment](../alignment/README.md). Suppose two high and two low probes have pairwise joint red contacts. This only requires six independent couplings, with no compatibility assumptions. We allow repeated probes when the required contacts exist.

Name the high probes 0,1 and the low probes 2,3, in each case choosing the numbering so that a joint red arrow goes from the first to the second. For each high and low pair take a return on a chosen joint contact of arbitrary sign. Thus there is a coupling with samples h < w < l and a red edge between h and l. Use probes 4 through 7 for the middle marginals in the order (0,2), (0,3), (1,2), (1,3). Also take both signed conditional companions of each original probe at the opposite end, with their return middles. Consecutive pairs of indices from 8 through 23 give a companion and its middle. All these probes are nonprincipal.

The extra observation is that each blue side of a return supplies two ordinary witness tests. For the side between middle W and endpoint J, take ordinary samples u and v from their coupling such that the row of u on all 24 probes agrees with the ordered row of W and that of v agrees with the ordered row of J. Each row agreement is a finite intersection of generic conditions on one marginal, so both hold together. The edge between u and v is blue, even though their probes might have an ordered red comparison. For either red sign r there must be an ordinary z with both u and v seeing z at sign r. If K is any of our probes, the triangles on u,z,K and v,z,K must be legal, sampling K after the ordinary points. This imposes two tests on the same entry [z,K]. Use these demands for both sides of each of the first four returns, giving sixteen ordinary rows. No relation between different witnesses is needed.

The checker [square.py](square.py) builds a formula using comparisons from all 40 rows to the 24 probe columns. The first four Boolean variables record the positive signs of the chosen mixed contacts. The remaining variables encode comparison labels by the convention in alignment. Use the usual column restrictions, blue diagonals, ordered triangles, and triangles obtained by sampling before or after a joint pair. Ordinary points enter only as first samples. Apply the return-sign rule for ordered targets to all rows and for conditional companions to their parents. The final clauses are exactly the witness tests above.

Run `python3 -B square.py` with the Python standard library. The checker selects clauses by index from the regenerated formula and uses the unit propagation checker in alignment to verify the certificate [square.json](square.json). The output gives the formula size, selected clause count and number of intermediate deductions.

    210456 3226 2200

This contradiction excludes the four contacts across the ends whenever the pair at each end is jointly red.
