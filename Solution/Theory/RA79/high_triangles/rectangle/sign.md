# The sign forced by one missed companion

Suppose a high H misses a conditional low companion N₊ in sign +.
**For every conditional low companion N₋ in sign −, the ordered
comparison [H,N₋] is −.** Both ends and both sign conventions are
arbitrary. Equivalently, if some companion in sign d receives the
opposite ordered sign, all companions in sign −d are hit.

Use the [hit theorem and sampling construction](hit.md). That theorem
already gives a hit at N₋. Suppose for a contradiction [H,N₋] = +.
Use the following eleven initial probes, numbered from zero.

    H  N₊  W₊  N₋  W₋  K₊  T₊  K₋  T₋  J  S

Here W₊,W₋ are the usual return middles at H. Take conditional
high companions K₊,K₋ of N₊ with middles T₊,T₋ in positive and
negative sign order. Take a negative high companion J of N₋
with middle S. By the hit theorem N₊ hits at least one of K₊,K₋.

At an ordinary sample x from H append the actual low targets and
middle probes U₊,V₊,U₋,V₋ giving the choices N₊,W₊,N₋,W₋.
Each of these probes and x has its marginal row on the eleven
initial columns. This is precisely the first marginal construction
in the hit theorem.

Since [x,N₋] = +, choose an ordinary y from N₋ with its generic
row on all fifteen columns and with x sending + to y. Take a red
triangle by choosing a witness receiving − from x and + from y.
Also sample the coupled blue side N₊,W₊ and take a witness receiving
+,−. On the coupled blue side N₋,S take witnesses receiving +,+ and
+,− respectively. All four ordinary witnesses are tested separately
against the fifteen fixed columns.

The [checker](sign.py) uses the same rules as the hit theorem with
x at row 15 and the four witnesses in order at 16 through 19. It uses
the N₋ row for y. Run `python3 -B sign.py` with standard Python and
assertions enabled to check the [certificate](sign.json) by unit
propagation. The output gives generated clauses, retained clauses
and additional deductions.

    41432 394 199
