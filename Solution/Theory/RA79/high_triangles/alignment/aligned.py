"""The four diversity labels and the triangle rule."""
from itertools import product

A = (1, -1, 2, -2)
R = (1, -1)

def legal(a, b, c):
    if abs(a) == abs(b) == abs(c) == 1:
        return a == b == -c
    if abs(a) == abs(b) == abs(c) == 2:
        return a != b or a == c
    return True

bad = [v for v in product(A, repeat=3) if not legal(*v)]
