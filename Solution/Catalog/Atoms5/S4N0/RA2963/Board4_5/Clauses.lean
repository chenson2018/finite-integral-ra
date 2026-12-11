/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 4_5 of $2963_{3013}$

The board of the chart 5 of the far graphs on 4 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db4_5.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 4_5. -/
def board4_5 : Board :=
  ⟨24,
    (words [0x631a108410842101, 0x28318c6318c6318c, 0xbdef7ad6b5844208, 0x448f7bdef7bdef7,
        0xf7bdef7ad6b58841, 0x208888f7bdef7bde, 0xdef7bdef7ad6b588, 0x84111088f7bdef7b,
        0x7bdef7bdef7ad6b5, 0xb582221048f7bdef, 0xef7bdef7bdef7ad6, 0x8106d6b5ad0f7bd,
        0x822105ef7bc8421, 0x791208ad6b5ad011, 0x2105ef7bc84211ef, 0x221041922d6b5ad0,
        0xd0f7bc84211ef7bc, 0x4420822422d6b5a, 0x7bc64211ef7bc221, 0xfffe410444f23def,
        0xef7bc6ffffffffff, 0xfffffe208884f23d, 0x3def7bc6ffffffff, 0xfffffffe111082f2,
        0x47bdef7bc6ffffff, 0xffffe42083fffc5e, 0x9e47bdef7bc6ffff, 0xffffffe41045fffc,
        0xfc9e47bdef7bc6ff, 0xffffffffe20889ff, 0xfffc5e47bdef7bc6, 0xc6ffffffffe11109,
        0xffffffc8f0bdef7b, 0x7bc6fffe42083fff, 0xffffffffc8f13def, 0xef7bc6fffe41045f,
        0x9fffffffffc8f13d, 0xbdef7bc6fffe2088, 0x109fffffffffc8f0, 0x113def7bc6fffe11,
        0xfffffffffffffd1e, 0x1e213def7bc62083, 0x45fffffffffffffd, 0xfd1e20bdef7bc610,
        0x889ffffffffffff]),
    (words [0x0, 0x3e00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1f00000000, 0x0,
        0x1e2000000, 0x0, 0x1e004000, 0x0, 0xe000c0])⟩

/-- The clauses of the refutation of the board 4_5. -/
def db4_5 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2963
