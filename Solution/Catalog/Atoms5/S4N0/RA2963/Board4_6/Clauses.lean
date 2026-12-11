/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 4_6 of $2963_{3013}$

The board of the chart 6 of the far graphs on 4 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db4_6.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 4_6. -/
def board4_6 : Board :=
  ⟨22,
    (words [0x631a108410842101, 0x820a0c6318c6318c, 0xbdef7bdeb5ad6110, 0x588410448f7bdef7,
        0xf7bdef7bdef7ad6b, 0xeb5ad620822223de, 0x88f7bdef7bdef7bd, 0xbdef7ad6b5841110,
        0x8884123def7bdef7, 0xf7bdef7bdeb5ad60, 0x8106d6b5ad0f7bde, 0x4420884f7bc84210,
        0xbde42022b5ad6b40, 0x5ad0210442090847, 0x1108221041422d6b, 0x8b5ad6b43def2108,
        0x1ef7884110820890, 0x444f23def7bc6421, 0x1bffffffffffe410, 0xf8822213c8f7bdef,
        0xef7bc6ffffffffff, 0xfffffe111082f23d, 0x11ef7bdef1bfffff, 0xffffffc820ffff11,
        0xffc8447bdef7bc6f, 0xef1bfffffff1045f, 0x2227fff2091ef7bd, 0x3def7bc6fffffffc,
        0x9041ffffffffc811, 0xf2084f7bdef1bfff, 0x6fffe208bfffffff, 0xfffffc820bdef7bc,
        0xbdef1bfff8444fff, 0xfffffffff47844f7, 0x213def7bc62083ff, 0x117ffffffffffd1e,
        0xff47882f7bdef184, 0x889fffffffff]),
    (words [0x0, 0xf8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7c0000000, 0x0, 0xe3000,
        0x300000000000000, 0x1c, 0x3800c000000000])⟩

/-- The clauses of the refutation of the board 4_6. -/
def db4_6 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2963
