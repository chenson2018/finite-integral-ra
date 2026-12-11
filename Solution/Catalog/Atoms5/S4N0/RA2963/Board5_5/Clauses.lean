/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 5_5 of $2963_{3013}$

The board of the chart 5 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db5_5.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 5_5. -/
def board5_5 : Board :=
  ⟨26,
    (words [0x6342108410842101, 0xc6318c6318c6318c, 0xbd6b5ad6110820a0, 0x7bdef7bdef7bdef7,
        0xf5ad6b588410448f, 0xef7bdef7bdef7bde, 0xd6b5ad620822223d, 0xbdef7bdef7bdef7b,
        0x5ad6b584111088f7, 0xf7bdef7bdef7bdef, 0x6b5ad608884123de, 0xdef7bdef7bdef7bd,
        0x908106d6b5ad0f7b, 0x8841109ef790840, 0x40822b5ad6b43def, 0x420bdef2108f7bc8,
        0x41122d6b5ad01108, 0xbde4211ef7844220, 0x8908b5ad6b408417, 0x423def0884210420,
        0x840ad6b5ad0f7bc8, 0xde2104420bdef044, 0x3c8f7bdef190847b, 0xfffffffff2083e11,
        0xf23def7bc6ffffff, 0xffffffffc4117884, 0xc8f7bdef1bffffff, 0xffffffff0889e20b,
        0x7bdef7bc6fffffff, 0xfffe4107fff889e4, 0xef7bdef1bfffffff, 0xfff8822fffe42791,
        0xbdef7bc6ffffffff, 0xffe1113fff905e47, 0xf7bdef1bffffffff, 0x20fffffffe2f23c4,
        0xdef7bc6fffffffc8, 0x45fffffff93c8f13, 0x7bdef1bfffffff10, 0x27ffffffe4f23c2f,
        0xef7bc6fffffffc22, 0xfffffffff91e113d, 0xbdef1bfff9041fff, 0xffffffffe47884f7,
        0xf7bc6fffe208bfff, 0xffffffff91e20bde, 0xdef1bfff8444ffff, 0xffffffe8f089ef7b,
        0x7bc62083ffffffff, 0xffffffa3c427bdef, 0xef184117ffffffff, 0xfffffe8f105ef7bd,
        0x889fffffffff]),
    (words [0x0, 0xf8000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xec00000000, 0x0,
        0x1c6000000000, 0x0, 0x3811000000000, 0x0, 0x7000c000000000, 0x0, 0xe00060000000000])⟩

/-- The clauses of the refutation of the board 5_5. -/
def db5_5 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2963
