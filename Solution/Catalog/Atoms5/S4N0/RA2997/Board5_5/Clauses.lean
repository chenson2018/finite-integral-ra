/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 5_5 of $2997_{3013}$

The board of the chart 5 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db5_5.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 5_5. -/
def board5_5 : Board :=
  ⟨26,
    (words [0x6142108410842101, 0x86110c2218443088, 0xbd6b5ad6110820a0, 0x7bdef7bdef7bdef7,
        0xf5ad6b588410448f, 0xef7bdef7bdef7bde, 0xd6b5ad620822223d, 0xbdef7bdef7bdef7b,
        0x5ad6b584111088f7, 0xf7bdef7bdef7bdef, 0x6b5ad608884123de, 0xdef7bdef7bdef7bd,
        0x908306d6b5ad0f7b, 0x18c6318def790841, 0x41826b5ad6b43def, 0x631bdef2108f7bc8,
        0xc1322d6b5ad0318c, 0xbde4211ef78c6320, 0x9908b5ad6b40c637, 0x423def18c6318c60,
        0x841ad6b5ad0f7bc8, 0xde318c631bdef04c, 0xbc8f7bdef090847b, 0xfffffffff3183e31,
        0xf23def7bc6ffffff, 0xffffffffcc1378c6, 0xc8f7bdef13ffffff, 0xffffffff098de31b,
        0x7bdef7bc2fffffff, 0xfffe6307fff98de4, 0xef7bdef1bfffffff, 0xfff9826fffe63791,
        0xbdef7bc4ffffffff, 0xffe131bfff98de47, 0xf7bdef0bffffffff, 0x60fffffffe6f23c6,
        0xdef7bc6fffffffcc, 0x4dfffffff9bc8f1b, 0x7bdef13fffffff30, 0x37ffffffe6f23c6f,
        0xef7bc2fffffffc26, 0xfffffffff91e31bd, 0xbdef1bfff98c1fff, 0xffffffffe478c6f7,
        0xf7bc4fffe609bfff, 0xffffffff91e31bde, 0xdef0bfff84c6ffff, 0xffffffe8f18def7b,
        0x7bc63183ffffffff, 0xffffffa3c637bdef, 0xef10c137ffffffff, 0xfffffe8f18def7bd,
        0x98dfffffffff]),
    (words [0x0, 0xf8000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xec00000000, 0x0,
        0x1c6000000000, 0x0, 0x3811000000000, 0x0, 0x7000c000000000, 0x0, 0xe00060000000000])⟩

/-- The clauses of the refutation of the board 5_5. -/
def db5_5 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x663661) (.leaf 0x98b)) (.fork (.leaf 0x87e770)
      (.leaf 0x76f))) (.fork (.fork (.leaf 0x98d98b) (.leaf 0x87f)) (.leaf 0x98c680))) (.fork
      (.fork (.fork (.leaf 0x77176f) (.leaf 0x67e)) (.leaf 0x98c87e)) (.fork (.fork
      (.leaf 0x680662) (.leaf 0x770)) (.leaf 0x770662)))) (.fork (.fork (.fork (.fork
      (.leaf 0x68167f) (.leaf 0x87c)) (.fork (.leaf 0x98a87c) (.leaf 0x0))) (.fork (.fork
      (.leaf 0x67e660) (.leaf 0x662)) (.leaf 0x76e660))) (.fork (.fork (.fork (.leaf 0x87f87d)
      (.leaf 0x681)) (.leaf 0x98a67e)) (.fork (.fork (.leaf 0x87c76e) (.leaf 0x661))
      (.leaf 0x98c)))))

end RACatalog.S4N0.RA2997
