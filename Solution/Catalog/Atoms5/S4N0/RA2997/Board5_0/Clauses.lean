/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 5_0 of $2997_{3013}$

The board of the chart 0 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db5_0.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 5_0. -/
def board5_0 : Board :=
  ⟨30,
    (words [0x6142108410842101, 0xc6110c6110c6110c, 0xad6110820a086110, 0x7bdef7bdef7bd6b5,
        0x10448f7bdef7bdef, 0xef7bdef5ad6b5884, 0xdef7bdef7bdef7bd, 0xbd6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdef5ad6, 0x84123def7bdef7bd,
        0xbdef7bd6b5ad6088, 0x7bdef7bdef7bdef7, 0x41906306d6b5ad0f, 0x637bdef7bdef2108,
        0x26b5ad6b43def18c, 0xbc84211ef7bc8318, 0x5ad0318def7bdef7, 0xf7bdef20c131ad6b,
        0x637bdef210847bde, 0xc6098c8b5ad6b40c, 0x11ef7bdef7bc6318, 0x1ad6b5ad0f7bc842,
        0x318c637bdef04c84, 0xef090847bdef18c6, 0xe63183e37bc8f7bd, 0xffffffffffffffff,
        0x78def23def7bc6ff, 0xfffffffffff98c13, 0x8f7bdef1bfffffff, 0xfffffe6098de37bc,
        0xbc4fffffffffffff, 0x84c6378def23def7, 0xffffffffffffffff, 0x6f791ef7bdef0bff,
        0xfffffe63183ffffe, 0xbdef7bc6ffffffff, 0x98c137ffff9bde47, 0xf1bfffffffffffff,
        0xffffe6f791ef7bde, 0xffffffffffe6098d, 0xbde47bdef7bc4fff, 0xfffff84c637ffff9,
        0xf7bdef0bffffffff, 0xfffffffffe6f23de, 0xc6ffffffffe63183, 0xffff9bc8f7bdef7b,
        0xfffff98c137fffff, 0xf23def7bdef1bfff, 0x6098dfffffffffe6, 0xdef7bc4ffffffffe,
        0xfffffffff9bc8f7b, 0xbffffffff84c637, 0xffffe47bc6f7bdef, 0x63183fffffffffff,
        0x1ef1bdef7bc6fffe, 0xfffffffffffffff9, 0x7bdef1bfff98c137, 0xfffffffffe47bc6f,
        0x4fffe6098dffffff, 0xffff91ef1bdef7bc, 0x4c637fffffffffff, 0x18def7bdef0bfff8,
        0xfffffffffffffe8f, 0xef7bc63183ffffff, 0xffffffffa3c637bd, 0xc137fffffffffff,
        0xffe8f18def7bdef1, 0xffffffffffffffff, 0x98df]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1e8000000000, 0x0, 0x4000000000000000, 0x78, 0x0, 0x1e0100000, 0x0, 0x780004000000000,
        0x0, 0x6000000000000000, 0xe0000])⟩

/-- The clauses of the refutation of the board 5_0. -/
def db5_0 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x11c11a) (.leaf 0xbab11b)) (.leaf 0xbb4baaba0af3))
      (.fork (.fork (.leaf 0xbb7bb5) (.leaf 0x829)) (.leaf 0xba281e))) (.fork (.fork (.fork
      (.leaf 0xba3ba1) (.leaf 0xbaa)) (.leaf 0xbac82811b)) (.fork (.fork (.leaf 0xbab829)
      (.leaf 0x11d)) (.leaf 0xbb4baaba0)))) (.fork (.fork (.fork (.fork (.leaf 0xaf4af2)
      (.leaf 0xbb5)) (.leaf 0xbb4baaba0af5)) (.fork (.fork (.leaf 0xba181f) (.leaf 0x11b))
      (.leaf 0xbb6832))) (.fork (.fork (.fork (.leaf 0xbadbab) (.leaf 0xbad)) (.leaf 0xbac82811d))
      (.fork (.fork (.leaf 0xbb5833) (.leaf 0x0)) (.leaf 0xba1)))))

end RACatalog.S4N0.RA2997
