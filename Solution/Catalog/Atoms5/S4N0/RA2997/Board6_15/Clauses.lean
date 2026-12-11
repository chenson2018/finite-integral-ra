/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_15 of $2997_{3013}$

The board of the chart 15 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_15.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_15. -/
def board6_15 : Board :=
  ⟨30,
    (words [0x2842108410842101, 0xc22184430886110c, 0xad6110820a086110, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x32106306d6b5ad0f, 0x6318def7bdef2108,
        0x26b5ad6b43def18c, 0xbde4211ef7906418, 0x5ad0318def78c637, 0xf7bde420c131ad6b,
        0x6318c6f7bc8423de, 0xc609908b5ad6b40c, 0x90847bde318c6318, 0x22d6b5ad0f7bdef7,
        0x31bdef18c6304c83, 0x6b43def2108f7bc6, 0xdef782632106b5ad, 0x11ef7bdef18c6318,
        0x18def23def7bc242, 0xfffffffffff98c1f, 0x8f7bdef1bfffffff, 0xfffffe609bc637bc,
        0xbc4fffffffffffff, 0x84c6f18def23def7, 0xffffffffffffffff, 0xe3791ef7bdef0bff,
        0xfffffff3183fffcd, 0xbdef7bc6ffffffff, 0xfcc137fff378de47, 0xf13fffffffffffff,
        0xfffcde3791ef7bde, 0xffffffffffff098d, 0xbc8f7bdef7bc2fff, 0xffe6307fffffff31,
        0xf7bdef1bffffffff, 0x6fffffffcc6f23de, 0xc4fffffffffff982, 0xfff31bc8f7bdef7b,
        0xfffffffe131bffff, 0x478c6f7bdef0bfff, 0x60ffffffffffffde, 0xdef7bc6fffffffcc,
        0xfffffffff791e31b, 0x13fffffff304dfff, 0xfffde478c6f7bdef, 0xfffc2637ffffffff,
        0xc6f1bdef7bc2ffff, 0xffffffffffffff23, 0x7bdef1bfff98c1ff, 0xffffffffc8f1bc6f,
        0x4fffe609bfffffff, 0xfff23c6f1bdef7bc, 0x4c6fffffffffffff, 0x18def7bdef0bfff8,
        0xffffffffffffd1ef, 0xef7bc63183ffffff, 0xfffffff47bc637bd, 0xc137fffffffffff,
        0xfd1ef18def7bdef1, 0xffffffffffffffff, 0x98df]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1d8000000000, 0x0, 0xa000000000000000, 0x38, 0x0, 0x70300000, 0x0, 0xe000c000000000, 0x0,
        0x5000000000000000, 0x1c000, 0x0, 0x38000180000])⟩

/-- The clauses of the refutation of the board 6_15. -/
def db6_15 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0xfe0fc) (.leaf 0xdf0b98940)) (.fork (.leaf 0xddd92b)
      (.leaf 0xb8f))) (.fork (.fork (.leaf 0x94193f) (.leaf 0x92b)) (.leaf 0x93e93492a89d))) (.fork
      (.fork (.fork (.leaf 0x92d92b) (.leaf 0x93e93492a)) (.fork (.leaf 0xdf193f) (.leaf 0x0)))
      (.fork (.fork (.leaf 0xb8f935) (.leaf 0x934)) (.leaf 0xde6b8e9360fd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x89c89a) (.leaf 0xb9893f)) (.fork (.leaf 0xde7935) (.leaf 0xde7))) (.fork
      (.fork (.leaf 0xb8592b) (.leaf 0x93f)) (.leaf 0xddcb8492c))) (.fork (.fork (.fork
      (.leaf 0x937935) (.leaf 0xde6b8e936)) (.leaf 0x93e93492a89b)) (.fork (.fork (.leaf 0xb9993f)
      (.leaf 0x937)) (.leaf 0xde6b8e9360ff)))))

end RACatalog.S4N0.RA2997
