/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_4 of $2997_{3013}$

The board of the chart 4 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_4.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_4. -/
def board6_4 : Board :=
  ⟨30,
    (words [0x2842108410842101, 0x863088630886110c, 0xad6110820a082208, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x420c6306d6b5ad0f, 0xef7bdef7bdef2108,
        0x26b5ad6b40c631bd, 0xbde4211ef7908318, 0x5ad0318c6f7bdef7, 0xf7bde320c131ad6b,
        0xe31bdef7908423de, 0x6098c6b5ad6b43d, 0x108f7bdef7bdef79, 0x22d6b5ad031bde42,
        0x318c6318c6304c84, 0x6b43de423def78c6, 0xc63182641908b5ad, 0x3de318c6f7bde318,
        0x1bdef23def7bc242, 0xfffffffffff98c13, 0x8f7bdef1bfffffff, 0xfffffe6098c6f7bc,
        0xbc4fffffffffffff, 0x84c631bdef23def7, 0xffffffffffffffff, 0x6f791ef7bdef0bff,
        0xfffffff3183fffcc, 0xbdef7bc6ffffffff, 0xfcc137fff31bde47, 0xf13fffffffffffff,
        0xfffcc6f791ef7bde, 0xffffffffffff098d, 0xbc8f7bdef7bc2fff, 0xfcc6307ffffffff1,
        0xf7bdef1bffffffff, 0x6ffffffffc6f23de, 0xc6ffffffffff3182, 0xffff1bc8f7bdef7b,
        0xffffffcc131bffff, 0xf23def7bdef13fff, 0xf098c6ffffffffc6, 0xdef7bc2fffffffff,
        0xffffffff3791ef7b, 0x1bffffcc6307ffff, 0xffcde47bdef7bdef, 0xf31826ffffffffff,
        0x1ef7bdef7bc6ffff, 0xbffffffffffff379, 0x7bdef13ffffcc131, 0xfffffffcde47bdef,
        0x2fffff098c6fffff, 0xfff23c631bdef7bc, 0x7fffffffffffffff, 0x18c6f7bdef13ff30,
        0xfffffffffffffc8f, 0xef7bc2ffc26fffff, 0xfffffff478de31bd, 0xc1fffffffffffff,
        0xfd1e378c6f7bdef1, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1f0000000000, 0x0, 0xc000000000000000, 0x38, 0x0, 0xf0100000, 0x0, 0x3c0080000000000,
        0x0, 0x7000000000000000, 0x30000, 0x0, 0x300002c0000])⟩

/-- The clauses of the refutation of the board 6_4. -/
def db6_4 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 0xaf4af2) (.leaf 0xdfaba2)) (.fork (.leaf 0xdfbba1)
      (.leaf 0xba3))) (.fork (.fork (.leaf 0xba3ba1) (.leaf 0xb97)) (.fork (.leaf 0xba0b96af5)
      (.leaf 0x0)))) (.fork (.fork (.fork (.leaf 0xb99b97) (.leaf 0xba0b96)) (.fork
      (.leaf 0xba0b96af3) (.leaf 0xdfb))) (.fork (.fork (.leaf 0xdf1b97) (.leaf 0xba0))
      (.leaf 0xdf0b98))))

end RACatalog.S4N0.RA2997
