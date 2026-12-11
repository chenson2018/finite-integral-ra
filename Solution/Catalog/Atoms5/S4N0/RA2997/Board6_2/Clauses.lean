/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_2 of $2997_{3013}$

The board of the chart 2 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_2.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_2. -/
def board6_2 : Board :=
  ⟨32,
    (words [0x2842108410842101, 0xc6110c6110c6110c, 0x8442082820886110, 0x7bdef7bdeb5ad6b5,
        0xf7bdef7bdef7bdef, 0xeb5ad6b588410448, 0xdef7bdef7bdef7bd, 0x88208888f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0xeb5ad6b584111088, 0xdef7bdef7bdef7bd,
        0x82221048f7bdef7b, 0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0x8420c6306d6b5ad0,
        0xdef7bdef7bdef210, 0xad6b5ad0318c637b, 0x210847bde320c609, 0xf78c637bdef7bdef,
        0xe418c131ad6b5ad0, 0xdef210847bdef7bd, 0xad6b5ad031bdef7b, 0x7bdef7bde4182631,
        0x31bdef210847bdef, 0x6304c6422d6b5ad0, 0xdef7bdef18c6318c, 0x2d6b5ad0f790847b,
        0x7bdef18c60990832, 0x423def18c6318c63, 0x131bdef23def7bc2, 0xfffffffffffff98c,
        0x3def7bc6ffffffff, 0xfffff982631bdef2, 0xffffffffffffffff, 0x631bdef23def7bc4,
        0xfffffffffffff84c, 0xbdef7bc2ffffffff, 0x98c60fffff1bde47, 0xffffffffffffffff,
        0xff1bde47bdef7bc6, 0xffffffff98c137ff, 0xbdef7bc6ffffffff, 0x982637ffff1bde47,
        0xffffffffffffffff, 0xff1bde47bdef7bc4, 0xffffffff84c637ff, 0xbdef7bc2ffffffff,
        0xfffffffff37bc8f7, 0xfffffffffff98c60, 0xf37bc8f7bdef7bc6, 0xfff98c137fffffff,
        0xbdef7bc6ffffffff, 0x7ffffffff37bc8f7, 0xfffffffffff98263, 0xf37bc8f7bdef7bc4,
        0xfff84c637fffffff, 0xbdef7bc2ffffffff, 0xfffffffff3791ef7, 0xffffff98c60fffff,
        0xf3791ef7bdef7bc6, 0xc137ffffffffffff, 0xbdef7bc6ffffff98, 0xfffffffff3791ef7,
        0xffffff982637ffff, 0xf3791ef7bdef7bc4, 0xc637ffffffffffff, 0xbdef7bc2ffffff84,
        0xffffffffff23de31, 0xffcc60ffffffffff, 0xff23de31bdef7bc6, 0xffffffffffffffff,
        0xbdef7bc4ffcc137f, 0xffffffffff23de31, 0xffc2637fffffffff, 0xf478c6f1bdef7bc2,
        0xffffffffffffffff, 0xbdef7bc4307fffff, 0xfffffffff478c6f1, 0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x7c0000000000, 0x0, 0x0, 0x78400, 0x0, 0x78080000000000, 0x0, 0x0, 0x7800800, 0x0,
        0x380000c000000000, 0x0, 0x0, 0xc0000340])⟩

/-- The clauses of the refutation of the board 6_2. -/
def db6_2 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x932930) (.leaf 0x9f2)) (.leaf 0xdbedb4cf3)) (.fork
      (.leaf 0xdb59f3) (.leaf 0xdb4931))) (.fork (.fork (.fork (.leaf 0x9f59f3) (.leaf 0xdb5))
      (.leaf 0xdb49f4)) (.fork (.leaf 0x9fc9f2931) (.leaf 0x931)))) (.fork (.fork (.fork (.fork
      (.leaf 0x933931) (.leaf 0x9f5)) (.leaf 0xcf2932)) (.fork (.leaf 0xdbf9fd) (.leaf 0x9fd)))
      (.fork (.fork (.fork (.leaf 0x9ff9fd) (.leaf 0x0)) (.leaf 0xdbe9fe)) (.fork
      (.leaf 0x9fc9f2933) (.leaf 0x932)))))

end RACatalog.S4N0.RA2997
