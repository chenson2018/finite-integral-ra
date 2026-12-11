/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 4_4 of $2997_{3013}$

The board of the chart 4 of the far graphs on 4 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db4_4.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 4_4. -/
def board4_4 : Board :=
  ⟨26,
    (words [0x630a108410842101, 0x8630886308863088, 0xbdeb5ad6110820a0, 0x7bdef7bdef7bdef7,
        0xf7ad6b588410448f, 0xef7bdef7bdef7bde, 0xdeb5ad620822223d, 0xbdef7bdef7bdef7b,
        0x7ad6b584111088f7, 0xf7bdef7bdef7bdef, 0xeb5ad608884123de, 0xdef7bdef7bdef7bd,
        0xc8306d6b5ad0f7b, 0x78c631bdef790842, 0x41826b5ad6b43def, 0x6f7bde42108f7bde,
        0xc1322d6b5ad0318c, 0x908423def78c6318, 0x9906b5ad6b43def7, 0xf7bde318c6f7bde0,
        0x6f23def7bc242108, 0xfffffffffcc6307c, 0xbc8f7bdef1bfffff, 0xfffffffff31826f1,
        0xf23def7bc6ffffff, 0xffffffffcc131bc6, 0xc8f7bdef13ffffff, 0xffffffff098c6f1b,
        0x7bdef7bc2fffffff, 0xffcc6307ffffcde4, 0xef7bdef1bfffffff, 0xff31826fffff3791,
        0xbdef7bc6ffffffff, 0xfcc131bffffcde47, 0xf7bdef13ffffffff, 0xf098c6fffff3791e,
        0xdef7bc2fffffffff, 0x7ffffffffffc8f1b, 0x7bdef1bffffcc630, 0xfffffffffff23c6f,
        0xef7bc6fffff31826, 0xffffffffffc8f1bd, 0xbdef13ffffcc131b, 0xffffffffff23c6f7,
        0xf7bc2fffff098c6f, 0xffffffffd1e37bde, 0xdef18c6307ffffff, 0xffffffff478def7b,
        0x7bc631826fffffff, 0xfffffffd1e37bdef, 0xef10c131bfffffff, 0xfffffff478def7bd,
        0x98c6ffffffff]),
    (words [0x0, 0xf8000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf400000000, 0x0,
        0x3c2000000000, 0x0, 0xf001000000000, 0x0, 0x3c0008000000000])⟩

/-- The clauses of the refutation of the board 4_4. -/
def db4_4 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0xea0e8) (.leaf 0x9187100f5)) (.fork (.leaf 0x90d707)
      (.leaf 0x90d))) (.fork (.fork (.leaf 0x90f90d) (.leaf 0x903)) (.fork
      (.leaf 0x92091690c90287f) (.leaf 0xf3)))) (.fork (.fork (.fork (.leaf 0x87e87c)
      (.leaf 0x92271a)) (.fork (.leaf 0x92171b) (.leaf 0x919))) (.fork (.fork (.leaf 0x923921)
      (.leaf 0x9170f3)) (.fork (.leaf 0x90e7060eb) (.leaf 0x0))))) (.fork (.fork (.fork (.fork
      (.leaf 0xf40f2) (.leaf 0x9046fc)) (.fork (.leaf 0x917711) (.leaf 0x916))) (.fork (.fork
      (.leaf 0x919917) (.leaf 0x90d0eb)) (.fork (.leaf 0x90e7060e9) (.leaf 0xf5)))) (.fork (.fork
      (.fork (.leaf 0x905903) (.leaf 0x92091690c902)) (.fork (.leaf 0x92091690c90287d)
      (.leaf 0x711))) (.fork (.fork (.leaf 0x9036fd) (.leaf 0x921)) (.leaf 0x9187100f3)))))

end RACatalog.S4N0.RA2997
