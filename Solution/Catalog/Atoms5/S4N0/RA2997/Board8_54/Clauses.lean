/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_54 of $2997_{3013}$

The board of the chart 54 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_54.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_54. -/
def board8_54 : Board :=
  ⟨36,
    (words [0x842108410842101, 0x44318443088220a1, 0x8282088221844318, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0x106420c6306d6b5a, 0x18def7bdef7bde42, 0xb5ad031bde318c63,
        0x8f7908418c609ad6, 0xdef7bdef7bdef790, 0xad6b5ad0318c6318, 0x23def7908318c131,
        0xf7bdef7bdef7bc84, 0x631ad6b5ad0318c6, 0x1ef7bdef78c83182, 0x8c6f7bdef7bc8421,
        0x4c6322d6b5ad0f7, 0xf7bdef7bde318c63, 0xf7bdef7bc84211e, 0xc6098c6422d6b5ad,
        0xbdef7bdef78c6318, 0x5ad0f7bde4211ef7, 0xf78c13190841ad6b, 0xef7bc6318c6318c6,
        0xd6b5ad0f7908f7bd, 0x8c631826318c8422, 0x7bdef7bdef7bc631, 0xf23def7bc2423def,
        0xffffff304de31bde, 0xffffffffffffffff, 0xbdef23def7bc4fff, 0xfffffffff098de31,
        0xffffffffffffffff, 0x637bde47bdef7bc2, 0xfffffffffcc1ffcc, 0xbc4fffffffffffff,
        0xfcc637bde47bdef7, 0xffffffffffffc26f, 0xef7bc2ffffffffff, 0xffffcc6f7bc8f7bd,
        0xfffffffffffe6307, 0x7bdef7bc6fffffff, 0x9bffffcc6f7bc8f, 0xffffffffffffffe6,
        0xc8f7bdef7bc4ffff, 0xfe131bffffcc6f7b, 0xffffffffffffffff, 0xf791ef7bdef7bc2f,
        0x63183fffffffffc6, 0xc6fffffffffffffe, 0xfc6f791ef7bdef7b, 0xffe6304dffffffff,
        0xf7bc6fffffffffff, 0xffffc6f791ef7bde, 0xfffffe6098dfffff, 0xbdef7bc4ffffffff,
        0xfffffffc6f791ef7, 0xffffffffe1318dff, 0xef1bdef7bc2fffff, 0xffffffffffdef23d,
        0xffffffe63183ffff, 0x23def1bdef7bc6ff, 0xfffffffffffffdef, 0x6ffffffffe6304df,
        0xdef23def1bdef7bc, 0x8dffffffffffffff, 0x7bc4ffffffffe609, 0xfffdef23def1bdef,
        0x1318dfffffffffff, 0xdef7bc2ffffffffe, 0xffffffde47bde31b, 0x183fffffffffffff,
        0x31bdef7bc6fffff3, 0xfffffffffde47bde, 0xff304dffffffffff, 0xbde31bdef7bc4fff,
        0xffffffffffffde47, 0xfffff098dfffffff, 0x8f78c637bdef7bc2, 0xfffffffffffffffc,
        0xbc4ffcc1ffffffff, 0xffc8f78c637bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd1ef7bc631bd, 0xffffffffffffffff, 0x1bdef7bc4307ffff, 0xfffffffd1ef7bc63,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xec00000000000, 0x0, 0x0, 0x33800000000, 0x0, 0x0, 0x1c3000000, 0x0, 0x0,
        0x1e01000, 0x0, 0x400000000000000, 0x1e000, 0x0, 0xc00000000000, 0xe0, 0x0,
        0x3000003800000000, 0x0, 0x0, 0xc000001c00000])⟩

/-- The clauses of the refutation of the board 8_54. -/
def db8_54 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x119c8cc) (.leaf 0x117d)) (.leaf 0x3511a748cd)) (.fork
      (.fork (.leaf 0x22e6d3b) (.leaf 0xd44)) (.leaf 0x45f22e48eb))) (.fork (.fork (.fork
      (.leaf 0x1a7ad3b) (.leaf 0xd3b)) (.leaf 0x3511a748cf)) (.fork (.fork (.leaf 0x22fad45)
      (.leaf 0x0)) (.leaf 0x1a88d3a)))) (.fork (.fork (.fork (.fork (.leaf 0x11d88ea)
      (.leaf 0x1172)) (.leaf 0x3519a788cd)) (.fork (.fork (.leaf 0x22e6d3d) (.leaf 0xd46))
      (.leaf 0x45f22e48ed))) (.fork (.fork (.fork (.leaf 0x1a8ed45) (.leaf 0xd3d))
      (.leaf 0x3519a788cf)) (.fork (.leaf 0x22fad47) (.leaf 0x1a8cd3c)))))

end RACatalog.S4N0.RA2997
