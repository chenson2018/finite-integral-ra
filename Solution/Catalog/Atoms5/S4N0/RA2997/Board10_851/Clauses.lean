/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_851 of $2997_{3013}$

The board of the chart 851 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_851.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_851. -/
def board10_851 : Board :=
  ⟨40,
    (words [0x842108410842101, 0xc221844110c28421, 0x8822088221844110, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x31906320c6306d6b,
        0x637bdef7bdef2108, 0xd0f7bde31bdef7bc, 0x906418c609ad6b5a, 0x7bdef7bc847bde41,
        0x31bde31bde318def, 0x8318c131ad6b5ad0, 0xde4211ef7bde3190, 0xbde318c6f7bdef7b,
        0x182631ad6b5ad0f7, 0xf7bdef7bde320c83, 0x6f78c6f7bdef2108, 0xc6322d6b5ad0f78c,
        0xbdef18c6420c6304, 0x7bdef7bc847bdef7, 0x41ad6b5ad0318c6f, 0x637bde320c6098c6,
        0xde4211ef7bdef7bc, 0xad6b5ad0f78c6f7b, 0x7bde418c13190831, 0xf7bdef18c6318def,
        0x6b5ad031bdef7908, 0xc631826318c8422d, 0xbdef7bde318c6318, 0x5ad0f7bde423def7,
        0x304c64210631ad6b, 0x6318c6f7bdef7bde, 0xd0f7908f7bde318c, 0x8c8320c641ad6b5a,
        0x7bdef7bc637bde09, 0x423def78c6f7bc63, 0xef1bdef23def7bc2, 0xffffffff98c1f78d,
        0xffffffffffffffff, 0x1bdef23def7bc6ff, 0xffffff9826f78def, 0xffffffffffffffff,
        0xdef23def7bc4ffff, 0xffff84c6f78def1b, 0xffffffffffffffff, 0x47bdef7bc2ffffff,
        0x60ffff378de37bde, 0xfffffffffffffffe, 0xbdef7bc4ffffffff, 0x7fff378de37bde47,
        0xfffffffffffffe13, 0xef7bc2ffffffffff, 0xfff78c6f7bc8f7bd, 0xffffffff3183ffff,
        0x7bc6ffffffffffff, 0xf78c6f7bc8f7bdef, 0xffffff304dffffff, 0xc4ffffffffffffff,
        0x8c6f7bc8f7bdef7b, 0xffff098dfffffff7, 0xffffffffffffffff, 0x6f791ef7bdef7bc2,
        0xc1fffffffffff1bc, 0xffffffffffffff98, 0x791ef7bdef7bc6ff, 0xfffffffffff1bc6f,
        0xffffffffffff9826, 0x1ef7bdef7bc4ffff, 0xfffffffff1bc6f79, 0xffffffffff84c6ff,
        0xf1bdef7bc2ffffff, 0xffffff31bdef23de, 0xfffffe60ffffffff, 0xbdef7bc4ffffffff,
        0xffff31bdef23def1, 0xfffe137fffffffff, 0xef7bc2ffffffffff, 0xfff1bde47bde37bd,
        0x83ffffffffffffff, 0x7bc6ffffffffff31, 0xf1bde47bde37bdef, 0xffffffffffffffff,
        0xc4ffffffffff304d, 0xbde47bde37bdef7b, 0xfffffffffffffff1, 0xffffffffff098dff,
        0x8f78c6f7bdef7bc2, 0xffffffffffff37bc, 0xfffffcc1ffffffff, 0x78c6f7bdef7bc4ff,
        0xffffffffff37bc8f, 0xfffc26ffffffffff, 0xc631bdef7bc2ffff, 0xfffffffff791ef7b,
        0x7ffffffffffffff, 0x31bdef7bc4fffff3, 0xfffffff791ef7bc6, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23de318def7, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23de318def7bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bc6f1bde37bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbc6f1bde37bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x724000000000000, 0x0, 0x0, 0xa800000000000000, 0x18, 0x0,
        0x0, 0xe030, 0x0, 0x0, 0x7005000, 0x0, 0x0, 0x1800c04000, 0x0, 0x0, 0xe00040800000, 0x0,
        0x0, 0x300008300000000, 0x0, 0x0, 0x1c000000000, 0xc, 0x0, 0xe000000000000, 0x3000, 0x0,
        0x1480000000000000, 0xc00000])⟩

/-- The clauses of the refutation of the board 10_851. -/
def db10_851 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1a20d0e) (.leaf 0x1bf0dee)) (.leaf 0x37e1bdcd0f))
      (.fork (.fork (.leaf 0x2b7edef) (.leaf 0xdf9)) (.leaf 0x5722b7d4e1))) (.fork (.fork (.fork
      (.leaf 0x2b835bf) (.leaf 0x15ca)) (.leaf 0x5722b7d4df)) (.fork (.fork (.leaf 0x2b92df9)
      (.leaf 0xdee)) (.leaf 0x2b915be)))) (.fork (.fork (.fork (.fork (.leaf 0x29c14de)
      (.leaf 0x15c1)) (.leaf 0x37e1bdcd11)) (.fork (.fork (.leaf 0x2b82def) (.leaf 0x15be))
      (.leaf 0x572ab814e1))) (.fork (.fork (.fork (.leaf 0x2b975c9) (.leaf 0x15c9))
      (.leaf 0x572ab814df)) (.fork (.fork (.leaf 0x2b96df9) (.leaf 0x0)) (.leaf 0x2b955c0)))))

end RACatalog.S4N0.RA2997
