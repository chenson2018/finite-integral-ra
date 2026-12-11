/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_17 of $2997_{3013}$

The board of the chart 17 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_17.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_17. -/
def board8_17 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc6110c22184430a1, 0x8220886110c6110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7bdeb, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdef7a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7bde, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdef7, 0x123def7bdef7bdef, 0xeb5ad6b5ad608884,
        0xdef7bdef7bdef7bd, 0xad0f7bdef7bdef7b, 0x20c8418c6306d6b5, 0xf7bdef7bdef7bc84,
        0x6b43de318c637bde, 0xde4190631826b5ad, 0xbdef7bdef790847b, 0x5ad031bde318def7,
        0xf7908318c131ad6b, 0xef7bdef2108f7bde, 0xd6b40c631bdef7bd, 0xbde320c6098c6b5a,
        0x7bc84211ef7bdef7, 0xb5ad0f78c6f7bdef, 0xef7906304c631ad6, 0x847bdef7bdef7bd,
        0xad6b40c6f7bdef21, 0x18c63182631908b5, 0xf7bdef7bdef78c63, 0x6b5ad0f7bde4211e,
        0xc6318c131908322d, 0xbdef18c6318c6f7b, 0x5ad6b43de423def7, 0x37bde098c832106b,
        0x6318def7bc6318c6, 0xdef7bc2423def7bc, 0xfe6307c637bdef23, 0xffffffffffffffff,
        0xf7bdef1bffffffff, 0xff9826f18def7bc8, 0xffffffffffffffff, 0x3def7bc4ffffffff,
        0xffe131bc637bdef2, 0xffffffffffffffff, 0xef7bdef0bfffffff, 0xc60ffff378def791,
        0xfffffffffffffffc, 0x7bdef7bc6fffffff, 0x304dfffcde37bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc2637fff378def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1fffffffcc6f7bc8, 0xfffffffffffff98c, 0x3def7bdef1bfffff, 0x9bfffffff31bdef2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xc6fffffffcc6f7bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xfffffffffff1bde4, 0xfffffffffe63183f, 0x1ef7bdef7bc6ffff,
        0xfffffffffffc6f79, 0xffffffffff98c137, 0x47bdef7bdef1bfff, 0xffffffffffff1bde,
        0xffffffffffe6098d, 0x91ef7bdef7bc4fff, 0x7fffffffffffc6f7, 0xfffffffffff84c63,
        0x8f7bdef7bdef0bff, 0xffffffffffff37bc, 0xffffffe63183ffff, 0x23def7bdef7bc6ff,
        0xffffffffffffcdef, 0xfffffff98c137fff, 0xc8f7bdef7bdef1bf, 0xfffffffffffff37b,
        0xfffffffe6098dfff, 0xf23def7bdef7bc4f, 0xfffffffffffffcde, 0xffffffff84c637ff,
        0x91ef78c6f7bdef0b, 0xfffffffffffffff7, 0xfffff3183fffffff, 0xe47bde31bdef7bc6,
        0xfffffffffffffffd, 0x3ffffcc137ffffff, 0x791ef78c6f7bdef1, 0xffffffffffffffff,
        0x2fffff098dffffff, 0xc8f78c6f1bdef7bc, 0xffffffffffffffff, 0x13ff307fffffffff,
        0xf23de31bc6f7bdef, 0xffffffffffffffff, 0xc2ffc26fffffffff, 0xd1ef1bc637bdef7b,
        0xffffffffffffffff, 0xf10c1fffffffffff, 0xf47bc6f18def7bde, 0xffffffffffffffff,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x76000000000000, 0x0, 0x0, 0xe2800000000000, 0x0, 0x0,
        0x1c0c00000000000, 0x0, 0x0, 0x780100000000000, 0x0, 0x0, 0x1e00080000000000, 0x0, 0x0,
        0x3800000c00000000, 0x0, 0x0, 0x3000000d00000000, 0x0, 0x0, 0x3000000580000000])⟩

/-- The clauses of the refutation of the board 8_17. -/
def db8_17 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ade) (.leaf 0xbc1)) (.leaf 0x40f2064f53))
      (.fork (.leaf 0x2362bbf) (.leaf 0x23751b0))) (.fork (.fork (.fork (.leaf 0x206b033)
      (.leaf 0x1034)) (.leaf 0x52ca951255)) (.fork (.leaf 0x2953033) (.leaf 0x52ca374bca)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1796bc9) (.leaf 0x14a9)) (.leaf 0x46ea3610cf)) (.fork
      (.leaf 0x2952bbf) (.leaf 0x2079032))) (.fork (.fork (.fork (.leaf 0x21a10ce) (.leaf 0x1033))
      (.leaf 0xa5446c2068bc0)) (.fork (.leaf 0x2f2177cadf) (.leaf 0xbc9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1782bbf) (.leaf 0x11b1)) (.leaf 0x40f2064f55)) (.fork
      (.leaf 0x2376bc9) (.leaf 0x1790bbe))) (.fork (.fork (.fork (.leaf 0x207f03d) (.leaf 0x103d))
      (.leaf 0x52ca951257)) (.fork (.leaf 0x296703d) (.leaf 0x11ba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ea8f52) (.leaf 0x14b2)) (.leaf 0x46ea3610d1)) (.fork (.leaf 0x2966bc9)
      (.leaf 0x29654a8))) (.fork (.fork (.fork (.leaf 0x24ad254) (.leaf 0x0))
      (.leaf 0xa5946ea07cbca)) (.fork (.leaf 0x2f2177cae1) (.leaf 0xbbe))))))

end RACatalog.S4N0.RA2997
