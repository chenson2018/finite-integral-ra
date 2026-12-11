/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_22 of $2997_{3013}$

The board of the chart 22 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_22.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_22. -/
def board8_22 : Board :=
  ⟨36,
    (words [0x842108410842101, 0x86110c22184430a1, 0x8282088220886308, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc8418c6306d6b5a, 0x7bdef7bdef7bc842, 0xb5ad0f78c631bdef,
        0xef7906418c609ad6, 0xdef7bdef7bde4211, 0xad6b5ad031bde31b, 0x7bdef7906418c131,
        0x31bdef7bdef2108f, 0x631ad6b5ad031bde, 0xdef7bdef79083182, 0x8c6f7bdef790847b,
        0x4c631ad6b5ad031, 0xf7bdef7bdef78c83, 0xf78c6f7908423de, 0xc6098c8422d6b5ad,
        0xbdef18c6318c6318, 0x5ad0f7bde423def7, 0x318c132106322d6b, 0x6318c637bdef7bc6,
        0xd6b5ad0f7908f78c, 0x8def78263190841a, 0x7bdef78c6318c631, 0xf23def7bc2423def,
        0xffffe6307c637bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bc637,
        0xffffffffffffffff, 0x637bdef23def7bc4, 0xffffffffffe131bc, 0xbc2fffffffffffff,
        0xfcde37bde47bdef7, 0xffffffffff3183ff, 0xef7bc6ffffffffff, 0xdfffcde37bde47bd,
        0xfffffffffffff304, 0x7bdef7bc4fffffff, 0x98dfffcde37bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc2ffff, 0x8c1fffffffcde37b, 0xfffffffffffffff9, 0x37bc8f7bdef7bc6f,
        0xff9826fffffffcde, 0xc4ffffffffffffff, 0xcde37bc8f7bdef7b, 0xfffff84c6fffffff,
        0xf7bc2fffffffffff, 0xfffcc6f791ef7bde, 0xffffcc60ffffffff, 0xbdef7bc6ffffffff,
        0xffffffcc6f791ef7, 0xfffffffcc137ffff, 0xef7bdef7bc4fffff, 0xfffffffffcc6f791,
        0xffffffffffc2637f, 0x23def7bdef7bc2ff, 0xfffffffffffffc6f, 0x6fffffffcc6307ff,
        0xc6f23def7bdef7bc, 0xbfffffffffffffff, 0x7bc6fffffffcc609, 0xfffc6f23def7bdef,
        0x131bffffffffffff, 0xdef7bc4fffffffcc, 0xffffffc6f23def7b, 0xfc2631bfffffffff,
        0x31bdef7bc2ffffff, 0xfffffffffde47bc6, 0xff307fffffffffff, 0xbc631bdef7bc4fff,
        0xffffffffffffde47, 0xfffff09bffffffff, 0x8f18def1bdef7bc2, 0xfffffffffffffffc,
        0xbc4ffcc1ffffffff, 0xffc8f18def1bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd1ef78c637bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd1ef78c63,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1d800000000000, 0x0, 0x0, 0xe2800000000, 0x0, 0x0, 0x702800000, 0x0, 0x0,
        0x3803000, 0x0, 0x0, 0x3c001, 0x0, 0x1c00000000000, 0xc0, 0x0, 0x3000006400000000, 0x0,
        0x0, 0xc000003800000])⟩

/-- The clauses of the refutation of the board 8_22. -/
def db8_22 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11ec8f4) (.leaf 0x9cd)) (.leaf 0x3dd1ed4e95))
      (.fork (.leaf 0x21aa9cb) (.leaf 0x21bd0d4))) (.fork (.fork (.fork (.leaf 0x1edaf6b)
      (.leaf 0x1246)) (.leaf 0x491a479165)) (.fork (.leaf 0x247af6b) (.leaf 0x491a1bc9d6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x13ae9d5) (.leaf 0x123d)) (.leaf 0x437a1a8ffd)) (.fork
      (.leaf 0x247a9cb) (.leaf 0x13a89ca))) (.fork (.fork (.fork (.leaf 0x1ffcffc) (.leaf 0xf75))
      (.leaf 0x91e4351ed89cc)) (.fork (.leaf 0x27513948f5) (.leaf 0x9d5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x139a9cb) (.leaf 0x10d5)) (.leaf 0x3dd1ed4e97)) (.fork
      (.leaf 0x21be9d5) (.leaf 0x1ee8f6a))) (.fork (.fork (.fork (.leaf 0x1eeef75) (.leaf 0xf6b))
      (.leaf 0x491a479167)) (.fork (.leaf 0x248ef75) (.leaf 0x10de)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d2ce94) (.leaf 0xf6c)) (.leaf 0x437a1a8fff)) (.fork (.leaf 0x248e9d5)
      (.leaf 0x248d23c))) (.fork (.fork (.fork (.leaf 0x22cd164) (.leaf 0x0))
      (.leaf 0x9234379eec9d6)) (.fork (.leaf 0x27513948f7) (.leaf 0x9ca))))))

end RACatalog.S4N0.RA2997
