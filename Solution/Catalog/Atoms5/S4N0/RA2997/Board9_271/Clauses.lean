/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 9_271 of $2997_{3013}$

The board of the chart 271 of the far graphs on 9 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db9_271.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 9_271. -/
def board9_271 : Board :=
  ⟨34,
    (words [0x842108410842101, 0x8611044110441421, 0x820a08220882208, 0x7bd6b5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef5ad6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bd6b, 0x111088f7bdef7bde, 0xdef5ad6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bd6b5ad6b, 0xf7bdef7bdef7bde,
        0xc8320c6306d6b5ad, 0x8c637bdef7bc8420, 0x5ad6b40c6f78c6f7, 0x47bc64210631826b,
        0x6318c6f7bdef7bc8, 0xc131ad6b5ad0f78c, 0xbc847bdef20c8418, 0x40c6f78c631bdef7,
        0x41906098c6b5ad6b, 0x6f7bc847bdef7bc8, 0xd6b5ad0318c6f78c, 0xbc631906304c6322,
        0x1bdef790847bdef7, 0x42106b5ad6b43de3, 0x6318c637bc631826, 0xd0f7bdef7908f7bc,
        0x8c1318c8422d6b5a, 0x7bdef7bc6318c631, 0xb5ad6b43def7908f, 0x637bc6098c841906,
        0x8f7bde318c637bc, 0x908322d6b5ad0f79, 0x18c637bc6304c631, 0xf0908f7bdef7bdef,
        0x6f1bc6f7bc8f7bde, 0xfffffffffffff982, 0x3def7bc4ffffffff, 0xffe131bc6f1bdef2,
        0xffffffffffffffff, 0xef791ef7bdef0bff, 0xfffffe60fffe318d, 0xbc4fffffffffffff,
        0xf8c637bde47bdef7, 0xfffffffffff84dff, 0xef7bdef0bfffffff, 0x3ffffe6f18def23d,
        0xffffffffffffff98, 0x7bc8f7bdef7bc4ff, 0xfffe137ffff9bc63, 0xef0bffffffffffff,
        0xe6378de47bdef7bd, 0xffffffe60fffffff, 0x7bdef7bc4fffffff, 0xffffff98de3791ef,
        0xffffffffffff84df, 0xc8f7bc6f7bdef0bf, 0x83ffffffffffe37b, 0x7bc6ffffffffff31,
        0xff8def23def1bdef, 0xfffcc137ffffffff, 0xc6f7bdef13ffffff, 0xfffffffe37bc8f7b,
        0xfffffffff098dfff, 0x478c637bdef7bc2f, 0xfffffffffffffbde, 0xdef13fffffff307f,
        0xffef791e318def7b, 0xfc26ffffffffffff, 0x31bdef7bc2ffffff, 0xffffffffbc8f7bc6,
        0xffffcc1fffffffff, 0x3def18c6f7bdef13, 0xfffffffffffffef2, 0xf7bc2fffff09bfff,
        0xfff91ef18de37bde, 0xffffffffffffffff, 0x8def7bdef13ff307, 0xffffffffe47bc637,
        0xffc26fffffffffff, 0xef78c6f1bdef7bc2, 0xfffffffffffffa3d, 0xbdef10c1ffffffff,
        0xffe8f7bde31bc6f7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x7500000000000, 0x0, 0x0, 0x63800000, 0x0, 0x0, 0x616, 0x0, 0x60680000000000,
        0x0, 0x0, 0xe00810000, 0x0, 0x3800000000000000, 0xc000, 0x0, 0xc00007000000000, 0x0, 0x0,
        0xc000068000, 0x0, 0xd00000000000000, 0xc0000])⟩

/-- The clauses of the refutation of the board 9_271. -/
def db9_271 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1610b06) (.leaf 0x1213)) (.leaf 0x3859c18b07)) (.fork
      (.fork (.leaf 0x2412e0d) (.leaf 0xe16)) (.leaf 0x484a410b25))) (.fork (.fork (.fork
      (.leaf 0x1c1ee0d) (.leaf 0xe0d)) (.leaf 0x3859c18b09)) (.fork (.fork (.leaf 0x2426e17)
      (.leaf 0x0)) (.leaf 0x1c2ce0c)))) (.fork (.fork (.fork (.fork (.leaf 0x164cb24)
      (.leaf 0x1208)) (.leaf 0x3861c1cb07)) (.fork (.fork (.leaf 0x2412e0f) (.leaf 0xe18))
      (.leaf 0x484a410b27))) (.fork (.fork (.fork (.leaf 0x1c32e17) (.leaf 0xe0f))
      (.leaf 0x3861c1cb09)) (.fork (.leaf 0x2426e19) (.leaf 0x1c30e0e)))))

end RACatalog.S4N0.RA2997
