/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_868 of $2997_{3013}$

The board of the chart 868 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_868.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_868. -/
def board10_868 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x8220886110c28421, 0x822088220882208, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x18c8320c6306d6b5, 0x31bdef7bdef21083,
        0x6b43def7bde31bde, 0xc64190631826b5ad, 0xbdef7bde4211ef78, 0x5ad0f7bde31bde31,
        0x32108318c131ad6b, 0xef7bde423def7bde, 0xd6b43de318c631bd, 0x906420c6098c6b5a,
        0x7bde423def7bdef7, 0xb5ad031bde318c6f, 0x6420c6304c6322d6, 0xde423def7bdef18c,
        0xad6b40c631bdef7b, 0x79083182631906b5, 0x423def7bde318def, 0x6b5ad0318c6f7bde,
        0xc6318c131908322d, 0x3def78c631bdef18, 0x5ad6b43def7bde42, 0xf78c6098c642106b,
        0xef7bde318c6318de, 0xd6b5ad0f7bde423d, 0xbde304c6420c831a, 0x78c631bde31bdef7,
        0xb5ad6b43de423def, 0xef782631908418c6, 0xde318c631bdef7bd, 0x3def7bc2423def7b,
        0x98c1f7bc6f1bdef2, 0xffffffffffffffff, 0x8f7bdef1bfffffff, 0xe609bdef1bc6f7bc,
        0xffffffffffffffff, 0x23def7bc4fffffff, 0xf84c6f7bc6f1bdef, 0xffffffffffffffff,
        0x1ef7bdef0bffffff, 0x83ffffde378def79, 0xffffffffffffff31, 0x47bdef7bc6ffffff,
        0x137ffff78de37bde, 0xffffffffffffffcc, 0x91ef7bdef13fffff, 0x98dffffde378def7,
        0xfffffffffffffff0, 0x8f7bdef7bc2fffff, 0xffffffff18c6f7bc, 0xfffffffffffff307,
        0x23def7bdef13ffff, 0xffffffffc631bdef, 0xfffffffffffffc26, 0x1ef7bdef7bc2ffff,
        0xffffffff378c6f79, 0xfffffffffffcc1ff, 0x47bdef7bdef13fff, 0xffffffffcde31bde,
        0xffffffffffff09bf, 0x3def1bdef7bc2fff, 0xfffffffff31bdef2, 0xffffffffff307fff,
        0x8f7bc6f7bdef13ff, 0xfffffffffcc6f7bc, 0xffffffffffc26fff, 0x7bde37bdef7bc2ff,
        0xffffffffff31bde4, 0xffffffffcc1fffff, 0x1ef78def7bdef13f, 0xffffffffffcc6f79,
        0xfffffffff09bffff, 0xf78c6f1bdef7bc2f, 0xffffffffffff7bc8, 0xfffffff307ffffff,
        0x3de31bc6f7bdef13, 0xffffffffffffdef2, 0xfffffffc26ffffff, 0xef78c637bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bde318def7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xde31bc6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf78c6f1bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbde318def7bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef78c637bdef7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x1c5000000000000, 0x0, 0x0, 0x382800000000000, 0x0, 0x0,
        0x301c00000000000, 0x0, 0x0, 0x300b00000000000, 0x0, 0x0, 0x300301000000000, 0x0, 0x0,
        0x3000c0800000000, 0x0, 0x0, 0x300000d00000000, 0x0, 0x0, 0x300000380000000, 0x0, 0x0,
        0x300000340000000, 0x0, 0x0, 0x3000000e0000000])⟩

/-- The clauses of the refutation of the board 10_868. -/
def db10_868 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1598aca) (.leaf 0x28b0f5d)) (.fork
      (.leaf 0x2de16dcacb) (.leaf 0x1458))) (.fork (.fork (.leaf 0x28aeb6f) (.leaf 0xb78))
      (.leaf 0x51828acf5f))) (.fork (.fork (.fork (.leaf 0x28b3457) (.leaf 0xf5e))
      (.leaf 0x51828acf5d)) (.fork (.fork (.leaf 0x28c2b79) (.leaf 0x1463)) (.leaf 0x16f0b6e))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ebcf5c) (.leaf 0xf5d)) (.fork (.leaf 0x2de16dcacd)
      (.leaf 0x0))) (.fork (.fork (.leaf 0x28b2b6f) (.leaf 0x1461)) (.leaf 0x518a8b0f5f))) (.fork
      (.fork (.fork (.leaf 0x28c7461) (.leaf 0xb6f)) (.leaf 0x518a8b0f5d)) (.fork (.fork
      (.leaf 0x28c6b79) (.leaf 0x1456)) (.leaf 0x28b2f5d)))))

end RACatalog.S4N0.RA2997
