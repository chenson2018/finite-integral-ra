/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_904 of $2997_{3013}$

The board of the chart 904 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_904.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_904. -/
def board10_904 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x8611044110c28421, 0x822088220882208, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1906320c6306d6b5, 0x31bdef7bdef21083,
        0x6b43def78c6f7bde, 0xc64210631826b5ad, 0xbdef7bdef211ef78, 0x5ad0f7bde318c631,
        0x32106418c131ad6b, 0x6f7bdef211ef7bde, 0xd6b43de318c6f78c, 0x8c8320c6098c6b5a,
        0x7bde4211ef7bdef7, 0xb5ad0f78c6f78c6f, 0x6420c6304c6322d6, 0xde423def7bdef18c,
        0xad6b40c631bdef7b, 0x79063182632106b5, 0x423def7bc6318def, 0x6b5ad031bdef7bde,
        0xde418c13190641ad, 0x3def78c637bc637b, 0x5ad6b40c6f7bde42, 0x318c6098c632108b,
        0xef7bdef7bc6318c6, 0xd6b5ad0f7bde423d, 0xbde304c63210831a, 0x7bde318c6318def7,
        0xb5ad6b43de423def, 0xef782632108318c6, 0xc6318c6f7bdef7bd, 0x3def7bc2423def78,
        0x98c1f78def1bdef2, 0xffffffffffffffff, 0x8f7bdef1bfffffff, 0xe609bde37bc6f7bc,
        0xffffffffffffffff, 0x23def7bc4fffffff, 0xf84c6f78def1bdef, 0xffffffffffffffff,
        0x1ef7bdef0bffffff, 0x83ffffde318def79, 0xfffffffffffffff9, 0x47bdef7bc4ffffff,
        0x137ffff78c637bde, 0xfffffffffffffffe, 0x3def7bdef0bfffff, 0xfffffffc6378def2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xdfffffff18de37bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xffffffffc6f1bde4, 0xfffffffffff3183f, 0x1ef7bdef7bc6ffff,
        0xfffffffff1bc6f79, 0xfffffffffffcc137, 0x47bdef7bdef13fff, 0xfffffffffc6f1bde,
        0xffffffffffff098d, 0x3def1bdef7bc2fff, 0xfffffffff31bdef2, 0xffffffffff307fff,
        0x8f7bc6f7bdef13ff, 0xfffffffffcc6f7bc, 0xffffffffffc26fff, 0x7bc637bdef7bc2ff,
        0xffffffffff37bde4, 0xffffffffcc1fffff, 0x1ef18def7bdef13f, 0xffffffffffcdef79,
        0xfffffffff09bffff, 0xf78de37bdef7bc2f, 0xfffffffffff37bc8, 0xfffffff307ffffff,
        0x3de378def7bdef13, 0xfffffffffffcdef2, 0xfffffffc26ffffff, 0xef7bc631bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bdef18c6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xdef18c6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf7bc631bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbc631bdef7bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef18c6f7bdef7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x1c9000000000000, 0x0, 0x0, 0x183800000000000, 0x0, 0x0,
        0x181a00000000000, 0x0, 0x0, 0x380500000000000, 0x0, 0x0, 0x300301000000000, 0x0, 0x0,
        0x300081800000000, 0x0, 0x0, 0x300020a00000000, 0x0, 0x0, 0x3000001c0000000, 0x0, 0x0,
        0x3000001c0000000, 0x0, 0x0, 0x3000001c0000000])⟩

/-- The clauses of the refutation of the board 10_904. -/
def db10_904 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1598aca) (.leaf 0x1597)) (.leaf 0x3e99f38acb)) (.fork
      (.fork (.leaf 0x2b1af9d) (.leaf 0xfa6)) (.leaf 0x565ab18af3))) (.fork (.fork (.fork
      (.leaf 0x1f3ef9d) (.leaf 0xf9d)) (.leaf 0x3e99f38acd)) (.fork (.fork (.leaf 0x2b2efa7)
      (.leaf 0x0)) (.leaf 0x1f4cf9c)))) (.fork (.fork (.fork (.fork (.leaf 0x15e8af2)
      (.leaf 0x158c)) (.leaf 0x3ea1f3cacb)) (.fork (.fork (.leaf 0x2b1af9f) (.leaf 0xfa8))
      (.leaf 0x565ab18af5))) (.fork (.fork (.fork (.leaf 0x1f52fa7) (.leaf 0xf9f))
      (.leaf 0x3ea1f3cacd)) (.fork (.leaf 0x2b2efa9) (.leaf 0x1f50f9e)))))

end RACatalog.S4N0.RA2997
