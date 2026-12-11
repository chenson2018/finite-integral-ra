/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_902 of $2997_{3013}$

The board of the chart 902 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_902.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_902. -/
def board10_902 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4411044110c28421, 0x822088221844110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1906320c6306d6b5, 0xf18def7bdef21083,
        0x6b43def78c6f7bde, 0xc64210631826b5ad, 0x8def7bdef211ef78, 0x5ad0f7bde318c631,
        0x32106418c131ad6b, 0x637bdef211ef7bde, 0xd6b43de318c6f7bc, 0x908320c6098c6b5a,
        0x7bdef211ef7bdef7, 0xb5ad0318c6f78c63, 0x6420c6304c6322d6, 0xdef211ef7bdef18c,
        0xad6b40c631bdef7b, 0x79063182632106b5, 0xf211ef7bc6318def, 0x6b5ad031bdef7bde,
        0xde318c13190641ad, 0x11ef7bc637bc637b, 0x5ad6b43def7bde42, 0x318c6098c632108b,
        0xef7bdef7bc6318c6, 0xd6b5ad0f7bde423d, 0xbde304c63210831a, 0x7bdef18c6318def7,
        0xb5ad6b43de423def, 0xef782631908418c6, 0xdef18c6318def7bd, 0x3def7bc2423def7b,
        0x98c1f78def1bdef2, 0xffffffffffffffff, 0x8f7bdef1bfffffff, 0xe609bde37bc6f7bc,
        0xffffffffffffffff, 0x23def7bc4fffffff, 0xf84c6f78def1bdef, 0xffffffffffffffff,
        0x1ef7bdef0bffffff, 0x83ffffde318def79, 0xfffffffffffffff9, 0x47bdef7bc4ffffff,
        0x137ffff78c637bde, 0xfffffffffffffffe, 0x3def7bdef0bfffff, 0xfffffffc6378def2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xdfffffff18de37bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xfffffffcc6f1bde4, 0xffffffffffff983f, 0x1ef7bdef7bc4ffff,
        0xffffffff31bc6f79, 0xffffffffffffe137, 0xf7bc6f7bdef0bfff, 0xffffffffcc6f7bc8,
        0xffffffffffe60fff, 0x3def1bdef7bc4fff, 0xfffffffff31bdef2, 0xfffffffffff84dff,
        0xef18def7bdef0bff, 0xfffffffffcdef791, 0xfffffffff983ffff, 0x7bc637bdef7bc4ff,
        0xffffffffff37bde4, 0xfffffffffe137fff, 0xde378def7bdef0bf, 0xfffffffffffdef23,
        0xffffffcc60ffffff, 0xf78de37bdef7bc6f, 0xffffffffffff7bc8, 0xfffffff304dfffff,
        0x3de378def7bdef13, 0xffffffffffffdef2, 0xfffffffc2637ffff, 0xef7bc631bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bdef18c6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xdef18c6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf7bc631bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbde318def7bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef78c637bdef7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x1c9000000000000, 0x0, 0x0, 0x183800000000000, 0x0, 0x0,
        0x181a00000000000, 0x0, 0x0, 0x180d00000000000, 0x0, 0x0, 0x180301000000000, 0x0, 0x0,
        0x180081800000000, 0x0, 0x0, 0x380000a00000000, 0x0, 0x0, 0x3000001c0000000, 0x0, 0x0,
        0x3000001c0000000, 0x0, 0x0, 0x3000000e0000000])⟩

/-- The clauses of the refutation of the board 10_902. -/
def db10_902 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1bc4de0) (.leaf 0x178b)) (.leaf 0x3ab1d44de1)) (.fork
      (.fork (.leaf 0x2f16ea3) (.leaf 0xea2)) (.leaf 0x5e52f153e5))) (.fork (.fork (.fork
      (.leaf 0x1d5eead) (.leaf 0xead)) (.leaf 0x3ab1d44de3)) (.fork (.fork (.leaf 0x2f2aead)
      (.leaf 0x0)) (.leaf 0x1d58ea2)))) (.fork (.fork (.fork (.fork (.leaf 0x1d4aea3)
      (.leaf 0x1794)) (.leaf 0x3ab9d48de1)) (.fork (.fork (.leaf 0x2f16ea5) (.leaf 0xea4))
      (.leaf 0x5e52f153e7))) (.fork (.fork (.fork (.leaf 0x27cd3e4) (.leaf 0xeaf))
      (.leaf 0x3ab9d48de3)) (.fork (.leaf 0x2f2aeaf) (.leaf 0x1d5cea4)))))

end RACatalog.S4N0.RA2997
