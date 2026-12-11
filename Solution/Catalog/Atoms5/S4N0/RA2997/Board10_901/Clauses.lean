/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_901 of $2997_{3013}$

The board of the chart 901 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_901.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_901. -/
def board10_901 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc220882208828421, 0x822088221844110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1906320c6306d6b5, 0xf18c6f7bdef79084,
        0x6b40c6f78c6f7bde, 0xc64210631826b5ad, 0x8def7bdef7908f78, 0x5ad0f7bde318c631,
        0x32106418c131ad6b, 0x637bdef7908f7bde, 0xd6b43de318c6f7bc, 0x908320c6098c6b5a,
        0x7bdef7908f7bdef7, 0xb5ad0318c6f78c63, 0x6320c6304c6322d6, 0xdef2108f7bdef78c,
        0xad6b43de31bdef7b, 0x79063182632106b5, 0xf211ef7bde318c6f, 0x6b5ad031bdef7bde,
        0xde318c13190641ad, 0x11ef7bde31bde31b, 0x5ad6b43def7bde42, 0x318c6098c632108b,
        0xef7bdef7bde318c6, 0xd6b5ad0f7bde423d, 0xbde304c63210831a, 0x7bdef18c6318c6f7,
        0xb5ad6b43de423def, 0xe3182631906418c8, 0xdef18def78c6f7bd, 0x3def7bc2423def7b,
        0xfcc1378def1bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff098de37bc6f7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307fff78c637bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc26fffde318def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1ffffff18de37bc8, 0xffffffffffffffcc, 0x3def7bdef13fffff, 0x9bfffffc6378def2,
        0xfffffffffffffff0, 0xef7bdef7bc2fffff, 0xfffffff31bc6f791, 0xfffffffffffff307,
        0x7bdef7bdef13ffff, 0xfffffffcc6f1bde4, 0xfffffffffffffc26, 0xdef1bdef7bc2ffff,
        0xfffffffff1bdef23, 0xffffffffff98c1ff, 0xf7bc6f7bdef1bfff, 0xfffffffffc6f7bc8,
        0xffffffffffe609bf, 0x3def1bdef7bc4fff, 0xffffffffff1bdef2, 0xfffffffffff84c6f,
        0xef18def7bdef0bff, 0xfffffffffcdef791, 0xfffffffff983ffff, 0x7bc637bdef7bc4ff,
        0xffffffffff37bde4, 0xfffffffffe137fff, 0xde378def7bdef0bf, 0xfffffffffffdef23,
        0xffffffcc60ffffff, 0xf78de37bdef7bc6f, 0xffffffffffff7bc8, 0xfffffff304dfffff,
        0x3de378def7bdef13, 0xffffffffffffdef2, 0xfffffffc2637ffff, 0xef7bc631bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bdef18c6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xdef18c6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf7bc631bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbde378def1bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef78de37bc6f7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xe9000000000000, 0x0, 0x0, 0xc3800000000000, 0x0, 0x0,
        0xc1a00000000000, 0x0, 0x0, 0xc0d00000000000, 0x0, 0x0, 0x1c0101000000000, 0x0, 0x0,
        0x180081800000000, 0x0, 0x0, 0x380000a00000000, 0x0, 0x0, 0x3000001c0000000, 0x0, 0x0,
        0x3000001c0000000, 0x0, 0x0, 0x3000000a4000000])⟩

/-- The clauses of the refutation of the board 10_901. -/
def db10_901 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1598aca) (.leaf 0x1583)) (.leaf 0x3e71f24acb)) (.fork
      (.fork (.leaf 0x2b06f93) (.leaf 0xf92)) (.leaf 0x5632b04af3))) (.fork (.fork (.fork
      (.leaf 0x1f2af93) (.leaf 0xf9d)) (.leaf 0x3e71f24acd)) (.fork (.fork (.leaf 0x2b1af9d)
      (.leaf 0x0)) (.leaf 0x1f38f92)))) (.fork (.fork (.fork (.fork (.leaf 0x15e8af2)
      (.leaf 0x158c)) (.leaf 0x3e79f28acb)) (.fork (.fork (.leaf 0x2b06f95) (.leaf 0xf94))
      (.leaf 0x5632b04af5))) (.fork (.fork (.fork (.leaf 0x1f3ef9d) (.leaf 0xf9f))
      (.leaf 0x3e79f28acd)) (.fork (.leaf 0x2b1af9f) (.leaf 0x1f3cf94)))))

end RACatalog.S4N0.RA2997
