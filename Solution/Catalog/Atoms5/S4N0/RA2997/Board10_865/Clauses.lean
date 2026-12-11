/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_865 of $2997_{3013}$

The board of the chart 865 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_865.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_865. -/
def board10_865 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4411044308828421, 0x822088220882218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1908320c6306d6b5, 0x318def7bdef79083,
        0x6b43def78c631bde, 0xc64190631826b5ad, 0xbdef7bdef2108f78, 0x5ad0f7bde31bde31,
        0x41908318c131ad6b, 0xef7bdef211ef7bde, 0xd6b40c6f78c631bd, 0x908320c6098c6b5a,
        0x7bdef211ef7bdef7, 0xb5ad0318c6f78c6f, 0x6320c6304c6322d6, 0xde4211ef7bdef78c,
        0xad6b43de31bdef7b, 0x79083182631906b5, 0x423def7bdef18c6f, 0x6b5ad0318c6f7bde,
        0xc6318c131908322d, 0x3def7bc6318def78, 0x5ad6b43def7bde42, 0x318c6098c632108b,
        0xef7bdef7bc6318c6, 0xd6b5ad0f7bde423d, 0xbde304c64210631a, 0x78c6318c637bdef7,
        0xb5ad6b43de423def, 0xef782631906420c6, 0xde31bdef18c637bd, 0x3def7bc2423def7b,
        0xfcc1f78c6f1bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff09bde31bc6f7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307fff78de37bde4, 0xffffffffffffffe6,
        0x1ef7bdef1bffffff, 0x826fffde378def79, 0xfffffffffffffff9, 0x47bdef7bc4ffffff,
        0x131bfff78de37bde, 0xfffffffffffffffe, 0x3def7bdef0bfffff, 0xffffffcde31bdef2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xdffffff378c6f7bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xfffffffcc6f1bde4, 0xffffffffffff983f, 0x1ef7bdef7bc4ffff,
        0xffffffff31bc6f79, 0xffffffffffffe137, 0xf7bc6f7bdef0bfff, 0xfffffffffc6f7bc8,
        0xfffffffffcc60fff, 0x3def1bdef7bc6fff, 0xffffffffff1bdef2, 0xffffffffff304dff,
        0x8f7bc6f7bdef13ff, 0xffffffffffc6f7bc, 0xffffffffffc2637f, 0x7bde37bdef7bc2ff,
        0xffffffffff31bde4, 0xffffffffcc1fffff, 0x1ef78def7bdef13f, 0xffffffffffcc6f79,
        0xfffffffff09bffff, 0xf78c6f1bdef7bc2f, 0xffffffffffff7bc8, 0xfffffff307ffffff,
        0x3de31bc6f7bdef13, 0xffffffffffffdef2, 0xfffffffc26ffffff, 0xef7bc631bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bdef18c6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xde318def7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf78c637bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbde378c6f7bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef78de31bdef7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xcd000000000000, 0x0, 0x0, 0x1c2800000000000, 0x0, 0x0,
        0x182c00000000000, 0x0, 0x0, 0x180d00000000000, 0x0, 0x0, 0x380101000000000, 0x0, 0x0,
        0x3000c0800000000, 0x0, 0x0, 0x300000d00000000, 0x0, 0x0, 0x3000001c0000000, 0x0, 0x0,
        0x300000380000000, 0x0, 0x0, 0x3000000b0000000])⟩

/-- The clauses of the refutation of the board 10_865. -/
def db10_865 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x18e0c6e) (.leaf 0x1a88d3a)) (.leaf 0x3511a74c6f))
      (.fork (.fork (.leaf 0x294ed3b) (.leaf 0xd45)) (.leaf 0x52c294d3dd))) (.fork (.fork (.fork
      (.leaf 0x29534a7) (.leaf 0x14b2)) (.leaf 0x52c294d3db)) (.fork (.fork (.leaf 0x2962d45)
      (.leaf 0xd3a)) (.leaf 0x29614a6)))) (.fork (.fork (.fork (.fork (.leaf 0x27b93da)
      (.leaf 0x14a9)) (.leaf 0x3511a74c71)) (.fork (.fork (.leaf 0x2952d3b) (.leaf 0x14a6))
      (.leaf 0x52ca9513dd))) (.fork (.fork (.fork (.leaf 0x29674b1) (.leaf 0x14b1))
      (.leaf 0x52ca9513db)) (.fork (.fork (.leaf 0x2966d45) (.leaf 0x0)) (.leaf 0x29654a8)))))

end RACatalog.S4N0.RA2997
