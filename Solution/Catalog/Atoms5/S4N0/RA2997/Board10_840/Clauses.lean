/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_840 of $2997_{3013}$

The board of the chart 840 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_840.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_840. -/
def board10_840 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4430882208828421, 0x822088220882218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x18c8320c6306d6b5, 0x318def7bdef79084,
        0x6b40c6f7bde31bde, 0xc64210631826b5ad, 0xbdef7bdef7908f78, 0x5ad0f7bde318c631,
        0x420c8318c131ad6b, 0xef7bdef7908f7bde, 0xd6b40c631bde31bd, 0x8c8418c6098c6b5a,
        0x7bdef2108f7bdef7, 0xb5ad0f78c631bdef, 0x631906304c6322d6, 0xde4211ef7bdef78c,
        0xad6b43def78c6f7b, 0x79083182631906b5, 0x423def7bdef78c6f, 0x6b5ad0318c6f7bde,
        0xc6318c1318c8422d, 0x3def7bdef78c6318, 0x5ad6b43def7bde42, 0xf78c6098c841906b,
        0xef78c6318c6f78c6, 0xd6b5ad0f7bde423d, 0xbde304c64190831a, 0x78c6f7bc6318c6f7,
        0xb5ad6b43de423def, 0xe3182631906320c8, 0xde31bdef7bde31bd, 0x3def7bc2423def7b,
        0xfcc137bc6f1bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff098def1bc6f7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307fff78c637bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc26fffde318def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1fffff31bc6f7bc8, 0xffffffffffffffcc, 0x3def7bdef13fffff, 0x9bffffcc6f1bdef2,
        0xfffffffffffffff0, 0xef7bdef7bc2fffff, 0xffffffff18def791, 0xfffffffffffe6307,
        0x7bdef7bdef1bffff, 0xffffffffc637bde4, 0xffffffffffff9826, 0x1ef7bdef7bc4ffff,
        0xbffffffff18def79, 0xffffffffffffe131, 0xf7bc6f7bdef0bfff, 0xfffffffffde37bc8,
        0xfffffffffcc60fff, 0x3def1bdef7bc6fff, 0xffffffffff78def2, 0xffffffffff304dff,
        0x8f7bc6f7bdef13ff, 0xffffffffffde37bc, 0xffffffffffc2637f, 0x7bde37bdef7bc2ff,
        0xffffffffff31bde4, 0xffffffffcc1fffff, 0x1ef78def7bdef13f, 0xffffffffffcc6f79,
        0xfffffffff09bffff, 0xf7bc631bdef7bc2f, 0xffffffffffff7bc8, 0xfffffff307ffffff,
        0x3def18c6f7bdef13, 0xffffffffffffdef2, 0xfffffffc26ffffff, 0xef18de37bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bc6378def7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xde378c6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf78de31bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbde37bc6f1bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef78def1bc6f7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xe5000000000000, 0x0, 0x0, 0xc3800000000000, 0x0, 0x0,
        0xc3400000000000, 0x0, 0x0, 0x1c0600000000000, 0x0, 0x0, 0x380081000000000, 0x0, 0x0,
        0x3000c0800000000, 0x0, 0x0, 0x300000700000000, 0x0, 0x0, 0x300000680000000, 0x0, 0x0,
        0x3000002c0000000, 0x0, 0x0, 0x300000094000000])⟩

/-- The clauses of the refutation of the board 10_840. -/
def db10_840 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x18ccc64) (.leaf 0x178b)) (.leaf 0x34c1a4cc65)) (.fork
      (.fork (.leaf 0x2f16d27) (.leaf 0xd26)) (.leaf 0x5e52f153e5))) (.fork (.fork (.fork
      (.leaf 0x1a66d31) (.leaf 0xd31)) (.leaf 0x34c1a4cc67)) (.fork (.fork (.leaf 0x2f2ad31)
      (.leaf 0x0)) (.leaf 0x1a60d26)))) (.fork (.fork (.fork (.fork (.leaf 0x1a52d27)
      (.leaf 0x1794)) (.leaf 0x34c9a50c65)) (.fork (.fork (.leaf 0x2f16d29) (.leaf 0xd28))
      (.leaf 0x5e52f153e7))) (.fork (.fork (.fork (.leaf 0x27cd3e4) (.leaf 0xd33))
      (.leaf 0x34c9a50c67)) (.fork (.leaf 0x2f2ad33) (.leaf 0x1a64d28)))))

end RACatalog.S4N0.RA2997
