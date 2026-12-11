/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_688 of $2997_{3013}$

The board of the chart 688 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_688.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_688. -/
def board10_688 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc220882208828421, 0x822088220886110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1908418c6306d6b5, 0x37bdef7bdef79083,
        0x6b43def78c6318c6, 0x83190631826b5ad, 0x8def7bdef7908f79, 0x5ad0318c6f7bde31,
        0x41908318c131ad6b, 0xef7bdef7908f7bde, 0xd6b40c6f78c631bd, 0x908320c6098c6b5a,
        0x7bdef7908f7bdef7, 0xb5ad0318c6f78c6f, 0xe32106304c631ad6, 0xdef2108f7bdef7bd,
        0xad6b43de318c6f7b, 0x18c63182631908b5, 0x4211ef7bdef78c63, 0x6b5ad0f7bdef7bde,
        0xc6318c131908322d, 0x3def7bde318c6f78, 0x5ad6b43def7bde42, 0x318c6098c8320c8b,
        0xef7bc631bde31bde, 0xd6b5ad0f7bde423d, 0xbde304c63210641a, 0x7bdef18c631bde31,
        0xb5ad6b43de423def, 0x6f7826318c642106, 0xdef7bdef78c6318c, 0x3def7bc2423def7b,
        0xfcc1f78c637bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff09bde318def7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307ff31bde37bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc26ffcc6f78def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1fffff378c6f7bc8, 0xffffffffffffffcc, 0x3def7bdef13fffff, 0x9bffffcde31bdef2,
        0xfffffffffffffff0, 0xef7bdef7bc2fffff, 0xfffffff31bc6f791, 0xfffffffffffff307,
        0x7bdef7bdef13ffff, 0xfffffffcc6f1bde4, 0xfffffffffffffc26, 0xdef7bdef7bc2ffff,
        0xfffffffff18def23, 0xffffffffff98c1ff, 0xf7bdef7bdef1bfff, 0xfffffffffc637bc8,
        0xffffffffffe609bf, 0x3def7bdef7bc4fff, 0xffffffffff18def2, 0xfffffffffff84c6f,
        0xef78c6f7bdef0bff, 0xffffffffffdef791, 0xffffffff3183ffff, 0x7bde31bdef7bc6ff,
        0xfffffffffff7bde4, 0xffffffffcc137fff, 0x1ef78c6f7bdef13f, 0xfffffffffffdef79,
        0xfffffffff098dfff, 0xf78c6f1bdef7bc2f, 0xffffffffffff7bc8, 0xfffffff307ffffff,
        0x3de31bc6f7bdef13, 0xffffffffffffdef2, 0xfffffffc26ffffff, 0xef1bc6f1bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bc6f1bc6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xdef18de37bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf7bc6378def7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbdef78c637bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef7bde318def7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xce000000000000, 0x0, 0x0, 0xcc800000000000, 0x0, 0x0,
        0xc2c00000000000, 0x0, 0x0, 0xc0d00000000000, 0x0, 0x0, 0x1c0180000000000, 0x0, 0x0,
        0x380000c00000000, 0x0, 0x0, 0x300000d00000000, 0x0, 0x0, 0x300000540000000, 0x0, 0x0,
        0x3000001a0000000, 0x0, 0x0, 0x300000038000000])⟩

/-- A part of `db10_688`. -/
def db10_688_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1264930) (.leaf 0x1643))
      (.leaf 0x355f6f7)) (.fork (.leaf 0x2deab17) (.leaf 0x14c0a56))) (.fork (.fork
      (.leaf 0xb7b5bd2de56f0) (.leaf 0x29814ac983)) (.fork (.leaf 0x6abec7b579) (.leaf 0x16eb))))
      (.fork (.fork (.fork (.fork (.leaf 0x7c03df9ef8f7a) (.leaf 0x1640)) (.leaf 0x55e2adc979))
      (.fork (.leaf 0x2c83051) (.leaf 0x2af156e))) (.fork (.fork (.leaf 0x298ea61)
      (.leaf 0x531a9793e7)) (.fork (.leaf 0x32536e9) (.leaf 0xa60))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1304980) (.leaf 0x163f)) (.leaf 0x2c59618933)) (.fork (.leaf 0x298f051)
      (.leaf 0x355f6f4))) (.fork (.fork (.leaf 0x1aa5) (.leaf 0x414208cf73)) (.fork
      (.leaf 0x6abec87579) (.leaf 0x1929)))) (.fork (.fork (.fork (.fork (.leaf 0xb215902c7d63c)
      (.leaf 0x0)) (.leaf 0x6abb264a61)) (.fork (.leaf 0x64a608ef7d) (.leaf 0xb0c))) (.fork (.fork
      (.leaf 0x2af2b17) (.leaf 0x355ca61)) (.fork (.leaf 0x355f6f1) (.leaf 0x1aae)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x12f0976) (.leaf 0x163d)) (.leaf 0x2c59618931))
      (.fork (.leaf 0x297b047) (.leaf 0x162cb0c))) (.fork (.fork (.leaf 0x1933)
      (.leaf 0x414208cf71)) (.fork (.leaf 0x6abec7f579) (.leaf 0x1578)))) (.fork (.fork (.fork
      (.fork (.leaf 0x27cd3e4) (.leaf 0x1050)) (.leaf 0x6a93250a57)) (.fork (.leaf 0x64a608ef7b)
      (.leaf 0xb17))) (.fork (.fork (.leaf 0x2adeb0d) (.leaf 0x3250a57)) (.fork (.leaf 0x32536ed)
      (.leaf 0x14c7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ee4f70) (.leaf 0x1047))
      (.leaf 0x55e2adc977)) (.fork (.leaf 0x2adef7f) (.leaf 0x20a1046))) (.fork (.fork
      (.leaf 0x297aa57) (.leaf 0x531a9793e5)) (.fork (.leaf 0x32536e7) (.leaf 0xa57)))) (.fork
      (.fork (.fork (.leaf 0xb765baadd16e6) (.leaf 0x29814ac981)) (.fork (.leaf 0x64a608ef81)
      (.leaf 0x156f))) (.fork (.fork (.leaf 0x2dd6b0d) (.leaf 0x298d4bc)) (.fork (.leaf 0x355f6f3)
      (.leaf 0x14bc))))))

/-- The clauses of the refutation of the board 10_688. -/
def db10_688 : Bank ℕ :=
  db10_688_0

end RACatalog.S4N0.RA2997
