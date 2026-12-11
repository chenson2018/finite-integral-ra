/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_781 of $2997_{3013}$

The board of the chart 781 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_781.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_781. -/
def board10_781 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x8611044308828421, 0x8822088611044308, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x31908320c6306d6b,
        0x631bdef7bdef7908, 0xd0f7bde318c637bc, 0x906418c609ad6b5a, 0x7bdef7bc8423de31,
        0xf7bde31bdef18def, 0x8318c131ad6b5ad0, 0xdef211ef7bde420c, 0x8c6f78c637bdef7b,
        0x182631ad6b5ad031, 0x47bdef7bde321063, 0x631bdef7bdef7908, 0xc6322d6b5ad0f78c,
        0xbdef78c6418c6304, 0x7bdef7bc8423def7, 0x41ad6b5ad031bdef, 0x631bde420c6098c6,
        0xdef211ef7bdef7bc, 0x2d6b5ad0318c6f7b, 0x78c6318c1318c832, 0x47bdef7bdef18def,
        0x6b5ad0f7bdef7908, 0xc63182631906422d, 0xbdef78c637bc6318, 0x5ad0f7bde423def7,
        0x304c64190831ad6b, 0xef78c6318def7bde, 0xd0f7908f7bdef18d, 0x8c6420c831ad6b5a,
        0x1bdef18def7bde09, 0x423def7bdef18c63, 0x6f1bdef23def7bc2, 0xfffffffffcc1f78c,
        0xffffffffffffffff, 0x1bdef23def7bc4ff, 0xfffffffc26f78c6f, 0xffffffffffffffff,
        0xde47bdef7bc2ffff, 0xfe6307fff78de37b, 0xffffffffffffffff, 0x47bdef7bc6ffffff,
        0x609bfff78de37bde, 0xfffffffffffffffe, 0xbdef7bc4ffffffff, 0x1bfff78de37bde47,
        0xfffffffffffffe13, 0xef7bc2ffffffffff, 0xff31bc6f7bc8f7bd, 0xfffffffff983ffff,
        0x7bc4ffffffffffff, 0x31bc6f7bc8f7bdef, 0xfffffff84dffffff, 0xc2ffffffffffffff,
        0x8def791ef7bdef7b, 0xfcc60ffffffffff1, 0xffffffffffffffff, 0xef791ef7bdef7bc6,
        0xc137fffffffff18d, 0xfffffffffffffffc, 0x791ef7bdef7bc4ff, 0x37fffffffff18def,
        0xfffffffffffffc26, 0xdef1bdef7bc2ffff, 0xffffffff37bdef23, 0xfffffffe6307ffff,
        0xf1bdef7bc6ffffff, 0xffffff37bdef23de, 0xfffffe609bffffff, 0xbdef7bc4ffffffff,
        0xffff37bdef23def1, 0xfffe131bffffffff, 0xef7bc2ffffffffff, 0xff31bde47bde37bd,
        0x83ffffffffffffff, 0x7bc4fffffffffff9, 0x31bde47bde37bdef, 0xffffffffffffffff,
        0xc2fffffffffff84d, 0xbc8f7bc6f1bdef7b, 0xfffffffffffffff7, 0xfffffffcc60fffff,
        0x8f7bc6f1bdef7bc6, 0xfffffffffffff7bc, 0xfffffcc137ffffff, 0x7bc6f1bdef7bc4ff,
        0xfffffffffff7bc8f, 0xfffc2637ffffffff, 0xde31bdef7bc2ffff, 0xfffffffff791ef78,
        0x7ffffffffffffff, 0x31bdef7bc4fffff3, 0xfffffff791ef78de, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23de378c6f7, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23de378c6f7bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bde31bc6f7bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbde31bc6f7bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x334000000000000, 0x0, 0x0, 0x2800000000000000, 0x1c, 0x0,
        0x0, 0x60d0, 0x0, 0x0, 0x3806000, 0x0, 0x0, 0x1c00804000, 0x0, 0x0, 0x6000c0800000, 0x0,
        0x0, 0x380000140000000, 0x0, 0x0, 0x2c000000000, 0xc, 0x0, 0xb000000000000, 0x3000, 0x0,
        0xd00000000000000, 0xc00000])⟩

/-- The clauses of the refutation of the board 10_781. -/
def db10_781 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04) (.leaf 0x18cb)) (.leaf 0x3791bb4d05)) (.fork
      (.fork (.leaf 0x3196ddb) (.leaf 0xdda)) (.leaf 0x63531954e9))) (.fork (.fork (.fork
      (.leaf 0x1bcede5) (.leaf 0xde5)) (.leaf 0x3791bb4d07)) (.fork (.fork (.leaf 0x31aade5)
      (.leaf 0x0)) (.leaf 0x1bc8dda)))) (.fork (.fork (.fork (.fork (.leaf 0x1bbaddb)
      (.leaf 0x18d4)) (.leaf 0x3799bb8d05)) (.fork (.fork (.leaf 0x3196ddd) (.leaf 0xddc))
      (.leaf 0x63531954eb))) (.fork (.fork (.fork (.leaf 0x29d54e8) (.leaf 0xde7))
      (.leaf 0x3799bb8d07)) (.fork (.leaf 0x31aade7) (.leaf 0x1bccddc)))))

end RACatalog.S4N0.RA2997
