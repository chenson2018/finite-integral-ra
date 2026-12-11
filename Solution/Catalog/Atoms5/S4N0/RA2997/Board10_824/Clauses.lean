/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_824 of $2997_{3013}$

The board of the chart 824 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_824.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_824. -/
def board10_824 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x8611044308828421, 0x8822088611044308, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x418c8320c6306d6b,
        0x631bdef7bdef7908, 0xd031bdef78c637bc, 0x906418c609ad6b5a, 0x7bdef7bc8423de31,
        0xf7bde31bdef18def, 0x8318c131ad6b5ad0, 0xdef211ef7bde3210, 0x8c6318c637bdef7b,
        0x182631ad6b5ad0f7, 0x47bdef7bde419063, 0xe31bdef7bdef7908, 0xc6322d6b5ad031bd,
        0xbdef78c6320c6304, 0x7bdef7bc8423def7, 0x41ad6b5ad0f78c6f, 0x631bde420c6098c6,
        0xdef211ef7bdef7bc, 0x2d6b5ad0318c6f7b, 0x78c6318c1318c832, 0x47bdef7bdef18def,
        0x6b5ad0f7bdef7908, 0xde318263190841ad, 0xbdef78c6318c631b, 0x5ad0f7bde423def7,
        0x304c6420c831ad6b, 0x631bdef18def7bde, 0xd0f7908f7bdef18c, 0x8c641906322d6b5a,
        0x78c637bdef78c609, 0x423def7bdef18def, 0x6f1bdef23def7bc2, 0xfffffffffcc137bc,
        0xffffffffffffffff, 0x1bdef23def7bc4ff, 0xfffffffc2637bc6f, 0xffffffffffffffff,
        0xde47bdef7bc2ffff, 0xfe6307fff78de37b, 0xffffffffffffffff, 0x47bdef7bc6ffffff,
        0x609bfff78de37bde, 0xfffffffffffffffe, 0xbdef7bc4ffffffff, 0x1bfff78de37bde47,
        0xfffffffffffffe13, 0xef7bc2ffffffffff, 0xfff18c6f7bc8f7bd, 0xfffffffff983ffff,
        0x7bc4ffffffffffff, 0xf18c6f7bc8f7bdef, 0xfffffff84dffffff, 0xc2ffffffffffffff,
        0x8def791ef7bdef7b, 0xfcc60fffffffff37, 0xffffffffffffffff, 0xef791ef7bdef7bc6,
        0xc137ffffffff378d, 0xfffffffffffffffc, 0x791ef7bdef7bc4ff, 0x37ffffffff378def,
        0xfffffffffffffc26, 0xdef1bdef7bc2ffff, 0xfffffffff1bdef23, 0xfffffffe6307ffff,
        0xf1bdef7bc6ffffff, 0xfffffff1bdef23de, 0xfffffe609bffffff, 0xbdef7bc4ffffffff,
        0xfffff1bdef23def1, 0xfffe131bffffffff, 0xef7bc2ffffffffff, 0xff31bde47bde37bd,
        0x83ffffffffffffff, 0x7bc4fffffffffff9, 0x31bde47bde37bdef, 0xffffffffffffffff,
        0xc2fffffffffff84d, 0xbc8f7bc6f1bdef7b, 0xfffffffffffffff7, 0xfffffffcc60fffff,
        0x8f7bc6f1bdef7bc6, 0xfffffffffffff7bc, 0xfffffcc137ffffff, 0x7bc6f1bdef7bc4ff,
        0xfffffffffff7bc8f, 0xfffc2637ffffffff, 0xc637bdef7bc2ffff, 0xfffffffff791ef78,
        0x7ffffffffffffff, 0x37bdef7bc4fffff3, 0xfffffff791ef78c6, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23de31bc6f7, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23de31bc6f7bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bde378def1bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbde378def1bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x394000000000000, 0x0, 0x0, 0x2800000000000000, 0x1c, 0x0,
        0x0, 0x6070, 0x0, 0x0, 0x380a000, 0x0, 0x0, 0x1c00404000, 0x0, 0x0, 0x6000c0800000, 0x0,
        0x0, 0x380000140000000, 0x0, 0x0, 0x38000000000, 0xc, 0x0, 0xd000000000000, 0x3000, 0x0,
        0xa40000000000000, 0xc00000])⟩

/-- The clauses of the refutation of the board 10_824. -/
def db10_824 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x13cc9e4) (.leaf 0x22090fa)) (.leaf 0x2b115749e5))
      (.fork (.fork (.leaf 0x21f6abb) (.leaf 0x10fd)) (.leaf 0x44121f5027))) (.fork (.fork (.fork
      (.leaf 0x21fb0fb) (.leaf 0xaba)) (.leaf 0x44121f5025)) (.fork (.fork (.leaf 0x220aac5)
      (.leaf 0x1106)) (.leaf 0x1588aba)))) (.fork (.fork (.fork (.fork (.leaf 0x204d024)
      (.leaf 0xac5)) (.leaf 0x2b115749e7)) (.fork (.fork (.leaf 0x21faabb) (.leaf 0x1104))
      (.leaf 0x441a1f9027))) (.fork (.fork (.fork (.leaf 0x220f105) (.leaf 0x10fb))
      (.leaf 0x441a1f9025)) (.fork (.fork (.leaf 0x220eac5) (.leaf 0x0)) (.leaf 0x220d0fc)))))

end RACatalog.S4N0.RA2997
