/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_842 of $2997_{3013}$

The board of the chart 842 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db10_842.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_842. -/
def board10_842 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x86110c2208828421, 0x8822088221844308, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x41906320c6306d6b,
        0x631bdef7bdef7908, 0xd031bde31bdef7bc, 0x106418c609ad6b5a, 0x7bdef7bde423de32,
        0xf78c631bde318def, 0x8318c131ad6b5ad0, 0xdef2108f7bde3190, 0xbde318c6f7bdef7b,
        0x182631ad6b5ad0f7, 0x47bdef7bde320c83, 0x6f78c6f7bdef7908, 0xc6322d6b5ad0f78c,
        0xbdef78c6320c6304, 0x7bdef7bc8423def7, 0x41ad6b5ad0f78c6f, 0xe31bde418c6098c6,
        0xde4211ef7bdef7bd, 0xad6b5ad031bdef7b, 0x7bde418c13190831, 0xf7bdef78c6318c6f,
        0x6b5ad031bdef7908, 0xc631826318c8422d, 0xbdef7bdef18c6318, 0x5ad0f7bde423def7,
        0x304c63210641ad6b, 0x6318c637bde31bde, 0xd0f7908f7bdef7bc, 0x8c8418c6322d6b5a,
        0x7bdef7bdef78c609, 0x423def78c6318def, 0xef1bdef23def7bc2, 0xfffffffffcc1378d,
        0xffffffffffffffff, 0x1bdef23def7bc4ff, 0xfffffffc26378def, 0xffffffffffffffff,
        0xde47bdef7bc2ffff, 0xfff307fff18de37b, 0xffffffffffffffff, 0x47bdef7bc4ffffff,
        0xf09bfff18de37bde, 0xffffffffffffffff, 0xbdef7bc2ffffffff, 0xfffff78c6f7bc8f7,
        0xfffffffffff98c1f, 0xef7bc6ffffffffff, 0xfff78c6f7bc8f7bd, 0xfffffffff9826fff,
        0x7bc4ffffffffffff, 0xf78c6f7bc8f7bdef, 0xfffffff84c6fffff, 0xc2ffffffffffffff,
        0xbc6f791ef7bdef7b, 0xfcc60ffffffffff1, 0xffffffffffffffff, 0x6f791ef7bdef7bc6,
        0xc137fffffffff1bc, 0xfffffffffffffffc, 0x791ef7bdef7bc4ff, 0x37fffffffff1bc6f,
        0xfffffffffffffc26, 0xdef1bdef7bc2ffff, 0xfffffffff1bdef23, 0xfffffffe6307ffff,
        0xf1bdef7bc6ffffff, 0xfffffff1bdef23de, 0xfffffe609bffffff, 0xbdef7bc4ffffffff,
        0xfffff1bdef23def1, 0xfffe131bffffffff, 0xef7bc2ffffffffff, 0xff37bde47bde37bd,
        0x83ffffffffffffff, 0x7bc6ffffffffff31, 0x37bde47bde37bdef, 0xffffffffffffffff,
        0xc4ffffffffff304d, 0xbde47bde37bdef7b, 0xffffffffffffff37, 0xffffffffff098dff,
        0x8f78c6f7bdef7bc2, 0xffffffffffff37bc, 0xfffffcc1ffffffff, 0x78c6f7bdef7bc4ff,
        0xffffffffff37bc8f, 0xfffc26ffffffffff, 0xc631bdef7bc2ffff, 0xfffffffff791ef7b,
        0x7ffffffffffffff, 0x31bdef7bc4fffff3, 0xfffffff791ef7bc6, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23def18de37, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23def18de37bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bc637bdef1bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbc637bdef1bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3a4000000000000, 0x0, 0x0, 0x6800000000000000, 0xc, 0x0,
        0x0, 0x7030, 0x0, 0x0, 0x3805000, 0x0, 0x0, 0x1c00404000, 0x0, 0x0, 0xe00080800000, 0x0,
        0x0, 0x300008300000000, 0x0, 0x0, 0x1c000000000, 0xc, 0x0, 0x6800000000000, 0x3000, 0x0,
        0x1840000000000000, 0xc00000])⟩

/-- A part of `db10_842`. -/
def db10_842_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27709da) (.leaf 0x338ece118b349e0aa8))
      (.fork (.leaf 0x3b573824df9) (.leaf 0x1762))) (.fork (.fork (.leaf 0x5129448)
      (.leaf 0x31f8c74)) (.leaf 0x3510ce0143f3e40e00))) (.fork (.fork (.fork (.leaf 0x3e54f91)
      (.leaf 0x3b4e5d8511e3e38c6e)) (.fork (.leaf 0xe6f575f) (.leaf 0x3388))) (.fork (.fork
      (.leaf 0x337f) (.leaf 0x18de)) (.leaf 0x18e8637967b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3440d0e) (.leaf 0x3b56ed318e9)) (.fork (.leaf 0x33714a85279) (.leaf 0xe09))) (.fork
      (.fork (.leaf 0xce2f389) (.leaf 0x63a18de)) (.leaf 0xada2b409f1))) (.fork (.fork (.fork
      (.leaf 0x47011be) (.leaf 0x3b5063ad4364a98ad6)) (.leaf 0x3ce9d46750f)) (.fork (.fork
      (.leaf 0x63a4adb) (.leaf 0x1765)) (.leaf 0xc7e31d0b8b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b6cad7) (.leaf 0xed63b4e63954344a90ad4)) (.fork (.leaf 0x5db4f9f) (.leaf 0xf9e)))
      (.fork (.fork (.leaf 0x62d18b2) (.leaf 0xce3b38449e0aa8)) (.leaf 0x351ace294493e68e0a)))
      (.fork (.fork (.fork (.leaf 0x40e9038) (.leaf 0xe6f18df)) (.fork (.leaf 0xed5d76b)
      (.leaf 0x0))) (.fork (.fork (.leaf 0x39c7) (.leaf 0x12aa)) (.leaf 0xed439c05d851203e40c70))))
      (.fork (.fork (.fork (.fork (.leaf 0x383ce09) (.leaf 0xd4394413e38dfe)) (.fork
      (.leaf 0xcda5431) (.leaf 0x2ac8aa8))) (.fork (.fork (.leaf 0xd44750f) (.leaf 0xada))
      (.leaf 0x12aa4a811c1))) (.fork (.fork (.fork (.leaf 0x4d4134e) (.leaf 0x3838e04))
      (.leaf 0xab22aa09dd)) (.fork (.fork (.leaf 0x5db4c7f) (.leaf 0x1437))
      (.leaf 0xf9e3e50eab)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa3)
      (.leaf 0x338ece118b549e0aa8)) (.fork (.leaf 0x3b57383cdf9) (.leaf 0xf95))) (.fork (.fork
      (.leaf 0x5d917625d8175e) (.leaf 0x350e3e38dfe)) (.leaf 0x3510ce014413e40e00))) (.fork (.fork
      (.fork (.leaf 0x3e7cf99) (.leaf 0xce218b349c8aa2)) (.fork (.leaf 0xe6f5765) (.leaf 0x1449)))
      (.fork (.fork (.leaf 0x351b) (.leaf 0x1431)) (.leaf 0xed439c05d7d1203e40c70)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3814dff) (.leaf 0xed6bb5063ad4364a98ad6)) (.fork (.leaf 0x637d431)
      (.leaf 0x3b50))) (.fork (.fork (.leaf 0xce3f38b) (.leaf 0xce3d8e9)) (.leaf 0xdf837b8d11)))
      (.fork (.fork (.fork (.leaf 0x4aad2a5) (.leaf 0x37e0dee)) (.leaf 0x3ce9ed5fb51)) (.fork
      (.fork (.leaf 0x350b2b6cab3) (.leaf 0x12a7)) (.leaf 0xe0e3810d1b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31d4c6f) (.leaf 0xed63b4e639d4344a90ad4)) (.fork (.leaf 0x637d2a1)
      (.leaf 0xf99))) (.fork (.fork (.leaf 0x3370cdbb36ccdab368) (.leaf 0x2b68ad0))
      (.leaf 0x351ace2944b3e68e0a))) (.fork (.fork (.fork (.leaf 0x4495121)
      (.leaf 0x3b50639d4364a98ad6)) (.leaf 0x39c1ce0736d)) (.fork (.fork (.leaf 0x3b5b)
      (.leaf 0x175f)) (.leaf 0xed439c05d951203e40c70)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3aa8ea8) (.leaf 0xce2944b3e68e0a)) (.fork (.leaf 0xd40d43b) (.leaf 0x4a09278)))
      (.fork (.fork (.leaf 0xf3abce8) (.leaf 0xad7)) (.leaf 0x143a50c1351))) (.fork (.fork (.fork
      (.leaf 0x50ed437) (.leaf 0x33803e54e05)) (.leaf 0x128249e11ad)) (.fork (.fork
      (.leaf 0x50ecdf9) (.leaf 0x3503)) (.leaf 0x112e449103b))))))

/-- A part of `db10_842`. -/
def db10_842_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27c09ee) (.leaf 0x3388cdf98b549c8aa2))
      (.fork (.leaf 0x3b57382cdf9) (.leaf 0xdee))) (.fork (.fork (.leaf 0x59e9678)
      (.leaf 0x3e78f94)) (.leaf 0x350ecdf94413e38dfe))) (.fork (.fork (.fork (.leaf 0x3e6cf99)
      (.leaf 0x3b4e5d9511e3e38c6e)) (.fork (.leaf 0xe6f5761) (.leaf 0x338b))) (.fork (.fork
      (.leaf 0x3507) (.leaf 0x12a1)) (.leaf 0xed3b9be5d7d11e3e38c6e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3468d18) (.leaf 0xed63b4e63ad4344a90ad4)) (.fork (.leaf 0x350b4aad283)
      (.leaf 0xe0b))) (.fork (.fork (.leaf 0xce3f389) (.leaf 0xed5f9c0)) (.leaf 0xdf837b8d0f)))
      (.fork (.fork (.fork (.leaf 0x49e5273) (.leaf 0x50e9430)) (.leaf 0x3cebed5fb4f)) (.fork
      (.fork (.leaf 0x33712b44aa9) (.leaf 0x12a5)) (.leaf 0xe0e3810d19))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e28b88) (.leaf 0xed6bb5063954364a98ad6)) (.fork (.leaf 0x5db512f)
      (.leaf 0xe0e))) (.fork (.fork (.leaf 0x63a98e863998e4) (.leaf 0x3518ce3d4493828e08))
      (.leaf 0x3518ce2144b3e60e08))) (.fork (.fork (.fork (.leaf 0x449511f)
      (.leaf 0x3b5063954364a98ad6)) (.leaf 0xed5d76f)) (.fork (.fork (.leaf 0x3b4d) (.leaf 0x143a))
      (.leaf 0xed3b9be5d9511e3e38c6e)))) (.fork (.fork (.fork (.fork (.leaf 0x383ce0b)
      (.leaf 0xce294493e68e0a)) (.fork (.leaf 0xcdbd431) (.leaf 0x3b58))) (.fork (.fork
      (.leaf 0xed47b4f) (.leaf 0xad5)) (.leaf 0x143a50c134f))) (.fork (.fork (.fork
      (.leaf 0x50ed435) (.leaf 0xce014413e54e05)) (.leaf 0x128249e11ab)) (.fork (.fork
      (.leaf 0x50c4def) (.leaf 0xdf9)) (.leaf 0x112e4491039)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b6cad5) (.leaf 0x39c6e6f18df)) (.fork (.leaf 0x5d8cf95)
      (.leaf 0xe05))) (.fork (.fork (.leaf 0x5db976c5da9768) (.leaf 0x4aa92a0))
      (.leaf 0x3518ce214493e60e08))) (.fork (.fork (.fork (.leaf 0x3e7cf9b)
      (.leaf 0xce218b549c8aa2)) (.fork (.leaf 0xed5d769) (.leaf 0x144b))) (.fork (.fork
      (.leaf 0x39bf) (.leaf 0x39bc)) (.leaf 0xed3b9be5d8511e3e38c6e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3814e01) (.leaf 0xd43943f3e38dfe)) (.fork (.leaf 0x63a543b) (.leaf 0x3b4f))) (.fork
      (.fork (.leaf 0x350ad423506d413502) (.leaf 0xad1)) (.leaf 0x12aa4a811bf))) (.fork (.fork
      (.fork (.leaf 0x4aad2a7) (.leaf 0xd4633883e60e08)) (.leaf 0xab22aa09db)) (.fork (.fork
      (.leaf 0x5d8cc75) (.leaf 0x1435)) (.leaf 0xf9e3e50ea9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31d4c71) (.leaf 0xed6bb50639d4364a98ad6)) (.fork (.leaf 0x63a52ab) (.leaf 0xf9b)))
      (.fork (.fork (.leaf 0xce17381) (.leaf 0xf3afb57)) (.leaf 0xada2b409ef))) (.fork (.fork
      (.fork (.leaf 0x46b11aa) (.leaf 0xed598e9)) (.leaf 0x3b59d467505)) (.fork (.fork
      (.leaf 0x637cad1) (.leaf 0x1761)) (.leaf 0xc7e31d0b89)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3e54f8f) (.leaf 0x3b4e5d7d11e3e38c6e)) (.fork (.leaf 0xd42543b)
      (.leaf 0x338849c8aa2))) (.fork (.fork (.leaf 0x336b) (.leaf 0x18e9)) (.leaf 0x18e86379679)))
      (.fork (.fork (.fork (.leaf 0x510143e) (.leaf 0x44b9124)) (.leaf 0x350ecdf943f3e38dfe))
      (.fork (.fork (.leaf 0x39bd3814def) (.leaf 0x3509)) (.leaf 0x3388cdf98b349c8aa2))))))

/-- A part of `db10_842`. -/
def db10_842_2 : Bank ℕ :=
  .fork db10_842_0 db10_842_1

/-- The clauses of the refutation of the board 10_842. -/
def db10_842 : Bank ℕ :=
  db10_842_2

end RACatalog.S4N0.RA2997
