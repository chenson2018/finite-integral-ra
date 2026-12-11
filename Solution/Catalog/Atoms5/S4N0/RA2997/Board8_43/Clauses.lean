/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_43 of $2997_{3013}$

The board of the chart 43 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_43.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_43. -/
def board8_43 : Board :=
  ⟨28,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b584420828318, 0x7bdef7bdef7ad6b5,
        0xb588410448f7bdef, 0xef7bdef7ad6b5ad6, 0x8208888f7bdef7bd, 0xbdef7ad6b5ad6b58,
        0x1088f7bdef7bdef7, 0xf7ad6b5ad6b58411, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58222104,
        0xbdef7bdef7bdef7a, 0x20c6306d6b5ad0f7, 0x358c6318c6b21064, 0x609ad6b5ad031bc8,
        0xd635908418c8418c, 0xad6b5ad0f1bde318, 0x20d6b1908318c131, 0xb5ad03791e31ad64,
        0x6459063182631ad6, 0xd037bdeb2108b58d, 0x8c6304c6322d6b5a, 0x7bc645ac8b22c8b1,
        0x98c6422d6b5ad0f, 0x6b5916458c6318c6, 0xc841ad6b5ad0f23c, 0x2d6318c6320c1318,
        0x22d6b5ad0f78de42, 0x3191631826319083, 0xef7bc6478c6b18c6, 0xdef04c831ac6323d,
        0xbc6f7bc631bdef7b, 0xf8c63591645bdef7, 0xf7bdef18c6f78c60, 0x6322d641bdef7bc6,
        0xde37bc6f18c137ac, 0x8c641bdef7bc6f7b, 0x7bdef78263790635, 0xb1bdef7bc637bdef,
        0x6307c6f78c6b22c8, 0xdef7bc6f78de37bc, 0xbdef78c645ac831b, 0x7bc6f18def78de09,
        0x378d6b2116b1bdef, 0x6f7bde318c1f1bc6, 0xd64591631bdef7bc, 0xbdef182637bde378,
        0x590635bdef7bc6f1, 0x304c6f7bde318c8b, 0x631bdef7bc6f7bde, 0xc6f1bc6f1ac8b22c,
        0x3def7bc6f7bde09b, 0x7bdef18de31bdef2, 0xf7bc6fffe1f7bdef, 0xef78c6f7bc8f7bde,
        0xc6ffc3ff7bde31bd, 0xbde47bde31bdef7b, 0x87fff78de37bdef7, 0xf78c6f1bdef7bc6f,
        0xff7bdef78def791e, 0xfff]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1006c000000000, 0x0, 0x398000000000000, 0x0, 0x0, 0x20c3, 0x0, 0x70a000, 0x0,
        0x950040000, 0x0, 0x42800c0000000, 0x0, 0xc04180000000000, 0x0, 0x340000000000000, 0x802])⟩

/-- A part of `db8_43`. -/
def db8_43_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x2ed953c0c3))
      (.leaf 0x56de70f35f)) (.fork (.fork (.leaf 0x26e736f) (.leaf 0x26e5368)) (.leaf 0x1be0b6d)))
      (.fork (.fork (.fork (.leaf 0x1908c82) (.leaf 0xf26)) (.leaf 0x139894045a1a108a7)) (.fork
      (.fork (.leaf 0x24c6bd5) (.leaf 0xcc1)) (.leaf 0x17a8b6b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1250926) (.leaf 0x792)) (.leaf 0x1500807)) (.fork (.fork (.leaf 0x22d295f)
      (.leaf 0x202d00c)) (.leaf 0x1e88c8d))) (.fork (.fork (.fork (.leaf 0x37e9becdf4)
      (.leaf 0x12d095e)) (.leaf 0x10f0807)) (.fork (.leaf 0x2fcacf7) (.leaf 0x1c6cda5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xecc764) (.leaf 0x1925)) (.leaf 0x1c3070d)) (.fork (.fork
      (.leaf 0x2fcf7e5) (.leaf 0x5fc2054bca)) (.leaf 0x1a34b7652f2518bf9))) (.fork (.fork (.fork
      (.leaf 0x19dace9) (.leaf 0x4e1a6f9002)) (.leaf 0x829405a01894f)) (.fork (.leaf 0x56b57aabb7)
      (.leaf 0x9c34df2004dcd)))) (.fork (.fork (.fork (.fork (.leaf 0x2a79534a98)
      (.leaf 0x26f137693049799da889)) (.leaf 0x137893045219d0887)) (.fork (.fork (.leaf 0x2052a6d)
      (.leaf 0x135f)) (.leaf 0x52ea910cbf))) (.fork (.fork (.fork (.leaf 0x22ab151)
      (.leaf 0x603a6e499a)) (.leaf 0x5f922a8ac3)) (.fork (.leaf 0x68d5e8af27)
      (.leaf 0xd1f4e19e4eac6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de)
      (.leaf 0xd1e)) (.leaf 0x68febbf5b7)) (.fork (.fork (.leaf 0x270f383) (.leaf 0x2ff56e2))
      (.leaf 0xbf3522a4b4bc5))) (.fork (.fork (.fork (.leaf 0x196ccb4) (.leaf 0x64424caced))
      (.leaf 0x2fc976c927)) (.fork (.fork (.leaf 0x4e957faba3) (.leaf 0xeef)) (.leaf 0x1e4cda5))))
      (.fork (.fork (.fork (.fork (.leaf 0x134099e) (.leaf 0x17e4bb6)) (.leaf 0x136e92b44f9bec87d))
      (.fork (.fork (.leaf 0x5fc537299b) (.leaf 0x1016)) (.leaf 0x946496a48ccab))) (.fork (.fork
      (.fork (.leaf 0x1df4ef8) (.leaf 0x137d)) (.leaf 0xa495222244a91)) (.fork (.leaf 0x5fc5c32dfb)
      (.leaf 0xaef4d79df2a9e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10fc87c)
      (.leaf 0x1a14cc4)) (.leaf 0xe5c6db)) (.fork (.fork (.leaf 0x644cf26775) (.leaf 0x1368))
      (.leaf 0x1a3eb7b531a52cc03))) (.fork (.fork (.fork (.leaf 0x1b4cda4) (.leaf 0x1259))
      (.leaf 0xbfd5229bf499b)) (.fork (.leaf 0x52559dacc5) (.leaf 0x5f92050df5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1700b7e) (.leaf 0x9bdc9824bcced)) (.leaf 0x138293545499e4891)) (.fork
      (.fork (.leaf 0x24b2a81) (.leaf 0x1355)) (.leaf 0xd1a5f9ab6ccf1))) (.fork (.fork (.fork
      (.leaf 0x24cb25f) (.leaf 0x2dd94bc)) (.leaf 0x1912bfd5b8a2d4adb)) (.fork (.leaf 0x577e52f247)
      (.leaf 0x14d8091))))))

/-- A part of `db8_43`. -/
def db8_43_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x6fd2f293340d7))
      (.leaf 0x5f9e70f373)) (.fork (.fork (.leaf 0x26f7379) (.leaf 0x2b59494))
      (.leaf 0x8104031ff0b81))) (.fork (.fork (.fork (.leaf 0x1930c96) (.leaf 0x4991ff0968))
      (.leaf 0xf246e3)) (.fork (.fork (.leaf 0x4dcd796ba3) (.leaf 0x14c7)) (.leaf 0x33d99d8c83))))
      (.fork (.fork (.fork (.fork (.leaf 0x12a094e) (.leaf 0x1913)) (.leaf 0x1dc082f)) (.fork
      (.fork (.leaf 0x291299b) (.leaf 0x99a)) (.leaf 0x82e40aa02cc97))) (.fork (.fork (.fork
      (.leaf 0x1bf6df7) (.leaf 0x4a5e48eba3)) (.leaf 0x9be4dca6d0a87)) (.fork (.leaf 0x68fda3ecf7)
      (.leaf 0xa634d51ddea94))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x100c804)
      (.leaf 0xdf0)) (.leaf 0xbf840a9794767)) (.fork (.fork (.leaf 0x45acf2672f) (.leaf 0x26e6df7))
      (.leaf 0x1a34b7652f2518bfd))) (.fork (.fork (.fork (.leaf 0x19eecf1) (.leaf 0x577a6bca9e))
      (.leaf 0x9cd4d7a6a896d)) (.fork (.leaf 0x2fcabcb) (.leaf 0xadb56b202cde1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x56d2b615acad4) (.leaf 0x9bb497a28cce6)) (.leaf 0x137893045219d0889))
      (.fork (.fork (.leaf 0x22aaac7) (.leaf 0x16ed)) (.leaf 0x5baab2ccd3))) (.fork (.fork (.fork
      (.leaf 0x24b7255) (.leaf 0x9b7495a27cdf6)) (.leaf 0x1912bfd5b8a2d4ad7)) (.fork
      (.leaf 0x5b8e0a7021) (.leaf 0x1924c8d644320d5aaa494dea4c40e1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0x1907)) (.leaf 0x13706e5)) (.fork (.fork
      (.leaf 0x2917489) (.leaf 0x26e725a)) (.leaf 0xbf3522a4b4bc7))) (.fork (.fork (.fork
      (.leaf 0x33619a8cd2) (.leaf 0x22aacf7)) (.leaf 0x3429988931)) (.fork (.leaf 0x2926bd5)
      (.leaf 0x9323fe1b86968)))) (.fork (.fork (.fork (.fork (.leaf 0x150ca84) (.leaf 0x116b))
      (.leaf 0x136e92b44f9bec87f)) (.fork (.fork (.leaf 0x403552aa6d) (.leaf 0xbb6))
      (.leaf 0x9d24dca6bccb5))) (.fork (.fork (.fork (.leaf 0x227f13d) (.leaf 0x37e979499a))
      (.leaf 0xad5565a258a9b)) (.fork (.leaf 0x324ae37) (.leaf 0xc074dc9e1a99a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1124890) (.leaf 0x1263)) (.leaf 0x25a12bc7fd)) (.fork (.fork
      (.leaf 0x224695f) (.leaf 0x17f1)) (.leaf 0x2b9153ca49))) (.fork (.fork (.fork
      (.leaf 0x1b9cdcc) (.leaf 0xee0)) (.leaf 0xc8956b29289a1)) (.fork (.leaf 0x2b56ced)
      (.leaf 0x1a3cc8d)))) (.fork (.fork (.fork (.fork (.leaf 0x5fe2fe97f0bf6) (.leaf 0xa6c))
      (.leaf 0x138293545499e4893)) (.fork (.fork (.leaf 0x56dd58ea9f) (.leaf 0xa95))
      (.leaf 0xee870b))) (.fork (.fork (.fork (.leaf 0x24d7269) (.leaf 0xbf3522a4b4bca))
      (.leaf 0x26412d0929)) (.fork (.leaf 0x522e6e7355) (.leaf 0x17440af))))))

/-- A part of `db8_43`. -/
def db8_43_2 : Bank ℕ :=
  .fork db8_43_0 db8_43_1

/-- A part of `db8_43`. -/
def db8_43_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x6fd2f293340d5))
      (.leaf 0x5bb674b369)) (.fork (.fork (.leaf 0x26f7377) (.leaf 0x15c8a9e))
      (.leaf 0x8104031ff0b7f))) (.fork (.fork (.fork (.leaf 0x191cc8c) (.leaf 0x1a35))
      (.leaf 0x8a9)) (.fork (.fork (.leaf 0x4d7d76eba3) (.leaf 0xcc4)) (.leaf 0x17a8b6d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1264930) (.leaf 0xd09)) (.leaf 0x1dc082d)) (.fork (.fork
      (.leaf 0x496d336969) (.leaf 0x5222244a94)) (.leaf 0x1e88c8f))) (.fork (.fork (.fork
      (.leaf 0x1bf6df5) (.leaf 0x176ca9e)) (.leaf 0x9be4dca6d0a85)) (.fork (.leaf 0x3236ced)
      (.leaf 0x1c6cda7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa) (.leaf 0xe18))
      (.leaf 0xbf840a9794765)) (.fork (.fork (.leaf 0x1a12793) (.leaf 0x414a02d00c))
      (.leaf 0xbfb))) (.fork (.fork (.fork (.leaf 0x33d99e4cf0) (.leaf 0x56dab59016))
      (.leaf 0x829405a018951)) (.fork (.leaf 0x577d80ebb7) (.leaf 0x9c34df2004dcf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2b19584ac0) (.leaf 0xc8d6442b5537a)) (.leaf 0x137692f45199cc889))
      (.fork (.fork (.leaf 0x41755caa6d) (.leaf 0x13a4)) (.leaf 0x52ea910cc1))) (.fork (.fork
      (.fork (.leaf 0x22ab153) (.leaf 0x9b64952278df4)) (.leaf 0x1912bfd5b8a2d4ad5)) (.fork
      (.leaf 0x4dce057003) (.leaf 0x1924c8d644320d5aaa494dea4c40df)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xdb46d8) (.leaf 0x774)) (.leaf 0x13706e3)) (.fork (.fork
      (.leaf 0x2737399) (.leaf 0x5f966e725a)) (.leaf 0xbf252224b0bc7))) (.fork (.fork (.fork
      (.leaf 0x3311980cbe) (.leaf 0x45559ee893)) (.leaf 0x2fc976c929)) (.fork (.fork
      (.leaf 0x2912bcb) (.leaf 0x0)) (.leaf 0x1e4cda7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1494a48) (.leaf 0x72e)) (.leaf 0x136c92a44f1be887f)) (.fork (.fork
      (.leaf 0x3fe5502a6d) (.leaf 0xa9f)) (.leaf 0x946496a48ccad))) (.fork (.fork (.fork
      (.leaf 0x1e1cf0c) (.leaf 0x5bb274b355)) (.leaf 0xad5565a258a99)) (.fork (.leaf 0x603dc6edfb)
      (.leaf 0xaef4d79df6a9e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1110886)
      (.leaf 0xbd4)) (.leaf 0x25a12bc7fb)) (.fork (.fork (.leaf 0x5b8d156879) (.leaf 0x204100c))
      (.leaf 0xc05))) (.fork (.fork (.fork (.leaf 0x1b88dc2) (.leaf 0xff9))
      (.leaf 0xc8956b292899f)) (.fork (.leaf 0x531da3ecc5) (.leaf 0x5f92050df7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f2978cbc4) (.leaf 0x878)) (.leaf 0x138093445419e0893)) (.fork (.fork
      (.leaf 0x52f55caa95) (.leaf 0x14bb)) (.leaf 0xd1a5f9ab6ccf3))) (.fork (.fork (.fork
      (.leaf 0x24cb261) (.leaf 0x4e6a6bd354)) (.leaf 0x26412d0927)) (.fork (.leaf 0x6446503265)
      (.leaf 0x17440ad))))))

/-- A part of `db8_43`. -/
def db8_43_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac0d4) (.leaf 0x19eccec))
      (.leaf 0x5fee737373)) (.fork (.fork (.leaf 0x270f381) (.leaf 0x4e926e535e))
      (.leaf 0xbf252224b0bc5))) (.fork (.fork (.fork (.leaf 0x1958caa) (.leaf 0x1320968))
      (.leaf 0xf246e5)) (.fork (.fork (.leaf 0x4df57aaba3) (.leaf 0xef1)) (.leaf 0x33d99d8c85))))
      (.fork (.fork (.fork (.fork (.leaf 0x12dc96c) (.leaf 0xd1a5f9ab6ccf6))
      (.leaf 0x136c92a44f1be887d)) (.fork (.fork (.leaf 0x2b2e991) (.leaf 0x1489))
      (.leaf 0x82e40aa02cc99))) (.fork (.fork (.fork (.leaf 0x1de0eee) (.leaf 0xba2))
      (.leaf 0xa495222244a8f)) (.fork (.leaf 0x5bddc6edf1) (.leaf 0xa634d51de2a94))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x105c82c) (.leaf 0x16f7)) (.leaf 0xe5c6d9)) (.fork (.fork
      (.leaf 0x320e775) (.leaf 0x1373)) (.leaf 0x1a3eb7b531a52cc01))) (.fork (.fork (.fork
      (.leaf 0x19eecf3) (.leaf 0xa80)) (.leaf 0x9cd4d7a6a896f)) (.fork (.leaf 0x5fed7e6bcb)
      (.leaf 0xadb56b202cde3)))) (.fork (.fork (.fork (.fork (.leaf 0x16d8b6a) (.leaf 0x9b8))
      (.leaf 0x138093445419e0891)) (.fork (.fork (.leaf 0x491d53ea81) (.leaf 0x14bc))
      (.leaf 0x5baab2ccd5))) (.fork (.fork (.fork (.leaf 0x24b7257) (.leaf 0x24b6969))
      (.leaf 0xad9)) (.fork (.leaf 0x5fee0a702b) (.leaf 0x14d808f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xe1870a) (.leaf 0xe36)) (.leaf 0x1c3070b)) (.fork (.fork
      (.leaf 0x297b4bb) (.leaf 0x4e6e6e7280)) (.leaf 0x1a34b7652f2518bf7))) (.fork (.fork (.fork
      (.leaf 0x19dace7) (.leaf 0x4a324b5246)) (.leaf 0x3429988933)) (.fork (.leaf 0x2b2ebb7)
      (.leaf 0x9323fe1b8a968)))) (.fork (.fork (.fork (.fork (.leaf 0x2a51520a8e) (.leaf 0xf44))
      (.leaf 0x137692f45199cc887)) (.fork (.fork (.leaf 0x405d53ea6d) (.leaf 0xae4))
      (.leaf 0x9d24dca6bccb7))) (.fork (.fork (.fork (.leaf 0x2293147) (.leaf 0x1bf499a))
      (.leaf 0x5f922a8ac1)) (.fork (.leaf 0x4a35e8aee1) (.leaf 0xc074dc9e1e99a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x45522a114c8a4) (.leaf 0x1493)) (.leaf 0x1500805)) (.fork (.fork
      (.leaf 0x225a95f) (.leaf 0x4172055016)) (.leaf 0x2b9153ca4b))) (.fork (.fork (.fork
      (.leaf 0x1bc4de0) (.leaf 0x128d)) (.leaf 0x10f0805)) (.fork (.leaf 0x5b8da16cd9)
      (.leaf 0x1a3cc8f)))) (.fork (.fork (.fork (.fork (.leaf 0x6033011804c00) (.leaf 0x1029))
      (.leaf 0x139894045a1a108a5)) (.fork (.fork (.leaf 0x2dd6ae5) (.leaf 0xcbf))
      (.leaf 0xee870d))) (.fork (.fork (.fork (.leaf 0x26e736d) (.leaf 0x17f0bf24dce4b4767))
      (.leaf 0x1be0b6b)) (.fork (.leaf 0x52f674b355) (.leaf 0x2ed953c0c1))))))

/-- A part of `db8_43`. -/
def db8_43_5 : Bank ℕ :=
  .fork db8_43_3 db8_43_4

/-- A part of `db8_43`. -/
def db8_43_6 : Bank ℕ :=
  .fork db8_43_2 db8_43_5

/-- The clauses of the refutation of the board 8_43. -/
def db8_43 : Bank ℕ :=
  db8_43_6

end RACatalog.S4N0.RA2997
