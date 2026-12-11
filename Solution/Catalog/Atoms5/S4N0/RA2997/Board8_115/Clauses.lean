/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_115 of $2997_{3013}$

The board of the chart 115 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_115.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_115. -/
def board8_115 : Board :=
  ⟨32,
    (words [0x842108410842101, 0x44110441104430a1, 0x8442082820882218, 0x7bdef7ad6b5ad6b5,
        0xf7bdef7bdef7bdef, 0x6b5ad6b588410448, 0xdef7bdef7bdef7ad, 0x88208888f7bdef7b,
        0x7bdef7ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x6b5ad6b584111088, 0xdef7bdef7bdef7ad,
        0x82221048f7bdef7b, 0x7bdef7ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x632106306d6b5ad0,
        0xc6318def7bc8420c, 0xad6b5ad0f7bdef7b, 0x211ef78c8420c609, 0xf78c6318c637bdef,
        0x8418c131ad6b5ad0, 0xdef7bc847bdef790, 0x2d6b5ad0318c6318, 0x7bc6319083182632,
        0x318c6f7bdef211ef, 0x6304c6422d6b5ad0, 0xc847bdef18c63190, 0xad6b5ad031bdef7b,
        0x18def78c6098c841, 0xf7bde4211ef7bc63, 0x13190841ad6b5ad0, 0xdef18c6318def78c,
        0xad6b5ad0f7908f7b, 0x7bdef78263210831, 0x423def7bc6318c63, 0xef18def23def7bc2,
        0xffffffffffe6307d, 0x3def7bc6ffffffff, 0xffe609bdef18def2, 0xffffffffffffffff,
        0xef18def23def7bc4, 0xffffffffffe131bd, 0xbdef7bc2ffffffff, 0x983ffffc631bde47,
        0xffffffffffffffff, 0x631bde47bdef7bc4, 0xffffffff84dffffc, 0xbdef7bc2ffffffff,
        0xffffffcc637bc8f7, 0xfffffffffffffe60, 0x637bc8f7bdef7bc4, 0xfffffe137fffffcc,
        0xbdef7bc2ffffffff, 0xffffffcc6f791ef1, 0xfffffffffff983ff, 0x6f791ef1bdef7bc4,
        0xfff84dffffffffcc, 0xbdef7bc2ffffffff, 0xffffffcdef23de31, 0xffffffffe60fffff,
        0xef23de31bdef7bc4, 0xe137ffffffffffcd, 0xbdef7bc2ffffffff, 0xfffffffde47bc637,
        0xfffff3183fffffff, 0xe47bc637bdef7bc6, 0xdffffffffffffffd, 0xbdef7bc4fffff304,
        0xfffffffde47bc637, 0xfffff098dfffffff, 0x8f78c637bdef7bc2, 0xfffffffffffffffc,
        0xbdef7bc4ffcc1fff, 0xfffffffc8f78c637, 0xffc26fffffffffff, 0xef18c6f7bdef7bc2,
        0xffffffffffffffd1, 0xbdef7bc4307fffff, 0xffffffd1ef18c6f7, 0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x1c60000000000, 0x0, 0x0, 0x61c00, 0x0, 0x18380000000000, 0x0, 0x0, 0x603040, 0x0,
        0x18020c000000000, 0x0, 0x0, 0xe000180, 0x0, 0x3000038000000000, 0x0, 0x0, 0xc0000700])⟩

/-- A part of `db8_115`. -/
def db8_115_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf
      (words [0x832600840042009a, 0x4d473494cfd301c9, 0xea0fa639a0e66353, 0x25d014c143a10e63,
      0x18d2623174]))) (.leaf 0x1b4b54154d5)) (.fork (.leaf 0x394c953)
      (.leaf 0x18fc63a18d463298b662897445311384))) (.fork (.fork (.leaf 0x6d9db65)
      (.leaf 0x3ea0f9e3e507fd)) (.fork (.leaf 0x1b3b360cd55)
      (.leaf 0x21b2630902e3bf8ea33624d5033f4c4a2c24ae1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f80fde) (.leaf 0xe51)) (.leaf 0x1b7168c59d7)) (.fork (.leaf 0x683cb13)
      (.leaf 0x7210ea32c24a6829787d4))) (.fork (.fork (.leaf 0xb1122447d3)
      (.leaf 0x1f0c773114c361c88c)) (.fork (.leaf 0x1a114044fcb) (.leaf 0x6d251494024fd5)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f90be2) (.leaf 0x1c874030c57274c099))
      (.leaf 0x1b476315897)) (.fork (.leaf 0x1b67279c997) (.leaf 0x68b902e3bb8b31))) (.fork (.fork
      (.leaf 0x13c50424099) (.leaf 0x1a1663591564058b11)) (.fork (.leaf 0x6d14e9b)
      (.leaf 0x86c21ae8685ca5677d8fa40e90073680d5e33f0ade)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e0d77d) (.leaf 0x1b526cf98c9)) (.leaf 0x20756db5b3f)) (.fork (.leaf 0x1a013104c11)
      (.leaf 0x6809a0067f99fc))) (.fork (.fork (.leaf 0x54cc8b5) (.leaf 0x1b6a6d80fd52b6899a))
      (.fork (.leaf 0x1a11454510b) (.leaf 0x81458d162fd1504040d463510c4c2c409bd2230881)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x264498d) (.leaf 0x8bca2f0685cd5027bc9d1))
      (.leaf 0x18d75e55745)) (.fork (.leaf 0x58ec9bd) (.leaf 0x81f20687c01c806801780540009a)))
      (.fork (.fork (.leaf 0x207e81f207a81e2076) (.leaf 0x17b659d89fd)) (.fork
      (.leaf 0x2193364cd89) (.leaf 0x1c9c6774991)))) (.fork (.fork (.fork (.fork (.leaf 0x458515b)
      (.leaf 0x18d7)) (.leaf 0x21b168c5a09)) (.fork (.leaf 0xef931e4bb1) (.leaf 0x103840b8cfa)))
      (.fork (.fork (.leaf 0x493c851) (.leaf 0x1a1268219fe3a3498c)) (.fork (.leaf 0x21bd40fd00b)
      (.leaf 0x6d1da076768d87353499b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3624d87)
      (.leaf 0x721d0073ffc9a5)) (.leaf 0x2061637d8c1)) (.fork (.leaf 0x3a8cae3)
      (.leaf 0x22f686d8efd))) (.fork (.fork (.leaf 0x1b3d) (.leaf 0x19dc6748c0f)) (.fork
      (.leaf 0x10e33e8cf85) (.leaf 0x1b3f63098974531103)))) (.fork (.fork (.fork (.leaf 0x63fd8fd)
      (.leaf 0x21b972e5c87)) (.fork (.leaf 0x10093624cfd)
      (.leaf 0x63598d4632914644f1101404cfcd3e14d472618847))) (.fork (.fork (.leaf 0x1cb122c4861)
      (.leaf 0x18fa63c11013508c02)) (.fork (.leaf 0x8bf5157) (.leaf 0x1c9071f1a17681c9a5))))))

/-- A part of `db8_115`. -/
def db8_115_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234887) (.leaf
      (words [0xdb266c981041c09a, 0xea439a0d803540a, 0xd114da4598efe3bf, 0xd6d59a17675d8d45,
      0x21a08179b5]))) (.leaf 0x1a3159b560f)) (.fork (.leaf 0x48ac94f)
      (.leaf 0x453100c3630c4c2230109))) (.fork (.fork (.leaf 0x7735dcb) (.leaf 0x5d3960e353898d))
      (.fork (.leaf 0x1c853624d65) (.leaf 0x19d7625cfd7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43cd0f1) (.leaf 0x1251)) (.leaf 0x1dd9687d9eb)) (.fork (.leaf 0x20532c4caff)
      (.leaf 0x86e98f1631914a351cc4b301cb08))) (.fork (.fork (.leaf 0x365c895)
      (.leaf 0xd903618d7c33cca66)) (.fork (.leaf 0x1dc3400cfef) (.leaf 0x1c7f2b849a1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x33c8cf0) (.leaf 0x99)) (.leaf 0x1c8f635d89f)) (.fork
      (.leaf 0x22e527949d1) (.leaf 0x19ea4430d4d263084c))) (.fork (.fork (.leaf 0x1761)
      (.leaf 0x3578d5433e8ba7)) (.fork (.leaf 0x1cb73bfcea3)
      (.leaf 0x814da1167fd13e3ff8d963650d5030f8afe274c87e)))) (.fork (.fork (.fork
      (.leaf 0x630d8c1) (.leaf 0x2051723dc7f)) (.fork (.leaf 0x7234c4b)
      (.leaf 0x21bc86c914c4528c4a))) (.fork (.fork (.leaf 0x1a03220484f) (.leaf 0x256c90b1033))
      (.fork (.leaf 0x20614585143) (.leaf 0x72709a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca9d) (.leaf 0x1c87685da0763458a4361cd64350c9a5)) (.leaf 0x207f5edd77f)) (.fork
      (.leaf 0x18f527d4987) (.leaf 0x58d0ff43ad09b5))) (.fork (.fork (.leaf 0x8bd62f1)
      (.leaf 0x5d4174643f0ab9)) (.fork (.leaf 0x12a93bace53) (.leaf 0x19df627d88d4404f87)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1606581160258015fe) (.leaf 0x721d9fc631d006))
      (.leaf 0x1c7f6cedb1f)) (.fork (.leaf 0x14c13004be3) (.leaf 0x53694d853594d4))) (.fork (.fork
      (.leaf 0x4f5c895) (.leaf 0x8aa22807fb)) (.fork (.leaf 0x150f455d0e5)
      (.leaf 0x20537c29b706cfda1e6839a0c67f91523a64d563544997262c947))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a64e97) (.leaf 0x88c)) (.leaf 0x22f163c58d3)) (.fork
      (.leaf 0x15072c1caa3) (.leaf 0x207844fcd7c30f0afc))) (.fork (.fork (.leaf 0x86bc107)
      (.leaf 0x1c9a6d6915a317489a)) (.fork (.leaf 0x15054024fa9)
      (.leaf 0x207281b1a3168599ff26408b52258851)))) (.fork (.fork (.fork (.leaf 0x6885a1d)
      (.leaf 0x219d8176049)) (.fork (.leaf 0x18cd3634d47) (.leaf
      (words [0x3e3028b092b9499e, 0x4ea035f8d50352cc, 0x50914040090003f3, 0x5680d9df67618a04,
      0x707269c8771fda3, 0x2])))) (.fork (.fork (.leaf 0x257f22fc8ab)
      (.leaf 0x86e21ae4524d863118b06)) (.fork (.leaf 0x1b514f45395) (.leaf 0x1a094519006))))))

/-- A part of `db8_115`. -/
def db8_115_2 : Bank ℕ :=
  .fork db8_115_0 db8_115_1

/-- A part of `db8_115`. -/
def db8_115_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c845)
      (.leaf 0x5325394302c9a52644850)) (.leaf 0x18c15905605)) (.fork (.leaf 0x1103260c947)
      (.leaf 0x3e10e442510804))) (.fork (.fork (.leaf 0x7275c9b) (.leaf 0x53e93ba49e8881)) (.fork
      (.leaf 0x1b53364cd57) (.leaf
      (words [0x72b848b0221887e, 0x8d473130c4a310cb, 0xbd0063ff8ea335f, 0x767fd9da451913e4,
      0x81c5cb27211a0]))))) (.fork (.fork (.fork (.fork (.leaf 0x4055013) (.leaf 0x1c81))
      (.leaf 0x1c91685d9dd)) (.fork (.leaf 0x1c792be4ae5) (.leaf 0x269099a))) (.fork (.fork
      (.leaf 0x3154895) (.leaf 0x1f2e77b8db127b88ae)) (.fork (.leaf 0x1b7940e4fd5)
      (.leaf 0x6cecc40))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x310cc3f)
      (.leaf 0x21b2723d9ff53251423f7cea33594d603578d552b7899b2234881)) (.leaf 0x1c7162cd8a5))
      (.fork (.leaf 0x1cb527d49a5) (.leaf 0x1c7c44f0ffc310c87c))) (.fork (.fork (.leaf 0x1519)
      (.leaf 0x1a2e63b902e3bb8b31)) (.fork (.leaf 0x722cea3) (.leaf 0x677d89f6234f87)))) (.fork
      (.fork (.fork (.leaf 0x625d893) (.leaf 0x21bb6dedb49)) (.fork (.leaf 0x6d14c4d)
      (.leaf 0x7c59f147c41f0e))) (.fork (.fork (.leaf 0x18c3220c847)
      (.leaf 0x819205a3ffcc3c2bf09bc)) (.fork (.leaf 0x6db5117) (.leaf
      (words [0x1327249bd21147d5, 0x18a240490083100b, 0xd15a1768218cd629, 0xc8125c9d7251c8e6,
      0x86b206]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27989e4)
      (.leaf 0x63f98f445a115e455114a45010fa43c10e643710d23518c06)) (.leaf 0x1b1f5d7d755)) (.fork
      (.leaf 0x5e3c9d1) (.leaf 0x138c4930d4c3030851))) (.fork (.fork (.leaf 0x86e61b7)
      (.leaf 0x3030c022ec8a5f)) (.fork (.leaf 0x10e53994e47)
      (.leaf 0x22f98bc9c947241b54625d1504050eff3550c573150ada2b60ad42208880)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4d91362) (.leaf 0x18cd)) (.leaf 0x22f368cda17)) (.fork
      (.leaf 0x4534c4b) (.leaf 0x6841a0667f098a))) (.fork (.fork (.leaf 0x4af48bf)
      (.leaf 0x8b8a1a28188ee9)) (.fork (.leaf 0x90f503f)
      (.leaf 0x1b4563458bf62918a245410104024ea52b80ad527449a026547d5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36c0dae) (.leaf 0x8644c54)) (.leaf 0x21a963a58cb)) (.fork
      (.leaf 0x48fca8f) (.leaf 0x8b89015))) (.fork (.fork (.leaf 0x771c107)
      (.leaf 0x7221b4845210083124888)) (.fork (.leaf 0x124d3f34f91)
      (.leaf 0x19df44f0ffc3130c40223088a)))) (.fork (.fork (.fork (.leaf 0x680d9fd)
      (.leaf 0x22f972e5c91)) (.fork (.leaf 0x14d53554d23) (.leaf 0x1c873a8cb072b889c7))) (.fork
      (.fork (.leaf 0x21bd22fc88b) (.leaf 0x1cba72c111f3580ae0)) (.fork (.leaf 0x18c54a25247)
      (.leaf 0x1a0b59196443538b092af4a682634913))))))

/-- A part of `db8_115`. -/
def db8_115_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9)
      (.leaf 0x8125ca567f18d163258a44540e993558d513500c4a2c40b072b5c99524707c8))
      (.leaf 0x1c8f594d623)) (.fork (.leaf 0x14db266c969)
      (.leaf 0x18fc63a18d462d98a25d114c44e10108))) (.fork (.fork (.leaf 0x7c5df15)
      (.leaf 0x1786591900636189c9)) (.fork (.leaf 0x7c04d83) (.leaf
      (words [0x4a3130c4a22d4883, 0x4ea33690d653540d, 0x43502f401cffe3bd, 0x2685da09679514d4,
      0xca47289a2e6891a2, 0x922e2867205e8161, 0x8b]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x450d141) (.leaf 0x98b)) (.leaf 0x206d68c59fd)) (.fork (.leaf 0xd413004ba7)
      (.leaf 0x67f98be44f8ffe))) (.fork (.fork (.leaf 0x1007221c7fb) (.leaf 0x17905e1977c39dcab6))
      (.fork (.leaf 0x207f40fd003) (.leaf 0x811cd8c35f4afd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3544d4d) (.leaf 0x114c4030d51)) (.leaf 0x1dcd63358af)) (.fork (.leaf 0xd892c24a69)
      (.leaf 0x5e2177e39dcab8))) (.fork (.fork (.leaf 0x18e3) (.leaf 0x17625d610fa2fe483a)) (.fork
      (.leaf 0x86b4ef5) (.leaf 0x817d8e063718c262f91434404f85)))) (.fork (.fork (.fork
      (.leaf 0x637d8dd) (.leaf 0x219f7275c85)) (.fork (.leaf 0xefb36eccf3) (.leaf
      (words [0xfe27f099a2660890, 0x8c572bf8ada2b609, 0xed0083640d7e355, 0x6ced15044f51154,
      0x8be60707241b7])))) (.fork (.fork (.leaf 0x1a2922ac84f) (.leaf 0x40e102e3e14cfa)) (.fork
      (.leaf 0x86b5149) (.leaf 0x6ce9a0d63258a43a64990)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2bf8afc) (.leaf
      (words [0xa426889942240881, 0xcc502c24ae12b509, 0x7618c7453100c401, 0x27201b5467fd9da6,
      0x8645c917215c8]))) (.leaf 0x1a3963e588b)) (.fork (.leaf 0x1a11274498b) (.leaf 0x6248ad9)))
      (.fork (.fork (.leaf 0x1255) (.leaf 0x19e66298aed)) (.fork (.leaf 0x18dd3b74e83)
      (.leaf 0x7231c8a72119df451d0093f2cfc1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167459c967059b966c) (.leaf 0x1260)) (.leaf 0x20476d15b3f)) (.fork
      (.leaf 0x18c13104c07) (.leaf 0x5d917625d7975c))) (.fork (.fork (.leaf 0x533c851)
      (.leaf 0x459915c3e1c946)) (.fork (.leaf 0x18bf44fd103)
      (.leaf 0x22e281a1b3f686915a44f4b112b5c9a525107d3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bd0ef23bc0eee) (.leaf 0x845)) (.leaf 0x1b3b680d9d7)) (.fork (.leaf 0x628cae5)
      (.leaf 0x81fa07445091403608c42))) (.fork (.fork (.leaf 0x99521547c9) (.leaf 0xc3830b8ba9))
      (.fork (.leaf 0x18c7401cfc1) (.leaf
      (words [0xa2264098e2600845, 0xcd8d3594ae426909, 0x4f91014030ffe36a, 0xf637189745251404,
      0xb4c6d29b4467fd9d, 0x8161c8571fd]))))) (.fork (.fork (.fork (.leaf 0x6cddb35)
      (.leaf 0x257d86f61a9)) (.fork (.leaf 0x67c4d51) (.leaf
      (words [0xd2c24afd2b8487e, 0xcd8935f0d50310cc, 0x30ffe3ff0fe03a8, 0xe86b207168bd13e4,
      0x86ca1a])))) (.fork (.fork (.leaf 0xb252794913) (.leaf 0x243690b115f)) (.fork
      (.leaf 0x19ff54054c9) (.leaf 0x1a16310088d))))))

/-- A part of `db8_115`. -/
def db8_115_5 : Bank ℕ :=
  .fork db8_115_3 db8_115_4

/-- A part of `db8_115`. -/
def db8_115_6 : Bank ℕ :=
  .fork db8_115_2 db8_115_5

/-- A part of `db8_115`. -/
def db8_115_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc87f0)
      (.leaf 0x2ec091f1f487c8041c099)) (.leaf 0x2053543d4fd)) (.fork (.leaf 0x3bd49f3)
      (.leaf 0x8041fe87f01f487c8))) (.fork (.fork (.leaf 0x6dfdb79)
      (.leaf 0x533138c4930d4c3030851)) (.fork (.leaf 0x1b453634d55)
      (.leaf 0x1b48681d9ff67698cd44f903040b8ffe3624d7d351c8b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x400d001) (.leaf 0x19df)) (.leaf 0x1c8568359dd)) (.fork (.leaf 0x1b452c1cad7)
      (.leaf 0xc4a225488c))) (.fork (.fork (.leaf 0x303c84f) (.leaf 0x7c49dd24548d972748892))
      (.fork (.leaf 0x1b3b3ff4fd7) (.leaf
      (words [0x442b58ad42658994, 0x4d603568d583518d, 0x3100a3f54e9b364, 0xe6345897453114a4,
      0x1b3])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3034c0b) (.leaf
      (words [0x664020d8d2b6c109, 0x94c44f293844a291, 0x3298b66289618584, 0x26d29b4963f18d46,
      0x21b]))) (.leaf 0x1b57635d89b)) (.fork (.leaf 0x1c85271c9a1) (.leaf 0x189e4400fc0301c840)))
      (.fork (.fork (.leaf 0x14bf) (.leaf 0x1a2463911643b90b25)) (.fork (.leaf 0x1b733bd4e99)
      (.leaf 0x18c86308d502b907d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5e5d791) (.leaf 0xfff))
      (.leaf 0x207f6de5b3b)) (.fork (.leaf 0x1a17315cc11) (.leaf 0x6da9b686d99b64))) (.fork (.fork
      (.leaf 0x175f217c837) (.leaf 0x1ca67270fe12b809a0)) (.fork (.leaf 0x1b454525115)
      (.leaf 0x8bf5a2e454d01733f0895)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26a89a8) (.leaf 0x8be19fc4f393c63544c462c209d326f49152250107))
      (.leaf 0x1a075e1d74b)) (.fork (.leaf 0x5d14987)
      (.leaf 0x1f0c773114c36a0d9e3624d623560d4e351088c))) (.fork (.fork
      (.leaf 0x21aa86a21a686921a2) (.leaf 0x9902618913)) (.fork (.leaf 0x26b936e4daf)
      (.leaf 0x257c95da1bd867a1987295c9d68458c240e8d5033f0c4a2b78107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12464911242490123e) (.leaf 0x19db)) (.leaf 0x22e56895a11)) (.fork
      (.leaf 0x4054c55) (.leaf 0x1b796d19a3f3bfcd473154ad4))) (.fork (.fork (.leaf 0x4a54897)
      (.leaf 0x1f147c29f003ad4af6)) (.fork (.leaf 0x22f140c5013)
      (.leaf 0x6cfd0092b58a6626fc99a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x365cd91)
      (.leaf 0x19ff315088c)) (.leaf 0x207b63ed8bf)) (.fork (.leaf 0x3ea4aa7)
      (.leaf 0x6d90fd52b50994))) (.fork (.fork (.leaf 0x1c75) (.leaf 0x7201b40450100030fc880))
      (.fork (.leaf 0x11213f84f87)
      (.leaf 0x7245b3e6c859df5e2113e4484ffe3ff0fe03658d943130adb26909802228883)))) (.fork (.fork
      (.fork (.leaf 0x67b59e9) (.leaf 0x22ef72c5c8f)) (.fork (.leaf 0x4584d9f)
      (.leaf 0x864605181249d1))) (.fork (.fork (.leaf 0x207d22fc881) (.leaf 0x1a3868b910d3528c0a))
      (.fork (.leaf 0x137f48fd21b) (.leaf 0x1b443a649c72654913))))))

/-- A part of `db8_115`. -/
def db8_115_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x225c893)
      (.leaf 0x864e04968419fc6330e993140c1126f4995264098224707c8)) (.leaf 0x1c7f58fd621)) (.fork
      (.leaf 0x12892724951) (.leaf 0xdaa3658d643540108))) (.fork (.fork (.leaf 0x7c05eff)
      (.leaf 0x177458d0ff43ad09b5)) (.fork (.leaf 0x1c9d3674d61)
      (.leaf 0x21bc86c9a0963210084018c4a)))) (.fork (.fork (.fork (.fork (.leaf 0x448111e)
      (.leaf 0x1246)) (.leaf 0x1f2f68bd9f3)) (.fork (.leaf 0x22f92ce4b11) (.leaf 0x19fc44f0ffc)))
      (.fork (.fork (.leaf 0xf8520147fb) (.leaf 0x455914c4508e45)) (.fork (.leaf 0x8164ffd)
      (.leaf 0x8160edf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3518d443508d40)
      (.leaf 0x13d3)) (.leaf 0x1c8f63558a5)) (.fork (.leaf 0xc512c44a5d) (.leaf 0x7cb8daf27b88ae)))
      (.fork (.fork (.leaf 0x189d) (.leaf 0xea43a68bb3)) (.fork (.leaf 0x81ccef5)
      (.leaf 0x7215b3f63258c23540b092b84ad4)))) (.fork (.fork (.fork (.leaf 0x18d663518d263418ce)
      (.leaf 0x21917245c87)) (.fork (.leaf 0x26b931e4c6f) (.leaf 0xd8c3578d503104ba829a088a)))
      (.fork (.fork (.leaf 0x1a0b222c851) (.leaf 0x8be22d0807)) (.fork (.leaf 0x219b456d147)
      (.leaf 0x224c880)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b5cad5)
      (.leaf 0x1b47451d007)) (.leaf 0x19df627d88b)) (.fork (.leaf 0x19dd2684991)
      (.leaf 0x17ae40b8eee36b89f5))) (.fork (.fork (.leaf 0x257495ca57095ba56c)
      (.leaf 0x19d26248ad9)) (.fork (.leaf 0x5414e63) (.leaf 0x8661a0963218c24020d50)))) (.fork
      (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf
      (words [0xc926f89442268106, 0xcd9e2c40afe2b789, 0x4090ee4030fdf3f5, 0x458f962258091534,
      0x1a06d45b3f67f165, 0x8bda]))) (.leaf 0x1c9d6d75b21)) (.fork (.leaf 0x1787311cbf7)
      (.leaf 0x5891622588161e))) (.fork (.fork (.leaf 0x4fcc8b5) (.leaf 0xeea3b80e3b)) (.fork
      (.leaf 0x5ecd0fd) (.leaf 0x11644568944))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b80ede3b70eda) (.leaf 0xd5f)) (.leaf 0x243363d58df)) (.fork (.leaf 0x5d14abd)
      (.leaf 0x3bf8ef4))) (.fork (.fork (.leaf 0x242f) (.leaf 0x1cb06dc103031c48b0)) (.fork
      (.leaf 0x188b3f2cfc1) (.leaf
      (words [0xe42b789f227c0991, 0xcd8d3594d503040a, 0x691caf7291a0d36a, 0x586ea1b886da1a68,
      0x243]))))) (.fork (.fork (.fork (.leaf 0x68d5a31) (.leaf 0x22db866e191)) (.fork
      (.leaf 0x19d53554d4b) (.leaf 0x86c9c84675d8c24020ea33540c4a2c24ae129a08bf))) (.fork (.fork
      (.leaf 0xae12684915) (.leaf 0x8be22ee454cd903140b10)) (.fork (.leaf 0x19d753554c9)
      (.leaf 0x1a1763f18f16341167266c88d))))))

/-- A part of `db8_115`. -/
def db8_115_9 : Bank ℕ :=
  .fork db8_115_7 db8_115_8

/-- A part of `db8_115`. -/
def db8_115_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220888021f887c) (.leaf
      (words [0x1f244c7c8041c09a, 0x4d5033e8b1326509, 0xea0fa639a0e66359, 0xc53554c143a10e63,
      0x723db40675588]))) (.leaf 0x18f159b5607)) (.fork (.leaf 0x112b26ac947)
      (.leaf 0x3a68d5a2b6899a))) (.fork (.fork (.leaf 0x72d5caf) (.leaf 0xabc2ac8913)) (.fork
      (.leaf 0x71c4d65) (.leaf 0xd503530cfc2ecca67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40f903c40e9038) (.leaf 0xc49)) (.leaf 0x1ca568959df)) (.fork (.leaf 0x1c852c1cae5)
      (.leaf 0x2138844))) (.fork (.fork (.leaf 0x3604881) (.leaf 0x225088a22007f3)) (.fork
      (.leaf 0x1c894024fe1) (.leaf 0x63098974530c42))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3154c51) (.leaf 0x114c3554ade2204099)) (.leaf 0x1c8563358a3)) (.fork
      (.leaf 0x207127c49bf) (.leaf 0x6d99166319c8a6))) (.fork (.fork (.leaf 0x591c107)
      (.leaf 0x9a02658946247c7ca)) (.fork (.leaf 0x723cea5)
      (.leaf 0x21916d519da67618c963098a15e217833540abc)))) (.fork (.fork (.fork (.leaf 0x62d58b3)
      (.leaf 0x2047721dc7d)) (.fork (.leaf 0x7204c41) (.leaf 0x8bd22f28bc22ee))) (.fork (.fork
      (.leaf 0x18df2284845) (.leaf 0x8ba22de4044c54)) (.fork (.leaf 0x1c8f4545121)
      (.leaf 0x18c23a8c9c7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x297ca5d)
      (.leaf 0x21b286ba1ac81f6049454d13d35f8c5430f8afe225488d)) (.leaf 0x1b575e5d75b)) (.fork
      (.leaf 0x18a52694987) (.leaf 0x17403f00e803500987))) (.fork (.fork (.leaf 0x8b7e2db)
      (.leaf 0x124848f8a93)) (.fork (.leaf 0x12633a8ce53) (.leaf
      (words [0x503128ade2b548af, 0x4d873600d613560d, 0xb90163bd0ef23a9, 0x744fd10140ed0304,
      0x9db67618cd455d14, 0xc1b6c6845a096801, 0x90b21bf867a1986d, 0x95ca432]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x14da53614d653514d2) (.leaf 0x18f0)) (.leaf 0x243368d5a1f)) (.fork
      (.leaf 0x124d3034bd1) (.leaf 0x6d118c64030d863584d503130c4a30f8b07))) (.fork (.fork
      (.leaf 0x4f04881) (.leaf 0x8bc21b081c0ef52cc09f0)) (.fork (.leaf 0x1293454d0d1)
      (.leaf 0x814d8d162fd15044f90103ff8d963650d463510c3e3018c042bf89be224087e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x39a4e67) (.leaf 0x1155)) (.leaf 0x21b763e58cd)) (.fork
      (.leaf 0x4e24a9b) (.leaf 0x63e11033500c00))) (.fork (.fork (.leaf 0x205b)
      (.leaf 0x7241b504541010314c890)) (.fork (.leaf 0x13833f0cf9b) (.leaf 0x18b24400845)))) (.fork
      (.fork (.fork (.leaf 0x6835a09) (.leaf 0x2193774ddc9)) (.fork (.leaf 0x629cd41)
      (.leaf 0x72e1cae3578ade))) (.fork (.fork (.leaf 0x22eb22ac897) (.leaf 0x207c81c913f3600c40))
      (.fork (.leaf 0x20514a4d27b) (.leaf 0x22f886ca1b086b1a1768258f96325142310088d220484f))))))

/-- A part of `db8_115`. -/
def db8_115_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25a09662590962)
      (.leaf 0x22f8864d9fc4f393c63544d433118b0826f49152218107)) (.leaf 0x21915945647)) (.fork
      (.leaf 0x57fc983) (.leaf 0x1a346881a0c68099ee67696104940098))) (.fork (.fork
      (.leaf 0x817e05d) (.leaf 0x1796595901636589d3)) (.fork (.leaf 0x2047361cd7d)
      (.leaf 0x68258c8630903f40210073540c4a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45591544549150) (.leaf 0x1297)) (.leaf 0x2191683da0d)) (.fork (.leaf 0xd93314cba9)
      (.leaf 0x68c18f040c0ef0))) (.fork (.fork (.leaf 0x113f21fc807) (.leaf 0x18d663318c23a04986))
      (.fork (.leaf 0x868d009) (.leaf 0x16203f809a4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3584d5f) (.leaf 0x11514048c54265c945)) (.leaf 0x204963258bf)) (.fork
      (.leaf 0x3974a9d) (.leaf 0x1c8e7210ea3))) (.fork (.fork (.leaf 0x6814107)
      (.leaf 0x62798944400fc0301c840)) (.fork (.leaf 0x8bdceff) (.leaf 0x1a09630914c351cc40))))
      (.fork (.fork (.fork (.leaf 0x63cd8f1) (.leaf 0x21b172d5c85)) (.fork (.leaf 0xfcb352ccfb)
      (.leaf 0x18e43000980))) (.fork (.fork (.leaf 0x1b3b2204855) (.leaf 0x12b64ab10d3)) (.fork
      (.leaf 0x22db456d151) (.leaf
      (words [0xa0261c9462454888, 0xd543518c482b809, 0x7698c94534d96365, 0x66d51b3b6841a066,
      0x1b5]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc0b2e)
      (.leaf 0x8bca2f072b901122d4897)) (.leaf 0x1b3b62fd89b)) (.fork (.leaf 0x1b3b26f4997)
      (.leaf 0x67f113c3ff0aff))) (.fork (.fork (.leaf 0x4dac09b) (.leaf 0x1a0663191464018b07))
      (.fork (.leaf 0x6d04e99) (.leaf 0x634901640310063658c562c4c896)))) (.fork (.fork (.fork
      (.fork (.leaf 0x175a5d617565d51752) (.leaf 0x22df68918e66344ffd)) (.leaf 0x20596d85b3f))
      (.fork (.leaf 0x18d53154c07) (.leaf 0x63598d463498d0))) (.fork (.fork (.leaf 0x543c891)
      (.leaf 0x18e46368fc13000980)) (.fork (.leaf 0x19d5445510b)
      (.leaf 0x21b06cfda39683114944f8ffc3f54e993550d512c449a02654945))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3e50f923e40f8e) (.leaf 0x150b)) (.leaf 0x1b4968159d5)) (.fork
      (.leaf 0x6774ae1) (.leaf 0x6cec881))) (.fork (.fork (.leaf 0x9d122447c9)
      (.leaf 0x67d19ea4430d4b263084c)) (.fork (.leaf 0x18fb40ecfc3)
      (.leaf 0x67f98c24530d503150ae5)))) (.fork (.fork (.fork (.leaf 0x6d35b49)
      (.leaf 0x26b98be62ef)) (.fork (.leaf 0x1a113644d4b) (.leaf 0x68c18cd6308d8935f0d5031288b4)))
      (.fork (.fork (.leaf 0xc65279491d) (.leaf 0x81ca05e7701b4063016404f01280)) (.fork
      (.leaf 0x1a1d547d4c9) (.leaf 0x264084f))))))

/-- A part of `db8_115`. -/
def db8_115_12 : Bank ℕ :=
  .fork db8_115_10 db8_115_11

/-- A part of `db8_115`. -/
def db8_115_13 : Bank ℕ :=
  .fork db8_115_9 db8_115_12

/-- A part of `db8_115`. -/
def db8_115_14 : Bank ℕ :=
  .fork db8_115_6 db8_115_13

/-- A part of `db8_115`. -/
def db8_115_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f287c8) (.leaf
      (words [0xbf21f47d5041c099, 0x8be32ea4aa82a989, 0x5f8d2533ecc5130f, 0x649110023f0ce553,
      0x2964a5128a4a1124, 0x63498c953f9]))) (.leaf 0x1b5d54754d7)) (.fork (.leaf 0x3a64999)
      (.leaf 0x8bf22e87c51c94685179454513d4))) (.fork (.fork (.leaf 0x1b746dc9b706db9b6c)
      (.leaf 0x52f937e48f8845)) (.fork (.leaf 0x1b3b35f4d5b) (.leaf 0x1a306308efe3624d7c3540c4a))))
      (.fork (.fork (.fork (.fork (.leaf 0x3ffcffd) (.leaf 0x1245)) (.leaf 0x1c7367cd9df)) (.fork
      (.leaf 0x1b3b2bfcad5) (.leaf 0x3bf8efc36ecc792ec4ba7))) (.fork (.fork (.leaf 0xb2f22bc7d3)
      (.leaf 0x7c49dd24548d912748892)) (.fork (.leaf 0x1a3940e4fcb)
      (.leaf 0x18c2625d14c3f54d96364cd5133ecc4c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x300cc01) (.leaf 0x1c9d4598fdf3e14946)) (.leaf 0x1b45631d89b)) (.fork
      (.leaf 0x1b7f27fc99b) (.leaf 0x5848bf1))) (.fork (.fork (.leaf 0x4f3c099)
      (.leaf 0x1a1a636915a3b68b1b)) (.fork (.leaf 0x6d54e9b) (.leaf 0x18cd63218c2401cd50)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5e2d787) (.leaf 0x1c8867f1007)) (.leaf 0x207b6de5b3b)) (.fork
      (.leaf 0x1a05312cc11) (.leaf 0x68f9a3c68e1a36))) (.fork (.fork (.leaf 0x1607211c833)
      (.leaf 0x1ca47268fdf2b7899e)) (.fork (.leaf 0x1b214485117)
      (.leaf 0x86459fc6308d512c4c9d1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x266c997) (.leaf
      (words [0x9f26589472204107, 0xcfd3134ad626fc9, 0x22d0163a6cd55354, 0x168419da67618d36,
      0x1a07231c8a6d75b5, 0x2]))) (.leaf 0x19e55d95751)) (.fork (.leaf 0x59b49ef)
      (.leaf 0x243c81f1dfc6df18fc59f13fc4af0106))) (.fork (.fork (.leaf 0x81fe07d)
      (.leaf 0x84e21107d5)) (.fork (.leaf 0x21bb36ecd89) (.leaf 0x1caa7280ae4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45ad165) (.leaf 0xd59)) (.leaf 0x21bf68dda07)) (.fork
      (.leaf 0x400cc41) (.leaf 0xd8c3540cfc3104ba829a088a))) (.fork (.fork (.leaf 0x4a1488d)
      (.leaf 0x6d49b486cf8e9b2b58996)) (.fork (.leaf 0x8b8d013) (.leaf 0x6cf98c2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3634d89) (.leaf 0x8645c876881a1e6869a0c67f11464048d51))
      (.leaf 0x207163c58bf)) (.fork (.leaf 0x3e54a93) (.leaf 0x6390fc13000980))) (.fork (.fork
      (.leaf 0x1b5b) (.leaf 0x71f9b3e44f8ffe30f487e)) (.fork (.leaf 0x110d3f34f87)
      (.leaf 0x18d363218c2625d103)))) (.fork (.fork (.fork (.leaf 0x19e467899e067799dc)
      (.leaf 0x22db726dc91)) (.fork (.leaf 0x452cd8d) (.leaf 0x1b6645988a6))) (.fork (.fork
      (.leaf 0x20612284883) (.leaf 0x18fe63d11033518c06)) (.fork (.leaf 0x90f5161)
      (.leaf 0x8171a176841a0c63998c9459d0103b78c412c9499a261c915))))))

/-- A part of `db8_115`. -/
def db8_115_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22588942248890)
      (.leaf 0x1c8f634588c53194c23594d4726507c8042009a)) (.leaf 0x1b495925617)) (.fork
      (.leaf 0x12612684951) (.leaf 0x45a8eea36a88aa))) (.fork (.fork (.leaf 0x775ddd5)
      (.leaf 0x5d816203f80ea0358099f)) (.fork (.leaf 0x1c8f365cd63)
      (.leaf 0x1b706d45a02630902f4020fd73f04f873becd47315488b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x440d101) (.leaf 0x1a01)) (.leaf 0x1f07681d9f3)) (.fork (.leaf 0x21a52c94b07)
      (.leaf 0x811cb07))) (.fork (.fork (.leaf 0xe47201c7f3) (.leaf 0x405900c4008e3b)) (.fork
      (.leaf 0x2047401cffd) (.leaf 0x6cf98c2625d14c4529149))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3468d18) (.leaf 0x137f)) (.leaf 0x1c8f63458a3)) (.fork (.leaf 0xbf92ae4a5f)
      (.leaf 0x1dd24548d912748892))) (.fork (.fork (.leaf 0x17a7) (.leaf 0x3580d5633f0ba9)) (.fork
      (.leaf 0x8164ee1) (.leaf
      (words [0xbc225488c22287d3, 0xc3e2c24ae12b50a, 0xffe3580d5e354, 0x95e5d13e403100a4,
      0xb3f68359ff635d8c, 0x1c857201]))))) (.fork (.fork (.fork (.leaf 0x63358c7)
      (.leaf 0x207172c5c7f)) (.fork (.leaf 0x7254c57)
      (.leaf 0x21b96821a043618d7c355cd503130c4a2ea0b3b))) (.fork (.fork (.leaf 0x1a0b222c84f)
      (.leaf 0x22e08ae20147d2)) (.fork (.leaf 0x81b5143) (.leaf 0x2618846)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ae4ab7)
      (.leaf 0x6d25b3a6325898624951153fd4da5360e9b2b50994)) (.leaf 0x22ff5efd797)) (.fork
      (.leaf 0x19d5265498b) (.leaf 0x594901236489d3))) (.fork (.fork (.leaf 0x8bfe2f9)
      (.leaf 0x676989a3a68ad5)) (.fork (.leaf 0x14c13a04e63)
      (.leaf 0x68258c8630900a40210073540cfb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x161a58616165851612) (.leaf 0x1b3f67fcd7f)) (.leaf 0x1c896d15b1f)) (.fork
      (.leaf 0x17513044bfd) (.leaf 0x548151e547151a))) (.fork (.fork (.leaf 0x4f8c8a7)
      (.leaf 0xda63670cfd2ea0a68)) (.fork (.leaf 0x1653454d0ef) (.leaf
      (words [0x623558d51265c947, 0xfd53a64d883590d, 0x2917625d71152402, 0xd6cfda0c68259d76,
      0x1f0a7295c9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a94e9f) (.leaf 0xd91))
      (.leaf 0x22f763e58d7)) (.fork (.leaf 0x583cab3) (.leaf 0x8bd9155))) (.fork (.fork
      (.leaf 0x22d9) (.leaf 0x1cae6db902e31bc8ae)) (.fork (.leaf 0x16173f5cfaf)
      (.leaf 0x22e086820603b80ede)))) (.fork (.fork (.fork (.leaf 0x68c5a2f) (.leaf 0x22e18166051))
      (.fork (.leaf 0x18e13684d47) (.leaf 0x1a306308e993624d503128b06))) (.fork (.fork
      (.leaf 0xaa52594915) (.leaf 0x21b686b114b)) (.fork (.leaf 0x18c754154c3)
      (.leaf 0x16505918aac))))))

/-- A part of `db8_115`. -/
def db8_115_17 : Bank ℕ :=
  .fork db8_115_15 db8_115_16

/-- A part of `db8_115`. -/
def db8_115_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214484d) (.leaf 0x9a51f487c8041c099))
      (.leaf 0x18d3594d603)) (.fork (.leaf 0x1117265c947) (.leaf 0x43f0bfc2af083c))) (.fork (.fork
      (.leaf 0x1caa72a1ca67291ca2) (.leaf 0x54393ce4a38895)) (.fork (.leaf 0x1b6b36acd5b)
      (.leaf 0x6308d503154c42)))) (.fork (.fork (.fork (.fork (.leaf 0x40c502f) (.leaf 0x1b5c))
      (.leaf 0x1c9168459df)) (.fork (.leaf 0x1c872c1cadf) (.leaf 0x26b936bcb2f))) (.fork (.fork
      (.leaf 0x351c845) (.leaf 0x1f3a77e8dbb27e88ba)) (.fork (.leaf 0x1c854024fdf)
      (.leaf 0x6cf915345250133f54e9b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x312cc49)
      (.leaf 0x721d9de453114a3f78e9e2b8499f26309862610982)) (.leaf 0x1c85631d8a1)) (.fork
      (.leaf 0x204927249bf) (.leaf 0x1b524549012315c892))) (.fork (.fork (.leaf 0x1609)
      (.leaf 0x99e265094424747c8)) (.fork (.leaf 0x723ce9f) (.leaf
      (words [0x8d3540b092254883, 0x100c40290083ff8d, 0x3058a4453114a405, 0x568359df635d8c96,
      0xca57231c8a7211b4, 0x1]))))) (.fork (.fork (.fork (.leaf 0x628589f) (.leaf 0x22f96de5b51))
      (.fork (.leaf 0x6d54c55) (.leaf 0x81d207281c206c))) (.fork (.fork (.leaf 0x18cd2234847)
      (.leaf 0x86a219e401cc4a)) (.fork (.leaf 0x1c87451d11f) (.leaf 0x1b453634d5a)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x27f89fc27e89f8) (.leaf
      (words [0x97222c845041c09a, 0xab627489c825108, 0x530c492c4cb072ae, 0x744550163ff4f843,
      0x6545929500454914, 0x7a07c71fd75f5959, 0x8bca1a886]))) (.leaf 0x1b3b5df575b)) (.fork
      (.leaf 0x5ef49ff) (.leaf 0x4e812603580861))) (.fork (.fork (.leaf 0x86f61bb)
      (.leaf 0xd503518a67)) (.fork (.leaf 0x115b3b6ce45) (.leaf
      (words [0xee2b94a5d27d48b0, 0xd803588d583540a, 0xbc8daf36a0d9e365, 0x8677d10140b8ef43,
      0x1ae71c1a3268459e, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x13d64f513d24f413ce)
      (.leaf 0x18d5)) (.leaf 0x22f768e5a17)) (.fork (.leaf 0x121b2f6cbd1)
      (.leaf 0x452100c401cd893584d503128b07))) (.fork (.fork (.leaf 0x4e3c84f)
      (.leaf 0x22f486d20743bbc9f4)) (.fork (.leaf 0x95f503f) (.leaf 0x98c2608946))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3950e523940e4e) (.leaf 0x895)) (.leaf 0x21b563d58cd)) (.fork
      (.leaf 0x12612b84a91) (.leaf 0x54d90e7))) (.fork (.fork (.leaf 0x1f19)
      (.leaf 0x7221b4845210083134888)) (.fork (.leaf 0x127b3ff4f93)
      (.leaf 0x864604963458bf454113e4040ffe3658d943518d44314cc5030f89be224087e)))) (.fork (.fork
      (.fork (.leaf 0x6825a07) (.leaf 0x256f72bdca5)) (.fork (.leaf 0x1897355cd43)
      (.leaf 0x19da67618cd40310083a6cd893554d503154c4c2c1cad62b50996265088c))) (.fork (.fork
      (.leaf 0x22e322ac891) (.leaf 0x81ea07044f4d7e30f8afe)) (.fork (.leaf 0x1b494a25257)
      (.leaf 0x7221b4845210083130c4a))))))

/-- A part of `db8_115`. -/
def db8_115_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d)
      (.leaf 0x219368e53ce4f18c463000b0826f48862114107)) (.leaf 0x2049592563f)) (.fork
      (.leaf 0x150f2744965) (.leaf 0x1a326879a0067b19d8583924e0418098))) (.fork (.fork
      (.leaf 0x7cf5f39) (.leaf 0x1792594901236489d1)) (.fork (.leaf 0x7c7cda1)
      (.leaf 0x68258c863090083554d50)))) (.fork (.fork (.fork (.fork (.leaf 0x4535147)
      (.leaf 0x955)) (.leaf 0x207d68f5a03)) (.fork (.leaf 0xd7f30fcba9) (.leaf 0x18be351cc41)))
      (.fork (.fork (.leaf 0x1117215c807) (.leaf 0x17925e2177e39e4ab8)) (.fork (.leaf 0x868500b)
      (.leaf 0x1b47631d897361cd46))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x356cd55)
      (.leaf 0x1a0d67fd51454393d44f3900c354488b)) (.leaf 0x1f07631d8b3)) (.fork
      (.leaf 0xdb92ce4a67) (.leaf 0x68219fe3a2c98c))) (.fork (.fork (.leaf 0x19e1)
      (.leaf 0x62798944400fc0300c840)) (.fork (.leaf 0x8b7cee1)
      (.leaf 0x6d75b3f6309897450d1033ff884f)))) (.fork (.fork (.fork (.leaf 0x63a58e5)
      (.leaf 0x21a372adc87)) (.fork (.leaf 0xfad34b4cfb) (.leaf 0x18fa40e8efa))) (.fork (.fork
      (.leaf 0x1a3d22fc84f) (.leaf 0x40e90303e1ccfc)) (.fork (.leaf 0x86dd147)
      (.leaf 0x205c68458c962911674040e992c9499024548ab)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c48b10) (.leaf 0x869a1a47245b6668359fc63958d2634114c405100c4018946225c881))
      (.leaf 0x1b3b630d897)) (.fork (.leaf 0x1a3527d4991) (.leaf 0x18a04480fe03a80ae5))) (.fork
      (.fork (.leaf 0x128f) (.leaf 0x1a0263091424008afd)) (.fork (.leaf 0x1a2f3bbce8b)
      (.leaf 0x1a0863090084018d502c1c7d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5d1d743)
      (.leaf 0x1c7e)) (.leaf 0x20536d45b3b)) (.fork (.leaf 0x18c5312cc07)
      (.leaf 0x62698986259892))) (.fork (.fork (.leaf 0x540c881) (.leaf 0x13e24f60f9d)) (.fork
      (.leaf 0x18d3454d103) (.leaf 0x6cfda06626cd512668947))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bf4efb) (.leaf 0xc4b)) (.leaf 0x1b3b67f59db)) (.fork (.leaf 0x6314b07)
      (.leaf 0x45590163658c55))) (.fork (.fork (.leaf 0x9bd21f47c9)
      (.leaf 0x62d18aa4408d412608842)) (.fork (.leaf 0x6364fc1) (.leaf 0x1dfa27e88ba)))) (.fork
      (.fork (.fork (.leaf 0x6d05b3f) (.leaf 0x243f8bfe2e1)) (.fork (.leaf 0x1a03360cd51)
      (.leaf 0x22fc86f207c72f1b4868f99ff3a8cd5735408bf))) (.fork (.fork (.leaf 0xc3d26f491d)
      (.leaf 0x22c089c222087e21a8856210882e)) (.fork (.leaf 0x1a11545d4c9)
      (.leaf 0x115a3b98ee1300098c))))))

/-- A part of `db8_115`. -/
def db8_115_20 : Bank ℕ :=
  .fork db8_115_18 db8_115_19

/-- A part of `db8_115`. -/
def db8_115_21 : Bank ℕ :=
  .fork db8_115_17 db8_115_20

/-- A part of `db8_115`. -/
def db8_115_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2114841)
      (.leaf 0xcfa247c7fd1f487c8041c099)) (.leaf 0x2191543d50d)) (.fork (.leaf 0x40fc9fd)
      (.leaf 0x29a0a5e24507d4))) (.fork (.fork (.leaf 0x71fdc7d) (.leaf 0x14e44e91264359085f))
      (.fork (.leaf 0x1b453634d59)
      (.leaf 0x7211a0767fd9da6321148451913d3ff8ea335f8c4c3128c432c1cae2221887e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4035009) (.leaf 0x9a3)) (.leaf 0x1c85681d9e5)) (.fork
      (.leaf 0x1b512c44ad5) (.leaf 0x86a21a14030c4a))) (.fork (.fork (.leaf 0x310c881)
      (.leaf 0x1f2877a1168369c8a8)) (.fork (.leaf 0x1b45401cfd7)
      (.leaf 0x63098974530d963544c4c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3108c4030f8c3c) (.leaf
      (words [0x5427408962240099, 0x11504040d963650c, 0x4513d44a51156455, 0x463518c65e4174f5,
      0x8ba22de7245a1]))) (.leaf 0x1b6b63ad89b)) (.fork (.leaf 0x1c8f27449a1) (.leaf 0x71c0c37)))
      (.fork (.fork (.leaf 0x14fb) (.leaf 0x1a2663991663b98b27)) (.fork (.leaf 0x720cea3)
      (.leaf 0x63218c235407d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5ed57af) (.leaf 0x19fd))
      (.leaf 0x21a16d75b45)) (.fork (.leaf 0x6cecc43) (.leaf 0x7259c947241c8e))) (.fork (.fork
      (.leaf 0x1797225c83d) (.leaf 0x1f227c60ff7)) (.fork (.leaf 0x1b514545115)
      (.leaf 0x1f154559150364c9d02258890)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27249c7) (.leaf 0x1b512b54995)) (.leaf 0x1a175e5574f)) (.fork (.leaf 0x5d3c991)
      (.leaf 0x136a48a8831))) (.fork (.fork (.leaf 0x86ce1b1) (.leaf 0x3028c002ec0a5d)) (.fork
      (.leaf 0xfc13a04e3b) (.leaf 0x68258c863090344020d50)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12644989260497925c) (.leaf 0x1899)) (.leaf 0x22eb68a5a15)) (.fork (.leaf 0x4504c43)
      (.leaf 0x86e5a3f3bfcd57351cc4a))) (.fork (.fork (.leaf 0x4a7c8a1) (.leaf 0x8b621988160edf))
      (.fork (.leaf 0x90b502f) (.leaf 0x6cfd1534454ffe364cc3e2c1c9be266898c260887e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3684d9d) (.leaf 0x67f0c54)) (.leaf 0x219f637d8cb))
      (.fork (.leaf 0x437ca9d) (.leaf 0x7760fed))) (.fork (.fork (.leaf 0x1c93)
      (.leaf 0x7219b464519006311c886)) (.fork (.leaf 0x11494024f87) (.leaf
      (words [0xdb2690980225c88a, 0x10103ff8ffc3f80a, 0x55115044f9121405, 0x16cf9b21677d7884,
      0x1c9]))))) (.fork (.fork (.fork (.leaf 0x19f867d99f467c99f0) (.leaf 0x22f372c5c8f)) (.fork
      (.leaf 0x127b35f4d11) (.leaf 0x68c18c262690104018d89360cd573540cfb3128b07299c88b))) (.fork
      (.fork (.leaf 0x21a922ac88b) (.leaf 0x1b7a6dc11153558ad6)) (.fork (.leaf 0x18c349fd23f)
      (.leaf 0x21932c24afd))))))

/-- A part of `db8_115`. -/
def db8_115_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ac8a7)
      (.leaf 0x68e58cc631950f5308e99364cd5433f4c112a949952640965244c851)) (.leaf 0x1c91594561f))
      (.fork (.leaf 0x14c92644963) (.leaf 0x18f263798c062b189858113844910106))) (.fork (.fork
      (.leaf 0x7c35f09) (.leaf 0x177e58f8ffe35f89bf)) (.fork (.leaf 0x772cd8d)
      (.leaf 0x21bd8671a0945290083f2cf853630d883540d4a33e8c4c310cc40)))) (.fork (.fork (.fork
      (.fork (.leaf 0x44fd13d) (.leaf 0x99a)) (.leaf 0x2051683da03)) (.fork (.leaf 0xcf12ec4ba7)
      (.leaf 0x10124020ffe))) (.fork (.fork (.leaf 0xfd7215c7fd) (.leaf 0x4f393c44ee8e5d)) (.fork
      (.leaf 0x81a5003) (.leaf 0x18972114107))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x351cd45) (.leaf 0x1a11545150e4f513ce49ed14c44f484f)) (.leaf 0x1ca5639589f)) (.fork
      (.leaf 0xc792ce4a5d) (.leaf 0x128449e8e53))) (.fork (.fork (.leaf 0x6314109)
      (.leaf 0x162258610f02fbc830)) (.fork (.leaf 0x8664ee1) (.leaf
      (words [0xf027b89d32254883, 0x4d603578d5031509, 0x761617454d0123e1, 0x281b1b5367fd9da6,
      0x207]))))) (.fork (.fork (.fork (.leaf 0x63558d3) (.leaf 0x2191723dc8d)) (.fork
      (.leaf 0xe8d3534cf3) (.leaf
      (words [0x3b2c1c99a266088d, 0x4d563550d50352cb, 0xced13d4454eff362, 0x886da0706dc1b496,
      0x21b])))) (.fork (.fork (.leaf 0x1a17225c851) (.leaf 0x9fe27d0947)) (.fork
      (.leaf 0x21a7459d149) (.leaf 0x68418d04541010)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b84adf) (.leaf 0x18c6315c099)) (.leaf 0x1a1b636588d)) (.fork (.leaf 0x19ff26fc98d)
      (.leaf 0x5320aa7))) (.fork (.fork (.leaf 0x9aea6b8) (.leaf 0x67898a23a88ae1)) (.fork
      (.leaf 0x543ce65) (.leaf 0x68258c96308d50)))) (.fork (.fork (.fork (.fork (.leaf 0x594d651)
      (.leaf 0x721dc7f67f18c84031006)) (.leaf 0x20496d15b3b)) (.fork (.leaf 0x18af30bcc07)
      (.leaf 0x59d167259c166c))) (.fork (.fork (.leaf 0x5314847) (.leaf 0x459115a3e14944)) (.fork
      (.leaf 0x189f447d101) (.leaf 0x8145b516cfd8d162fd1504040e993518d442654881))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3ba8ee83b98ee4) (.leaf 0xc41)) (.leaf 0x1b1f677d9d5)) (.fork
      (.leaf 0x17652b94abd) (.leaf 0x22a88a0))) (.fork (.fork (.leaf 0x9131f4c7c9)
      (.leaf 0x1cbe6df903e31ec8be)) (.fork (.leaf 0x18a13f84fc3)
      (.leaf 0x19ff63098974530ea33150986)))) (.fork (.fork (.fork (.leaf 0x68fda39)
      (.leaf 0x22ff86de191)) (.fork (.leaf 0x19e53594d51)
      (.leaf 0x1a3063090343a8cd893540c4a2c248b4))) (.fork (.fork (.leaf 0xb092724915)
      (.leaf 0x22f68bb1155)) (.fork (.leaf 0x19e5537d4c9) (.leaf 0x685d8f86320ea3))))))

/-- A part of `db8_115`. -/
def db8_115_24 : Bank ℕ :=
  .fork db8_115_22 db8_115_23

/-- A part of `db8_115`. -/
def db8_115_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220c87f) (.leaf
      (words [0x9424747c8042009a, 0x4d4d351cd2533f49, 0xea0fa639a0e66359, 0x162314c143a10e63,
      0x723d8d]))) (.leaf 0x1a0d592d60f)) (.fork (.leaf 0x1147271c945)
      (.leaf 0x11424008d823108882))) (.fork (.fork (.leaf 0x7705dbf) (.leaf 0x10f643b0f843910947))
      (.fork (.leaf 0x1c87361cd5f) (.leaf 0x68259d7633588b3f54d893554d50)))) (.fork (.fork (.fork
      (.fork (.leaf 0x40fd03b) (.leaf 0x851)) (.leaf 0x1cb568d59e5)) (.fork (.leaf 0x1c8f2c44ae1)
      (.leaf 0xae42b787d2))) (.fork (.fork (.leaf 0x362c88d) (.leaf 0x3150c4a3100bb3)) (.fork
      (.leaf 0x728cfdf) (.leaf 0x1b536cf98c863098974530fd7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3170c5a) (.leaf 0x4530d552204099)) (.leaf 0x1c85632d8a5)) (.fork
      (.leaf 0x219d27749c9) (.leaf 0x18b24400d412600840))) (.fork (.fork (.leaf 0x1677)
      (.leaf 0xae42b68a5d)) (.fork (.leaf 0x1ca93bacea3)
      (.leaf 0x869a1a481720476891a0d67f18c6400cffe3150895220c84f)))) (.fork (.fork (.fork
      (.leaf 0x62e58b5) (.leaf 0x20497215c81)) (.fork (.leaf 0x7214c49) (.leaf 0x95fa57c95e2576)))
      (.fork (.fork (.leaf 0x18f322d4845) (.leaf 0x8baa2e0404cc56)) (.fork (.leaf 0x2047451d13d)
      (.leaf 0x18c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a54a91)
      (.leaf 0x8145ca563958dc63458a145511503ff8c56274c9bf251c9132254845)) (.leaf 0x1c975e5d765))
      (.fork (.leaf 0x18d3274c983) (.leaf 0x16203f80ea0358099f))) (.fork (.fork (.leaf 0x8bae2e5)
      (.leaf 0x14c852f8aa7)) (.fork (.leaf 0x49ece55) (.leaf
      (words [0x5b3550d503128ade, 0xef23a94d883584d, 0xc102e40210063bd, 0xd453114a450103b4,
      0x1986db1a09680d8c, 0xca43290b21b0867a, 0x95]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0x721d14c447cfde2b8499f)) (.leaf 0x257568d5a2b)) (.fork
      (.leaf 0x137f300cbd9) (.leaf 0x4991262498125e))) (.fork (.fork (.leaf 0x4f2c88d)
      (.leaf 0x22fc86f207c3bec9fc)) (.fork (.leaf 0x14c144050e3) (.leaf
      (words [0x92224088c21f8851, 0x89fa26f898b251c8, 0x130c063010b132bf, 0x63650d4a3518d443,
      0x13e40410003ff8d9, 0x5115245411424501, 0x67c19ec63458bf45, 0x1e6839a0a67f99f6,
      0xdc806d01a3268b9a, 0x22fc8bda05e814])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a30e8a) (.leaf 0x1c8e)) (.leaf 0x22e163858d7)) (.fork (.leaf 0x5324aa5)
      (.leaf 0x6de11173550ad4))) (.fork (.fork (.leaf 0x864c109) (.leaf 0x7241b504541010315c890))
      (.fork (.leaf 0x14c13f04fa3) (.leaf 0x6cf98d263318c86309897453084f)))) (.fork (.fork (.fork
      (.leaf 0x685da15) (.leaf 0x21ab7cadf0d)) (.fork (.leaf 0x18bf35fcd43)
      (.leaf 0x68c18c23a8cd8935f0d503128b07))) (.fork (.fork (.leaf 0x22ff22fc897)
      (.leaf 0x86e21ae451cd863118b06)) (.fork (.leaf 0x18c94f25383)
      (.leaf 0x205c81618c9459c99b))))))

/-- A part of `db8_115`. -/
def db8_115_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x261c983) (.leaf 0x7c8041c099))
      (.leaf 0x257d59f5669)) (.fork (.leaf 0x584c997) (.leaf 0x1b7c6da1b546d29b366761758536009a)))
      (.fork (.fork (.leaf 0x81a6067) (.leaf 0x17b259c90323bc89ef)) (.fork (.leaf 0x20613684d83)
      (.leaf 0x95f2576867a19868258c8630914c40e90384018d8d3550d50)))) (.fork (.fork (.fork (.fork
      (.leaf 0x455d153) (.leaf 0x1265)) (.leaf 0x21ab68ada0d)) (.fork (.leaf 0xe83300cbb3)
      (.leaf 0x8bd502e3154b2f))) (.fork (.fork (.leaf 0x4914845) (.leaf 0x1a1068199fc3a2c98a))
      (.fork (.leaf 0x21ad40d5007) (.leaf 0x1b3e630899a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35fcd7d) (.leaf 0x53913a44990d64)) (.leaf 0x205963858c1)) (.fork (.leaf 0x399caa9)
      (.leaf 0x22e28688ee9))) (.fork (.fork (.leaf 0x1a2d) (.leaf 0x67919da302c850)) (.fork
      (.leaf 0x256f3bbcee5) (.leaf 0x18a4625c845)))) (.fork (.fork (.fork (.leaf 0x63ed8f9)
      (.leaf 0x21b572c5c85)) (.fork (.leaf 0xfdf357ccfb) (.leaf
      (words [0xd62b50996265088c, 0xcd5033ecc4c2c1ca, 0x58e9b3624d83355, 0x863358c245591544,
      0x68c1a0967699d])))) (.fork (.fork (.leaf 0x1b592284857) (.leaf 0x17be5ed10f72ff0abc)) (.fork
      (.leaf 0x8bcd157) (.leaf 0x86f21a87229a0a4018d8836189c72234107)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ec8bb0) (.leaf 0xc572204099)) (.leaf 0x1b456315897)) (.fork
      (.leaf 0x1b45271c997) (.leaf 0x686915a3b68b1d))) (.fork (.fork (.leaf 0x4e3409b)
      (.leaf 0x1a0863211484020b09)) (.fork (.leaf 0x6d14e95)
      (.leaf 0x21ba86e21b681c206c68359da676103b400cfc33580d502b508bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17645d897605d7975c) (.leaf 0x86459fc40410062678109)) (.leaf 0x20676d9db3f))
      (.fork (.leaf 0x6774c11) (.leaf 0x63f98fc63e98f8))) (.fork (.fork (.leaf 0x5454897)
      (.leaf 0x1a246868fcd302898a)) (.fork (.leaf 0x19fd44f510b) (.leaf 0x268099625187ca)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ee0fb6) (.leaf 0xd64)) (.leaf 0x1b51683d9d7))
      (.fork (.leaf 0x67dcaf9) (.leaf 0x8962230882))) (.fork (.fork (.leaf 0x9f122c47cb)
      (.leaf 0x1c707198d63)) (.fork (.leaf 0x19fd3ff4fcb) (.leaf
      (words [0x8022fc8512108106, 0x4b13269099026089, 0x3ecc4c3100c2c304, 0xe3658d463510d413,
      0x10240ed0063bbced, 0x114c44e111504531, 0x63f18c262fd8a25d, 0x7c6da1a0c68099df,
      0xa0497251c9171fdb, 0x257886c]))))) (.fork (.fork (.fork (.leaf 0x6d5db53)
      (.leaf 0x39a0e5e39507f1)) (.fork (.leaf 0x1a2f36bcd4b) (.leaf 0x6d25a093a8cd893554d50)))
      (.fork (.fork (.leaf 0x354498f) (.leaf 0x257286a206877a1b6863a16684fa12a8)) (.fork
      (.leaf 0x1b3b540d4d5) (.leaf 0x4a50e522f44ba92a78a9d041c099))))))

/-- A part of `db8_115`. -/
def db8_115_27 : Bank ℕ :=
  .fork db8_115_25 db8_115_26

/-- A part of `db8_115`. -/
def db8_115_28 : Bank ℕ :=
  .fork db8_115_24 db8_115_27

/-- A part of `db8_115`. -/
def db8_115_29 : Bank ℕ :=
  .fork db8_115_21 db8_115_28

/-- A part of `db8_115`. -/
def db8_115_30 : Bank ℕ :=
  .fork db8_115_14 db8_115_29

/-- A part of `db8_115`. -/
def db8_115_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106)
      (.leaf 0x33e8bb22ea491f21147fd1f487c8041c099)) (.leaf 0x1b5154454d5)) (.fork
      (.leaf 0x399c967) (.leaf 0x81f20687c01c80680178054013c0))) (.fork (.fork (.leaf 0x6dadb65)
      (.leaf 0x43a10de4350807)) (.fork (.leaf 0x1b3f35fcd57) (.leaf
      (words [0x5f27c08b022b87cb, 0xd4c33f0ba9299ca, 0x34903a40b8eee354, 0xc4e1115445291404,
      0x9e563518ca53113e, 0x71d9c706de9]))))) (.fork (.fork (.fork (.fork (.leaf 0x3fe4ff5)
      (.leaf 0x123f)) (.leaf 0x1b7968e59d5)) (.fork (.leaf 0x688cb27) (.leaf 0x40f9034))) (.fork
      (.fork (.leaf 0xb1b226c7d3) (.leaf 0x1f0c773114c362488c)) (.fork (.leaf 0x688cfcd) (.leaf
      (words [0xd4265098d223088a, 0xffe3f54e9b2b84a, 0x53114a4031009400, 0xc6d19b3e681d8d24,
      0x1c857201b4])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff0bfa2fe0bf6)
      (.leaf 0x100c315c099)) (.leaf 0x1b456325899)) (.fork (.leaf 0x1b7927e4995)
      (.leaf 0x63e903a3be8b3b))) (.fork (.fork (.leaf 0x13c5041c09b) (.leaf 0x1a1263491524048b13))
      (.fork (.leaf 0x6d54e99) (.leaf 0x6308d502c207d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e0d77f) (.leaf 0x86459fc4041006)) (.leaf 0x20756dd5b43)) (.fork
      (.leaf 0x1a07311cc0b) (.leaf 0x68a9a286891a22))) (.fork (.fork (.leaf 0x54dc8bf)
      (.leaf 0x1b666d70fd72b58996)) (.fork (.leaf 0x1a1d457510d)
      (.leaf 0x21b86cfda0c68219fc62fd0103518d442b5499a26409802208851)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x265c995) (.leaf 0x21a071f9b5d6d2513e4058c402204107))
      (.leaf 0x18df5e7d745)) (.fork (.leaf 0x59149c7) (.leaf 0x8bf22e87c51c946851794545009a)))
      (.fork (.fork (.leaf 0x81fe079) (.leaf 0x84e21107d3)) (.fork (.leaf 0x21ab36acd8d)
      (.leaf 0x1c9c68258c245310343550d503128ade)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45a91684599164) (.leaf 0x995)) (.leaf 0x21b568d5a0d)) (.fork (.leaf 0x4004c41)
      (.leaf 0x68f9a343540c10))) (.fork (.fork (.leaf 0x49ec87d) (.leaf 0x6d39b446ce8e99)) (.fork
      (.leaf 0x8b7d017) (.leaf 0x6cf99fc6308d50))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3634d87) (.leaf 0x100c315098d)) (.leaf 0x206163858c3)) (.fork (.leaf 0x3e4ca93)
      (.leaf 0x5488fa7))) (.fork (.fork (.leaf 0x6d1c107) (.leaf 0x1c706cc0c37)) (.fork
      (.leaf 0x11033f0cf87) (.leaf 0x634d8c76309897)))) (.fork (.fork (.fork (.leaf 0x676d9d5)
      (.leaf 0x22db7285c8f)) (.fork (.leaf 0x103b36eccfd) (.leaf 0x1b51404cfd73e1cc55))) (.fork
      (.fork (.leaf 0x20592284881) (.leaf 0x18f863b91033500c00)) (.fork (.leaf 0x90b5161)
      (.leaf 0x7221a39681d9da67611474020c4d26689452454888))))))

/-- A part of `db8_115`. -/
def db8_115_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234889) (.leaf
      (words [0x9420187d3041c09a, 0x8adb274499b22588, 0x580d553540bb12b8, 0xc3a90e683648d803,
      0x8d463414da5360ef, 0x205e6d75b56685d]))) (.leaf 0x1b3f58fd617)) (.fork (.leaf 0x123f261c951)
      (.leaf 0x11564058d963158896))) (.fork (.fork (.leaf 0x775ddd1)
      (.leaf 0x5d516143f50e943550997)) (.fork (.leaf 0x1c913644d5f)
      (.leaf 0x63318c863198c23540c40)))) (.fork (.fork (.fork (.fork (.leaf 0x43f50fb)
      (.leaf 0x14d1)) (.leaf 0x1dd968759ed)) (.fork (.leaf 0x21932c4cb09)
      (.leaf 0x21bc86c98c863190084018d8a3128b07))) (.fork (.fork (.leaf 0x36a48ab)
      (.leaf 0x40410063ff0e3b)) (.fork (.leaf 0x777cfef) (.leaf
      (words [0xe2268488b220c106, 0xd4630f8c042b90a, 0x4351013ff8fd5358, 0x1453114a452513e4,
      0x8d7631d8bf628915, 0x4dcb4721dc7f6d0d, 0x86ae07c81ca06c81, 0x22f8])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x33f4cfb) (.leaf 0x1365)) (.leaf 0x1c8f63458a1)) (.fork
      (.leaf 0x22f927e49d1) (.leaf 0x1b324450d552650854))) (.fork (.fork (.leaf 0x5e24109)
      (.leaf 0xd643568ba7)) (.fork (.leaf 0x1cb73becea5)
      (.leaf 0x6d51b476cfda1167557975d6163e3ff8d963650d603578d4b2c4caae26fc913)))) (.fork (.fork
      (.fork (.leaf 0x63258c7) (.leaf 0x20657295c7d)) (.fork (.leaf 0x723cc53)
      (.leaf 0x68c1a093624c49))) (.fork (.fork (.leaf 0x1a03220c851) (.leaf 0x95fa43e40ec9fe))
      (.fork (.leaf 0x2067459d13f) (.leaf 0x883)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2accaad) (.leaf 0x6344c542618099)) (.leaf 0x21915e3d78d)) (.fork
      (.leaf 0x18fd27f4987) (.leaf 0x5df0ffc35f09bf))) (.fork (.fork (.leaf 0x22fe8bf22fa8be22f6)
      (.leaf 0x67598964458fd63a58ad5)) (.fork (.leaf 0x13a53a94e5f) (.leaf
      (words [0x133a94b312234880, 0x98f144fd01640510, 0x66206a7295c8271f, 0x295ba2f5867a19a8,
      0x257]))))) (.fork (.fork (.fork (.fork (.leaf 0x584560b)
      (.leaf 0x1c87498514644f50062514109)) (.leaf 0x1c856d25b1f)) (.fork (.leaf 0x1607301cbf3)
      (.leaf 0x540950053f94fc))) (.fork (.fork (.leaf 0x4f648a1) (.leaf 0xda63670cfb2ea0a68))
      (.fork (.leaf 0x54dd0e5) (.leaf 0x81458d162fd1504040d463510c4c2c409d02230881))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0xea1)) (.leaf 0x22f963e58d1))
      (.fork (.leaf 0x150f2c4caa9) (.leaf 0x2078450cd7c30f0afc))) (.fork (.fork (.leaf 0x86dc107)
      (.leaf 0x1ca66d9916631948a6)) (.fork (.leaf 0x150f405cfa5)
      (.leaf 0x6891a1a40f1032405100a4000ff63fb0fa63e70f92302898a)))) (.fork (.fork (.fork
      (.leaf 0x68a5a25) (.leaf 0x21b381b6049)) (.fork (.leaf 0x18d3364cd43)
      (.leaf 0x68b98fa40e8cfc))) (.fork (.fork (.leaf 0xa5f247c915) (.leaf 0x21bc86c91493628c4a))
      (.fork (.leaf 0x188d53254c1) (.leaf
      (words [0x5031088942234106, 0x1244459d1423a8cd, 0x7f18fa63c58de4e1, 0x88bda2e28185a176,
      0x22f])))))))

/-- A part of `db8_115`. -/
def db8_115_33 : Bank ℕ :=
  .fork db8_115_31 db8_115_32

/-- A part of `db8_115`. -/
def db8_115_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214484b) (.leaf 0xbb01f487c8041c099))
      (.leaf 0x18c95925603)) (.fork (.leaf 0x110d2634947) (.leaf 0x4368f9a3968d1a2f68a9a2568099)))
      (.fork (.fork (.leaf 0x7285c9b) (.leaf 0x54193c64a18d86311888d)) (.fork (.leaf 0x1b613684d5b)
      (.leaf 0x68c18c23624d50)))) (.fork (.fork (.fork (.fork (.leaf 0x405d015) (.leaf 0x1c8b))
      (.leaf 0x1c8f68559df)) (.fork (.leaf 0x1c7f2bfcae1) (.leaf 0x7281b6045808a0))) (.fork (.fork
      (.leaf 0x315c895) (.leaf 0x1f3a77e8db927e88ba)) (.fork (.leaf 0x1c7d3ff4fdf)
      (.leaf 0x18c2453100c365cd50))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3130c4a3120c46)
      (.leaf 0x100c2204099)) (.leaf 0x1c85632589f)) (.fork (.leaf 0x1cbf27fc9a5)
      (.leaf 0x1b524549012314c892))) (.fork (.fork (.leaf 0x153b) (.leaf 0x1a3a63e903a3be8b39))
      (.fork (.leaf 0x7214ea5) (.leaf 0x1b45677d8a46289897451d007)))) (.fork (.fork (.fork
      (.leaf 0x626d897) (.leaf 0x22dd6d75b53)) (.fork (.leaf 0x6d2cc4d) (.leaf 0x818205e8172058)))
      (.fork (.fork (.leaf 0x18cd222c845) (.leaf 0x81aa0603ffcc42)) (.fork (.leaf 0x1c7f44fd121)
      (.leaf 0x18c22600895)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49ef) (.leaf
      (words [0xb82ad899e225c09a, 0xd623580d562b78a, 0xff4ea53648d87359, 0x635175f59515003,
      0x7c7c01c7c6d51a0, 0x8bca]))) (.leaf 0x1b3f5dfd757)) (.fork (.leaf 0x5ecc9f5)
      (.leaf 0x53513943550857))) (.fork (.fork (.leaf 0x86f61b9) (.leaf 0xd4a3500cfa33c0a67))
      (.fork (.leaf 0x110b3a2ce45) (.leaf 0xae02b587d4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13904e3938c4e29388) (.leaf 0xc03)) (.leaf 0x22f768fda11)) (.fork (.leaf 0x4554c57)
      (.leaf 0x22f88b4))) (.fork (.fork (.leaf 0x4e14847) (.leaf 0x8bc21b081c0eef2cc09f0)) (.fork
      (.leaf 0x95dd03b) (.leaf
      (words [0x9a264098c2608851, 0x8d443044ad627449, 0x24ffd3f2cd96351, 0xc63458a444550104,
      0x6cfda3268319e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38f0e3a) (.leaf 0xc51))
      (.leaf 0x21b163c58c9)) (.fork (.leaf 0x48fca95) (.leaf 0x95d903d))) (.fork (.fork
      (.leaf 0x1def) (.leaf 0x1c846d10c4b)) (.fork (.leaf 0x127b3ff4f91)
      (.leaf 0x1a07453114a440d0093f04f87)))) (.fork (.fork (.fork (.leaf 0x680da01)
      (.leaf 0x243172c5c9d)) (.fork (.leaf 0x1617355cd2f) (.leaf 0x68c18c23624d7c3540cfc3128b07)))
      (.fork (.fork (.leaf 0x22df2284895) (.leaf 0x1cba72c11213580ae0)) (.fork
      (.leaf 0x19ff49ed24b) (.leaf 0x205c8161b6b63998c9459d0104030b252668990))))))

/-- A part of `db8_115`. -/
def db8_115_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2450912)
      (.leaf 0x4f38d512b5c96224708861f20107)) (.leaf 0x1c9d5975621)) (.fork (.leaf 0x1507271c963)
      (.leaf 0x18fe63a98d663318b86291746531809a))) (.fork (.fork (.leaf 0x7cc5f2f)
      (.leaf 0x178c593100c36309c9)) (.fork (.leaf 0x7c3cd97)
      (.leaf 0x90ca42c86d619c866a19881c605e81608a1222c883)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4525147) (.leaf 0x987)) (.leaf 0x207568d5a03)) (.fork (.leaf 0xd4b302cba7)
      (.leaf 0x68598d64559016))) (.fork (.fork (.leaf 0x1013224c7fd) (.leaf 0x17965e3178239dcabc))
      (.fork (.leaf 0x2193404d009) (.leaf 0x811db3e631d8bf45191214024d463128ae22b6cad62690109)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3568d583558d54) (.leaf 0x6829a086818d512630106))
      (.leaf 0x1df163c58ab)) (.fork (.leaf 0xda52c94a67) (.leaf 0x63418c63a04980))) (.fork (.fork
      (.leaf 0x18f7) (.leaf 0x62898983004844)) (.fork (.leaf 0x86ccef5) (.leaf 0x1897440cfc3))))
      (.fork (.fork (.fork (.leaf 0x18ea63a18e663918e2) (.leaf 0x21997275c87)) (.fork
      (.leaf 0xf993464cfb) (.leaf 0x8bfa1be81f8efe3bf09fe))) (.fork (.fork (.leaf 0x1a3322d484f)
      (.leaf 0x103e40d0f85)) (.fork (.leaf 0x86b514d) (.leaf 0x680cc41)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c20b06) (.leaf 0x8b79c916d99166454cf852518897))
      (.leaf 0x1b3b62fd893)) (.fork (.leaf 0x1a25279498b) (.leaf 0x18a04480fe03a80adf))) (.fork
      (.fork (.leaf 0x4a14109) (.leaf 0x19fc62f113c3ff0afd)) (.fork (.leaf 0x18f13bc4e83)
      (.leaf 0x18c863091484020d50)))) (.fork (.fork (.fork (.fork (.leaf 0x5d15741) (.leaf 0x1c7d))
      (.leaf 0x20496d15b43)) (.fork (.leaf 0x18c7311cc01) (.leaf 0x5e597945e4178e))) (.fork (.fork
      (.leaf 0x5404881) (.leaf 0x12a84a78f8f2a48952)) (.fork (.leaf 0x18c94525103)
      (.leaf 0x8bfe2e96dc1b6c68c5a2a6891a0e68318d1626d13d3a64c40223087e21f0845))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3bd4eef) (.leaf 0x887)) (.leaf 0x1b3b67f59d9)) (.fork
      (.leaf 0x62dcaf9) (.leaf 0x72c1b7040c08b0))) (.fork (.fork (.leaf 0x9a121847cb)
      (.leaf 0xff83fb8cfd)) (.fork (.leaf 0x18d14044fc1)
      (.leaf 0x1c7f67fd8c2625d14c45251403a8cd963518c3e)))) (.fork (.fork (.fork
      (.leaf 0x1b426d01b3e6cf1b3a) (.leaf 0x257f86fe1ab)) (.fork (.leaf 0x19fd35f4d4b)
      (.leaf 0x7225c827200b092b90ae2))) (.fork (.fork (.leaf 0xb3b27ec915)
      (.leaf 0x95f2572459cda8)) (.fork (.leaf 0x1a0754354c9)
      (.leaf 0x22e2869a1a481720586845a0d67f18d2458514c4051012404100c225c881))))))

/-- A part of `db8_115`. -/
def db8_115_36 : Bank ℕ :=
  .fork db8_115_34 db8_115_35

/-- A part of `db8_115`. -/
def db8_115_37 : Bank ℕ :=
  .fork db8_115_33 db8_115_36

/-- A part of `db8_115`. -/
def db8_115_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2018804) (.leaf 0x3528d4033e8cf0))
      (.leaf 0x2191545d505)) (.fork (.leaf 0x40d49f3) (.leaf 0x251891e24507ca))) (.fork (.fork
      (.leaf 0x1c7871d9c7471c9c70) (.leaf 0x14d44e512543550857)) (.fork (.leaf 0x1b453634d57)
      (.leaf 0x1c846d1da0767fd9da44f8ffe3a8cd7e310cb072b8487e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4025007) (.leaf 0xe95)) (.leaf 0x1c87681d9df)) (.fork (.leaf 0x1b452c1cadb)
      (.leaf 0x10164031002))) (.fork (.fork (.leaf 0x3104881) (.leaf 0x1f1e777915e367489e)) (.fork
      (.leaf 0x1b454024fd5) (.leaf 0x1b4c6d29b44453114a44550093f5cf87))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3044c0d) (.leaf 0x40310072204099)) (.leaf 0x1b61638589b)) (.fork
      (.leaf 0x1c8f274c99f) (.leaf 0x6770c0f))) (.fork (.fork (.leaf 0x14d3)
      (.leaf 0x1a2a63a916a3ba8b25)) (.fork (.leaf 0x1b7d3bfce99)
      (.leaf 0x18cc63218c663090093540b09)))) (.fork (.fork (.fork (.fork (.leaf 0x5e7d79b)
      (.leaf 0x19fe)) (.leaf 0x21916d45b47)) (.fork (.leaf 0x6cecc3d) (.leaf 0x71e1c7671c9c70)))
      (.fork (.fork (.leaf 0x178b222c83d) (.leaf 0x1de87778fe930b0aec)) (.fork
      (.leaf 0x1b45451d117) (.leaf
      (words [0x5030f89be224087e, 0xd463510c563150c, 0x4f90103ff8d96365, 0x181258d162fd1504,
      0x219]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc)
      (.leaf 0x22e34051010)) (.leaf 0x1a115e4574b)) (.fork (.leaf 0x5d2498d)
      (.leaf 0x17be5ed11684579154452914043f50e643710d22ff0abc))) (.fork (.fork
      (.leaf 0x21b486ca1b086ba1ac) (.leaf 0x26309822518915)) (.fork (.leaf 0xf853914e3b)
      (.leaf 0x21bd867a1987275a09630903f361cd543540c4a2b7899e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x493524b) (.leaf 0xad7)) (.leaf 0x22e968a5a15)) (.fork (.leaf 0x405cc55)
      (.leaf 0x1b4668fceff3550d473154ad4))) (.fork (.fork (.leaf 0x4a6489b)
      (.leaf 0x8b7a19e8178edd)) (.fork (.leaf 0x22f740ed011)
      (.leaf 0x6cfd8d162fd15344550093658d923518d4430f8ad6266898c260887e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3680d9e3670d9a) (.leaf 0x219167f0c54)) (.leaf 0x2193634d8c9)) (.fork
      (.leaf 0x434ca93) (.leaf 0x7270fdf2b809a0))) (.fork (.fork (.leaf 0x7214107)
      (.leaf 0x71f1b3c44f0ffc310c87c)) (.fork (.leaf 0x113f3ffcf87)
      (.leaf 0x71f9b3e44f8ffe3100881)))) (.fork (.fork (.fork (.leaf 0x67b59eb)
      (.leaf 0x22f172d5c8f)) (.fork (.leaf 0x45acda9) (.leaf 0x1c873a8cb072b849c7))) (.fork (.fork
      (.leaf 0x219f228488b) (.leaf 0x1a3e68d110d3540c10)) (.fork (.leaf 0x189b496d247)
      (.leaf 0x1c886d31b4a6d21b4467558c645211463134888))))))

/-- A part of `db8_115`. -/
def db8_115_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489b)
      (.leaf 0x8125a1067f18cc3a64c112c44b0726f4995264098224707c8)) (.leaf 0x1c895925621)) (.fork
      (.leaf 0x13bf26fc95b) (.leaf 0x115c452113e44a911644090ee4340098))) (.fork (.fork
      (.leaf 0x7c2df07) (.leaf 0x177e58f8ffe35f89bd)) (.fork (.leaf 0x1cab36acd65)
      (.leaf 0x1a0963218c24020f873554d50)))) (.fork (.fork (.fork (.fork (.leaf 0x44d1132)
      (.leaf 0x18fb)) (.leaf 0x204968259ff)) (.fork (.leaf 0x26b92ce4b2f) (.leaf 0x1a2e40b8eee)))
      (.fork (.fork (.leaf 0xfb920e47fd) (.leaf 0x455914c4508e47)) (.fork (.leaf 0x8165003)
      (.leaf 0x625d1484020c4c3128109))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x351cd41)
      (.leaf 0x10e843790d4)) (.leaf 0x1c9d63758a1)) (.fork (.leaf 0xc6f2cbca5d)
      (.leaf 0x77e8db927e88ba))) (.fork (.fork (.leaf 0x18b1) (.leaf 0x162258610f02fb4830)) (.fork
      (.leaf 0x8664edb) (.leaf 0x18c96308d502b78ad4)))) (.fork (.fork (.fork (.leaf 0x63558d1)
      (.leaf 0x2191723dc89)) (.fork (.leaf 0xe3d33f4cf3) (.leaf 0x86e5a306308d8935f0d503128b07)))
      (.fork (.fork (.leaf 0x1a17225484f) (.leaf 0x9fe27d0945)) (.fork (.leaf 0x21a1458514d)
      (.leaf 0x1a1a4568eda)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b6cad7) (.leaf
      (words [0xa7224884c21087d3, 0xcb092b6c9d3251c8, 0xe94d603568d58315, 0x7447d0063ff0fe13,
      0x4d85311384459914, 0x4961858494ff5369, 0x63298b6628989862, 0x1167fd9da63f18d6,
      0x1b406ce9a]))) (.leaf 0x1a09632588d)) (.fork (.leaf 0x19f326cc98b) (.leaf 0x48f8a93)))
      (.fork (.fork (.leaf 0x257e95f257a95e2576) (.leaf 0x67818a04480fe03a80adf)) (.fork
      (.leaf 0x5414e69) (.leaf 0x2199)))) (.fork (.fork (.fork (.fork (.leaf 0x592d649)
      (.leaf 0x6d45b3f67f18d3595165358f9622454d00c3f7cfd72bf8ade27249be2510106))
      (.leaf 0x1cb16dc5b21)) (.fork (.leaf 0x6264c07) (.leaf 0x59596545949650))) (.fork (.fork
      (.leaf 0x4ff48bf) (.leaf 0x3b98edc38f4bb2)) (.fork (.leaf 0x188d4435103) (.leaf
      (words [0x44225488c2228845, 0xd157404cffc31309, 0x239b3f68318cd62f, 0xe81620518125c947,
      0x219a81a205])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b84edb) (.leaf 0x87d))
      (.leaf 0x257163c58e7)) (.fork (.leaf 0x17552b54ab7) (.leaf 0x3fe0fee))) (.fork (.fork
      (.leaf 0x256d) (.leaf 0x1cba6de903a31e48ba)) (.fork (.leaf 0x18973f5cfc3)
      (.leaf 0x205c67fd8e063718d763098be45311494404c54)))) (.fork (.fork (.fork
      (.leaf 0x1a3e68f1a3a68e1a36) (.leaf 0x22f786fe191)) (.fork (.leaf 0x19db356cd51)
      (.leaf 0x68cda306308ea33624d503128b09))) (.fork (.fork (.leaf 0xaff26fc915)
      (.leaf 0x22fc8bc91533650c54)) (.fork (.leaf 0x19d553554cb) (.leaf 0x1a1763e18c73a8c897))))))

/-- A part of `db8_115`. -/
def db8_115_40 : Bank ℕ :=
  .fork db8_115_38 db8_115_39

/-- A part of `db8_115`. -/
def db8_115_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220c87d) (.leaf
      (words [0x9424707c8041c09a, 0xd4d3494cfd2c4c9, 0xe98e683998d65354, 0x553050e84398fa83,
      0xc8f6d019d562314d, 0x1]))) (.leaf 0x1a0b592d60f)) (.fork (.leaf 0x113d26f4945)
      (.leaf 0x3a90d642b909a4))) (.fork (.fork (.leaf 0x72d5cb1) (.leaf 0xabc2ac8915)) (.fork
      (.leaf 0x1c7d35f4d5f) (.leaf 0x3554c41)))) (.fork (.fork (.fork (.fork (.leaf 0x40fd039)
      (.leaf 0x114b)) (.leaf 0x1cab68ad9e5)) (.fork (.leaf 0x1c8f2c4cadf) (.leaf 0x1a1c303098c)))
      (.fork (.fork (.leaf 0x360c881) (.leaf 0x3150c4a3100bb1)) (.fork (.leaf 0x1c914044fdf)
      (.leaf 0x1b3e625d1534525101404ce9b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3154c53)
      (.leaf
      (words [0x5030009a1266c98c, 0x114a404cd603554d, 0x3614c94559154453, 0xf626189253fd4da5,
      0x9ff67699d8632589, 0x1c8f721db3a685d]))) (.leaf 0x1c85631d8a5)) (.fork (.leaf 0x219127449c7)
      (.leaf 0x72b902e31c48ae))) (.fork (.fork (.leaf 0x165b) (.leaf 0x2b78ad429747d2)) (.fork
      (.leaf 0x1c9f3b84ea3) (.leaf 0x19ff630913f)))) (.fork (.fork (.fork (.leaf 0x62e58b3)
      (.leaf 0x20477215c7f)) (.fork (.leaf 0x720cc41) (.leaf 0x90d243290c242c))) (.fork (.fork
      (.leaf 0x18e922ac845) (.leaf 0x8b922da404cc502c409d0)) (.fork (.leaf 0x1ca5459511f)
      (.leaf 0x81858c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67)
      (.leaf 0x817205172958e563718d162851544540c56274c9442254845)) (.leaf 0x1c875e1d75f)) (.fork
      (.leaf 0x18c92724983) (.leaf 0x17543f50e943550997))) (.fork (.fork (.leaf 0x8b862df)
      (.leaf 0x53294c04388fa23988aa5)) (.fork (.leaf 0x49ece4f) (.leaf
      (words [0x583540c4a2b78ad5, 0x8ea5361cd803584d, 0xc102e4058ef43bc, 0xc452913f440503b4,
      0xa00676d9d8633514, 0x61b706db1a116825, 0x90ca42c86fe19e86, 0x2572]))))) (.fork (.fork (.fork
      (.fork (.leaf 0x14e453894e053794dc) (.leaf 0x12ad)) (.leaf 0x257368d5a29)) (.fork
      (.leaf 0x1293314cbd1) (.leaf 0x494124e493124a))) (.fork (.fork (.leaf 0x4f1488d)
      (.leaf 0x22fe86fa07e3be49fe)) (.fork (.leaf 0x138944350df) (.leaf 0x312c87f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x39e0e76) (.leaf 0x1b55)) (.leaf 0x22dd63758d3)) (.fork
      (.leaf 0x531caa7) (.leaf 0x68c110d3530c0c))) (.fork (.fork (.leaf 0x206f)
      (.leaf 0x7251b544551014314c894)) (.fork (.leaf 0x13cd4034f9f)
      (.leaf 0x63358c863098974531100)))) (.fork (.fork (.fork (.leaf 0x6855a11)
      (.leaf 0x257d77f5de9)) (.fork (.leaf 0x62b4d47) (.leaf 0x1cb472c9cae6290d5e351cade))) (.fork
      (.fork (.leaf 0x22f522d4897) (.leaf 0x207681b1141)) (.fork (.leaf 0x14c94e25363) (.leaf
      (words [0xc826fc88d2220881, 0xffe3a8cd5031349, 0x53514244f900c402, 0x4685da0767fd8fa4,
      0x22f886c1c8])))))))

/-- A part of `db8_115`. -/
def db8_115_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x260c981)
      (.leaf 0x219381e53ce4f18d512c209bd265491d2218107)) (.leaf 0x21b559d564d)) (.fork
      (.leaf 0x5814987) (.leaf 0x6de9b666d49b346c819d65d594d6042009a))) (.fork (.fork
      (.leaf 0x206a81a20668192062) (.leaf 0x179c5970edc36709db)) (.fork (.leaf 0x20513644d7d)
      (.leaf
      (words [0x422b80ade2678108, 0x4d83357cd563540c, 0x55d0384018d96363, 0x57275c9768459df4,
      0x207]))))) (.fork (.fork (.fork (.fork (.leaf 0x455d151) (.leaf 0x1253))
      (.leaf 0x219b686da07)) (.fork (.leaf 0xdb131c4ba9) (.leaf 0x3648d8835f8a68))) (.fork (.fork
      (.leaf 0x11492224807) (.leaf 0x18d263218be3a0c982)) (.fork (.leaf 0x86a500d)
      (.leaf 0x1b3e6309897))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d61)
      (.leaf 0x8645a17681d14644fd11740490104018c4d2218845)) (.leaf 0x2061637d8bb)) (.fork
      (.leaf 0x397ca9d) (.leaf 0x21988160edf))) (.fork (.fork (.leaf 0x1a13)
      (.leaf 0x67819d64430fcc302c84c)) (.fork (.leaf 0x24353bd4ee1) (.leaf 0x6d70ea3)))) (.fork
      (.fork (.fork (.leaf 0x63d58f3) (.leaf 0x21b372c5c85)) (.fork (.leaf 0xfd53554cfb) (.leaf
      (words [0x96265098a2230107, 0xcc4c3028ad62b509, 0xf34d8c360cd57352, 0x6455101640210073,
      0x9d863358c1625d15, 0x1b516cfd9fe6769])))) (.fork (.fork (.leaf 0x1b47221c855)
      (.leaf 0x153654b10e7)) (.fork (.leaf 0x22e14585157)
      (.leaf 0x21916d11b3b681d9da6761153450914026689822514915)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ce8b38) (.leaf 0x68459ff4540ffd3140b10274c9bd2240881))
      (.leaf 0x1b456325893)) (.fork (.leaf 0x1b452724995) (.leaf 0x63491524048b13))) (.fork (.fork
      (.leaf 0x4dfc09b) (.leaf 0x1a0c633114c4030b07)) (.fork (.leaf 0x6cece9b)
      (.leaf 0x18c24018d502c207d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5d6d755)
      (.leaf 0x8645b3e67f18c840410062678109)) (.leaf 0x20596d75b43)) (.fork (.leaf 0x18fb31ecc03)
      (.leaf 0x63a98e863998e4))) (.fork (.fork (.leaf 0x543c897) (.leaf 0x18e46368fc33000980))
      (.fork (.leaf 0x19df447d10b) (.leaf
      (words [0x13265488c222887e, 0x8ffc3650d513130b, 0x2fd15044f910b3ff, 0x46cfda0c67f58d16,
      0x7251c8e6d59b5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ea0fa63e90fa2)
      (.leaf 0xe9a)) (.leaf 0x1b4968259d7)) (.fork (.leaf 0x678cae5) (.leaf 0x26b936e4c79))) (.fork
      (.fork (.leaf 0x9e7229c7cb) (.leaf 0x67d19ea4430d51263084c)) (.fork (.leaf 0x19d73f5cfcd)
      (.leaf 0x3594d5b)))) (.fork (.fork (.fork (.leaf 0x6d4db51) (.leaf 0x2aa0a9e2a507d5)) (.fork
      (.leaf 0x1a1b366cd4b) (.leaf 0x2074721dc8272018fa3580b092b90ae22b808ae))) (.fork (.fork
      (.leaf 0x351c985) (.leaf 0x21b28679dca6d298ca59293ca4a28109)) (.fork (.leaf 0x1b3b53fd4d5)
      (.leaf 0xe663970e52))))))

/-- A part of `db8_115`. -/
def db8_115_43 : Bank ℕ :=
  .fork db8_115_41 db8_115_42

/-- A part of `db8_115`. -/
def db8_115_44 : Bank ℕ :=
  .fork db8_115_40 db8_115_43

/-- A part of `db8_115`. -/
def db8_115_45 : Bank ℕ :=
  .fork db8_115_37 db8_115_44

/-- A part of `db8_115`. -/
def db8_115_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f507d2) (.leaf 0x14d44e50d54))
      (.leaf 0x1cbf54fd4e5)) (.fork (.leaf 0x3a8c9a3) (.leaf 0x25728bca1b27cc9cb268c97b254c93f2)))
      (.fork (.fork (.leaf 0x6dedb79) (.leaf 0x5321388492084f)) (.fork (.leaf 0x1b3b3604d5b)
      (.leaf 0x3630c4b)))) (.fork (.fork (.fork (.fork (.leaf 0x400cffd) (.leaf 0xd51))
      (.leaf 0x1c7d67f59df)) (.fork (.leaf 0x1b3f2bfcad7) (.leaf 0x3698d9c2ea0a68))) (.fork (.fork
      (.leaf 0x3014845) (.leaf 0x7c41dd04540d932740890)) (.fork (.leaf 0x1b213f84fd7)
      (.leaf 0x18c2625d14c3f54d96364cd513130883))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x301cc03) (.leaf 0x315c099)) (.leaf 0x1b4d633589b)) (.fork (.leaf 0x1c7f26fc9a1)
      (.leaf 0x189e4400fc0300c840))) (.fork (.fork (.leaf 0x4fdc099) (.leaf 0x1a1a636915a3b68b1d))
      (.fork (.leaf 0x1b693bace99)
      (.leaf 0x72c5c8767699d863458cd63218c663090164030e9b3540ad62b50994)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5e35789) (.leaf 0x44f0ffc)) (.leaf 0x207d6de5b3b)) (.fork
      (.leaf 0x1a0d3134c11) (.leaf 0x6d59b546d49b50))) (.fork (.fork (.leaf 0x164b222c833)
      (.leaf 0x1caa7280fdf2b909a4)) (.fork (.leaf 0x1b3b44f5117) (.leaf 0x1c894525009)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x269499f) (.leaf 0xd50041c099))
      (.leaf 0x19f75ddd751)) (.fork (.leaf 0x59cc9f5)
      (.leaf 0x67c99e84428da83678d943628d803588d583534d44262884a))) (.fork (.fork
      (.leaf 0x21a0867a19c866a198) (.leaf 0x26289802510913)) (.fork (.leaf 0x22eb36acd97)
      (.leaf 0x19df3f34d543540cfa)))) (.fork (.fork (.fork (.fork (.leaf 0x4869218) (.leaf 0x1619))
      (.leaf 0x21bf68fda0d)) (.fork (.leaf 0x402cc4d) (.leaf 0x1b783550ad4))) (.fork (.fork
      (.leaf 0x4a2c88d) (.leaf 0x7241c8671f0ea52b7899e)) (.fork (.leaf 0x8ba5017)
      (.leaf 0x68319fd63490063f2cd51))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3658d943648d90) (.leaf 0x21934030c54)) (.leaf 0x207563d58c3)) (.fork
      (.leaf 0x3e7ca9d) (.leaf 0x6870fcb303098c))) (.fork (.fork (.leaf 0x1b6f)
      (.leaf 0x71f1b3c44f0ffc30fc87c)) (.fork (.leaf 0x11173f5cf87) (.leaf 0x71fd13d44849a1))))
      (.fork (.fork (.fork (.leaf 0x67959e3) (.leaf 0x22e57295c91)) (.fork (.leaf 0x455cd95)
      (.leaf 0x1b642b50994))) (.fork (.fork (.leaf 0x207322d4881) (.leaf 0x1a3a68c110b3530c0c))
      (.fork (.leaf 0x95dd167) (.leaf 0x63258a44030e99312c990))))))

/-- A part of `db8_115`. -/
def db8_115_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x225c891) (.leaf 0xea335407c8041c099))
      (.leaf 0x1b5d5975617)) (.fork (.leaf 0x127b26f4951)
      (.leaf 0x9f027709be26a899626089500418098))) (.fork (.fork (.leaf 0x77eddf9)
      (.leaf 0x5d816203f80ea035809a5)) (.fork (.leaf 0x1c8f364cd65) (.leaf 0xfcb3f04f85)))) (.fork
      (.fork (.fork (.fork (.leaf 0x443510b) (.leaf 0xe52)) (.leaf 0x1f17685d9f9)) (.fork
      (.leaf 0x21b92ce4b07) (.leaf 0x81d18c34508ef5351cc563100894))) (.fork (.fork
      (.leaf 0xeef22bc7f1) (.leaf 0x40490083ff8e3d)) (.fork (.leaf 0x20514044ffd)
      (.leaf 0x18e063798dc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34b8d2c)
      (.leaf 0x13a1)) (.leaf 0x1c8f63458a5)) (.fork (.leaf 0xc472c1ca5d) (.leaf 0x7760d9f))) (.fork
      (.fork (.leaf 0x17bb) (.leaf 0xea43a68bb1)) (.fork (.leaf 0x81a4eeb) (.leaf 0x2af0ab2))))
      (.fork (.fork (.fork (.leaf 0x63358c9) (.leaf 0x2191725dc85)) (.fork (.leaf 0x21b931e4c47)
      (.leaf 0x21b968c18c23624d7c3540c4c3128b07))) (.fork (.fork (.leaf 0x1a0d222c84f)
      (.leaf 0x8be22d0805)) (.fork (.leaf 0x81f5143) (.leaf 0x21916d45b493a64b11)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2af4ab9) (.leaf
      (words [0x81213084220187d3, 0xe663578d5035388, 0x4351014394fd739a, 0xd67558fa63c54c14,
      0x207]))) (.leaf 0x26bb5edd7af)) (.fork (.leaf 0x19db266c991) (.leaf 0x5e68eda36689dd)))
      (.fork (.fork (.leaf 0x243490ca43090ba42c) (.leaf 0x67618983a60ad7)) (.fork (.leaf 0x5404e67)
      (.leaf 0x867a19868258c863090083540cfb)))) (.fork (.fork (.fork (.fork (.leaf 0x588d621)
      (.leaf
      (words [0xc926f89442454106, 0x100c3f5cf842ec09, 0x4f910243b90d4434, 0x6588960245711424,
      0x8681b515df175]))) (.leaf 0x1c8f6d4db1f)) (.fork (.leaf 0x17813104bfd)
      (.leaf 0x581960458095fe))) (.fork (.fork (.leaf 0x4fa48ab) (.leaf 0x3b90eda38ecbb0)) (.fork
      (.leaf 0x175544550f7) (.leaf 0x20517251c8e685d9e2677113c3ff0c4c3100895223088a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a94ea1) (.leaf 0x1dd5)) (.leaf 0x22ff63fd8d7)) (.fork
      (.leaf 0x16252b94ab3) (.leaf 0x95d9169))) (.fork (.fork (.leaf 0x22ed)
      (.leaf 0x1cb46dd103431bc8b4)) (.fork (.leaf 0x175f3f7cfb7) (.leaf 0x18c9625c845)))) (.fork
      (.fork (.fork (.leaf 0x68d5a2f) (.leaf 0x243181c605d)) (.fork (.leaf 0x18e7369cd43)
      (.leaf 0x86c9a0863350083128b0922fc847))) (.fork (.fork (.leaf 0xad7265c915)
      (.leaf 0x86ea1b04534d883120b08)) (.fork (.leaf 0x18f954e54c1)
      (.leaf 0x205c8161a1767698f963c58d1632161858491674058ea3265088d))))))

/-- A part of `db8_115`. -/
def db8_115_48 : Bank ℕ :=
  .fork db8_115_46 db8_115_47

/-- A part of `db8_115`. -/
def db8_115_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2158854) (.leaf 0x189f2650981247c7c8))
      (.leaf 0x18df597d607)) (.fork (.leaf 0x11212684947) (.leaf 0x110a3f28e8a3528c0a262884a)))
      (.fork (.fork (.leaf 0x1cb472c9cb072b9cac) (.leaf 0x2ad8aac2998913)) (.fork (.leaf 0x71b4d65)
      (.leaf 0xc0c3008bb2)))) (.fork (.fork (.fork (.fork (.leaf 0x40d502f) (.leaf 0xd5b))
      (.leaf 0x1c8f68459e5)) (.fork (.leaf 0x1c892c24ae1) (.leaf 0x86f21b2453114a3628c4a))) (.fork
      (.fork (.leaf 0x353c851) (.leaf 0x225888c22087f1)) (.fork (.leaf 0x1c85401cfe1)
      (.leaf 0x6d25149404cfd53a6cc55))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3134c4b)
      (.leaf 0x2058685d9ff53554c93e14d603554d50300099b2630946)) (.leaf 0x1c85631d8a3)) (.fork
      (.leaf 0x2053274c9bf) (.leaf 0x726915a317489a))) (.fork (.fork (.leaf 0x161d)
      (.leaf 0x9a4266891d)) (.fork (.leaf 0x7254ea3)
      (.leaf 0x1c9772119df630589f5e1d1474024fc13578d44312cc002b94ade251c7d3)))) (.fork (.fork
      (.fork (.leaf 0x62958a3) (.leaf 0x25796de5b65)) (.fork (.leaf 0x6d5cc55)
      (.leaf 0x8b822de8b722da))) (.fork (.fork (.leaf 0x18d52254847) (.leaf 0x86a219e4024c4a))
      (.fork (.leaf 0x1c8f454d11f) (.leaf 0x6308c4b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27fc9fb) (.leaf
      (words [0xde267898a225c88b, 0xcfff3a94c4a3028a, 0x7718d162918a2401, 0xd7211c7f68359e26,
      0x8ba22e28125c9]))) (.leaf 0x1b455e25759)) (.fork (.leaf 0x189f267c981)
      (.leaf 0x150e4f38895))) (.fork (.fork (.leaf 0x86fe1bd) (.leaf 0xd4c3508cfc33c8a69)) (.fork
      (.leaf 0x12533a6ce53) (.leaf
      (words [0xd527d499a26608b0, 0xc4c3128afd2b94a, 0x650d873600d58354, 0x43bc8daf36a0d9e3,
      0x8d044fd10140b8ef, 0x45a0968019df6761, 0x71c1b4968c9a1e68]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x530d4c1) (.leaf 0xbf1)) (.leaf 0x242d68cda1b)) (.fork (.leaf 0x123f300cbcf)
      (.leaf 0x67f4d8935f4d50))) (.fork (.fork (.leaf 0x4e4484f) (.leaf 0x8bb21ac81b0ef3)) (.fork
      (.leaf 0x127b44f50d1)
      (.leaf 0x1b3f68c9a0c68199ec675d8d162910104018d463510c1126689902608851))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x397ce5b) (.leaf 0x1015)) (.leaf 0x21b763e58c9)) (.fork
      (.leaf 0x12852c1ca93) (.leaf 0x5ed90fb))) (.fork (.fork (.leaf 0x1f3b)
      (.leaf 0x7249b5245490123144892)) (.fork (.leaf 0x128d4034f95) (.leaf
      (words [0x5030f89a4224087e, 0xd463510c563150c, 0x4f90103ff8d96365, 0x171fd8d162fd1504,
      0x21918125c9]))))) (.fork (.fork (.fork (.leaf 0x6835a07) (.leaf 0x257d72f5ca9)) (.fork
      (.leaf 0x18a13584d43) (.leaf 0x40eccfa))) (.fork (.fork (.leaf 0x22e322ac895)
      (.leaf 0x207e81d113d3608c42)) (.fork (.leaf 0x1c7d49ed261) (.leaf 0x18c9459d00c312c99b))))))

/-- A part of `db8_115`. -/
def db8_115_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945)
      (.leaf 0x22f867f0d883544b07274c9c826f49152250107)) (.leaf 0x2053594d63f)) (.fork
      (.leaf 0x150f274c969) (.leaf 0x1a326879a0067b19d8583938e4938106))) (.fork (.fork
      (.leaf 0x814a050) (.leaf 0x1790594101036409d3)) (.fork (.leaf 0x7c8cdab)
      (.leaf 0x179a3b68d9a)))) (.fork (.fork (.fork (.fork (.leaf 0x4535149) (.leaf 0x128d))
      (.leaf 0x2191685da05)) (.fork (.leaf 0xd893124ba9) (.leaf 0x1a303530c0c))) (.fork (.fork
      (.leaf 0x112b21ac807) (.leaf 0x18d063198bc3a04980)) (.fork (.leaf 0x867d00d)
      (.leaf 0x177c3ff0d7c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x356cd59)
      (.leaf 0x2b5499a2658946)) (.leaf 0x1f2563958b3)) (.fork (.leaf 0x394ca95)
      (.leaf 0x1b446ce8e99))) (.fork (.fork (.leaf 0x19f5) (.leaf 0x629189a300c846)) (.fork
      (.leaf 0x8ba4eeb) (.leaf 0x1b5d6cfd8c2625d14c440d016401cd47)))) (.fork (.fork (.fork
      (.leaf 0x63a58e7) (.leaf 0x21af72c5c85)) (.fork (.leaf 0xfc13504cfb)
      (.leaf 0x86e1a034018d8935f0d563540cfc3128b07))) (.fork (.fork (.leaf 0x1b212184857)
      (.leaf 0x4af12b2433ca92)) (.fork (.leaf 0x86dd14d)
      (.leaf 0x18d163251484020d963650d463510c482c4c9bf2454888)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c70b1a) (.leaf 0x7244b132b7c99f)) (.leaf 0x1b3b62fd899)) (.fork
      (.leaf 0x1a3f27fc991) (.leaf 0x67c0af7))) (.fork (.fork (.leaf 0x12b7)
      (.leaf 0x19fe62f913e3ff8aff)) (.fork (.leaf 0x6cece95) (.leaf 0x68318cc630900c3540c40))))
      (.fork (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748) (.leaf 0x2052))
      (.leaf 0x205f6d65b3b)) (.fork (.leaf 0x18cd3134c07) (.leaf 0x62b98ac62a98a6))) (.fork (.fork
      (.leaf 0x542c88b) (.leaf 0x15225460fa7)) (.fork (.leaf 0x18e7459d103)
      (.leaf 0x100c4020ffd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bfcefd)
      (.leaf 0x128b)) (.leaf 0x1b4568259d5)) (.fork (.leaf 0x6364b1d)
      (.leaf 0x8bfa2f445591543658c56))) (.fork (.fork (.leaf 0x9c7221c7c9)
      (.leaf 0x62c98a84400d472600840)) (.fork (.leaf 0x18f140c4fc3)
      (.leaf 0x19ff63098974530ea33658c4c)))) (.fork (.fork (.fork (.leaf 0x6d25b47)
      (.leaf 0x257d8bfe2e9)) (.fork (.leaf 0x1a093624d4d)
      (.leaf 0x6d21a3268c1a0744f4eff3a8cd573540c4a22fc880))) (.fork (.fork (.leaf 0xc49272491f)
      (.leaf 0x18f263798ca63018ac62616044e11244)) (.fork (.leaf 0x1a17543d4cb)
      (.leaf 0x8175c9b67fd0003ff8ffc2630945))))))

/-- A part of `db8_115`. -/
def db8_115_51 : Bank ℕ :=
  .fork db8_115_49 db8_115_50

/-- A part of `db8_115`. -/
def db8_115_52 : Bank ℕ :=
  .fork db8_115_48 db8_115_51

/-- A part of `db8_115`. -/
def db8_115_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2114843) (.leaf
      (words [0xbf21f47d5041c099, 0x4c3e300caa82a989, 0x64cd7e3504cfb314, 0xa4a1124649110023,
      0x3864e112964a5128, 0x593d64f513ca4f11, 0x63498c9543d4fe53]))) (.leaf 0x189b586d607)) (.fork
      (.leaf 0x10e52594947) (.leaf 0x2ec8ba8297891e))) (.fork (.fork (.leaf 0x7225c87)
      (.leaf 0x14e44e912643590861)) (.fork (.leaf 0x1b453624d5b) (.leaf 0x1a30630900c3624d50))))
      (.fork (.fork (.fork (.fork (.leaf 0x404d011) (.leaf 0xae3)) (.leaf 0x1c8d68359e5)) (.fork
      (.leaf 0x1b652c94ad5) (.leaf 0x3594d563550ba7))) (.fork (.fork (.leaf 0x312c88d)
      (.leaf 0x1f2e77b8daf27b88ae)) (.fork (.leaf 0x1b514044fd5) (.leaf 0x63098974530d96)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x310cc3d) (.leaf
      (words [0x9b26308b5223484c, 0x4d503538cfd2b789, 0x2c102f3594d5e355, 0x254014d853254c45,
      0x9d863e58f1626189, 0xe9a32685d9ff6769, 0x72c9cae723db666c, 0x21b2]))) (.leaf 0x1b7563d589b))
      (.fork (.leaf 0x1caf27bc99f) (.leaf 0x1c7c44f0ffc30fc87c))) (.fork (.fork (.leaf 0x5424109)
      (.leaf 0x1a2e63b902e3bb8b2f)) (.fork (.leaf 0x7214e9f) (.leaf 0x18c235407d2)))) (.fork (.fork
      (.fork (.leaf 0x623188a) (.leaf 0x21a56d95b47)) (.fork (.leaf 0x6d14c47)
      (.leaf 0x72d1cb272c1cae))) (.fork (.fork (.leaf 0x18c1220c845) (.leaf 0x81a205e3ff4c40))
      (.fork (.leaf 0x1b654595115) (.leaf 0x19fc6308d51)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x274c9d1) (.leaf 0x1b566d518d163251504040d463510c422b549d3271c997224088b))
      (.leaf 0x1a2f5ebd74b)) (.fork (.leaf 0x5d749a5) (.leaf 0x14c04e00d403000847))) (.fork (.fork
      (.leaf 0x86d61b3) (.leaf 0xc103018a5d)) (.fork (.leaf 0xfcb3a2ce3b)
      (.leaf 0x1a0963218c24020d5033f0adf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12964a512924a4128e) (.leaf 0x1385)) (.leaf 0x22eb68ada17)) (.fork (.leaf 0x452cc4b)
      (.leaf 0x6d24b072b5c997))) (.fork (.fork (.leaf 0x4ab48b5) (.leaf 0x8baa1aa81a8ee5)) (.fork
      (.leaf 0x90b5035) (.leaf
      (words [0x9a2630982224087e, 0x8d443158c3e2b589, 0x4550104024d96351, 0xf63458bf62911534,
      0x1b3])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36acda7) (.leaf 0x2191315088c))
      (.leaf 0x21a563958c7)) (.fork (.leaf 0x43a4aa7) (.leaf 0x20643ffcc3c2bf09bc))) (.fork (.fork
      (.leaf 0x1cad) (.leaf 0x7229b4a452900a311c88a)) (.fork (.leaf 0x1153404cf87)
      (.leaf 0x7245c856d11b3e63598c844f9115404d0103544adb2b58ad4269088a)))) (.fork (.fork (.fork
      (.leaf 0x67fd9fd) (.leaf 0x22f572c5c8f)) (.fork (.leaf 0x13d3364cd1b)
      (.leaf 0x7c01c8068019fc54013c044f90164048ffe35f8d7c30f8c3c26f887e))) (.fork (.fork
      (.leaf 0x21b322d488b) (.leaf 0x1b7a6dc11173558ad6)) (.fork (.leaf 0x18c349ed245) (.leaf
      (words [0x9a2608945225484a, 0xcfdf3668d4a30289, 0x54d142450110a401, 0xe5df574a4e3924e4,
      0x9da67618e5628578, 0xc9a17681da0067b1, 0x21916d11b3b68])))))))

/-- A part of `db8_115`. -/
def db8_115_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48af)
      (.leaf 0x19fc6330e993044b112c1c9bd2654990260891c1f20107)) (.leaf 0x1c8f5955621)) (.fork
      (.leaf 0x14c92644967) (.leaf 0x63e98e663498c862d18a06231742530809a))) (.fork (.fork
      (.leaf 0x7c55f11) (.leaf 0x1788592100836209c7)) (.fork (.leaf 0x7764da1)
      (.leaf 0x867219a8661ca47289a356891a226795161453502f3a8c9f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x450d13d) (.leaf 0x846)) (.leaf 0x2059686da03)) (.fork (.leaf 0xd0f2f3cba7)
      (.leaf 0x8bc9c946d5189740510123bfcc542b5c8942208880))) (.fork (.fork (.leaf 0xfe121847fd)
      (.leaf 0x1650591963c39b4aac)) (.fork (.leaf 0x207540d5003) (.leaf 0x6cf98c2625c107)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3534d4b) (.leaf 0x68454c94f513ce4e4138e405cf94))
      (.leaf 0x1cb963e589f)) (.fork (.leaf 0xd7d2bf4a67) (.leaf 0x594164639b4aac))) (.fork (.fork
      (.leaf 0x18cf) (.leaf 0x161c5848bf1)) (.fork (.leaf 0x868ceeb) (.leaf
      (words [0x502c4c9f027b89d3, 0x91494048d603578d, 0x35d8c2585d60457f, 0xf68359ff67699d86,
      0x1a472c1b5d6d51b3, 0x257886ea1b8869a]))))) (.fork (.fork (.fork (.leaf 0x635d8d5)
      (.leaf 0x219b7285c85)) (.fork (.leaf 0xeef36bccf1) (.leaf 0x8be513d35f0c3c2c4cafc))) (.fork
      (.fork (.leaf 0x1a1f228484f) (.leaf 0xefe3bd0e45)) (.fork (.leaf 0x21ab45ad14d)
      (.leaf 0x2604946)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b94adf)
      (.leaf 0x219168459ff45410103140b09274c9bf2240881)) (.leaf 0x1a25639588b)) (.fork
      (.leaf 0x1a05271c991) (.leaf 0x5d20abb))) (.fork (.fork (.leaf 0x1241) (.leaf 0x19dc6270ae3))
      (.fork (.leaf 0x15293bace67) (.leaf 0x2140846)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5955653) (.leaf 0x1b5167f18d358f915340310063f5cafe2b789c62510106))
      (.leaf 0x20496d2db3b)) (.fork (.leaf 0x18c33104c05) (.leaf 0x5d4174e5d29748))) (.fork (.fork
      (.leaf 0x5324851) (.leaf 0x116a4580f85)) (.fork (.leaf 0x18bb450d101)
      (.leaf 0x1c9a456889a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bacee5) (.leaf 0xd83))
      (.leaf 0x1b3b680d9d5)) (.fork (.leaf 0x624cadb) (.leaf 0x22ea8b810164050c56))) (.fork (.fork
      (.leaf 0x94520147c9) (.leaf 0xaf82bb8a69)) (.fork (.leaf 0x18bb400cfc1)
      (.leaf 0x68718dc4570edc)))) (.fork (.fork (.fork (.leaf 0x6c81b1e) (.leaf 0x243f86fe1a1))
      (.fork (.leaf 0x67c4d4b) (.leaf 0x1c7f58fcfe03a8c9bf))) (.fork (.fork (.leaf 0xb13274c915)
      (.leaf 0x90fa434456cda0)) (.fork (.leaf 0x19eb53b54c9)
      (.leaf 0x1b44685d8fa63c18c86260c40))))))

/-- A part of `db8_115`. -/
def db8_115_55 : Bank ℕ :=
  .fork db8_115_53 db8_115_54

/-- A part of `db8_115`. -/
def db8_115_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x223088a2220886)
      (.leaf 0x723d8d162314c65308d65351c994247c7c8042009a)) (.leaf 0x1a15595d60f)) (.fork
      (.leaf 0x11512744945) (.leaf 0x453100c3630c4c2230107))) (.fork (.fork (.leaf 0x7735dc7)
      (.leaf 0x5d016003f00e803500983)) (.fork (.leaf 0x1c893624d61)
      (.leaf 0x21b281ca06c68c5a086321008312898c222c883)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43a10e643910e2) (.leaf 0xd4f)) (.leaf 0x1cbf68fd9e5)) (.fork (.leaf 0x20492c24aff)
      (.leaf 0x3040c06))) (.fork (.fork (.leaf 0x3654895) (.leaf 0xd903618d7c33c4a66)) (.fork
      (.leaf 0x1caf40bcfdf) (.leaf 0x1a08630913c3ffcd65310c87c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31c0c6e) (.leaf 0x2204099)) (.leaf 0x1c8f634d89f)) (.fork
      (.leaf 0x21b127c49c9) (.leaf 0x18b24400d472600840))) (.fork (.fork (.leaf 0x174d)
      (.leaf 0x2b80ad6297c7d4)) (.fork (.leaf 0x1cb53bd4ea5) (.leaf
      (words [0x95223088a213c7d3, 0x90003ff8c542c248, 0x7698d7632500c402, 0xf6891a1168359ff6,
      0x5c7215c7d6d1db3, 0x8692]))))) (.fork (.fork (.fork (.leaf 0x63058bf) (.leaf 0x20517245c7d))
      (.fork (.leaf 0x722cc4b) (.leaf 0x86f21b24524c4a))) (.fork (.fork (.leaf 0x1a01220484f)
      (.leaf 0x95ca43240bc9f2)) (.fork (.leaf 0x2053454d13f) (.leaf 0x18c1)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a78a9c2a68a98) (.leaf 0x681914d3620c482c209c82220107))
      (.leaf 0x20515e4577d)) (.fork (.leaf 0x18e7279c983) (.leaf 0x16203f80ea035809a5))) (.fork
      (.fork (.leaf 0x22f48bca2f08bba2ec) (.leaf 0x160857f8ab1)) (.fork (.leaf 0x4a54e53) (.leaf
      (words [0xfc266899822e0888, 0xcc482b80ade27f89, 0x18d883578d54351, 0x968258a440c10084,
      0x21b06dc1b4]))))) (.fork (.fork (.fork (.fork (.leaf 0x1520547951c5469518)
      (.leaf 0x721d8c74041006)) (.leaf 0x257d68fda29)) (.fork (.leaf 0x137f301cbd9)
      (.leaf 0x53194c453094c0))) (.fork (.fork (.leaf 0x4f54895) (.leaf 0x8bda1b681d8efd)) (.fork
      (.leaf 0x150d45350e9) (.leaf 0x1f147c29dbe7201b4068018c0590113d400cd7e2bd89be220487e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a64e95) (.leaf 0x880)) (.leaf 0x22e363958d5))
      (.fork (.leaf 0x14d92b6caa7) (.leaf 0x72c11213580ae0))) (.fork (.fork (.leaf 0x868c107)
      (.leaf 0x1c9a6d6915a316c89a)) (.fork (.leaf 0x14d53f54fa3) (.leaf 0x18e96370fc12608980))))
      (.fork (.fork (.fork (.leaf 0x687da1b) (.leaf 0x21918146047)) (.fork (.leaf 0x18c7361cd41)
      (.leaf 0x18c23624d5f3540c4a))) (.fork (.fork (.leaf 0x243f22fc8a1)
      (.leaf 0x21bc86c91473628c4a)) (.fork (.leaf 0x1a114f4538b)
      (.leaf 0x21a068258df632d15c401cc4a))))))

/-- A part of `db8_115`. -/
def db8_115_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x263498b)
      (.leaf 0x21b572d1b744058ef53128c402234881)) (.leaf 0x18bb5e0d745)) (.fork (.leaf 0x586499b)
      (.leaf 0x1b7e6da9b566d31b38676975a536809a))) (.fork (.fork (.leaf 0x207481ca07081ba06c)
      (.leaf 0x5eb966e40b8eee36b89f5)) (.fork (.leaf 0x207136c4d7f) (.leaf 0x72719df351cc4a))))
      (.fork (.fork (.fork (.fork (.leaf 0x458115e457115a) (.leaf 0x985)) (.leaf 0x21af68bda07))
      (.fork (.leaf 0xeef31bcbb1) (.leaf 0x3640d8635f0a66))) (.fork (.fork (.leaf 0x491c845)
      (.leaf 0x1a166831a023a2c990)) (.fork (.leaf 0x21b540d500d) (.leaf 0x7239b3e6308d50)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x360cd7f) (.leaf 0x19fc4030d51263488d))
      (.leaf 0x205f63858c1)) (.fork (.leaf 0x3a64ad9) (.leaf 0x21ac81b0ef3))) (.fork (.fork
      (.leaf 0x1b29) (.leaf 0x67899d8303484e)) (.fork (.leaf 0x257f3bfceeb)
      (.leaf 0x63258a53a8c980)))) (.fork (.fork (.fork (.leaf 0x63fd8f9) (.leaf 0x21af72bdc87))
      (.fork (.leaf 0xffd35f4cfb) (.leaf 0xfcd3e1ce3d))) (.fork (.fork (.leaf 0x1c87221c85f)
      (.leaf 0x17b65eb10fb)) (.fork (.leaf 0x8bdd153)
      (.leaf 0x685da1068318e66325167405cc412c9499a261c915)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f40bce) (.leaf
      (words [0x833544897222c109, 0xd8d04040fa5399cd, 0x8359ff67899dc634, 0x57269c917229c846,
      0x2e88b8a2de8161ca, 0x2]))) (.leaf 0x1b45632d897)) (.fork (.leaf 0x1b512744995)
      (.leaf 0x63991663b98b27))) (.fork (.fork (.leaf 0x4e8409b) (.leaf 0x1a1063411504040b11))
      (.fork (.leaf 0x6d2ce99) (.leaf 0x1b3a68218c8401d0033620d50312cb08220c7d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5dfd77d) (.leaf 0x219167f10104018109)) (.leaf 0x20756dc5b3b)) (.fork
      (.leaf 0x19f330ccc0b) (.leaf 0x67919e267799dc))) (.fork (.fork (.leaf 0x548c8a7)
      (.leaf 0x1b646d68fd52b50994)) (.fork (.leaf 0x1a07451d10b) (.leaf 0x68e1a2e3528c0a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f30fca) (.leaf 0x84e)) (.leaf 0x1b6568959d5))
      (.fork (.leaf 0x6814b09) (.leaf 0x8942228880))) (.fork (.fork (.leaf 0xafd21f47d3)
      (.leaf 0x1f02770914235f4882)) (.fork (.leaf 0x1a07401cfcb) (.leaf
      (words [0xe42b88ae02690990, 0xd513504cfb3130a, 0xf54ede3a6cd96358, 0x8630915045311023,
      0xc827201b3e677d8c, 0x1c947245]))))) (.fork (.fork (.fork (.leaf 0x6d85b5d)
      (.leaf 0x39a0e5e39507f3)) (.fork (.leaf 0x1a3936e4d4b)
      (.leaf 0x81c5c7e63358c240c10083a8cd893578d553540c472c24ade26fc91322c087e))) (.fork (.fork
      (.leaf 0x356c999) (.leaf 0x243c86f207c77f1b7c63f167c4ff12bc)) (.fork (.leaf 0x1b47541d4d5)
      (.leaf 0xe543948a9d))))))

/-- A part of `db8_115`. -/
def db8_115_58 : Bank ℕ :=
  .fork db8_115_56 db8_115_57

/-- A part of `db8_115`. -/
def db8_115_59 : Bank ℕ :=
  .fork db8_115_55 db8_115_58

/-- A part of `db8_115`. -/
def db8_115_60 : Bank ℕ :=
  .fork db8_115_52 db8_115_59

/-- A part of `db8_115`. -/
def db8_115_61 : Bank ℕ :=
  .fork db8_115_45 db8_115_60

/-- A part of `db8_115`. -/
def db8_115_62 : Bank ℕ :=
  .fork db8_115_30 db8_115_61

/-- A part of `db8_115`. -/
def db8_115_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26c099) (.leaf 0x5324aa6))
      (.leaf 0x1b4d54154d5)) (.fork (.leaf 0x394c955) (.leaf 0x1a3c68a1a1468299f6678974e533938e)))
      (.fork (.fork (.leaf 0x6da5b65) (.leaf 0x43a10de4350805)) (.fork (.leaf 0x1b3b360cd57)
      (.leaf 0xefb33f0ba829a0a5f)))) (.fork (.fork (.fork (.fork (.leaf 0x3fb8fec3fa8fe8)
      (.leaf 0xe55)) (.leaf 0x1b7368cd9db)) (.fork (.leaf 0x688cb25) (.leaf 0xee63b70bb2))) (.fork
      (.fork (.leaf 0xb13224c7d5) (.leaf 0x7c19dc64518d892718886)) (.fork (.leaf 0x688cfcb)
      (.leaf 0x7215c7f2b849c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec)
      (.leaf 0x67fd00c315c099)) (.leaf 0x1b496325897)) (.fork (.leaf 0x1b7527d499b)
      (.leaf 0x63e903a3be8b39))) (.fork (.fork (.leaf 0x13c7041c099) (.leaf 0x1a1063411504040b13))
      (.fork (.leaf 0x6d2ce9b) (.leaf 0x18c23658d502c207d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e0577f) (.leaf 0x1c876325166457114c3f8499e)) (.leaf 0x20736dcdb43)) (.fork
      (.leaf 0x1a03310cc11) (.leaf 0x6859a146841a0e))) (.fork (.fork (.leaf 0x54dc8bb)
      (.leaf 0x1b646d68fd72b50994)) (.fork (.leaf 0x1a1b456d10b)
      (.leaf 0x5e417875d8975c40490103ff4ea535f4d542c4cafd2b94ab62678915)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x26689982658994)
      (.leaf 0x21a0723db746d758d363258a13bf8efc3580d5e3540c4a27449471f4c107))
      (.leaf 0x18d75e5d747)) (.fork (.leaf 0x58ec9bf) (.leaf 0x8bca2de7751b5463516544a50098)))
      (.fork (.fork (.leaf 0x81f6079) (.leaf 0x213084220187fc1fc87d3)) (.fork (.leaf 0x21a13684d8d)
      (.leaf 0x1c8f682513e40d0d5033f099b220c7d3)))) (.fork (.fork (.fork (.fork (.leaf 0x458515d)
      (.leaf 0x18a5)) (.leaf 0x21ad68c5a0d)) (.fork (.leaf 0xefb31ecbb3) (.leaf 0x3658c55))) (.fork
      (.fork (.leaf 0x494484f) (.leaf 0x1a166831a023a34990)) (.fork (.leaf 0x21bf40fd00d)
      (.leaf 0x6d25b4668418d463298c240210063ff8d503130c4a2c4c9d126fc99f266c886))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x362cd87) (.leaf 0x1c912254845)) (.leaf 0x205f637d8c3)) (.fork
      (.leaf 0x3a8cae5) (.leaf 0x4a60f93))) (.fork (.fork (.leaf 0x6d14109) (.leaf 0x1c666c98c2d))
      (.fork (.leaf 0x11013f04f85) (.leaf 0x634d8c76294987)))) (.fork (.fork (.fork
      (.leaf 0x19da67619d667519d2) (.leaf 0x21bf72ddc87)) (.fork (.leaf 0x1013364ccfd) (.leaf
      (words [0x50352cc553028986, 0xcfd53f34d83355cd, 0x30589a451913c404, 0x86d45b3f67558ca6,
      0x205])))) (.fork (.fork (.leaf 0x2059228487f) (.leaf 0x18fe63d11013518c06)) (.fork
      (.leaf 0x90b515b) (.leaf 0x86aa1a88689c87685da07459d14c45289a5))))))

/-- A part of `db8_115`. -/
def db8_115_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x222c889) (.leaf
      (words [0x9420187d3041c09a, 0x8adb274499b22588, 0x600d553540af62b8, 0xc3becea439a0d923,
      0x8d463414da5360ef, 0x79b5d6d59a176751, 0x81]))) (.leaf 0x1b215885617)) (.fork
      (.leaf 0x123f261c94f) (.leaf 0x11504040d903140b102740890))) (.fork (.fork (.leaf 0x7755dd1)
      (.leaf 0x5d516143f50e943550995)) (.fork (.leaf 0x1c8f365cd5f)
      (.leaf 0x6d21b46633589b351cc40)))) (.fork (.fork (.fork (.fork (.leaf 0x43f10fa43e10f6)
      (.leaf 0x14cf)) (.leaf 0x1dd9686d9ed)) (.fork (.leaf 0x21912c44b07)
      (.leaf 0x68098c24509002))) (.fork (.fork (.leaf 0x367c8a1) (.leaf 0xd923620d7e33cca68))
      (.fork (.leaf 0x1dd7405cfef) (.leaf 0x2049631d8bf44f8ffe3630d4630f8b0926f887e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x33f0cfa) (.leaf 0x9a)) (.leaf 0x1c91634589f)) (.fork
      (.leaf 0x22ef27bc9d1) (.leaf 0x19ea4430d51263084c))) (.fork (.fork (.leaf 0x1775)
      (.leaf 0x3580d5633f0ba7)) (.fork (.leaf 0x1cbd3bfcea3) (.leaf 0x5e417865df0ab6)))) (.fork
      (.fork (.fork (.leaf 0x18cc63298c863198c4) (.leaf 0x205d7275c7f)) (.fork (.leaf 0x723cc51)
      (.leaf 0x86f21b263218c640210063128b07))) (.fork (.fork (.leaf 0x1a012204851)
      (.leaf 0x95f243c40ec9fc)) (.fork (.leaf 0x2065459513d) (.leaf 0x625c846)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2aa0aa62a90aa2) (.leaf 0x41c099)) (.leaf 0x21915e45787))
      (.fork (.leaf 0x18f927e4981) (.leaf 0x5df0ffc35f09bd))) (.fork (.fork (.leaf 0x8bd62f3)
      (.leaf 0x17485cf8abb)) (.fork (.leaf 0x12bd3bfce53)
      (.leaf 0x1b3b677d8a46289897623513d4404ffd)))) (.fork (.fork (.fork (.fork (.leaf 0x583d60b)
      (.leaf 0x1c8767f18c7)) (.leaf 0x1c7f6cfdb21)) (.fork (.leaf 0x150f3144be5)
      (.leaf 0x53914e253794dc))) (.fork (.fork (.leaf 0x4f6489b) (.leaf 0x8aa22807fd)) (.fork
      (.leaf 0x1517455d0e9) (.leaf 0x20516d45b3f3a64b11))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a6ce99) (.leaf 0xe9f)) (.leaf 0x22f563d58d7)) (.fork (.leaf 0x150f2c4caa3)
      (.leaf 0x81b1141))) (.fork (.fork (.leaf 0x86b4109) (.leaf 0x1ca06d8116031748a0)) (.fork
      (.leaf 0x150f405cfa3) (.leaf 0x95d62f486921a2683514c3bd4d5130449f422d48962144109)))) (.fork
      (.fork (.fork (.leaf 0x1a2a68a1a266891a22) (.leaf 0x21b181c6049)) (.fork
      (.leaf 0x18d13644d41) (.leaf
      (words [0x62b94a672678882, 0x8d50352cc3e3028b, 0x670d86360cd7e357, 0xa40090003f34ea03,
      0x9d86281142450100, 0x29a3268c1a03677d, 0x7269c8a721dc7f6d, 0x81c205c])))) (.fork (.fork
      (.leaf 0xa5d2474913) (.leaf 0x86ea1b04524d883120b08)) (.fork (.leaf 0x1c914f3d3a5)
      (.leaf 0x63458c7))))))

/-- A part of `db8_115`. -/
def db8_115_65 : Bank ℕ :=
  .fork db8_115_63 db8_115_64

/-- A part of `db8_115`. -/
def db8_115_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213c84b)
      (.leaf 0x351cbb01f487c8041c099)) (.leaf 0x18c1590d605)) (.fork (.leaf 0x110b262c945)
      (.leaf 0x10d03e40e503440bd02a40950))) (.fork (.fork (.leaf 0x727dc9b)
      (.leaf 0x54113c44a1088b)) (.fork (.leaf 0x1b5d3674d57) (.leaf 0x1a30630902f3624d50)))) (.fork
      (.fork (.fork (.fork (.leaf 0x405d013) (.leaf 0x1c83)) (.leaf 0x1c8f683d9df)) (.fork
      (.leaf 0x1c7d2bf4adf) (.leaf 0x1c9c2b809a0))) (.fork (.fork (.leaf 0x3154897)
      (.leaf 0x1f3077c0db127c08b0)) (.fork (.leaf 0x1b7b40ecfd7) (.leaf 0x63098974530ea5)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x310cc41)
      (.leaf 0x1c8f6d51b4a676150753614c940450093550ad4266c099)) (.leaf 0x1c7f62fd8a1)) (.fork
      (.leaf 0x1cbd27f49a5) (.leaf 0x1b5245490123144892))) (.fork (.fork (.leaf 0x152d)
      (.leaf 0x1a3063c10303bc0b31)) (.fork (.leaf 0x7234ea3) (.leaf 0x19df627cf87)))) (.fork (.fork
      (.fork (.leaf 0x6265897) (.leaf 0x21bf6dfdb4d)) (.fork (.leaf 0x6d2cc4b)
      (.leaf 0x7ca9f287c91f22))) (.fork (.fork (.leaf 0x18cb222c845) (.leaf 0x81a205e3ffcc40))
      (.fork (.leaf 0x1c7d44f511f) (.leaf 0x6308d51)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d09f227c09ee) (.leaf
      (words [0x87225c88b1f487c9, 0x8c0627bc9d126949, 0x3c10e6404cd46312, 0x6455114a451d0fa4,
      0x7081b1b7e6dc13f, 0x8bca]))) (.leaf 0x1b3b5df5757)) (.fork (.leaf 0x5e3c9d3)
      (.leaf 0x53513943550855))) (.fork (.fork (.leaf 0x86ee1b9) (.leaf 0xc103018a5f)) (.fork
      (.leaf 0x11013a04e45) (.leaf 0x6de9b703558ad6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13864e113824e0137e) (.leaf 0xc01)) (.leaf 0x22f568d5a17)) (.fork (.leaf 0x4554c55)
      (.leaf 0x72211484020d86355cc4a222c888))) (.fork (.fork (.leaf 0x4e14845)
      (.leaf 0x8baa1aa81a8eeb)) (.fork (.leaf 0x95cd035)
      (.leaf 0x1b3f63458bf629115344550104024d963518d443158ad6266898c2608890))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36e8db8) (.leaf 0xc54)) (.leaf 0x21ad63c58c7)) (.fork
      (.leaf 0x48fca91) (.leaf 0x90b1033))) (.fork (.fork (.leaf 0x1de3)
      (.leaf 0x7229b4a452900a312488a)) (.fork (.leaf 0x127b400cf8f) (.leaf 0x6859a0c6808990))))
      (.fork (.fork (.fork (.leaf 0x680d9ff) (.leaf 0x22ff72fdc97)) (.fork (.leaf 0x150f364cd23)
      (.leaf 0x1a3063090063624d7c3540cfc3128b07))) (.fork (.fork (.leaf 0x21bf22fc88d)
      (.leaf 0x1cb872b91213578ade)) (.fork (.leaf 0x18f14ab5247)
      (.leaf 0x7275b5f6c858e1628589b59616215848987))))))

/-- A part of `db8_115`. -/
def db8_115_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb)
      (.leaf 0x8b9205c81458e663718d245911544540c56274c9442254845)) (.leaf 0x1c8f594d625)) (.fork
      (.leaf 0x14fd26f4963) (.leaf 0x18fe63a98d662e18a45d194c6042009a))) (.fork (.fork
      (.leaf 0x1f2a7ca1f267c91f22) (.leaf 0x1788592100836209c9)) (.fork (.leaf 0x7c2cd8d)
      (.leaf 0x72e1cb53580d5e)))) (.fork (.fork (.fork (.fork (.leaf 0x453114a4521146)
      (.leaf 0x98d)) (.leaf 0x207168c59ff)) (.fork (.leaf 0xd43300cba9)
      (.leaf 0x8bd22f268bda1668518f14549012))) (.fork (.fork (.leaf 0x100922247fd)
      (.leaf 0x17925e2177e39dcab8)) (.fork (.leaf 0x21914045007) (.leaf
      (words [0xd626909132258894, 0xd46310cae22b6ca, 0xe211214024ffe3ff, 0xf721db3e631d8bf5,
      0x811dc8])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4f) (.leaf 0x1284222c107))
      (.leaf 0x1dd963858ad)) (.fork (.leaf 0xd932c4ca69) (.leaf 0x5e2177e39e4ab8))) (.fork (.fork
      (.leaf 0x18ef) (.leaf 0x175c5d48bfb)) (.fork (.leaf 0x86ccef3) (.leaf 0x18d9)))) (.fork
      (.fork (.fork (.leaf 0x63858df) (.leaf 0x219f7285c85)) (.fork (.leaf 0xf8f343ccfb) (.leaf
      (words [0x4a2c1cada2668998, 0xd563550d503150c, 0x4f51154020d8935f, 0xb6845a09625d1474,
      0xc947241b546d25b3, 0x21b886cd])))) (.fork (.fork (.leaf 0x1a2b22ac851)
      (.leaf 0x40e90303e14cfc)) (.fork (.leaf 0x86cd14b)
      (.leaf 0x8171a0d63258a4459d0164040e992640915)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bfcafd) (.leaf 0x631d89f2c2499426047d3)) (.leaf 0x1b216285897)) (.fork
      (.leaf 0x1a1d277498d) (.leaf 0x19d44450fd43a50adb))) (.fork (.fork (.leaf 0x125d)
      (.leaf 0x19f062c0af7)) (.fork (.leaf 0x18e53b94e81) (.leaf 0x1a0663198c240310063540b08))))
      (.fork (.fork (.fork (.fork (.leaf 0x17465d117425d0173e) (.leaf 0x1291))
      (.leaf 0x20496d25b3f)) (.fork (.leaf 0x18c3310cc07) (.leaf 0x5de17765dc9770))) (.fork (.fork
      (.leaf 0x534484f) (.leaf 0x116a4580f87)) (.fork (.leaf 0x18c7451d101)
      (.leaf 0x22ea8ba18d145910133150b11262c915))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bc4eef) (.leaf 0x127a)) (.leaf 0x1b3f67fd9d7)) (.fork (.leaf 0x6294ae3)
      (.leaf 0x1c866d191464018c4c3128886))) (.fork (.fork (.leaf 0x997215c7cb)
      (.leaf 0xff83fb8cfb)) (.fork (.leaf 0x18c94024fc3) (.leaf
      (words [0x5630f89a42254883, 0xffe3658d463510c, 0x52514344f9101403, 0x863458cd62fd8974,
      0x497245c7f67f18f, 0x21ba86e219181c2]))))) (.fork (.fork (.fork (.leaf 0x6ce5b37)
      (.leaf 0x257f86f61a9)) (.fork (.leaf 0x67dcd51) (.leaf
      (words [0x7c3540c4a310cb06, 0xd0354024ea33624d, 0x8bd8c6453514640e, 0x286b207e81ca06c6,
      0x86da1b])))) (.fork (.fork (.leaf 0xb27279c915) (.leaf 0x90fa4344584da0)) (.fork
      (.leaf 0x19ff540d4c9) (.leaf 0x68598d66349011))))))

/-- A part of `db8_115`. -/
def db8_115_68 : Bank ℕ :=
  .fork db8_115_66 db8_115_67

/-- A part of `db8_115`. -/
def db8_115_69 : Bank ℕ :=
  .fork db8_115_65 db8_115_68

/-- A part of `db8_115`. -/
def db8_115_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ff07fa)
      (.leaf 0x351c91f1f487c8041c099)) (.leaf 0x207b54dd4fd)) (.fork (.leaf 0x3bfc9fd)
      (.leaf 0x251091c24487c8))) (.fork (.fork (.leaf 0x6df5b7b) (.leaf 0x14d44e512543550855))
      (.fork (.leaf 0x1b47361cd55) (.leaf 0x68c18c240b900c3bfcd89355cd50)))) (.fork (.fork (.fork
      (.fork (.leaf 0x403100a4021006) (.leaf 0xc0f)) (.leaf 0x1c8568359df)) (.fork
      (.leaf 0x1b492c24ad7) (.leaf 0xc4a223088a))) (.fork (.fork (.leaf 0x304484f)
      (.leaf 0x1f1e777915e366c89e)) (.fork (.leaf 0x1b3f3ffcfd7)
      (.leaf 0x18c2625d14c3f54d963544c4c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3044c0b)
      (.leaf 0x5354fa53580d55)) (.leaf 0x1b5d6375897)) (.fork (.leaf 0x1c8527249a5)
      (.leaf 0x19d64430fcc302c84c))) (.fork (.fork (.leaf 0x14cd) (.leaf 0x1a2663991663b98b25))
      (.fork (.leaf 0x1b753bd4e9b) (.leaf 0x18cd63218c23540c54)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e7579b) (.leaf 0x2193)) (.leaf 0x21916d4db45)) (.fork (.leaf 0x1a3131c4c0d)
      (.leaf 0x6dd1b726dc1b6c))) (.fork (.fork (.leaf 0x1783220c83d) (.leaf 0x1caa7280fe12b909a4))
      (.fork (.leaf 0x1b47451d115) (.leaf 0x22f9454cd943150895)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x26d09b2) (.leaf 0x9d32654894041c099)) (.leaf 0x1a0d5e35751)) (.fork
      (.leaf 0x5d2498b) (.leaf 0x1a24686903c40c901440290003fd8fec3f2cfa63e70f92302898a))) (.fork
      (.fork (.leaf 0x86ae1a9) (.leaf 0x26289802510915)) (.fork (.leaf 0x26bb36ecdb1)
      (.leaf 0x8baa1a14059014404cc542234880)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1250493924c4929248) (.leaf 0xad5)) (.leaf 0x22e9688da11)) (.fork (.leaf 0x4054c57)
      (.leaf 0x355cc41))) (.fork (.fork (.leaf 0x4a5c895) (.leaf 0x8b821a08180edb)) (.fork
      (.leaf 0x22f540d5017) (.leaf 0x6cfd1534454e9926f4995))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x365cd93) (.leaf 0x8645c8767f0c54)) (.leaf 0x219163458c7)) (.fork (.leaf 0x3fb4aef)
      (.leaf 0x6d90fd72b50994))) (.fork (.fork (.leaf 0x1c7b) (.leaf 0x1c7a6ce8c41)) (.fork
      (.leaf 0x113d3ff4f85) (.leaf 0x1c9171fdb215e2115044f51214040ffc3f80c502b6c9bf2690890))))
      (.fork (.fork (.fork (.leaf 0x67bd9e9) (.leaf 0x22ef72d5c8f)) (.fork (.leaf 0x45a4dab) (.leaf
      (words [0x50299c9c6222c107, 0x19d845190063624d, 0x879a17681da0067c, 0x88645f147c39c8a6,
      0x21a])))) (.fork (.fork (.leaf 0x207f22fc883) (.leaf 0x1a3a68c110d3530c0c)) (.fork
      (.leaf 0x188b493523f) (.leaf 0x6d11b3b68e58cc63191464048e993550c4230449952640945244c851))))))

/-- A part of `db8_115`. -/
def db8_115_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x225c895)
      (.leaf 0x8125a1067f18d163251504040e993128bb02c1cad7265491c21147c8)) (.leaf 0x1c87591d61f))
      (.fork (.leaf 0x137f260495f) (.leaf 0x3bf8eea3ae0ea439a009a))) (.fork (.fork
      (.leaf 0x7c0deff) (.leaf 0x177c58f0ffc35f09bd)) (.fork (.leaf 0x1ca13684d65) (.leaf
      (words [0x473130c4030f0991, 0xcf873bd4d8c3620d, 0x43502f3ffcfdf3f2, 0x268c1a09451d1214,
      0x86ea1a171f5a3]))))) (.fork (.fork (.fork (.fork (.leaf 0x44a9128) (.leaf 0xd46))
      (.leaf 0x1f3968e59f3)) (.fork (.leaf 0x25712cc4b27) (.leaf 0x17885df8ab8))) (.fork (.fork
      (.leaf 0xf87201c7fd) (.leaf 0x1150451913c391c944)) (.fork (.leaf 0x8164fff)
      (.leaf 0x868900b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x350cd41) (.leaf 0x1362))
      (.leaf 0x1c97635d8a5)) (.fork (.leaf 0xc532c4ca5f) (.leaf 0x7cb8db127b88ae))) (.fork (.fork
      (.leaf 0x18a9) (.leaf 0x14e053590e43e90be3)) (.fork (.leaf 0x81f4eff)
      (.leaf 0x63258c23540b092b78ad4)))) (.fork (.fork (.fork (.leaf 0x634d8d1)
      (.leaf 0x2193723dc87)) (.fork (.leaf 0x26bb31ecc71)
      (.leaf 0x86f21b263218c64020d893584d503128b07))) (.fork (.fork (.leaf 0x1a0d2234851)
      (.leaf 0x9fa27c09452478914)) (.fork (.leaf 0x219d4575149) (.leaf 0x405d00d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b6cad5) (.leaf
      (words [0x8a220484c21087d3, 0xd4e310899622308, 0xa8ce683998d5e354, 0xa43a10e640310073,
      0x53853954c1453114, 0x698fa63c58c9622d, 0x7245b486d1d9ff67, 0x1cb6]))) (.leaf 0x19ff62fd88d))
      (.fork (.leaf 0x19e52694991) (.leaf 0x5ed89fd))) (.fork (.fork (.leaf 0x95d6573)
      (.leaf 0x67518944450fd43a50adb)) (.fork (.leaf 0x5414e65) (.leaf 0xee43b68bb0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x592d647) (.leaf 0x811d1464018d7d2718109))
      (.leaf 0x1ca56d95b1f)) (.fork (.leaf 0x624cc07) (.leaf 0x590964058f963a))) (.fork (.fork
      (.leaf 0x4fdc8bb) (.leaf 0x3b90eda38f4bb0)) (.fork (.leaf 0x188b442d101)
      (.leaf 0x20686cfd165455d13d404cc542254883))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b74edb) (.leaf 0xd63)) (.leaf 0x243563d58e1)) (.fork (.leaf 0x5d3cabd)
      (.leaf 0x36a8da0))) (.fork (.fork (.leaf 0x2437) (.leaf 0x1cb46dd103431c48b4)) (.fork
      (.leaf 0x188d3f34fc3) (.leaf 0x8b799ff63818dc63498c262f914c45251013bacc54)))) (.fork (.fork
      (.fork (.leaf 0x68d5a33) (.leaf 0x22eb868e191)) (.fork (.leaf 0x19d7355cd4d)
      (.leaf 0x72d1b7440d08b4))) (.fork (.fork (.leaf 0xafd26f4913)
      (.leaf 0x8bea2f0454cd923148b12)) (.fork (.leaf 0x19db53554c9)
      (.leaf 0x205c8161a1763e58f1459c99b))))))

/-- A part of `db8_115`. -/
def db8_115_72 : Bank ℕ :=
  .fork db8_115_70 db8_115_71

/-- A part of `db8_115`. -/
def db8_115_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220487d)
      (.leaf 0x6de5b6a6da1b666d59b546d49b4a6c819da67619d65d614da53614d6042009a))
      (.leaf 0x1a03590560f)) (.fork (.leaf 0x113526d4947) (.leaf 0x111e3f78e9e3578ade267885e)))
      (.fork (.fork (.leaf 0x72cdcb1) (.leaf 0x2ad8aac2998915)) (.fork (.leaf 0x71dcd65)
      (.leaf 0x6308eef3624d50)))) (.fork (.fork (.fork (.fork (.leaf 0x40ed039) (.leaf 0x100b))
      (.leaf 0x1ca968a59e5)) (.fork (.leaf 0x1c852c24ae5) (.leaf 0x3508c022e9c845))) (.fork (.fork
      (.leaf 0x3604883) (.leaf 0x225888c22087f3)) (.fork (.leaf 0x1c8f404cfdf)
      (.leaf 0x63218c2455914c452914844050164020c40))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x315cc51) (.leaf 0x721d8c9627d14c452911f)) (.leaf 0x1c8563158a5)) (.fork
      (.leaf 0x207927e49bd) (.leaf 0x72b902e31bc8ae))) (.fork (.fork (.leaf 0x164f)
      (.leaf 0x9a4266891f)) (.fork (.leaf 0x7254ea5) (.leaf 0x814db566d51b3f68459ff67699d8))))
      (.fork (.fork (.fork (.leaf 0x62dd8b3) (.leaf 0x20497215c7d)) (.fork (.leaf 0x7204c43)
      (.leaf 0x8bfa2fc8be22f6))) (.fork (.fork (.leaf 0x18e12284847) (.leaf 0x8baa2e04044c56))
      (.fork (.leaf 0x1c9d4575121) (.leaf 0x630914d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29a0a66) (.leaf
      (words [0x8d22188451f2809a, 0x4b13274c99725948, 0x4014c1404100c313, 0xe8125b4963198965,
      0x21a]))) (.leaf 0x1c7d5df575f)) (.fork (.leaf 0x18c7271c981) (.leaf 0x17543f50e943550995)))
      (.fork (.fork (.leaf 0x8b862db) (.leaf 0x13884df8a9d)) (.fork (.leaf 0x12653a8ce53)
      (.leaf 0x8b822b87d2)))) (.fork (.fork (.fork (.fork (.leaf 0x535d4d5) (.leaf 0x1b67))
      (.leaf 0x243d68fda1f)) (.fork (.leaf 0x12913144bcf) (.leaf 0x4919244490923e))) (.fork (.fork
      (.leaf 0x4f04883) (.leaf 0x22f486d20743bd49f4)) (.fork (.leaf 0x136543950db)
      (.leaf 0x20536d45b3f3a64aff))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x39b8e6c)
      (.leaf 0x1157)) (.leaf 0x21bf63fd8cd)) (.fork (.leaf 0x4e24a9f) (.leaf 0x68c110b3530c0c)))
      (.fork (.fork (.leaf 0x2063) (.leaf 0x7249b524549012314c892)) (.fork (.leaf 0x13c54024f9f)
      (.leaf 0x6cf98d263358c8625d14c4400d51)))) (.fork (.fork (.fork (.leaf 0x1a166851a126841a0e)
      (.leaf 0x243f77f5ddf)) (.fork (.leaf 0x629cd47) (.leaf
      (words [0xd626588b022b888c, 0xd653540cfd30f0a, 0x50d02f4034d8935f, 0x863353f24ac914c4,
      0xa0067899de67699d, 0xc9a3068bda176829, 0x81c5c827201b6668, 0x21be])))) (.fork (.fork
      (.leaf 0x22f322d4895) (.leaf 0x207e81d113f3608c42)) (.fork (.leaf 0x20674aa527b) (.leaf
      (words [0xc822348882204107, 0xcea33540c4831189, 0x3e914d4509008401, 0x886c1a17681d9ff6,
      0x22f])))))))

/-- A part of `db8_115`. -/
def db8_115_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26189842608980)
      (.leaf 0x8be19fc3544c462ea4b07274c9c826f49152250107)) (.leaf 0x21b559cd64b)) (.fork
      (.leaf 0x57fc987) (.leaf 0x1a3c68a1a1467d99e25d394ce4e38108))) (.fork (.fork
      (.leaf 0x818605d) (.leaf 0x179a5968eda36689db)) (.fork (.leaf 0x20493624d7f)
      (.leaf 0x63218c6351cc4b)))) (.fork (.fork (.fork (.fork (.leaf 0x454d151) (.leaf 0x1259))
      (.leaf 0x2193683da0d)) (.fork (.leaf 0xdaf31bcba7) (.leaf 0x86e98f16318d47312cb08))) (.fork
      (.fork (.leaf 0x1147221c805) (.leaf 0x18d063198bc3a0c980)) (.fork (.leaf 0x868d00d)
      (.leaf 0x7209c8068599df5d396425884ffc3538c563044ae126f499f264098e26007d3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3594d5f) (.leaf 0x100c315088c)) (.leaf 0x204963158c3)) (.fork
      (.leaf 0x3974a9f) (.leaf 0x1c8871f8ea52b809a0))) (.fork (.fork (.leaf 0x6824109)
      (.leaf 0x629189a301c846)) (.fork (.leaf 0x8bf4eff) (.leaf 0x1b5d6cfd8c2625d14c440cd47))))
      (.fork (.fork (.fork (.leaf 0x63d58f1) (.leaf 0x21b372bdc85)) (.fork (.leaf 0xfcd3534cfd)
      (.leaf 0x63518a4351c99b261c88b))) (.fork (.fork (.leaf 0x1b3b2204857) (.leaf 0x13f64fb10dd))
      (.fork (.leaf 0x22dd4575153) (.leaf 0x2191814db446ceda0767699d8454d142450099a2608945))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc4b2f)
      (.leaf 0x22f28bc1cb872d9cae67f153853950063ff0ea3225c881)) (.leaf 0x1b43630d89b)) (.fork
      (.leaf 0x1b3f26fc997) (.leaf 0x63491524048b11))) (.fork (.fork (.leaf 0x4e04099)
      (.leaf 0x1a0863211484020b07)) (.fork (.leaf 0x6d0ce99)
      (.leaf 0x25768bfe2fc8ba22e286f207c72f1a3e6760ea33a6cd573540ad422fc106)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5d5d755) (.leaf 0x1b516cf97914525013)) (.leaf 0x205d6d75b3f)) (.fork
      (.leaf 0x18d7315cc07) (.leaf 0x63818de63718d8))) (.fork (.fork (.leaf 0x543c893)
      (.leaf 0x18e66370fc13008982)) (.fork (.leaf 0x19d7445d10d) (.leaf
      (words [0x95264088c2228851, 0xc112c4cada2b609, 0x45d0124020ffc313, 0x46cfda0c634914c4,
      0x7251c8e6d59b5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e78f9c3e68f98)
      (.leaf 0x1a16)) (.leaf 0x1b45681d9d7)) (.fork (.leaf 0x6774ae5)
      (.leaf 0x451d0093e1c88c22287fd))) (.fork (.fork (.leaf 0x9db226c7c9)
      (.leaf 0x67d19ea4430d4d263084c)) (.fork (.leaf 0x19d53f54fcb)
      (.leaf 0x67f98c2625d14c3a64c54)))) (.fork (.fork (.fork (.leaf 0x1b566d51b526d41b4e)
      (.leaf 0x2a98a9c2a487d5)) (.fork (.leaf 0x1a17365cd51) (.leaf 0x2644987))) (.fork (.fork
      (.leaf 0x3514987) (.leaf 0x21b28679dca6d298ca59293ca4a28107)) (.fork (.leaf 0x1a1d54854c9)
      (.leaf 0x6d14990))))))

/-- A part of `db8_115`. -/
def db8_115_75 : Bank ℕ :=
  .fork db8_115_73 db8_115_74

/-- A part of `db8_115`. -/
def db8_115_76 : Bank ℕ :=
  .fork db8_115_72 db8_115_75

/-- A part of `db8_115`. -/
def db8_115_77 : Bank ℕ :=
  .fork db8_115_69 db8_115_76

/-- A part of `db8_115`. -/
def db8_115_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f2c7c9)
      (.leaf 0x18fe63f18fa62d988c53194c45308ea3301c91f1f487c8041c09a)) (.leaf 0x1c91543d4e5))
      (.fork (.leaf 0x3a6499b) (.leaf 0x243c8b7a19e7c79c9e687979e54793de))) (.fork (.fork
      (.leaf 0x6dcdb71) (.leaf 0x53013804900d403000847)) (.fork (.leaf 0x1b3b35fcd5b)
      (.leaf 0x68c18c23624d7c3540c4a)))) (.fork (.fork (.fork (.fork (.leaf 0x4004ffd)
      (.leaf 0x1a11)) (.leaf 0x1c7967e59e5)) (.fork (.leaf 0x1b3b2bf4ad7)
      (.leaf 0x114c4030d8c313088c))) (.fork (.fork (.leaf 0xb3122c47d5)
      (.leaf 0x1f1477511543644894)) (.fork (.leaf 0x1b1f3f7cfd5)
      (.leaf 0x6d1db3e454d14c45290093f54e9b2b58996))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x301cc01) (.leaf
      (words [0x7c356c9a52518106, 0x100640090003ff0d, 0x31d38e4939016405, 0xf68c9a0067b19d86,
      0x1c7]))) (.leaf 0x1b45632589b)) (.fork (.leaf 0x1c7d26f499f) (.leaf 0x5d70bfb))) (.fork
      (.fork (.leaf 0x4f4c09b) (.leaf 0x1a1c637115c3b70b1b)) (.fork (.leaf 0x1b5f3b84e99)
      (.leaf 0x1b4663350114024fc33a6cd472b50994)))) (.fork (.fork (.fork (.fork (.leaf 0x5e35787)
      (.leaf 0x86459fc)) (.leaf 0x207b6dfdb3b)) (.fork (.leaf 0x1a0b312cc11)
      (.leaf 0x6d09b406cf9b3a))) (.fork (.fork (.leaf 0x1621218482f) (.leaf 0x1ca67270fdf2b809a0))
      (.fork (.leaf 0x1b3b44fd115) (.leaf 0x1b456754b072b809a02654980)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x26909a2268099e) (.leaf 0x8681b5d6d25b406ce98e0632d8986248107))
      (.leaf 0x19f75dc5751)) (.fork (.leaf 0x59b49f5)
      (.leaf 0x2bd8aec2b88ad82ae8ab0213084220187fc1fc87d3))) (.fork (.fork (.leaf 0x864a190)
      (.leaf 0x85021187d5)) (.fork (.leaf 0x22e13684d97)
      (.leaf 0x95f2576867a19a8661ca572759df62fd8a440e8fdf351ccfb2b7888d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45ad167) (.leaf 0x1613)) (.leaf 0x21bf68dda09)) (.fork (.leaf 0x402cc4b)
      (.leaf 0x27f89f4))) (.fork (.fork (.leaf 0x4a2c88b) (.leaf 0x7239c8471e8ea3)) (.fork
      (.leaf 0x8b8d017) (.leaf 0x18c2625c845))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3634d8b) (.leaf 0x86459fc4030c54)) (.leaf 0x206d63c58c3)) (.fork (.leaf 0x3e74a9f)
      (.leaf 0x6390fc33000980))) (.fork (.fork (.leaf 0x1b63) (.leaf 0x7201b40450100030f4880))
      (.fork (.leaf 0x11153f54f85) (.leaf 0x63591564058d51)))) (.fork (.fork (.fork
      (.leaf 0x678d9df) (.leaf 0x22e372adc91)) (.fork (.leaf 0x4554d97)
      (.leaf 0x8161b516cfda3067558ca630589a451913c404cd83355cd50352ccfb3154986))) (.fork (.fork
      (.leaf 0x206b22ac883) (.leaf 0x1a3868b910b3528c0a)) (.fork (.leaf 0x95cd16b)
      (.leaf 0x81718e663251674040ede2c9499a2640915))))))

/-- A part of `db8_115`. -/
def db8_115_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2254891) (.leaf 0x267899425107c8))
      (.leaf 0x1b53594d617)) (.fork (.leaf 0x12652694955) (.leaf 0x40f8efe27f88be))) (.fork (.fork
      (.leaf 0x77cddf1) (.leaf 0x5d816203f80ea035809a1)) (.fork (.leaf 0x1c8f3644d65)
      (.leaf 0x1b5168098c2625d0083f5cfcb351ccfa315488b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x443110a) (.leaf 0x1a03)) (.leaf 0x1f1568559f9)) (.fork (.leaf 0x21a72c9cb09)
      (.leaf 0x1a0867f898c))) (.fork (.fork (.leaf 0xee7229c7f3) (.leaf 0x40410063ff0e3d)) (.fork
      (.leaf 0x20494024fff) (.leaf 0x1b3e6309897453114a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3490d22) (.leaf 0x138d)) (.leaf 0x1c8f635d8a3)) (.fork (.leaf 0xc3d2bf4a5d)
      (.leaf 0x1dd24548d972748892))) (.fork (.fork (.leaf 0x17ad) (.leaf 0xea23a60bb1)) (.fork
      (.leaf 0x817cee1) (.leaf
      (words [0x92b84abc225887e, 0xd883540c56310cb, 0x4f900c3ff8d96365, 0xe68199ff63498c64,
      0x7215b4c6d29b3]))))) (.fork (.fork (.fork (.leaf 0x632d8c9) (.leaf 0x2191723dc85)) (.fork
      (.leaf 0x1f3131c4c35) (.leaf 0x1a026308c41))) (.fork (.fork (.leaf 0x1a0b223484f)
      (.leaf 0x22e88b020147d4)) (.fork (.leaf 0x81cd143) (.leaf 0x18c86318c54)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2af4ab7) (.leaf 0x86460512c44b09))
      (.leaf 0x24335ecd79f)) (.fork (.leaf 0x19d7265c98d) (.leaf 0x5e68eda36689db))) (.fork (.fork
      (.leaf 0x8bfe2fd) (.leaf 0x67518944450fd43a50ad7)) (.fork (.leaf 0x14e53a94e69)
      (.leaf 0x81d5a0663090353bd4d5033f0c412b7888a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16245889620587961c) (.leaf 0x19d644311013f5cc0b)) (.leaf 0x1c856d1db21)) (.fork
      (.leaf 0x177930e4bfd) (.leaf 0x54f953c54e1536))) (.fork (.fork (.leaf 0x4f8c8ab)
      (.leaf 0xdaa3680cfd)) (.fork (.leaf 0x166145850f3) (.leaf 0x8144b132bf49bd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a8cea1) (.leaf 0xd93)) (.leaf 0x22fd63f58d7)) (.fork
      (.leaf 0x161b2b6cab3) (.leaf 0x90b115f))) (.fork (.fork (.leaf 0x22e7)
      (.leaf 0x1cb06dc103031bc8b0)) (.fork (.leaf 0x17433f0cfb9) (.leaf 0x18c863098974531100))))
      (.fork (.fork (.fork (.leaf 0x68cda2f) (.leaf 0x22f981e6051)) (.fork (.leaf 0x18e53694d41)
      (.leaf 0x1c8468cda3040ecea33540c552c24a68))) (.fork (.fork (.leaf 0xad52654913)
      (.leaf 0x86e21ae4534d863118b06)) (.fork (.leaf 0x18d1543d4c3)
      (.leaf 0x8172058685d8f963c58d1632161858491674508ea3265088d))))))

/-- A part of `db8_115`. -/
def db8_115_80 : Bank ℕ :=
  .fork db8_115_78 db8_115_79

/-- A part of `db8_115`. -/
def db8_115_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214484f) (.leaf 0x1f487c8041c099))
      (.leaf 0x18df5965607)) (.fork (.leaf 0x111f267c945) (.leaf 0x3518c062618846))) (.fork (.fork
      (.leaf 0x72adca5) (.leaf 0x83c20c87cb)) (.fork (.leaf 0x1b7136c4d57)
      (.leaf 0x18c23bfcd893540b07)))) (.fork (.fork (.fork (.fork (.leaf 0x40cd02f) (.leaf 0x1c6d))
      (.leaf 0x1c8f685d9e3)) (.fork (.leaf 0x1c852c1cae1) (.leaf 0x3a88e98))) (.fork (.fork
      (.leaf 0x353c84f) (.leaf 0x225088a22007f1)) (.fork (.leaf 0x1c87401cfdf) (.leaf
      (words [0x9b3108c402234881, 0x915145251433ff4e, 0x645b4c6d21b3e457, 0x86a21a6868a19e8,
      0x22e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3134c49)
      (.leaf 0x814db53454d149404ce9b)) (.leaf 0x1c8963258a1)) (.fork (.leaf 0x205127449bd)
      (.leaf 0x726915a316c89a))) (.fork (.fork (.leaf 0x1615) (.leaf 0x9a0265894624747ca)) (.fork
      (.leaf 0x723cea1) (.leaf 0x5e5978c5e08abc)))) (.fork (.fork (.fork (.leaf 0x628d8a1)
      (.leaf 0x24356dd5b61)) (.fork (.leaf 0x6d54c57) (.leaf 0x81fa07c81ea078))) (.fork (.fork
      (.leaf 0x18d52254845) (.leaf 0x86aa1a0401cc4c)) (.fork (.leaf 0x1c894525121)
      (.leaf 0x6308895)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27fc9f9)
      (.leaf 0x315c947041c099)) (.leaf 0x1b475e1d755)) (.fork (.leaf 0x189b266c987)
      (.leaf 0x13ba49e8881))) (.fork (.fork (.leaf 0x86fe1bb) (.leaf 0xd4a3500cfa33c0a69)) (.fork
      (.leaf 0x11673b9ce47) (.leaf 0x1a2f68458d044fcef43bc8daf3540afd29709ee1f48107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14c653114c253014be) (.leaf 0x1a0d)) (.leaf 0x22ff68fda17))
      (.fork (.leaf 0x12232f8cbcf) (.leaf 0x21b9311cb07))) (.fork (.fork (.leaf 0x4e3c851)
      (.leaf 0x8bba1ae81b8ef12cb89ee)) (.fork (.leaf 0x124d44350d1)
      (.leaf 0x19d7445499a2608946))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3954e51)
      (.leaf 0x897)) (.leaf 0x21b963e58c7)) (.fork (.leaf 0x12892c24a91) (.leaf 0x59b10f1))) (.fork
      (.fork (.leaf 0x1f27) (.leaf 0x7241b5045410103144890)) (.fork (.leaf 0x127b3ff4f95)
      (.leaf 0x20492bfc9bf)))) (.fork (.fork (.fork (.leaf 0x682da07) (.leaf 0x257972e5ca5)) (.fork
      (.leaf 0x189b356cd47) (.leaf 0x18c8631914d40210063128b07))) (.fork (.fork
      (.leaf 0x22e322ac893) (.leaf 0x207c81c913d3600c40)) (.fork (.leaf 0x1c7f49ed25f)
      (.leaf 0x63598d245449a5))))))

/-- A part of `db8_115`. -/
def db8_115_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944)
      (.leaf 0x8be0d8735449d327209442454897222c107)) (.leaf 0x2051595d63b)) (.fork
      (.leaf 0x150f274c967) (.leaf 0x1a326879a0a68019ec676160e4938098))) (.fork (.fork
      (.leaf 0x8122046) (.leaf 0x1796595901636589d1)) (.fork (.leaf 0x7c8cda7)
      (.leaf 0x63218c663090073550d503128c40)))) (.fork (.fork (.fork (.fork (.leaf 0x452d149)
      (.leaf 0xa95)) (.leaf 0x207f68fda03)) (.fork (.leaf 0xd87311cba7)
      (.leaf 0x81f207267f10033128c40))) (.fork (.fork (.leaf 0x111f217c805)
      (.leaf 0x17965e3178239e4abc)) (.fork (.leaf 0x866500d)
      (.leaf 0x1b3e68591213ff8ffc3634d5131009a12640894))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x356cd57) (.leaf 0x110d3f34d51)) (.leaf 0x1f23639d8b3)) (.fork (.leaf 0xdbb2ceca69)
      (.leaf 0x68219fe3a3498c))) (.fork (.fork (.leaf 0x19e7) (.leaf 0x6289898300c844)) (.fork
      (.leaf 0x8b8ceeb) (.leaf 0x18d24549012)))) (.fork (.fork (.fork (.leaf 0x63ad8e5)
      (.leaf 0x21a57295c87)) (.fork (.leaf 0xfb934e4cfd) (.leaf 0x103a40c0cfc))) (.fork (.fork
      (.leaf 0x1b1f217c855) (.leaf 0x103e40d0f87)) (.fork (.leaf 0x86dd149)
      (.leaf 0x8171a0d63998c962911674040e993550b25268099024548ab)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c4cb11) (.leaf 0x315cb092204099)) (.leaf 0x1b3f62fd897)) (.fork
      (.leaf 0x1a3927e498b) (.leaf 0x6298aed))) (.fork (.fork (.leaf 0x12a3)
      (.leaf 0x19fc62f113c3ff0aff)) (.fork (.leaf 0x1b393ae4e9b)
      (.leaf 0x681d8c863198c2451900c3540b07)))) (.fork (.fork (.fork (.fork (.leaf 0x5d1d745)
      (.leaf 0x2051)) (.leaf 0x20536d4db3f)) (.fork (.leaf 0x18cb312cc07)
      (.leaf 0x62918a2628189e))) (.fork (.fork (.leaf 0x541488d) (.leaf 0x15285478fa52a98966))
      (.fork (.leaf 0x18e54595101) (.leaf 0x1b3f3a64b1126fc995))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3bfcefb) (.leaf 0x1285)) (.leaf 0x1b43680d9db)) (.fork (.leaf 0x6364b1b)
      (.leaf 0x81a10023b84c40))) (.fork (.fork (.leaf 0x9bf21fc7cb)
      (.leaf 0x62c98a84400d432600840)) (.fork (.leaf 0x6364fc3)
      (.leaf 0x67fd8c2625d14c3a8cd963518c4c)))) (.fork (.fork (.fork (.leaf 0x1b4c6d29b486d19b44)
      (.leaf 0x25758bd62eb)) (.fork (.leaf 0x1a07361cd4b)
      (.leaf 0x1a3063358c240ed0083624d5033f0c4a2c188bf))) (.fork (.fork (.leaf 0xc47271c91d)
      (.leaf 0x54c951e542950053b14d853114b0)) (.fork (.leaf 0x1a1154454cb)
      (.leaf 0x6d95b406ce9a2567fd9da67618e56261892))))))

/-- A part of `db8_115`. -/
def db8_115_83 : Bank ℕ :=
  .fork db8_115_81 db8_115_82

/-- A part of `db8_115`. -/
def db8_115_84 : Bank ℕ :=
  .fork db8_115_80 db8_115_83

/-- A part of `db8_115`. -/
def db8_115_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c841) (.leaf
      (words [0xa626fc87d1f54099, 0xcc5130f8c032aa0a, 0x950e52364cd7e33e, 0x44e193844008fc33,
      0x3d64f513ca4f193c, 0x18c9543d4fe5359]))) (.leaf 0x1897585d603)) (.fork (.leaf 0x10cf253c945)
      (.leaf 0x2ec0ba6297091c))) (.fork (.fork (.leaf 0x1c8c7229c887219c84)
      (.leaf 0x14e04e812603580861)) (.fork (.leaf 0x1b45361cd5b) (.leaf 0x68c18c240b900c3624d50))))
      (.fork (.fork (.fork (.fork (.leaf 0x40590144049010) (.leaf 0x9a5)) (.leaf 0x1c8568259e5))
      (.fork (.leaf 0x1b532c4cad7) (.leaf 0x3a90e9a))) (.fork (.fork (.leaf 0x312c88b)
      (.leaf 0x1f227788da9)) (.fork (.leaf 0x1b494024fd7) (.leaf 0x18c2625d14c3658c4c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3104c3d) (.leaf 0x100c401c099)) (.leaf 0x1b7163c5897))
      (.fork (.leaf 0x1c9b276c99f) (.leaf 0x1c7c44f0ffc30f487c))) (.fork (.fork (.leaf 0x5414107)
      (.leaf 0x1a2a63a916a3ba8b27)) (.fork (.leaf 0x7204ea5) (.leaf 0xade2b507d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x0)) (.leaf 0x219d6d75b49)) (.fork
      (.leaf 0x6d04c43) (.leaf 0x72a9ca87291ca2))) (.fork (.fork (.leaf 0x18c12204845)
      (.leaf 0x819a05c3ff4c3e2bf89be)) (.fork (.leaf 0x1b53454d117) (.leaf 0x67f18c2354498a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27489d0) (.leaf 0x995041c099))
      (.leaf 0x1a175e5d751)) (.fork (.leaf 0x5d6499b) (.leaf 0x137e48f8845))) (.fork (.fork
      (.leaf 0x86d61b1) (.leaf 0x3030c022ec8a5d)) (.fork (.leaf 0xfc33a0ce3d) (.leaf 0x40fd035))))
      (.fork (.fork (.fork (.fork (.leaf 0x128c4a292884a19284) (.leaf 0x19d9))
      (.leaf 0x22e968a5a17)) (.fork (.leaf 0x450cc41) (.leaf 0x3590ae4))) (.fork (.fork
      (.leaf 0x4aa48ab) (.leaf 0x8b9a1a68198ee52c989e6)) (.fork (.leaf 0x90b5031)
      (.leaf 0x6c84fd7215c7fb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36a8da83698da4)
      (.leaf 0x86458c7315088c)) (.leaf 0x21a163858cd)) (.fork (.leaf 0x439caa7) (.leaf 0x7c88ff7)))
      (.fork (.fork (.leaf 0x1ca7) (.leaf 0x7221b484521008311c888)) (.fork (.leaf 0x11514044f85)
      (.leaf
      (words [0xdb2b509a4260088a, 0x10103ff8ffc3650a, 0x55113e4485115405, 0x17215b496cf99df4,
      0x1c9]))))) (.fork (.fork (.fork (.leaf 0x1a0268019fe67f19fa) (.leaf 0x22f572bdc8f)) (.fork
      (.leaf 0x12913644d0f) (.leaf 0x1a3063090104018d89360cd573540cfb3128b07299c88b))) (.fork
      (.fork (.leaf 0x21ab22ac88d) (.leaf 0x1b786db91173550ad4)) (.fork (.leaf 0x18c349ed243)
      (.leaf 0x6c851173f7cfd7))))))

/-- A part of `db8_115`. -/
def db8_115_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c48af)
      (.leaf 0x622d3ce3544ad7258891c1f20107)) (.leaf 0x1c8f5945621)) (.fork (.leaf 0x14c92644965)
      (.leaf 0x63e98e663498b4628188c5d094c2042009a))) (.fork (.fork (.leaf 0x1f167c51f127c41f0e)
      (.leaf 0x1786591900636189c7)) (.fork (.leaf 0x7754d97) (.leaf
      (words [0x653130c4a27d0108, 0xd0073a8cda43678d, 0xfc9160457114d40b, 0x268799ed67955324,
      0xca268d5a326891a2, 0x22f286c9cb27291]))))) (.fork (.fork (.fork (.fork (.leaf 0x450513d)
      (.leaf 0xada)) (.leaf 0x205d68759ff)) (.fork (.leaf 0xcf32eccba9)
      (.leaf 0x81f207267f10033128880))) (.fork (.fork (.leaf 0xfdf217c7fb)
      (.leaf 0x543950453e8e67)) (.fork (.leaf 0x207140c4fff) (.leaf 0x81258c96308d473128986)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3540d4e3530d4a) (.leaf 0xfa83e78f94))
      (.leaf 0x1cb163c58a1)) (.fork (.leaf 0xc7b2ceca5f) (.leaf 0x150e5410e67))) (.fork (.fork
      (.leaf 0x631c107) (.leaf 0x162458690f22fbc832)) (.fork (.leaf 0x867cee1) (.leaf
      (words [0x432b848962254883, 0xd603578d503158c, 0x4f900c3ff8d96362, 0x263298c7453114a4,
      0xb3e68459ff63518d, 0x1caf7215b4c6d29]))))) (.fork (.fork (.fork (.leaf 0x635d8d3)
      (.leaf 0x219b7275c85)) (.fork (.leaf 0xee7369ccf3) (.leaf
      (words [0x7299c99a266088d, 0x4d563550d50352cb, 0xced13d4454eff362, 0x886da0706dc1b496,
      0x21b])))) (.fork (.fork (.leaf 0x1a1f227c84f) (.leaf 0xefa3bc0e4533c8bb2)) (.fork
      (.leaf 0x21a3459d14d) (.leaf 0x2640986)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b8cadf) (.leaf 0x98a2600944)) (.leaf 0x1a1d637588d)) (.fork (.leaf 0x1a07271c98b)
      (.leaf 0x57f8ab1))) (.fork (.fork (.leaf 0x4864099) (.leaf 0x67918a43a90ae1)) (.fork
      (.leaf 0x543ce69) (.leaf 0x68198c64519006)))) (.fork (.fork (.fork (.fork (.leaf 0x5955651)
      (.leaf 0x6d491524044fd7)) (.leaf 0x20496d1db3b)) (.fork (.leaf 0x18bf30fcc03)
      (.leaf 0x5d197445d09740))) (.fork (.fork (.leaf 0x531c845) (.leaf 0x459915c3e14946)) (.fork
      (.leaf 0x18a14485103) (.leaf 0x22e96891a15))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b9cee5) (.leaf 0xc43)) (.leaf 0x1b3b67fd9d5)) (.fork (.leaf 0x177f2bfcab9)
      (.leaf 0x257f90fc8bf))) (.fork (.fork (.leaf 0x9151f547cb) (.leaf 0xaf82bb8a67)) (.fork
      (.leaf 0x18ab3facfc3) (.leaf 0x1c9c71fd9ff677d13d44849a426889902638980)))) (.fork (.fork
      (.fork (.leaf 0x68fda3d) (.leaf 0x243586d61a1)) (.fork (.leaf 0x67b4d51)
      (.leaf 0x21ae72d5c8f40b8ef527b87d3))) (.fork (.fork (.leaf 0xb112744913)
      (.leaf 0x90f2432456cd9e)) (.fork (.leaf 0x19e5538d4c9)
      (.leaf 0x6d11a1763e98f063218983100897))))))

/-- A part of `db8_115`. -/
def db8_115_87 : Bank ℕ :=
  .fork db8_115_85 db8_115_86

/-- A part of `db8_115`. -/
def db8_115_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220c881) (.leaf
      (words [0xd426907c8041c09a, 0x4d653540bb02c4ca, 0xc819d853614c9530, 0xd6d51b526d29b406,
      0x723db5]))) (.leaf 0x1a15595560f)) (.fork (.leaf 0x11492724947)
      (.leaf 0x45210083620c482c209c82220107))) (.fork (.fork (.leaf 0x770ddc1)
      (.leaf 0x5d116043510981)) (.fork (.leaf 0x1c853634d61) (.leaf 0x68218c84521008)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43510d243410ce) (.leaf 0xc11)) (.leaf 0x1cb968e59df)) (.fork
      (.leaf 0x20472c1cafd) (.leaf 0x18f83500c00))) (.fork (.fork (.leaf 0x363488b)
      (.leaf 0x3158c4c3108bb3)) (.fork (.leaf 0x728cfe1) (.leaf 0x19de3594845))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3198c64) (.leaf 0x114c2204099)) (.leaf 0x1c8d63358a5)) (.fork
      (.leaf 0x21af27bc9c7) (.leaf 0x18b24400d432600840))) (.fork (.fork (.leaf 0x173f)
      (.leaf 0x2b78ad4297c7d2)) (.fork (.leaf 0x1cb33bd4ea3) (.leaf 0x8646053811c9c7)))) (.fork
      (.fork (.fork (.leaf 0x18c263018be62f18ba) (.leaf 0x20497215c83)) (.fork (.leaf 0x7214c4d)
      (.leaf 0x86f21b2451cc4a))) (.fork (.fork (.leaf 0x18fd22fc845) (.leaf 0x22e28b61015)) (.fork
      (.leaf 0x2049452513f) (.leaf 0x18bf)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a54a93) (.leaf 0x9d3041c099)) (.leaf 0x1f2f5ebd773)) (.fork (.leaf 0x18dd2774983)
      (.leaf 0x16203f80ea035809a1))) (.fork (.fork (.leaf 0x8bae2e9) (.leaf 0x583960443c0aaf))
      (.fork (.leaf 0x4a34e53) (.leaf 0x72d1cb16290d5e351cade)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15165451512544150e) (.leaf 0x628499e)) (.leaf 0x257768fda29)) (.fork
      (.leaf 0x137f3014bd9) (.leaf 0x4a592944a49290))) (.fork (.fork (.leaf 0x4f3c897)
      (.leaf 0x22fe86fa07e3bec9fe)) (.fork (.leaf 0x150545350e5) (.leaf 0x16343fd0eb4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94) (.leaf 0xd96)) (.leaf 0x22e563958d1))
      (.fork (.leaf 0x5324aa9) (.leaf 0x72c111f3580ae0))) (.fork (.fork (.leaf 0x866c107)
      (.leaf 0x7249b524549012315c892)) (.fork (.leaf 0x14c93f34fa3)
      (.leaf 0x63318c863198a53a8c980)))) (.fork (.fork (.fork (.leaf 0x6875a1b)
      (.leaf 0x25757ccdf29)) (.fork (.leaf 0x18c3360cd47) (.leaf 0x1a306308d8935f0d503128b07)))
      (.fork (.fork (.leaf 0x243522d48a1) (.leaf 0x86ea1b0451cd883120b08)) (.fork
      (.leaf 0x1a074f1d38b) (.leaf 0x632114d4034c4a))))))

/-- A part of `db8_115`. -/
def db8_115_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264098e263098a)
      (.leaf 0x14c94e50c10303899a2644850)) (.leaf 0x189f5d7d741)) (.fork (.leaf 0x584c99b)
      (.leaf 0x1b7e6da9b566ce19da5d694da042009a))) (.fork (.fork (.leaf 0x81ae069)
      (.leaf 0x17ac59b09f3)) (.fork (.leaf 0x206b36acd83) (.leaf 0x7271b3b67898a2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x455d155) (.leaf 0xd43)) (.leaf 0x21ad68c5a07)) (.fork
      (.leaf 0xee7319cbb3) (.leaf 0x3608c41))) (.fork (.fork (.leaf 0x4914847)
      (.leaf 0x1a1268219fe3a2c98c)) (.fork (.leaf 0x21b140c5009) (.leaf 0x1a036794ea3263098a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x360cd7d) (.leaf 0x1c914f3c845))
      (.leaf 0x205f637d8c1)) (.fork (.leaf 0x39a4aa7) (.leaf 0x22ee86b8ef12cb89ee))) (.fork (.fork
      (.leaf 0x1a3b) (.leaf 0x67799d44428fca303484a)) (.fork (.leaf 0x25753bd4eeb)
      (.leaf 0x18d06318980)))) (.fork (.fork (.fork (.leaf 0x63f58f9) (.leaf 0x21ad72c5c87)) (.fork
      (.leaf 0xfe13584cfd) (.leaf 0x1b5144550133f54c55))) (.fork (.fork (.leaf 0x1b7122c4857)
      (.leaf 0x17be5ed10f92ff0abc)) (.fork (.leaf 0x8bdd151) (.leaf
      (words [0x412c949d32608915, 0xd643588d543510c, 0x2918a2459d146403, 0x767899dc63998c96,
      0xc8e7229b51685da0, 0x21bc864dc9d7251]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2eccbb1) (.leaf 0x63210073630c4c2230109)) (.leaf 0x1b45631d897)) (.fork
      (.leaf 0x1b492724997) (.leaf 0x63991663b98b25))) (.fork (.fork (.leaf 0x4e54099)
      (.leaf 0x1a0c633114c4030b09)) (.fork (.leaf 0x6d14e97)
      (.leaf 0x21ba86e21b681c206c72d1a0d67699d8400cfc33a6cd603540ad422fc7d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17785dd97745dc9770) (.leaf 0x1c8767f18c8404100d3ff499f))
      (.leaf 0x20736dc5b3b)) (.fork (.leaf 0x678cc11) (.leaf 0x67699d867599d4))) (.fork (.fork
      (.leaf 0x547c8a1) (.leaf 0x1a266870fcd303098c)) (.fork (.leaf 0x19ff44fd10d)
      (.leaf 0x1b452c1cae026809952628980))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f08fc0)
      (.leaf 0xc4c)) (.leaf 0x1b5d68759d7)) (.fork (.leaf 0x6814b07) (.leaf 0x11564531142))) (.fork
      (.fork (.leaf 0x9fb22ec7cb) (.leaf 0x7bf9dbe44f8d7d26f887e)) (.fork (.leaf 0x19ff3ffcfcd)
      (.leaf
      (words [0xd62b509a42640845, 0xcd4133ecc4c2c4ca, 0x24ede3a6cd96355, 0x262fd15045311024,
      0xb3e68b9a0c677d8c, 0x25cae7251c9171fd, 0x86ca1b181]))))) (.fork (.fork (.fork
      (.leaf 0x1b606d79b5c6d69b58) (.leaf 0x3998e5c39487f3)) (.fork (.leaf 0x1a3136c4d4d)
      (.leaf 0x204971f9b3e68218c86309008310cb09263087e))) (.fork (.fork (.leaf 0x356499b)
      (.leaf 0x243286ca07277c9b7263c96724fc92b2)) (.fork (.leaf 0x1b3f53fd4d7)
      (.leaf 0xe683978e54))))))

/-- A part of `db8_115`. -/
def db8_115_90 : Bank ℕ :=
  .fork db8_115_88 db8_115_89

/-- A part of `db8_115`. -/
def db8_115_91 : Bank ℕ :=
  .fork db8_115_87 db8_115_90

/-- A part of `db8_115`. -/
def db8_115_92 : Bank ℕ :=
  .fork db8_115_84 db8_115_91

/-- A part of `db8_115`. -/
def db8_115_93 : Bank ℕ :=
  .fork db8_115_77 db8_115_92

/-- A part of `db8_115`. -/
def db8_115_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x424107)
      (.leaf 0x1c8f63f98fa63a98e6634588c5d1974253194c2042009a)) (.leaf 0x1b53543d4d5)) (.fork
      (.leaf 0x399c969) (.leaf 0x21bc86a1f0a7229a0a5e2950a4f28107))) (.fork (.fork
      (.leaf 0x6dadb67) (.leaf 0x52a936a48a8831)) (.fork (.leaf 0x1b3b360cd59)
      (.leaf 0x68c18c240e8efe3624d7c3540c4a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40090003ff8ffc) (.leaf 0x1243)) (.leaf 0x1b7f68fd9db)) (.fork (.leaf 0x68dcb3b)
      (.leaf 0xb132c24915))) (.fork (.fork (.leaf 0xb27229c7d5) (.leaf 0x7c41dd04540d912740890))
      (.fork (.leaf 0x1a2f40bcfcb) (.leaf 0x3654c4b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3018c043008c00) (.leaf 0x6d41b3b6c85a0d67fd9e267719da67611504020c5726089462240109))
      (.leaf 0x1b456335899)) (.fork (.leaf 0x1b7b27ec997) (.leaf 0x53590e43e90be3))) (.fork (.fork
      (.leaf 0x13c9042409b) (.leaf 0x1a1663591564058b13)) (.fork (.leaf 0x6d5ce99)
      (.leaf 0x1c852c247d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5e25787) (.leaf 0x67f0fff))
      (.leaf 0x20796dedb3b)) (.fork (.leaf 0x1a093124c0d) (.leaf 0x68d1a3268c1a2e))) (.fork (.fork
      (.leaf 0x54f48bf) (.leaf 0x1b6a6d80fd72b6899a)) (.fork (.leaf 0x1b1f447d115)
      (.leaf 0x20536308ffd3544afe26f8883)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x266c995) (.leaf 0x6d45b3f4058fff)) (.leaf 0x19df5d7d74b)) (.fork (.leaf 0x59149c9)
      (.leaf 0x243c8b79f1e7279a1e5e7951e4f78108))) (.fork (.fork (.leaf 0x81f607b)
      (.leaf 0x85021187d3)) (.fork (.leaf 0x21b136c4d89) (.leaf 0x72a9ca02b909a4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x459d165) (.leaf 0x997)) (.leaf 0x21b968e5a07)) (.fork
      (.leaf 0x4004c43) (.leaf 0x9aecc712e9cb3b))) (.fork (.fork (.leaf 0x4a04881)
      (.leaf 0x6d41b466cf0e9b2b50994)) (.fork (.leaf 0x8b8d011) (.leaf 0x1b3e6308d50))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x362cd89) (.leaf 0x1a206869a0c68199fc583cd51))
      (.leaf 0x206963a58c3)) (.fork (.leaf 0x3e4ca95) (.leaf 0x5e70fb92fe0ab8))) (.fork (.fork
      (.leaf 0x1b4f) (.leaf 0x71f1b3c44f0ffc30f487c)) (.fork (.leaf 0x110b3f2cf85)
      (.leaf 0x6d491524454c55)))) (.fork (.fork (.fork (.leaf 0x67659d7) (.leaf 0x22df726dc8f))
      (.fork (.leaf 0x450cd81) (.leaf 0x817205863718d86304da1360cd47))) (.fork (.fork
      (.leaf 0x205f2284881) (.leaf 0x18fa63c11033508c02)) (.fork (.leaf 0x90cd161) (.leaf
      (words [0x9a261c9152220886, 0x10063b90c4d2c949, 0xe3924e459d14c402, 0xc67699d863254ce4,
      0xa17681da0067d99e, 0xa21a268e5a326879, 0x21aa86])))))))

/-- A part of `db8_115`. -/
def db8_115_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x223488b)
      (.leaf 0x6da9b686d99b566d51b526d29b2067699d85d614da53614c93550ad40420099))
      (.leaf 0x1b43590d61b)) (.fork (.leaf 0x123f261c953) (.leaf 0x4580ee036808a0))) (.fork (.fork
      (.leaf 0x7755dd3) (.leaf 0x5d516143f50e94355099b)) (.fork (.leaf 0x1c8f365cd61)
      (.leaf 0x6ce9a09675d8cd351cc40)))) (.fork (.fork (.fork (.fork (.leaf 0x4409100)
      (.leaf 0x990)) (.leaf 0x1de968a59ed)) (.fork (.leaf 0x219b2c6cb07) (.leaf 0xd8b))) (.fork
      (.fork (.leaf 0xe4520147f1) (.leaf 0x40490083ff8e3b)) (.fork (.leaf 0x1f0d4034ff9)
      (.leaf 0x1b3e63218c2625d14c4529149))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3440d0e)
      (.leaf 0x136b)) (.leaf 0x1c8f63558a1)) (.fork (.leaf 0xba7299ca5d) (.leaf 0x71c0d63))) (.fork
      (.fork (.leaf 0x1793) (.leaf 0x3578d5433e8ba9)) (.fork (.leaf 0x1cbf3bfcea5)
      (.leaf 0x68198d263190123ff8b13274c9c7)))) (.fork (.fork (.fork (.leaf 0x632d8c7)
      (.leaf 0x206d72bdc7f)) (.fork (.leaf 0x723cc57) (.leaf 0x6dc103040b88b5))) (.fork (.fork
      (.leaf 0x1a05223484f) (.leaf 0x257690d903d)) (.fork (.leaf 0x81b513d)
      (.leaf 0x18c86318987)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2accaaf)
      (.leaf 0x18d1315c099)) (.leaf 0x22ff5ef5795)) (.fork (.leaf 0x18ff27fc987)
      (.leaf 0x594901236489d1))) (.fork (.fork (.leaf 0x8bf62f9) (.leaf 0x67618983a60ad5)) (.fork
      (.leaf 0x4f3ce5f) (.leaf 0x86f219e8661a0963218c240210063540cfc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x584560f) (.leaf 0x6cf98d34045009)) (.leaf 0x1c876d1db1f)) (.fork
      (.leaf 0x164b312cbf3) (.leaf 0x5459514544150e))) (.fork (.fork (.leaf 0x4f7c8a1)
      (.leaf 0xdaa3680cfb)) (.fork (.leaf 0x164d45350f3) (.leaf
      (words [0xfc2b949fa26f4895, 0xc4030f0c112c4ca, 0x620d643588d46351, 0xd4020ffe3ff0d913,
      0x78e5d8975c5d2113, 0x15a1763458bf6291, 0x81460497251c8e6d, 0x8bf22f6])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a8ce9f) (.leaf 0xea5)) (.leaf 0x22f763e58d3)) (.fork
      (.leaf 0x5814ab3) (.leaf 0x22f0454cd923148b12))) (.fork (.fork (.leaf 0x86ec109)
      (.leaf 0x1ca66d99166319c8a6)) (.fork (.leaf 0x1517405cfa9) (.leaf
      (words [0x9022d48962144109, 0xd653544c1127d09, 0x5100a3bd4ea3369, 0x75811384491114c4,
      0x8de63298c0629589, 0x95b4368598f56395, 0x22f48691c876d]))))) (.fork (.fork (.fork
      (.leaf 0x1a3468c9a3068b9a2c) (.leaf 0x21bb81ee049)) (.fork (.leaf 0x18d7365cd47) (.leaf
      (words [0x3e3028afe2b9499e, 0xcd7e3540d4b3108c, 0xf80fcd3a80d9c360, 0x2450103b40090003,
      0xa33680d9df628114, 0x20707275c7f68fd])))) (.fork (.fork (.leaf 0xa8f253c913)
      (.leaf 0x21be86d11493630c4c)) (.fork (.leaf 0x18c7541d4c1) (.leaf
      (words [0x5031088942234106, 0x116745090093a8cd, 0x3318c86319384491, 0x1685d9fc63e98f16,
      0x22f88bda06])))))))

/-- A part of `db8_115`. -/
def db8_115_96 : Bank ℕ :=
  .fork db8_115_94 db8_115_95

/-- A part of `db8_115`. -/
def db8_115_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213c84d)
      (.leaf 0x53553883a68d5b351cad5)) (.leaf 0x18cd5935607)) (.fork (.leaf 0x11152654945)
      (.leaf 0x4378f9e3978a9e2578099))) (.fork (.fork (.leaf 0x7285c9d)
      (.leaf 0x54213c84a20d88312088d)) (.fork (.leaf 0x1b653694d55)
      (.leaf 0x6308eff3624d50310cb07)))) (.fork (.fork (.fork (.fork (.leaf 0x40d103240c102e)
      (.leaf 0x1c8d)) (.leaf 0x1c8f685d9df)) (.fork (.leaf 0x1c852c24adf) (.leaf 0xd8c3620d86)))
      (.fork (.fork (.leaf 0x3514845) (.leaf 0x1f3877e0dbb27e08b8)) (.fork (.leaf 0x1c7f3ffcfe1)
      (.leaf
      (words [0xdb269088c2228882, 0x8d513130c423100a, 0x50900c4028fd5360, 0xf63598d2632114c4,
      0xb4c6d29b446cf99d, 0x1c917215])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3134c47)
      (.leaf 0x4030099)) (.leaf 0x1c87631d89f)) (.fork (.leaf 0x2047271c9bd) (.leaf 0x7238c55)))
      (.fork (.fork (.leaf 0x1601) (.leaf 0x1a3a63e903a3be8b3b)) (.fork (.leaf 0x722cea5) (.leaf
      (words [0xe02680895220c108, 0xcfd53a94d8d3540a, 0x2858974525014404, 0xa72118d763258c16,
      0x5e8161ca57231c8, 0x2]))))) (.fork (.fork (.fork (.leaf 0x18a462898a0627989c)
      (.leaf 0x22e56d95b51)) (.fork (.leaf 0x6d34c4b) (.leaf 0x81aa068819a064))) (.fork (.fork
      (.leaf 0x18cb222c847) (.leaf 0x20628161001)) (.fork (.leaf 0x1c85452511f)
      (.leaf 0x6d118c22724895)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49f1)
      (.leaf
      (words [0x97222c845041c09a, 0xab627489c825108, 0xe10d402c4cb072ae, 0x2451d1154058ffd3,
      0x656595164a540115, 0xa219e81f1c7f5d7d, 0x22f286]))) (.leaf 0x1b3b5df5759)) (.fork
      (.leaf 0x5edc9ff) (.leaf 0x4e81260358085f))) (.fork (.fork (.leaf 0x86fe1b9)
      (.leaf 0xd4c3508cfc33c8a67)) (.fork (.leaf 0x110d3a34e47) (.leaf
      (words [0xee2b94a5d27d48b0, 0xd803588d583540a, 0xb8daf36a0d9e365, 0x268b99e8677d1014,
      0x71c1a3]))))) (.fork (.fork (.fork (.fork (.leaf 0x13cc4f293c84f193c4) (.leaf 0x18a3))
      (.leaf 0x22f968e5a11)) (.fork (.leaf 0x455cc55) (.leaf 0x3128889))) (.fork (.fork
      (.leaf 0x4e1c845) (.leaf 0x22f286ca0723bbc9f2)) (.fork (.leaf 0x95dd03f) (.leaf
      (words [0xd126689902608851, 0x8d463510c112b589, 0x410093ff4fcb365, 0xc675d8d162911154,
      0x6cfda3268319e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3918e44) (.leaf 0xc57))
      (.leaf 0x21ad63c58cd)) (.fork (.leaf 0x4944a93) (.leaf 0x4ab10d3))) (.fork (.fork
      (.leaf 0x1f13) (.leaf 0x7219b4645190063134886)) (.fork (.leaf 0x127b400cf91)
      (.leaf 0x63458bf454113e4040ffe3658d943518d443140c3e2bf89be224087e)))) (.fork (.fork (.fork
      (.leaf 0x1a0c6829a086819a04) (.leaf 0x243372d5c9f)) (.fork (.leaf 0x175f357cd37)
      (.leaf 0xd5e3550cfa))) (.fork (.fork (.leaf 0x22e12284897) (.leaf 0x81e206e44f4d7c30f0afc))
      (.fork (.leaf 0x1a0d4a1524d) (.leaf 0x817205863998c9459d0104030b252668990))))))

/-- A part of `db8_115`. -/
def db8_115_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247891c) (.leaf 0x72958e56285165))
      (.leaf 0x1eff58fd635)) (.fork (.leaf 0x150f274c963)
      (.leaf 0x68b9a1a68199fc67a19d4622960a4928098))) (.fork (.fork (.leaf 0x7ccdf2f)
      (.leaf 0x1790594101036409d1)) (.fork (.leaf 0x7c54d97) (.leaf
      (words [0xee354088b220c107, 0x1a226795035400ce, 0x2d9ca47289b66689, 0x881ca06c8161cb87,
      0x86ca1ac867219]))))) (.fork (.fork (.fork (.fork (.leaf 0x452d147) (.leaf 0x953))
      (.leaf 0x207968e59fd)) (.fork (.leaf 0xd4d3034ba9) (.leaf 0x6858d473154896))) (.fork (.fork
      (.leaf 0x11152154805) (.leaf 0x17905e1977c39e4ab6)) (.fork (.leaf 0x8665007)
      (.leaf 0x1b516cf90114024e9b2b58996))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf 0x6d45b49545150e5355284405d0093e5088b)) (.leaf 0x1dfb63ed8ab)) (.fork
      (.leaf 0xdaf2cbca67) (.leaf 0x63418c63a0c980))) (.fork (.fork (.leaf 0x19d3)
      (.leaf 0x629189a3004846)) (.fork (.leaf 0x86f4eff) (.leaf 0x8172058637d8c1)))) (.fork (.fork
      (.fork (.leaf 0x639d8e5) (.leaf 0x219d7275c89)) (.fork (.leaf 0xfa53494cfd)
      (.leaf 0x86ca1ae86b10354034eee3624d4b))) (.fork (.fork (.leaf 0x1a3722fc84f)
      (.leaf 0x40e102e3e1ccfa)) (.fork (.leaf 0x86cd14d) (.leaf 0x1a1668318cc3150990)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c24b07)
      (.leaf 0x22e2869a1a468359fc634916145310144030ffd225c881)) (.leaf 0x1b3b630d893)) (.fork
      (.leaf 0x1a3127c498d) (.leaf 0x6770ae3))) (.fork (.fork (.leaf 0x4a1c107)
      (.leaf 0x19fe62f913e3ff8afd)) (.fork (.leaf 0x1a1b3b6ce8b) (.leaf 0x68198c663090063540b08))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d15743) (.leaf 0x1292)) (.leaf 0x20516d4db3b)) (.fork
      (.leaf 0x18c93124c03) (.leaf 0x5ef97bc5ee17b6))) (.fork (.fork (.leaf 0x5404883)
      (.leaf 0x12a24a60f93)) (.fork (.leaf 0x18d14545101) (.leaf
      (words [0xbe224088a220087e, 0x8d443018c042bf89, 0x410003ff8d94351, 0x162fd150450113e4,
      0x814dc806d018d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bf8efc3be8ef8)
      (.leaf 0x889)) (.leaf 0x1b3b680d9d9)) (.fork (.leaf 0x62ecafd) (.leaf 0x26bb36ecb3b))) (.fork
      (.fork (.leaf 0x9ab21ac7cb) (.leaf 0x62c98a84400d412600840)) (.fork (.leaf 0x18d3404cfc3)
      (.leaf 0x68098d2630914c4509006)))) (.fork (.fork (.fork (.leaf 0x6cfdb3b)
      (.leaf 0x243d8bfe2df)) (.fork (.leaf 0x19ff35fcd4d) (.leaf 0x45a9160))) (.fork (.fork
      (.leaf 0xbe5259491f) (.leaf 0x257695b1169)) (.fork (.leaf 0x1a07541d4cb)
      (.leaf 0xc0a3000bb0))))))

/-- A part of `db8_115`. -/
def db8_115_99 : Bank ℕ :=
  .fork db8_115_97 db8_115_98

/-- A part of `db8_115`. -/
def db8_115_100 : Bank ℕ :=
  .fork db8_115_96 db8_115_99

/-- A part of `db8_115`. -/
def db8_115_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20f083a20e0836)
      (.leaf 0x18a13558d463500bb1)) (.leaf 0x2193543d507)) (.fork (.leaf 0x40f49ff)
      (.leaf 0x2998a5c24487d2))) (.fork (.fork (.leaf 0x1c827201c7e71f1c7a)
      (.leaf 0x14e04e81260358085f)) (.fork (.leaf 0x1b493624d57)
      (.leaf 0x1c84681d9ff676914644f50063ff8ea335f8c4c3128c432c1cae1221887e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4035007) (.leaf 0x1b41)) (.leaf 0x1c8568359e3)) (.fork
      (.leaf 0x1b452c24adb) (.leaf 0x8b8cc4a22ac88a))) (.fork (.fork (.leaf 0x3104883)
      (.leaf 0x1f187760d9f)) (.fork (.leaf 0x1b47401cfd5)
      (.leaf 0x19df634914c40490083130c40223088a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30e0c3630d0c32) (.leaf 0x3154880)) (.leaf 0x1b67639d897)) (.fork
      (.leaf 0x1c91274499f) (.leaf 0x6c98c2d))) (.fork (.fork (.leaf 0x14e1)
      (.leaf 0x1a2463911643b90b27)) (.fork (.leaf 0x7204ea3) (.leaf 0x72118c76309897315098c))))
      (.fork (.fork (.fork (.fork (.leaf 0x5e7d79d) (.leaf 0x2190)) (.leaf 0x21936d4db49)) (.fork
      (.leaf 0x6cecc3f) (.leaf 0x7209c8071f9c7c))) (.fork (.fork (.leaf 0x1795225483b)
      (.leaf 0x1de27760fed)) (.fork (.leaf 0x1b494525117) (.leaf
      (words [0x5633ecc032254845, 0xd0174024e993650d, 0x3958cd628589e454, 0xb86e21b681f1a2e6,
      0x8bda2e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6)
      (.leaf 0x2654894041c099)) (.leaf 0x1a155e5574f)) (.fork (.leaf 0x5d24991)
      (.leaf 0x18fe63d11684579154452914044050fa43c10e643710d23518c06))) (.fork (.fork
      (.leaf 0x86ce1af) (.leaf 0x9902618915)) (.fork (.leaf 0xf87391ce3d)
      (.leaf 0x21bd867a19868258c86309034361cd543540ade)))) (.fork (.fork (.fork (.fork
      (.leaf 0x125a49612564951252) (.leaf 0x1893)) (.leaf 0x22e968ada15)) (.fork (.leaf 0x4504c41)
      (.leaf 0x2b90ada))) (.fork (.fork (.leaf 0x4a648a1) (.leaf 0x8b821a08180edd)) (.fork
      (.leaf 0x22ff40fd017) (.leaf 0x11532c4c9d32630982))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3684d9b) (.leaf 0x1c8767f0c54)) (.leaf 0x219d63758c9)) (.fork (.leaf 0x4354a93)
      (.leaf 0x7270fe12b809a0))) (.fork (.fork (.leaf 0x7224109) (.leaf 0x71f9b3e44f8ffe310c87e))
      (.fork (.leaf 0x1147401cf85)
      (.leaf 0x7245c7f6c859df5e2115044f51214040ffc3f80c502b6c9a42600890)))) (.fork (.fork (.fork
      (.leaf 0x67bd9eb) (.leaf 0x22f372bdc8f)) (.fork (.leaf 0x12253494d11)
      (.leaf 0x1a30630989a40410063624d83355cd5033ecc4a2c1ca67222c107))) (.fork (.fork
      (.leaf 0x21a1228488d) (.leaf 0x1b786db91153550ad4)) (.fork (.leaf 0x18c349ed23f) (.leaf
      (words [0x963134b092b54886, 0x9896454d1464024e, 0x85d9e267719d6631, 0x47239b566d51b496,
      0x1c9])))))))

/-- A part of `db8_115`. -/
def db8_115_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a48a7) (.leaf 0x2244880))
      (.leaf 0x1c855925625)) (.fork (.leaf 0x52c4969) (.leaf 0x458114243c90d40418098))) (.fork
      (.fork (.leaf 0x7c2df09) (.leaf 0x177c58f0ffc35f09bf)) (.fork (.leaf 0x1cb136c4d61)
      (.leaf 0x90d242c8bca1b272c9a3268c5a2e54c93f24434d5035288ae)))) (.fork (.fork (.fork (.fork
      (.leaf 0x450914044f913c) (.leaf 0x18fd)) (.leaf 0x205168459fd)) (.fork (.leaf 0x26bb2cecb31)
      (.leaf 0x81f207244f4c4a3100880))) (.fork (.fork (.leaf 0xfd521547fb)
      (.leaf 0x4a3928449e8e53)) (.fork (.leaf 0x817d003) (.leaf 0x6cf98c2625d14c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x351cd43) (.leaf 0x68454c94f513ce4e4138e455d0d4))
      (.leaf 0x1ca163858a5)) (.fork (.leaf 0xc712cc4a5f) (.leaf 0x77e8dbb27e88ba))) (.fork (.fork
      (.leaf 0x18bd) (.leaf 0x162458690f22fb4832)) (.fork (.leaf 0x8664edd)
      (.leaf 0x6d31b4a6d11b3e6349788585d0134030e9b3658d883158b132b589c72658896)))) (.fork (.fork
      (.fork (.leaf 0x635d8d1) (.leaf 0x2191723dc8b)) (.fork (.leaf 0xe83350ccf3)
      (.leaf 0x63e98f03508c02))) (.fork (.fork (.leaf 0x1a152254851) (.leaf 0x9f827b89472470912))
      (.fork (.leaf 0x21a54595147) (.leaf 0x18c74585016405101235f09a5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2b90ae22b80ade) (.leaf
      (words [0x47229c84c21087d3, 0xcc402c24adb274c9, 0xe94d603568d58315, 0x6451d11f4018fe13,
      0x4da53614c44e1116, 0x61892586161253fd, 0x63598ca62d98a262, 0x4068459ff67698fc, 0x8645b])))
      (.leaf 0x1a11634588b)) (.fork (.leaf 0x19fd26f498b) (.leaf 0x14c24390fa43990aa5))) (.fork
      (.fork (.leaf 0x95fe57d) (.leaf 0x677989e4478fde3a78ae1)) (.fork (.leaf 0x543ce63)
      (.leaf 0x68318cc453100c)))) (.fork (.fork (.fork (.fork (.leaf 0x16565951652594164e)
      (.leaf 0x1c8771fd9fc632100c4018106)) (.leaf 0x20476d25b3b)) (.fork (.leaf 0x628cc07)
      (.leaf 0x598165e5971658))) (.fork (.fork (.leaf 0x5314845) (.leaf 0xeea3b80e3d)) (.fork
      (.leaf 0x1897445d103) (.leaf 0x1a23))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b84edd)
      (.leaf 0x87f)) (.leaf 0x257963e58e5)) (.fork (.leaf 0x175b2b6cabd) (.leaf 0x40fd03040b8f87)))
      (.fork (.fork (.leaf 0x257b) (.leaf 0x1cbe6df903e31e48be)) (.fork (.leaf 0x189f3f7cfc1)
      (.leaf 0x67fd8c2625d14c3a8cd473150986)))) (.fork (.fork (.fork (.leaf 0x68f5a39)
      (.leaf 0x22f986e6191)) (.fork (.leaf 0x19df357cd4b)
      (.leaf 0x86c98c23a8cd893540cfd3128b092b848bf))) (.fork (.fork (.leaf 0xb07271c913)
      (.leaf 0x22fe8bd11533658c56)) (.fork (.leaf 0x19e553754c9) (.leaf 0x685d8f8310088d))))))

/-- A part of `db8_115`. -/
def db8_115_103 : Bank ℕ :=
  .fork db8_115_101 db8_115_102

/-- A part of `db8_115`. -/
def db8_115_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x220487f) (.leaf 0x189f265098124747c8))
      (.leaf 0x1a0b593560f)) (.fork (.leaf 0x113f26fc947) (.leaf 0x113e3ff8d7e30f8afe26f887e)))
      (.fork (.fork (.leaf 0x1cbe72f1cba72e1cb6) (.leaf 0xbfc2fc891f)) (.fork (.leaf 0x1c853634d5f)
      (.leaf 0x6d99b5c2b58996)))) (.fork (.fork (.fork (.fork (.leaf 0x40f503b) (.leaf 0x84d))
      (.leaf 0x1caf68bd9df)) (.fork (.leaf 0x1c912c44adf) (.leaf 0x2b90ade29747d2))) (.fork (.fork
      (.leaf 0x362c88b) (.leaf 0x3158c4c3108bb1)) (.fork (.leaf 0x1c8f4044fe1)
      (.leaf 0x6d25b3e6309897453114a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x315cc55)
      (.leaf 0x2058685d9ff541d4d553250133554d503154c002b5099b2630946)) (.leaf 0x1c8563258a5))
      (.fork (.leaf 0x2193274c9c9) (.leaf 0x6de903a31e48ba))) (.fork (.fork (.leaf 0x166f)
      (.leaf 0x2b80ad629747d4)) (.fork (.leaf 0x1ca13b84ea5)
      (.leaf 0x21916d51a1167fd9da67618d763258bf628513e3ff8c43301c87e)))) (.fork (.fork (.fork
      (.leaf 0x62dd8b5) (.leaf 0x20497225c7f)) (.fork (.leaf 0x7214c47) (.leaf 0x95d257295c256e)))
      (.fork (.fork (.leaf 0x18ed22d4845) (.leaf 0x8ba22de404cc54)) (.fork (.leaf 0x72dd11f)
      (.leaf 0x18e64598ee6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a50a922a40a8e)
      (.leaf 0xc532c4c9d3)) (.leaf 0x1c915e4575f)) (.fork (.leaf 0x18d12744981)
      (.leaf 0x17543f50e94355099b))) (.fork (.fork (.leaf 0x22ea8ba22e68b922e2)
      (.leaf 0x53314c24390fa43990aa5)) (.fork (.leaf 0x49ece51) (.leaf
      (words [0x503128b132b78ad5, 0x8ea53620d61356cd, 0x590084018ef43bc, 0x440503b40c102e4,
      0x9d8633514c452914, 0xb1a116825a00676d, 0x86fe1b0867a1986d, 0x257290ca42c]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x150254014fe53f14fa) (.leaf 0x10d3)) (.leaf 0x257568cda29)) (.fork
      (.leaf 0x13632f8cbd9) (.leaf 0x49692584959252))) (.fork (.fork (.leaf 0x4f2c88b)
      (.leaf 0x8be21b881e0efb2ce09f8)) (.fork (.leaf 0x13d7455d0df) (.leaf
      (words [0x972250892220487e, 0x89d226f898b251c8, 0x528d463510c0a27e, 0x4454914244f8d913,
      0x9f063458bf590115, 0x4db4068b9a1567d9, 0x22fc8bda05e81])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3a08e80) (.leaf 0x1b57)) (.leaf 0x22df637d8d7)) (.fork (.leaf 0x5324aa3)
      (.leaf 0x6de11153550ad4))) (.fork (.fork (.leaf 0x2077) (.leaf 0x1c8e6d38c55)) (.fork
      (.leaf 0x13d7405cf9f) (.leaf 0x6cf98d263318c76309897453084f)))) (.fork (.fork (.fork
      (.leaf 0x685da11) (.leaf 0x21917c45f07)) (.fork (.leaf 0x62dcd47)
      (.leaf 0x207172d1cb2721113e40bd0063a8cd7e351cc432c1cade22c087e))) (.fork (.fork
      (.leaf 0x22fd22fc895) (.leaf 0x81e206e450cd7c30f0afc)) (.fork (.leaf 0x18c34efd37f)
      (.leaf 0x81720586325167403099b))))))

/-- A part of `db8_115`. -/
def db8_115_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x261c981)
      (.leaf 0x86458d163251504040d463510c422c409d0224088b)) (.leaf 0x22e15965651)) (.fork
      (.leaf 0x583c991) (.leaf 0x6de9b666d49b486cd1b206759756535809a))) (.fork (.fork
      (.leaf 0x81a6065) (.leaf 0x179a5968eda36689dd)) (.fork (.leaf 0x2053364cd7f)
      (.leaf 0x7291c9a2b7899e)))) (.fork (.fork (.fork (.fork (.leaf 0x4555153) (.leaf 0x1263))
      (.leaf 0x219d6875a09)) (.fork (.leaf 0xdb931e4ba7) (.leaf 0x1cae40b88ae))) (.fork (.fork
      (.leaf 0x11512244805) (.leaf 0x18d663318c23a0c986)) (.fork (.leaf 0x21ad40c5007)
      (.leaf 0x1896266c987))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3608d8035f8d7c)
      (.leaf 0x864e079681d3ce3544b0826f4995247488d)) (.leaf 0x205d63758bf)) (.fork
      (.leaf 0x399caa7) (.leaf 0x21a68198ee52c989e6))) (.fork (.fork (.leaf 0x1a27)
      (.leaf 0x67899d8302c84e)) (.fork (.leaf 0x243f3bfcee1) (.leaf 0x6cfd8c2625d14c440cd47))))
      (.fork (.fork (.fork (.leaf 0x18fe63f18fa63e18f6) (.leaf 0x21b572bdc85)) (.fork
      (.leaf 0xfd7355ccfd) (.leaf 0x10104018ffc))) (.fork (.fork (.leaf 0x1b512244855)
      (.leaf 0x167659b10f1)) (.fork (.leaf 0x22eb45ad157)
      (.leaf 0x72458d16284d913590d623518d44)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea0ba6) (.leaf
      (words [0xc926f49a12604881, 0x8ea33150c502c409, 0x31d5385395154401, 0xe6d51b4067fd9da6,
      0x864604972e1ca]))) (.leaf 0x1b456335893)) (.fork (.leaf 0x1b47271c995)
      (.leaf 0x686915a3b68b1b))) (.fork (.fork (.leaf 0x4e24099) (.leaf 0x1a0663191464018b09))
      (.fork (.leaf 0x6d04e9b) (.leaf 0x68258c24020d50)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d6d757) (.leaf 0x21916cf99fc40410062678109)) (.leaf 0x20696d9db3b)) (.fork
      (.leaf 0x6764c11) (.leaf 0x63d18f263c18ec))) (.fork (.fork (.leaf 0x5454895)
      (.leaf 0x1a266870fcb303098c)) (.fork (.leaf 0x19f344cd10b) (.leaf 0x1b3f681989b354499a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3eb8fac) (.leaf 0xea2)) (.leaf 0x1b5168459d5))
      (.fork (.leaf 0x67b4aef) (.leaf 0xc543128c40))) (.fork (.fork (.leaf 0x9ef22bc7c9)
      (.leaf 0x6cc9b284450d552650854)) (.fork (.leaf 0x19df3f7cfcb)
      (.leaf 0x95fa57d8bfe0606da18e859f503b3bfcede36348bf)))) (.fork (.fork (.fork
      (.leaf 0x6d5db51) (.leaf 0x3998e5c39487f1)) (.fork (.leaf 0x1a2b36acd51)
      (.leaf 0x721dc827200b092bfcae1))) (.fork (.fork (.leaf 0x353c991)
      (.leaf 0x8bca2de7751b5463516544f51294)) (.fork (.leaf 0x1b3b54054d5)
      (.leaf 0x3948a9f2a487d5))))))

/-- A part of `db8_115`. -/
def db8_115_106 : Bank ℕ :=
  .fork db8_115_104 db8_115_105

/-- A part of `db8_115`. -/
def db8_115_107 : Bank ℕ :=
  .fork db8_115_103 db8_115_106

/-- A part of `db8_115`. -/
def db8_115_108 : Bank ℕ :=
  .fork db8_115_100 db8_115_107

/-- A part of `db8_115`. -/
def db8_115_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f547d3)
      (.leaf 0xd472ec091f1f487c8041c099)) (.leaf 0x205154454fd)) (.fork (.leaf 0x3a8c9a5)
      (.leaf 0x257c8bf21bc7cf1cbc68f17bc54f13fc))) (.fork (.fork (.leaf 0x6df5b79)
      (.leaf 0x532938a4928d4a3028851)) (.fork (.leaf 0x1b453624d55) (.leaf 0x72f9b7e40f88be))))
      (.fork (.fork (.fork (.fork (.leaf 0x400cfff) (.leaf 0x18f8)) (.leaf 0x1c83680d9e5)) (.fork
      (.leaf 0x1b452c24ad5) (.leaf 0x100c3630c4b))) (.fork (.fork (.leaf 0x301c845)
      (.leaf 0x1f167759156364c896)) (.fork (.leaf 0x1b3b3ffcfd5)
      (.leaf 0x677d9da67618974404fd7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3040c0e3030c0a) (.leaf 0x7214c56)) (.leaf 0x1b53634d897)) (.fork
      (.leaf 0x1c87271c99f) (.leaf 0x6248c05))) (.fork (.fork (.leaf 0x14ab)
      (.leaf 0x1a1c637115c3b70b1d)) (.fork (.leaf 0x1b6d3bd4e99)
      (.leaf 0x72b9a0767699d8452914940c100d3630d603578d543534d473154c4c3128ad4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17965e517925e4178e) (.leaf 0x113f)) (.leaf 0x207d6dedb3b)) (.fork
      (.leaf 0x1a173154c0f) (.leaf 0x6d81b5e6d71b58))) (.fork (.fork (.leaf 0x1747211483b)
      (.leaf 0x1ca47268fe12b7899e)) (.fork (.leaf 0x1b3f44fd117)
      (.leaf 0x8645c947239c87685da0767899dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26949a1) (.leaf
      (words [0x952600944224009a, 0xada2b60ad6274c9, 0x40ffd3558c57303, 0xc540138e49391504,
      0x9ec67699d85d8975, 0xeda316829a086801, 0x1c806c]))) (.leaf 0x19fd5df574b)) (.fork
      (.leaf 0x59f49ff) (.leaf 0x7c19dc64518da83678d943624d803588d583538d442718886))) (.fork (.fork
      (.leaf 0x868619f) (.leaf 0x26309822518913)) (.fork (.leaf 0x22f936e4d91)
      (.leaf 0x95f257686f619e8661ca57275a11630903a3f7cd543540c4a2b78107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4891222) (.leaf 0x1759)) (.leaf 0x22df687da17)) (.fork (.leaf 0x4034c4b)
      (.leaf 0xd603558cfc))) (.fork (.fork (.leaf 0x4a54895) (.leaf 0x7249c8871f8ea52b809a0))
      (.fork (.leaf 0x22ef40bd011) (.leaf 0x63598d24044d51))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x364cd91) (.leaf 0x4030c54)) (.leaf 0x207f63e58bb)) (.fork (.leaf 0x3e9caa7)
      (.leaf 0x6870fcd303098c))) (.fork (.fork (.leaf 0x1c67) (.leaf 0x71f9b3e44f8ffe30fc87e))
      (.fork (.leaf 0x111f3f7cf85) (.leaf 0x113d2bf49bd2628980)))) (.fork (.fork (.fork
      (.leaf 0x67ad9e9) (.leaf 0x22e37295c97)) (.fork (.leaf 0x457cda1)
      (.leaf 0x8b921918125ca47285c8f44f90133ff8d7e3140c3e2c40ae12b7887e))) (.fork (.fork
      (.leaf 0x207522d4883) (.leaf 0x1a3e68d110b3540c10)) (.fork (.leaf 0x95f516b)
      (.leaf 0x6d9d167279c99a))))))

/-- A part of `db8_115`. -/
def db8_115_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2254893) (.leaf 0x35407c8041c099))
      (.leaf 0x1b5f597d619)) (.fork (.leaf 0x127f26fc951) (.leaf 0xda03608d5a3518106))) (.fork
      (.fork (.leaf 0x77f5dfb) (.leaf 0x177458d0ff43ad09b3)) (.fork (.leaf 0x1c8f3654d65)
      (.leaf 0x1b5168098c24020fd73f2cfc1351ccfa315488b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4459114) (.leaf 0xa93)) (.leaf 0x1f1f687d9f7)) (.fork (.leaf 0x22e52c94b11)
      (.leaf 0x11423bd4c4022fc881))) (.fork (.fork (.leaf 0xefb22ec7f3) (.leaf 0x405900c4008e3d))
      (.fork (.leaf 0x2053404cfff) (.leaf 0x868219e867219a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34e0d36) (.leaf 0x13bb)) (.leaf 0x1c8f634d8a5)) (.fork (.leaf 0xc492c24a5f)
      (.leaf 0x7c88da9))) (.fork (.fork (.leaf 0x1895) (.leaf 0xea23a60bb3)) (.fork
      (.leaf 0x81b4ef5) (.leaf 0x72158c96308d502c24ae12b50abc)))) (.fork (.fork (.fork
      (.leaf 0x63358cb) (.leaf 0x21937245c85)) (.fork (.leaf 0x22f731e4c55) (.leaf 0xd7e35f0881)))
      (.fork (.fork (.leaf 0x1a05222c851) (.leaf 0x22e08ae201c7d2)) (.fork (.leaf 0x21914545147)
      (.leaf 0x1b5245490123150892)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b68ad82b58ad4) (.leaf
      (words [0x89220484c21087d3, 0x8d5e3540d4e225c8, 0x398fd73a8ce68399, 0x5530514944f50e84,
      0x8f1632588b54e14e, 0xd9cb672459d563e9, 0x22fc8b]))) (.leaf 0x19d7625d88d)) (.fork
      (.leaf 0x19df267c98b) (.leaf 0x59b09f3))) (.fork (.fork (.leaf 0x90d6433)
      (.leaf 0x676989a3a68ad7)) (.fork (.leaf 0x540ce67) (.leaf 0x219e8661a0963218c24020d50))))
      (.fork (.fork (.fork (.fork (.leaf 0x1642590163e58f163a)
      (.leaf 0x8bd9b5159511534509030400cfd73678d542c4089a)) (.leaf 0x1c8f6d45b21)) (.fork
      (.leaf 0x1783310cbfd) (.leaf 0x58696185859612))) (.fork (.fork (.leaf 0x4fb48b5)
      (.leaf 0x3b98edc38ecbb2)) (.fork (.leaf 0x1783450d0fd)
      (.leaf 0x22e9867219a63718cd2254845))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a94ea3)
      (.leaf 0xd61)) (.leaf 0x243163c58dd)) (.fork (.leaf 0x16492c24aaf) (.leaf 0x3ba8ee0))) (.fork
      (.fork (.leaf 0x22fb) (.leaf 0x1cae6db902e31c48ae)) (.fork (.leaf 0x177d3ff4fb7)
      (.leaf 0x63098974531100)))) (.fork (.fork (.fork (.leaf 0x68cda31) (.leaf 0x243581d6061))
      (.fork (.leaf 0x18f936e4d41) (.leaf 0x991261c913))) (.fork (.fork (.leaf 0xadf267c913)
      (.leaf 0x22fe8bd11513658c56)) (.fork (.leaf 0x19d5535d4c9)
      (.leaf 0x8172058685d8f963c58d1459c99b))))))

/-- A part of `db8_115`. -/
def db8_115_111 : Bank ℕ :=
  .fork db8_115_109 db8_115_110

/-- A part of `db8_115`. -/
def db8_115_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218085e) (.leaf
      (words [0x94247c7c8042009a, 0x4d4d351cd2533f49, 0xea0fa639a0e66359, 0x162314c143a10e63,
      0x723d8d]))) (.leaf 0x18e15985607)) (.fork (.leaf 0x112926a4945) (.leaf 0x3540c102640850)))
      (.fork (.fork (.leaf 0x72c5caf) (.leaf 0x2ae0aae29a0913)) (.fork (.leaf 0x71c4d61)
      (.leaf 0x68c4eef3008bb2)))) (.fork (.fork (.fork (.fork (.leaf 0x40d5031) (.leaf 0xc47))
      (.leaf 0x1c97685d9e5)) (.fork (.leaf 0x1c852c24ae3) (.leaf 0x3510d423010c022e9c845))) (.fork
      (.fork (.leaf 0x354484f) (.leaf 0x224088621f07f31f487c8)) (.fork (.leaf 0x1c854034fe1)
      (.leaf 0x18c2625d14c3128c42))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50)
      (.leaf 0x4530d552b8499f2204099)) (.leaf 0x1c8563258a3)) (.fork (.leaf 0x205d27749bf)
      (.leaf 0x6d9916631948a6))) (.fork (.fork (.leaf 0x163d) (.leaf 0x99e2650944247c7c8)) (.fork
      (.leaf 0x725cea3) (.leaf 0x1c8463258c23540b092b78ad4)))) (.fork (.fork (.fork
      (.leaf 0x18ae62b18aa62a18a6) (.leaf 0x1f2f72bdc73)) (.fork (.leaf 0x71dcc39)
      (.leaf 0x8baa2e88b922e2))) (.fork (.fork (.leaf 0x18d7225c847) (.leaf 0x21a2866100b)) (.fork
      (.leaf 0x1c91454511f) (.leaf 0x630914c3a8c9c7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2978a5c) (.leaf 0xc57041c099)) (.leaf 0x1b515e45755)) (.fork (.leaf 0x18a12684983)
      (.leaf 0x17403f00e803500983))) (.fork (.fork (.leaf 0x22e08b7a2dc8b6a2d8)
      (.leaf 0xd503518a69)) (.fork (.leaf 0x12593a6ce53) (.leaf
      (words [0x9a26608bf22bc897, 0xc4a2bf4ada2b549, 0x61cd803560d50313, 0x53bd0ef23ba0daf3,
      0x3b40b90164050fd, 0x6d9d8455d13f4405, 0x6845a0968019df67, 0x706dc1b6c6d25a24,
      0x257c95e257290d5c]))))) (.fork (.fork (.fork (.fork (.leaf 0x14d053394cc53294c8)
      (.leaf 0x1b64)) (.leaf 0x243168c5a1d)) (.fork (.leaf 0x1243300cbd1)
      (.leaf 0x63598cc6308986))) (.fork (.fork (.leaf 0x4eec87d) (.leaf 0x8bba1ae81b8ef52cb89ee))
      (.fork (.leaf 0x127b44f50d5) (.leaf 0x6cfda06454cd512668947))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x39a0e663990e62) (.leaf 0x1017)) (.leaf 0x21bb63ed8c9)) (.fork
      (.leaf 0x4e24a99) (.leaf 0x63e11013500c00))) (.fork (.fork (.leaf 0x811c107)
      (.leaf 0x7251b5445510143144894)) (.fork (.leaf 0x12b540d4f95)
      (.leaf 0x6344d913518d443144c03)))) (.fork (.fork (.fork (.leaf 0x682da09)
      (.leaf 0x2053774ddbf)) (.fork (.leaf 0x18a53594d47) (.leaf 0x40f8efe35408be))) (.fork (.fork
      (.leaf 0x22e922ac895) (.leaf 0x81e206e44fcd7c30f0afc)) (.fork (.leaf 0x1c8f4a45261)
      (.leaf 0x6841a0d263098a))))))

/-- A part of `db8_115`. -/
def db8_115_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e)
      (.leaf 0x864d0023620c482c209d3272098025109152220107)) (.leaf 0x207159c563f)) (.fork
      (.leaf 0x57fc981) (.leaf 0x1a346881a0267b99da58412500418098))) (.fork (.fork
      (.leaf 0x2060817a05c816a058) (.leaf 0x1792594901236489d3)) (.fork (.leaf 0x7ca4dab)
      (.leaf 0x86fda3468259df40e8d54354088d)))) (.fork (.fork (.fork (.fork (.leaf 0x453514b)
      (.leaf 0x1295)) (.leaf 0x2191683da09)) (.fork (.leaf 0xd913144ba7) (.leaf 0x68c0d51))) (.fork
      (.fork (.leaf 0x113d21f4805) (.leaf 0x18d263218be3a04982)) (.fork (.leaf 0x868d007) (.leaf
      (words [0x92b6c9a42640894, 0x8ffc3648d863544b, 0x85978844850123ff, 0x18125c876d4db3e6,
      0x219])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3590d623580d5e)
      (.leaf 0x21917221a1168359fd6755010315c9bf2514845)) (.leaf 0x204963358bb)) (.fork
      (.leaf 0x3954a93) (.leaf 0x1b506d18e9b2b50994))) (.fork (.fork (.leaf 0x19fb)
      (.leaf 0x189c6248c05)) (.fork (.leaf 0x8bccef5) (.leaf 0x6d75b3f63098974531103404cd47))))
      (.fork (.fork (.fork (.leaf 0x18f463c98f063b98ec) (.leaf 0x21b172bdc85)) (.fork
      (.leaf 0xfc3350ccfd) (.leaf 0x21b86308d8935f0d563540cfc3128b07))) (.fork (.fork
      (.leaf 0x1b3b21fc855) (.leaf 0x4af92b4433ca94)) (.fork (.leaf 0x86f514d)
      (.leaf 0x864e053)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c98b24)
      (.leaf 0x7215c7f67f18a040310072b7c9a1)) (.leaf 0x1b3b630d899)) (.fork (.leaf 0x1b3b26fc995)
      (.leaf 0x67f113c3ff0afd))) (.fork (.fork (.leaf 0x4d9409b) (.leaf 0x1a0263091424008aff))
      (.fork (.leaf 0x6cece97) (.leaf 0x63198c24018d502c207d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4574f) (.leaf 0x45190062c189c9253c109)) (.leaf 0x205f6d75b3b)) (.fork
      (.leaf 0x18d13144c01) (.leaf 0x63098c062f98ba))) (.fork (.fork (.leaf 0x542c88d)
      (.leaf 0x17a65e70fb92fe0ab8)) (.fork (.leaf 0x63b5101)
      (.leaf 0x22fc8be22f681f207868b98bf454d038405cfff3650c542254883))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3e18f84) (.leaf 0x1505)) (.leaf 0x1b47681d9d5)) (.fork
      (.leaf 0x6764adb) (.leaf 0x11403ffcf8731047fd))) (.fork (.fork (.leaf 0x9c922247cb)
      (.leaf 0x67c99e84428d4b262884a)) (.fork (.leaf 0x18f940e4fc1)
      (.leaf 0x67fd8c2625d14c3658c4c)))) (.fork (.fork (.fork (.leaf 0x6d35b47)
      (.leaf 0x257f8bfe2eb)) (.fork (.leaf 0x1a0d3634d51)
      (.leaf 0x1a3063358c23624d7c3540cfc31288b4))) (.fork (.fork (.leaf 0xc53274c91f)
      (.leaf 0x1a326879a0a68019ec676160e4e3924e)) (.fork (.leaf 0x1a1d546d4c9)
      (.leaf 0x8175a29459d0003b9898c))))))

/-- A part of `db8_115`. -/
def db8_115_114 : Bank ℕ :=
  .fork db8_115_112 db8_115_113

/-- A part of `db8_115`. -/
def db8_115_115 : Bank ℕ :=
  .fork db8_115_111 db8_115_114

/-- A part of `db8_115`. -/
def db8_115_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c843) (.leaf 0x91f1f487c8041c099))
      (.leaf 0x18a15885603)) (.fork (.leaf 0x11012604945) (.leaf 0x33f0cf22ea0a68))) (.fork (.fork
      (.leaf 0x1c967251c927241c8e) (.leaf 0x53f93be49f8d7e30f887d)) (.fork (.leaf 0x1b513644d55)
      (.leaf 0x68c18c240d0d893540b09)))) (.fork (.fork (.fork (.fork (.leaf 0x405d011)
      (.leaf 0xae5)) (.leaf 0x1c8f685d9dd)) (.fork (.leaf 0x1b672c9cad7) (.leaf 0x1cb03580ae0)))
      (.fork (.fork (.leaf 0x313488b) (.leaf 0x1f3077c0daf27c08b0)) (.fork (.leaf 0x1b53404cfd7)
      (.leaf 0x63098974530c41))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3104c3f)
      (.leaf 0x1c872b7c99f)) (.leaf 0x1b7b63ed897)) (.fork (.leaf 0x1cb127c49a1)
      (.leaf 0x6ce8c41))) (.fork (.fork (.leaf 0x1513) (.leaf 0x1a3063c10303bc0b2f)) (.fork
      (.leaf 0x7214ea1) (.leaf 0x6cfcafd2b5c997)))) (.fork (.fork (.fork
      (.leaf 0x189a62618966251892) (.leaf 0x21b36db5b49)) (.fork (.leaf 0x6d14c49)
      (.leaf 0x72f9cbc72e1cb6))) (.fork (.fork (.leaf 0x18c32204845) (.leaf 0x81aa0603ff4c42))
      (.fork (.leaf 0x1b67459d117) (.leaf
      (words [0xc926f888c222887e, 0xd943544c4c2c4c9, 0x3458c84501016403, 0xe7201b3f685da086,
      0x20497251c8]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27709da)
      (.leaf 0x7229c827201a0d67fd9e2677175f40310023630d7c3130b072230107)) (.leaf 0x1a3f5efd751))
      (.fork (.leaf 0x5d8c9a5) (.leaf 0x14c84e2084f))) (.fork (.fork (.leaf 0x21be86f21ba86e21b6)
      (.leaf 0x3028c002ec0a5f)) (.fork (.leaf 0xfcd3a34e3d) (.leaf 0x21b368258c86308e9b3550d50))))
      (.fork (.fork (.fork (.fork (.leaf 0x4afd2bd) (.leaf 0x14c5)) (.leaf 0x22ef68bda11)) (.fork
      (.leaf 0x452cc4d) (.leaf 0x864e04927249bd))) (.fork (.fork (.leaf 0x4acc8b5)
      (.leaf 0x8baa1aa81a8ee7)) (.fork (.leaf 0x90cd035) (.leaf 0x1b3f454d1472b5c99a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x36acda9) (.leaf 0x18c7315088d)) (.leaf 0x21a7639d8c9))
      (.fork (.leaf 0x43ecabd) (.leaf 0x8161001))) (.fork (.fork (.leaf 0x1cbb)
      (.leaf 0x7219b4645190063124886)) (.fork (.leaf 0x12433f0cf91)
      (.leaf 0x71f113c3ff0c4c225488c)))) (.fork (.fork (.fork (.leaf 0x68059fd)
      (.leaf 0x22ff72e5c8f)) (.fork (.leaf 0x14c9352cd25) (.leaf 0x19ff6308fff))) (.fork (.fork
      (.leaf 0x21b522d488d) (.leaf 0x1cb872b911f3578ade)) (.fork (.leaf 0x18c94a25243) (.leaf
      (words [0x9a3028ae52634895, 0xfdf3e98f9c3e48d, 0x5100a4000ff63fb, 0x85d2938e49391674,
      0x7905e397625d7175, 0xb19d863958dc6325, 0x6829a066811a0067, 0x68c9a1e685da0c])))))))

/-- A part of `db8_115`. -/
def db8_115_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b1)
      (.leaf 0x81259fc63458c94540e993620d513128bb02c40b072b5c99524707c8)) (.leaf 0x1c8f595d621))
      (.fork (.leaf 0x14d52654963) (.leaf 0x18fc63a18d462d98a25d114c4042009a))) (.fork (.fork
      (.leaf 0x7c5df11) (.leaf 0x178c593100c36309c7)) (.fork (.leaf 0x77a4dab) (.leaf
      (words [0x503130c4a27c8883, 0xd0073a8cda43594d, 0x4c93f2453513f40b, 0x46889a0968019e55,
      0xca47289a3568c9a2, 0xca19c817a05872c9, 0x22f286]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x450d13f) (.leaf 0xc06)) (.leaf 0x206b68ada03)) (.fork (.leaf 0xd112f44ba9)
      (.leaf 0x22f48bc9a2f6859a1463c51524048b11))) (.fork (.fork (.leaf 0xfff21fc7fd)
      (.leaf 0x1650591963c39bcaac)) (.fork (.leaf 0x207b40ecfff) (.leaf 0x6cf98c2625cd47)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0x351cc54))
      (.leaf 0x1cb763e58a1)) (.fork (.leaf 0xd872c1ca67) (.leaf 0x594164639bcaac))) (.fork (.fork
      (.leaf 0x18db) (.leaf 0x17625d610fa2fdc83a)) (.fork (.leaf 0x86a4eeb)
      (.leaf 0x1b546d41b47635d8c7404d00c3658c072c4c896)))) (.fork (.fork (.fork
      (.leaf 0x18e063798dc63698d8) (.leaf 0x219d7285c85)) (.fork (.leaf 0xef136c4cf3) (.leaf
      (words [0xfe27f099a2660890, 0x8d7c3558c572ce49, 0x4550083be8d9035f, 0x6ced8fa454113d4,
      0x8be60707241b7])))) (.fork (.fork (.leaf 0x1a2322ac84f) (.leaf 0xefe3bd0e47)) (.fork
      (.leaf 0x86b5147) (.leaf 0x21918171b3b68198c6459d0164040915)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b94ae1) (.leaf 0x7215b47401c85f)) (.leaf 0x1a3163c588d)) (.fork
      (.leaf 0x1a052724991) (.leaf 0x19d44450fd43a50ad7))) (.fork (.fork (.leaf 0x1249)
      (.leaf 0x67818a04480fe03a80ae5)) (.fork (.leaf 0x188b3a2ce81) (.leaf 0x633514c4030d47))))
      (.fork (.fork (.fork (.fork (.leaf 0x1660597965c5969658) (.leaf 0x1c8771fd9fc4031006))
      (.leaf 0x20496d35b3b)) (.fork (.leaf 0x18bb3104c07) (.leaf 0x5d697585d59754))) (.fork (.fork
      (.leaf 0x533c84f) (.leaf 0x459115a3e1c944)) (.fork (.leaf 0x18bb450d103)
      (.leaf 0x20517295c9a6cfda0c6291157404d0103a649952510845))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3bacee7) (.leaf 0x1b3b)) (.leaf 0x1b3b67f59d7)) (.fork (.leaf 0x6264adb)
      (.leaf 0x8baa2e88b822de4059014))) (.fork (.fork (.leaf 0x947201c7cb) (.leaf 0xc3830b8ba7))
      (.fork (.leaf 0x18bf3ffcfc3) (.leaf 0x8b7a19e818205e81619ff637115c)))) (.fork (.fork (.fork
      (.leaf 0x6cddb33) (.leaf 0x257586d61ab)) (.fork (.leaf 0x67c4d4d) (.leaf
      (words [0x89310c9bf244c87e, 0xffe3f80ea336c4d, 0xdf967259b113e403, 0x286ba1ac81c5c875,
      0x21b])))) (.fork (.fork (.leaf 0xb1d2774915) (.leaf 0x90fa4344574da0)) (.fork
      (.leaf 0x19ff53f54c9) (.leaf 0x205c8161a17459c99b))))))

/-- A part of `db8_115`. -/
def db8_115_118 : Bank ℕ :=
  .fork db8_115_116 db8_115_117

/-- A part of `db8_115`. -/
def db8_115_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x222c887) (.leaf 0x3540d4a33e8bb1))
      (.leaf 0x1a2959a560f)) (.fork (.leaf 0x1153274c947) (.leaf 0x45190063618c462c189c62218109)))
      (.fork (.fork (.leaf 0x772ddc9) (.leaf 0x5d016003f00e803500987)) (.fork (.leaf 0x1c85361cd65)
      (.leaf 0x18c23624d50)))) (.fork (.fork (.fork (.fork (.leaf 0x43cd0ed) (.leaf 0x124f))
      (.leaf 0x1dd9686d9eb)) (.fork (.leaf 0x20512c44afd) (.leaf 0x3540d46))) (.fork (.fork
      (.leaf 0x3654897) (.leaf 0xd923620d7e33c4a68)) (.fork (.leaf 0x1cb940e4fdf)
      (.leaf 0x628189e3594d47))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31e8c78)
      (.leaf 0x67fc099)) (.leaf 0x1c8f635589f)) (.fork (.leaf 0x21bb27ec9c9)
      (.leaf 0x19ea4430d4b263084c))) (.fork (.fork (.leaf 0x1753) (.leaf 0xae42b68a5f)) (.fork
      (.leaf 0x1cb73becea3) (.leaf 0x8124b092bf49c9)))) (.fork (.fork (.fork (.leaf 0x630d8bf)
      (.leaf 0x2053723dc7d)) (.fork (.leaf 0x722cc4d)
      (.leaf 0x19f267a110a36a0d9e3650d803588d583534d44262884a))) (.fork (.fork
      (.leaf 0x1a01220c84f) (.leaf 0x95d243440bc9f4)) (.fork (.leaf 0x205d457513f)
      (.leaf 0x635c987)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b)
      (.leaf 0x6831a0663458c93658d943620d463510c482c4cb0827209bf2220107)) (.leaf 0x20795ee577d))
      (.fork (.leaf 0x18f127c4983) (.leaf 0x58d0ff43ad09b3))) (.fork (.fork (.leaf 0x8bce2ef)
      (.leaf 0x5d3974443e8ab9)) (.fork (.leaf 0x4a5ce53)
      (.leaf 0x19df62fd8a4628988d4509140440cffd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x153e54f153a54e1536) (.leaf 0x1c8767f18c74031006)) (.leaf 0x257f68fda2b)) (.fork
      (.leaf 0x13d13144bd9) (.leaf 0x53414ce53294c8))) (.fork (.fork (.leaf 0x4f54897)
      (.leaf 0x22fe86fa07e3bfc9fe)) (.fork (.leaf 0x150f454d0e3) (.leaf 0x62fcd7f30fc845)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a6ce95) (.leaf 0x1c85)) (.leaf 0x22f563b58d1))
      (.fork (.leaf 0x15052c24aa3) (.leaf 0x207844f4d7c30f0afc))) (.fork (.fork (.leaf 0x869c109)
      (.leaf 0x1ca06d81160316c8a0)) (.fork (.leaf 0x1507401cfa3)
      (.leaf 0x18fa63c18b3625d1033008845)))) (.fork (.fork (.fork (.leaf 0x687da1d)
      (.leaf 0x2193814e049)) (.fork (.leaf 0x18c93624d43) (.leaf
      (words [0x4b3028b092b7899e, 0x90003f84fcd3540d, 0x3191424501008400, 0xa6819a00677d9d86,
      0xc9a721dc7f68c9a0, 0x1])))) (.fork (.fork (.leaf 0x257522d48ab)
      (.leaf 0x21be86d11473630c4c)) (.fork (.leaf 0x1b494f15395) (.leaf
      (words [0x4a2b6c9942628894, 0xffe3a6cd60351cc, 0xe11161450900a402, 0x8628961858494c44,
      0x8f163a18d463318c, 0x20616d75a1063e5])))))))

/-- A part of `db8_115`. -/
def db8_115_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264498b)
      (.leaf 0x723db74634588c53194c23bd4d65351cc4a041c09a)) (.leaf 0x18c15e0d745)) (.fork
      (.leaf 0x588c9a5) (.leaf 0x1cb27279c8a7201c6c62896224988098))) (.fork (.fork
      (.leaf 0x81d6073) (.leaf 0x17bc59f103c3bf09fb)) (.fork (.leaf 0x21913644d87)
      (.leaf 0x19e467799dc351cade)))) (.fork (.fork (.fork (.fork (.leaf 0x457515b) (.leaf 0x18b7))
      (.leaf 0x21ad68bda09)) (.fork (.leaf 0xef131c4bb3) (.leaf 0x68bceef36bcd50))) (.fork (.fork
      (.leaf 0x493c84f) (.leaf 0x1a1068199fc3a3498a)) (.fork (.leaf 0x21bb40ed009)
      (.leaf 0x5e216484020d88))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3630d8a3620d86)
      (.leaf 0x2191685d9d563191464018c4d2218845)) (.leaf 0x206163658c1)) (.fork (.leaf 0x3a64adb)
      (.leaf 0x22ee86b8ef52cb89ee))) (.fork (.fork (.leaf 0x1b31) (.leaf 0x67919da3034850)) (.fork
      (.leaf 0x10cf3e3cf85) (.leaf 0x63498c862f8982)))) (.fork (.fork (.fork (.leaf 0x63f58fb)
      (.leaf 0x21b172c5c89)) (.fork (.leaf 0x1007361ccfb) (.leaf 0x11013f34e3d))) (.fork (.fork
      (.leaf 0x1c9d2274861) (.leaf 0x18f863b91013500c00)) (.fork (.leaf 0x8bdd157) (.leaf
      (words [0xe026809872454888, 0xcd543518c4d2c94a, 0x34ee03b78d94360, 0x84aa116745350134,
      0x8e863258a462893e, 0x41a0067899dc6769, 0x6d51b3b6879a1768, 0xa57251c8e6da1b56,
      0x8b81c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f68bd8)
      (.leaf 0x206963710093ff4c42222c845)) (.leaf 0x1b456335897)) (.fork (.leaf 0x1b53274c997)
      (.leaf 0x68b902e3bb8b2f))) (.fork (.fork (.leaf 0x4eec09b) (.leaf 0x1a1263491524048b11))
      (.fork (.leaf 0x6d34e99) (.leaf
      (words [0x402c1cae026947d2, 0xd603558d543540c, 0x4cefc3a94d88360, 0xd67fd9df629113d4,
      0x86ee1b07295a0]))))) (.fork (.fork (.fork (.fork (.leaf 0x5e0577d)
      (.leaf 0x1c8767f18c8404100d3ff4108)) (.leaf 0x20716dc5b3f)) (.fork (.leaf 0x19ff30fcc0d)
      (.leaf 0x67e19f667c99f0))) (.fork (.fork (.leaf 0x548c8ab) (.leaf 0x1b666d70fd52b58996))
      (.fork (.leaf 0x1a09452510d) (.leaf 0x86e1b3f68218c844f5010266898a2600882))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3f58fd4) (.leaf 0xe4f)) (.leaf 0x1b6d68bd9d7)) (.fork
      (.leaf 0x683cb11) (.leaf 0xc563130c42))) (.fork (.fork (.leaf 0xb07221c7d3)
      (.leaf 0x7c21dc84520d872720888)) (.fork (.leaf 0x1a094024fcd) (.leaf
      (words [0x402b6c9a4223088a, 0xffe3f54d513130c, 0x3598c8403100a402, 0xc6d29b446cf99df6,
      0x1c917215b4]))))) (.fork (.fork (.fork (.leaf 0x1b6a6da1b666d91b62)
      (.leaf 0x3ea0f9e3e507fb)) (.fork (.leaf 0x6c9cd57)
      (.leaf 0x1a30630903a40bcef53624d7c3540c4a))) (.fork (.fork (.leaf 0x358c9a5)
      (.leaf 0xdaa3658d8c3590d50)) (.fork (.leaf 0x1b4954154d5) (.leaf 0x53050e33f0cfa3))))))

/-- A part of `db8_115`. -/
def db8_115_121 : Bank ℕ :=
  .fork db8_115_119 db8_115_120

/-- A part of `db8_115`. -/
def db8_115_122 : Bank ℕ :=
  .fork db8_115_118 db8_115_121

/-- A part of `db8_115`. -/
def db8_115_123 : Bank ℕ :=
  .fork db8_115_115 db8_115_122

/-- A part of `db8_115`. -/
def db8_115_124 : Bank ℕ :=
  .fork db8_115_108 db8_115_123

/-- A part of `db8_115`. -/
def db8_115_125 : Bank ℕ :=
  .fork db8_115_93 db8_115_124

/-- A part of `db8_115`. -/
def db8_115_126 : Bank ℕ :=
  .fork db8_115_62 db8_115_125

/-- The clauses of the refutation of the board 8_115. -/
def db8_115 : Bank ℕ :=
  db8_115_126

end RACatalog.S4N0.RA2997
