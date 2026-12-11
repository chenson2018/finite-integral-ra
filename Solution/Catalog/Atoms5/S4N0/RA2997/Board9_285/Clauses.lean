/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 9_285 of $2997_{3013}$

The board of the chart 285 of the far graphs on 9 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db9_285.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 9_285. -/
def board9_285 : Board :=
  ⟨34,
    (words [0x842108410842101, 0x8611044110441421, 0x820a08220882208, 0x7bd6b5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef5ad6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bd6b, 0x111088f7bdef7bde, 0xdef5ad6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bd6b5ad6b, 0xf7bdef7bdef7bde,
        0xc841906306d6b5ad, 0xbdef18def7bc8418, 0x5ad6b43def78c631, 0x47bc8320c831826b,
        0xe31bde318def7bc8, 0xc131ad6b5ad031bd, 0xbc847bdef1908418, 0x43de318c631bdef7,
        0x418c6098c8b5ad6b, 0xef7bc847bdef18c8, 0xd6b5ad0318c6f7bd, 0x8def1906304c641a,
        0x1bdef790847bdef1, 0x320c8b5ad6b43de3, 0xef18def18c831826, 0xd031bdef7908f7bd,
        0x8c1318c8422d6b5a, 0x7bdef7bc6318c631, 0xb5ad6b43def7908f, 0xef7bc6098c8420c6,
        0x8f7bde318c6318d, 0x90641ad6b5ad0f79, 0x18def18def04c641, 0xf0908f7bde31bdef,
        0xef18de37bc8f7bde, 0xfffffffffffff983, 0x3def7bc4ffffffff, 0xffe137bc6378def2,
        0xffffffffffffffff, 0x6f791ef7bdef0bff, 0xfffffe60ffe6f1bc, 0xbc4fffffffffffff,
        0x9bc6f1bde47bdef7, 0xfffffffffff84dff, 0xef7bdef0bfffffff, 0x3fffffe318def23d,
        0xffffffffffffff98, 0x7bc8f7bdef7bc4ff, 0xfffe137fffff8c63, 0xef0bffffffffffff,
        0xe637bde47bc6f7bd, 0xffffffe60fffffff, 0x1bdef7bc4fffffff, 0xffffff98def791ef,
        0xffffffffffff84df, 0xc8f78def7bdef0bf, 0x83ffffffffffe37b, 0x7bc6ffffffffff31,
        0xff8def23de37bdef, 0xfffcc137ffffffff, 0xdef7bdef13ffffff, 0xfffffffe37bc8f78,
        0xfffffffff098dfff, 0x47bc6f1bdef7bc2f, 0xffffffffffff9bde, 0xdef13fffffff307f,
        0xfe6f791ef1bc6f7b, 0xfc26ffffffffffff, 0x31bdef7bc2ffffff, 0xffffffffbc8f7bc6,
        0xffffcc1fffffffff, 0x3def18c6f7bdef13, 0xfffffffffffffef2, 0xf7bc2fffff09bfff,
        0xfff91ef18c6f7bde, 0xffffffffffffffff, 0xbdef7bdef13ff307, 0xffffffffe47bc631,
        0xffc26fffffffffff, 0xe378de37bdef7bc2, 0xfffffffffffffa3d, 0xbdef10c1ffffffff,
        0xffe8f78de378def7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x6680000000000, 0x0, 0x0, 0x65400000, 0x0, 0x0, 0x60e, 0x0, 0x60604000000000,
        0x0, 0x0, 0xe00820000, 0x0, 0x1400000000000000, 0xc004, 0x0, 0xc00007000000000, 0x0, 0x0,
        0xc000070000, 0x0, 0x2a00000000000000, 0xc0000])⟩

/-- A part of `db9_285`. -/
def db9_285_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x89ca27089b226a))
      (.leaf 0x20ef441d0e3)) (.fork (.fork (.leaf 0x37bc9f5)
      (.leaf 0x6a15a5b4ecd3593ee8d1232e0a10)) (.leaf 0x27bb9456505))) (.fork (.fork (.fork
      (.leaf 0x1a846a09a8069f9a7c) (.leaf 0x9462512843965758ed4fd53a4b38298ca4b274c9ab))
      (.leaf 0x211154754e1)) (.fork (.leaf 0x1a3b33cccb7) (.leaf 0x1a6069590b328308b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ef4fb9) (.leaf 0x1f9d534d3ab3974de527449ab21f00f3))
      (.leaf 0x163b4e55341)) (.fork (.fork (.leaf 0x14f52ea4b3b) (.leaf 0x1646))
      (.leaf 0x1be26a392964508bef))) (.fork (.fork (.fork (.leaf 0x27bf)
      (.leaf 0x162953813824e0133c47a50da4361077274c0f3)) (.leaf 0x1a495e8575b)) (.fork
      (.leaf 0x8924e5d) (.leaf 0x1ce24e5924233dc8f6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ec8bb0) (.leaf 0x1912644190c)) (.leaf 0x17a149451f7)) (.fork (.fork
      (.leaf 0x1e4f298ca31) (.leaf 0x161052f0cc4)) (.leaf 0x11fa47c11d241d09d1))) (.fork (.fork
      (.fork (.leaf 0x14d5) (.leaf 0x2248890a23b839565653f54e94418cf433c8ce2))
      (.leaf 0x1f91591d62b)) (.fork (.leaf 0x47acdef) (.leaf 0x193464a934f3d48caa)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f593d44f493d0) (.leaf 0x20e57e0563b53d4e532ea4b3a2ce0afc))
      (.leaf 0x1a29534d4af)) (.fork (.leaf 0x22632f3cb9d) (.leaf 0x227c84a1fd44a30e8d))) (.fork
      (.fork (.fork (.leaf 0x593c909) (.leaf 0x164958e94f54cf51062d0c8ef)) (.leaf 0x223d7e55f8b))
      (.fork (.leaf 0x27c33f6cfc7) (.leaf 0x44b9124)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27a89e827989e4) (.leaf 0x59a95113f18fc2)) (.leaf 0x9f0512f)) (.fork (.fork
      (.leaf 0x14e929249e5) (.leaf 0x20f158c14f553a0f89)) (.leaf 0x58c94de4388f8e33988eb))) (.fork
      (.fork (.fork (.leaf 0x83c60ef) (.leaf 0x1643534cb982d24afe)) (.leaf 0x18b958455fd)) (.fork
      (.leaf 0x20e533ecceb) (.leaf 0x211884392393398b92)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47dd1f1) (.leaf 0x8395f9d397cde533c8b3f274c8fb21f484d21000f3))
      (.leaf 0x22434ea539b)) (.fork (.leaf 0x68ccb99) (.leaf 0x23e08ee239085f))) (.fork (.fork
      (.fork (.leaf 0x11d5222487f) (.leaf 0x1631490d1e7394cdec33ecb9c2e60a5629509f1))
      (.leaf 0x25216a05a4f)) (.fork (.leaf 0x16313e44f3f) (.leaf 0x54410892ce09e4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x379cde1) (.leaf 0x4f593cc)) (.leaf 0x148f4ced331))
      (.fork (.fork (.leaf 0xdd92cc4b09) (.leaf 0x163b3400946)) (.leaf 0x13644d691d44200b31)))
      (.fork (.fork (.fork (.leaf 0x1bdf)
      (.leaf 0x7ed1629535d4914cc11e247811dc338cb442d08b3a27a89e8274c9a9)) (.leaf 0x223b591d63d))
      (.fork (.leaf 0x164b394cdf1) (.leaf 0x546092b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1642590163e58f163a)
      (.leaf 0x947a28078e1e3258f54e9524539b4cc4f9f3df8de533c0c8d2bf49d326ac941))
      (.leaf 0x1f9153dd4d7)) (.fork (.leaf 0x4e44ceb) (.leaf 0x83c20e64e28f912e488ea))) (.fork
      (.fork (.fork (.leaf 0x2287252c8fb) (.leaf 0x8f0d6793410b382a2ca59)) (.leaf 0x250d843e0ef))
      (.fork (.leaf 0x16514405093) (.leaf 0x53e14f653d14f0))))))

/-- A part of `db9_285`. -/
def db9_285_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f5) (.leaf 0x53f94f44cc8b3a))
      (.leaf 0x226544850ef)) (.fork (.fork (.leaf 0x1207283c9d3) (.leaf 0x14e92d14b38))
      (.leaf 0x4cf13324200889))) (.fork (.fork (.fork (.leaf 0x1e3a78e1e3678d1e32) (.leaf
      (words [0x54279c9ab23e80f3, 0x8e552e88b382974a, 0x34d39a4cc124c3e7, 0xe53e54f453914e25,
      0x88f164958d94f]))) (.leaf 0x23c3549d4f5)) (.fork (.leaf 0x791cd0b) (.leaf 0x27ce99e9141))))
      (.fork (.fork (.fork (.fork (.leaf 0x43a50e3) (.leaf 0x124148b49d1)) (.leaf 0x1f894e55381))
      (.fork (.fork (.leaf 0x16392e64b49) (.leaf 0x14fc)) (.leaf 0x7881ccc4e0122c338c8e0))) (.fork
      (.fork (.fork (.leaf 0x33848e5) (.leaf 0x15112d140f3)) (.leaf 0x2a7364b591f)) (.fork
      (.leaf 0x12433e6cf23) (.leaf 0x8469fc63a0ca86))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x338ccdf) (.leaf 0x139f494124e474c887)) (.leaf 0x223b492d241)) (.fork (.fork
      (.leaf 0x23c72a2ca59) (.leaf 0x1f892924a41)) (.leaf 0x63b979a4e790f63938a55))) (.fork (.fork
      (.fork (.leaf 0x17a3) (.leaf
      (words [0x4927d49bd26a48fb, 0xccf633c0c6729eca, 0x34d2433f38f9f394, 0xe59f167658f56335,
      0x891610]))) (.leaf 0x20ef5945631)) (.fork (.leaf 0x14f93954de7)
      (.leaf 0x252a94813ab3418a5e)))) (.fork (.fork (.fork (.fork (.leaf 0x53e54f5) (.leaf
      (words [0xd326ac8f8212c843, 0x4ba62bf49ea27a09, 0x7810f7394cdf1340, 0xe53b14dd535d1e24,
      0x7e89f9153d54e]))) (.leaf 0x1cf153e54c7)) (.fork (.leaf 0xf9133a4c67)
      (.leaf 0x150253e13363cd4b3e))) (.fork (.fork (.fork (.leaf 0x1f9123fc8e7)
      (.leaf 0x844523933b0ce62e60b92)) (.leaf 0x25217f45f9f)) (.fork (.leaf 0x139f43dd07f)
      (.leaf 0x946a5103974d0a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a2ca85)
      (.leaf 0x58194b232e88be)) (.leaf 0x14fd49551dd)) (.fork (.fork (.leaf 0x167f2a2c9f5)
      (.leaf 0x1d324a48946)) (.leaf 0x16665448fc2346891f))) (.fork (.fork (.fork (.leaf 0x8f1e3c1)
      (.leaf 0x54094dd43d8e533794d0433f0cfa)) (.leaf 0x1be35a4d611)) (.fork (.leaf 0x224b342ccf7)
      (.leaf 0xbee2f90b2f2bf89a0)))) (.fork (.fork (.fork (.fork (.leaf 0x4cdd333)
      (.leaf 0x163b53d524d479ce532ea49f1267c0f3)) (.leaf 0x16355385491)) (.fork
      (.leaf 0x1fd52fa4b8f) (.leaf 0x17965e3178247d8df7))) (.fork (.fork (.fork (.leaf 0x53748f1)
      (.leaf 0x592563a4cf10f73794b38)) (.leaf 0x23a97415cf1)) (.fork (.leaf 0x1fbd3f34f87)
      (.leaf 0x23c04944e4e33e8ba6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94)
      (.leaf
      (words [0x382c1c8f623ac0f3, 0xcf9333d0cf22e4cb, 0xcc90f643bd0e23e7, 0x58e94e9534d33c4,
      0x88f164]))) (.leaf 0x14f54e85333)) (.fork (.fork (.leaf 0x148f2d0cb39) (.leaf 0xbe2))
      (.leaf 0x1b9068f10f03e70b9d))) (.fork (.fork (.fork (.leaf 0x83cc0f5)
      (.leaf 0x53acde52ce00f3)) (.leaf 0x23c159e5647)) (.fork (.leaf 0x7e5ce53)
      (.leaf 0x160247a10943d00b43)))) (.fork (.fork (.fork (.fork (.leaf 0x5ea57a5)
      (.leaf 0x590d4d34e41331)) (.leaf 0x1fdb54ed4d7)) (.fork (.leaf 0x160132d4c97)
      (.leaf 0x25288f50fe92fb0944))) (.fork (.fork (.fork (.leaf 0xbb3297c9a1)
      (.leaf 0x2243847da6c44188e5)) (.leaf 0x250b8996243)) (.fork (.leaf 0x1f9143dd0dd)
      (.leaf 0x6921a466911a40))))))

/-- A part of `db9_285`. -/
def db9_285_2 : Bank ℕ :=
  .fork db9_285_0 db9_285_1

/-- A part of `db9_285`. -/
def db9_285_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c5) (.leaf 0xa9d2a72a9c2a6e))
      (.leaf 0x223b43dd0ed)) (.fork (.fork (.leaf 0xf9b292c9bf) (.leaf 0x22645358b38))
      (.leaf 0x2d08b382bf084d))) (.fork (.fork (.fork (.leaf 0x1bce6f31bca6f21bc6)
      (.leaf 0x89de23d843a0dd58ed4f95384fce3e70ce83398b9e2e50a4b274c9a8267c843))
      (.leaf 0x224353f54ed)) (.fork (.leaf 0x7394cf7) (.leaf 0x225c89490ef2e808f8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4251092) (.leaf 0x10f243a10de)) (.leaf 0x1a394e55359)) (.fork (.fork
      (.leaf 0x5824b49) (.leaf 0x10d0)) (.leaf 0x14cc53093324778c8d))) (.fork (.fork (.fork
      (.leaf 0xa5f242c843) (.leaf 0x1f95479cb38274c0f3)) (.leaf 0x1b9763bd8b3)) (.fork
      (.leaf 0x108b3cdcf19) (.leaf 0x163a58c0def))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3238c8c) (.leaf 0x54f953c54c51ec47a8fe93f7cf7d3cfcc8d)) (.leaf 0x1f9d495522d))
      (.fork (.fork (.leaf 0x20ef297ca3f) (.leaf 0x5a416864cdc9f2)) (.leaf 0x18d05df13804360a35)))
      (.fork (.fork (.fork (.leaf 0x1627) (.leaf 0x88ed4f55370e533794b38274c0f3))
      (.leaf 0x20dd590d631)) (.fork (.leaf 0x5364de5) (.leaf 0x7f69fd04e1cf863378a36)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52ed4b9) (.leaf
      (words [0x5527d09f2274499f, 0x8f9e379cd0633f0a, 0x95925447790f643c, 0xe58b14f953d14ea4,
      0xfa07e61f967e0562, 0x8395]))) (.leaf 0x1b7f534d4b9)) (.fork (.leaf 0x251f2f8cbb1)
      (.leaf 0xe5c3948dbb))) (.fork (.fork (.fork (.leaf 0x1a8f252c8bf)
      (.leaf 0x83a564958cd24d47b11ea)) (.leaf 0x23c17f2df91)) (.fork (.leaf 0x124b43dd075)
      (.leaf 0x25203418a5e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28dca35)
      (.leaf 0x4da135e)) (.leaf 0x13a149351d5)) (.fork (.fork (.leaf 0x161128749f5)
      (.leaf 0x14ca4cc11dc)) (.leaf 0x164853d10f833f0901))) (.fork (.fork (.fork
      (.leaf 0x225e897225a8962256) (.leaf 0x225c43bcba02e78a4a23e08f6)) (.leaf 0x1a4d5945601))
      (.fork (.leaf 0x21013454ced) (.leaf 0x945a50c4954e5a3418bb2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x496d255) (.leaf 0x224383aa0e47e59f9053d4de534040f3)) (.leaf 0xa4653c7)) (.fork
      (.leaf 0x1d252f8cb7b) (.leaf 0x43c90e84378dc5))) (.fork (.fork (.fork (.leaf 0x1383238c889)
      (.leaf 0x164958e933c2ce09d3)) (.leaf 0x22716f35b93)) (.fork (.leaf 0x1d253f7cf77)
      (.leaf 0x24f8441cbb2297890a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3954e51)
      (.leaf 0x160b424cf3f)) (.leaf 0x14db4e1d337)) (.fork (.fork (.leaf 0x4784b3f)
      (.leaf 0x1a6028308b8)) (.leaf 0x1b7c68a10dc3e20b89))) (.fork (.fork (.fork (.leaf 0x1e51)
      (.leaf 0x590d63553f94d343d8de52ce00f3)) (.leaf 0x226d59f563b)) (.fork (.leaf 0x19353a54dff)
      (.leaf 0x5e4939643b8a49)))) (.fork (.fork (.fork (.fork (.leaf 0x16885a196845a09680)
      (.leaf 0x224588f533743d9080394cde534289d326a099f21000f3)) (.leaf 0x1fbd547d4d3)) (.fork
      (.leaf 0x14dd33b4c8d) (.leaf 0x250e8ee93ca3f2c92a))) (.fork (.fork (.fork
      (.leaf 0x2a752504937) (.leaf 0x224583bd651593133c37c4b45)) (.leaf 0x252984b60f1)) (.fork
      (.leaf 0x1cfb441d0cb) (.leaf 0x59d167259c166e))))))

/-- A part of `db9_285`. -/
def db9_285_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493d) (.leaf 0xb422ce0afc))
      (.leaf 0x23d144e50fd)) (.fork (.fork (.leaf 0x4d9ca1d) (.leaf 0xcfd)) (.leaf 0x160852d08c7)))
      (.fork (.fork (.fork (.leaf 0x7e7df9d) (.leaf 0x2262843963d4904de533c0b9c))
      (.leaf 0x252954e54fd)) (.fork (.leaf 0x1f9133f4ce3) (.leaf 0x152a54811df3798b3e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4491122448111e) (.leaf 0x163a27449a821f484d210c0f3))
      (.leaf 0x20e94e8538d)) (.fork (.leaf 0x166f2f3cb43) (.leaf 0x1e6874513c8348c928))) (.fork
      (.fork (.fork (.leaf 0x3e4c8f1) (.leaf 0x20f3)) (.leaf 0x1fd36a0da2b)) (.fork
      (.leaf 0x14913d04f37) (.leaf 0x223c4e58f9b2e788f6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3450d123440d0e) (.leaf 0x5f8153152714964a251e344d0f213a30d3932b49a9))
      (.leaf 0x250749bd25b)) (.fork (.fork (.leaf 0xce72e4cafd) (.leaf 0x1fd47f41387))
      (.leaf 0x19365f8913e3a58a99))) (.fork (.fork (.fork (.leaf 0x1a37)
      (.leaf 0x223b53d54e9534ce533794b38)) (.leaf 0x211959f5631)) (.fork (.leaf 0x58b4df1)
      (.leaf 0x53310d03df08d7)))) (.fork (.fork (.fork (.fork (.leaf 0x54f5539) (.leaf
      (words [0xab2314889212c840, 0x8e20341cba7274c9, 0x85133b43dce5338a, 0x96839752595561c5,
      0x239b73c5a4]))) (.leaf 0x1e8554e54cb)) (.fork (.leaf 0x10db337cc71)
      (.leaf 0x1ba26e613643d9c8c4))) (.fork (.fork (.fork (.leaf 0x20e523fc8f1)
      (.leaf 0x20ef7e5163b2ce0a59)) (.leaf 0x23b984460e9)) (.fork (.leaf 0x14eb43bd08b)
      (.leaf 0x17e244f8e96)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2de8b782dd8b74)
      (.leaf 0x1a5842cca0e28308bf)) (.leaf 0x163548e51e9)) (.fork (.fork (.leaf 0x63f4a63)
      (.leaf 0x59456494cf133a2fa49f124f493a)) (.leaf 0x5a1953244d893d))) (.fork (.fork (.fork
      (.leaf 0x949651f) (.leaf 0x892d0f7394cde5)) (.leaf 0x1e3f591d61f)) (.fork
      (.leaf 0x251534b4d05) (.leaf 0x54e152e4cc4f3432309e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e1d383) (.leaf 0x58e90f7394cde5341887c2134843)) (.leaf 0x1789538549b)) (.fork
      (.leaf 0x20f32eccb95) (.leaf 0x225c8421fb449b0e6f))) (.fork (.fork (.fork (.leaf 0x58148bf)
      (.leaf 0x1f90592563a4418b432a048ef)) (.leaf 0x252d7a25e4d)) (.fork (.leaf 0x211f3f6cf95)
      (.leaf 0x64b13513d50cac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3df4f7b)
      (.leaf 0x14dd4e513804cc907f41d4dd9)) (.leaf 0x16294e0533b)) (.fork (.fork
      (.leaf 0x14d72e2cb3b) (.leaf 0xde5)) (.leaf 0x1ba6694925a4418bb3))) (.fork (.fork (.fork
      (.leaf 0x2275) (.leaf
      (words [0xe627409aa26848e7, 0xca5928309f527c89, 0x8013874cf4cfc2e3, 0x2594564b58ad6045,
      0xfd47f31f9d7e55a5, 0x23d08f21]))) (.leaf 0x25215a1d64f)) (.fork (.leaf 0x83b4e53)
      (.leaf 0x6ef911e3f28bcf)))) (.fork (.fork (.fork (.fork (.leaf 0x1a166851a126841a0e)
      (.leaf 0x53f94fc441d0f6)) (.leaf 0x20ef53fd4df)) (.fork (.leaf 0x167934b4c97)
      (.leaf 0x126a4981075274887e))) (.fork (.fork (.fork (.leaf 0xcf129249a9)
      (.leaf 0x58ecba02e78b45)) (.leaf 0x251f89de245)) (.fork (.leaf 0x1fd944f50d9)
      (.leaf 0x78e9e3878d1e32))))))

/-- A part of `db9_285`. -/
def db9_285_5 : Bank ℕ :=
  .fork db9_285_3 db9_285_4

/-- A part of `db9_285`. -/
def db9_285_6 : Bank ℕ :=
  .fork db9_285_2 db9_285_5

/-- A part of `db9_285`. -/
def db9_285_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae)
      (.leaf 0x93f24fa93e24f6)) (.leaf 0x20ef44150e9)) (.fork (.fork (.leaf 0xf2127449bd)
      (.leaf 0x5384b992d14b38)) (.leaf 0x9f027989be26a8841))) (.fork (.fork (.fork
      (.leaf 0x1b886e19b846e09b80)
      (.leaf 0x1648547951853e54f453853314934e5333e8c8f2e38b8c28d49f1212c843))
      (.leaf 0x211954954df)) (.fork (.leaf 0x1b9733eccbf) (.leaf 0x7979e544354b8028b08d8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f6cfd7) (.leaf
      (words [0x9f23fc8ea21840f3, 0xa5527d09f226ac9, 0xe191e33e54dd92e5, 0x453894dc4e7938c4,
      0x64a58ed63858d95f, 0xa5f91595164e5931, 0x8e660f083]))) (.leaf 0x16714f2533d)) (.fork (.fork
      (.leaf 0x15312f94b3b) (.leaf 0x133c)) (.leaf 0xf803dd8c65))) (.fork (.fork (.fork
      (.leaf 0x9d321fc843) (.leaf 0x223b7e55f89394ca49)) (.leaf 0x1f995e85783)) (.fork
      (.leaf 0x23d13a44e55) (.leaf 0x74793d234b4932))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fa4be5) (.leaf 0x523d0893264c8d)) (.leaf 0x1e414935225)) (.fork (.fork
      (.leaf 0x1f9f297ca37) (.leaf 0x54f153253089eb)) (.leaf 0x57e15ee4cf109437b09ef))) (.fork
      (.fork (.fork (.leaf 0x1523) (.leaf 0x3794b3826a00f3)) (.leaf 0x1fb5598d629)) (.fork
      (.leaf 0x4a2ce91) (.leaf 0x1e8a7a013773e00a30)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52954a3) (.leaf 0x890223e8395fa058ed4f4535d24d48b50f62bf0a5829589d326a48e0))
      (.leaf 0x1a4753dd4b3)) (.fork (.leaf 0x239b2eccba9) (.leaf 0x3410cfa3194afc))) (.fork (.fork
      (.fork (.leaf 0x18ef23fc8af) (.leaf 0x83bdfa07e59f90594564958b962c53e14d743c907e33d8b43))
      (.leaf 0x23a97e95f91)) (.fork (.leaf 0x11fd42a5077) (.leaf 0x39c8e68)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2848a102838a0c) (.leaf 0x2d0cafe))
      (.leaf 0x1377488d1d3)) (.fork (.fork (.leaf 0x15272a1c9e7)
      (.leaf 0x1f967e4164958ad4f8437cd00)) (.leaf 0x59014ec43c0f9c33d08f7))) (.fork (.fork (.fork
      (.leaf 0x846e119) (.leaf 0x163d53a4cf1)) (.leaf 0x19395a455fd)) (.fork (.leaf 0x20f13414ce7)
      (.leaf 0x8f023b6492ce4e33e8ba6)))) (.fork (.fork (.fork (.fork (.leaf 0x48e1236)
      (.leaf 0x23cc8f222868a0153453ad3984e510fd4200e5327c893b)) (.leaf 0x23994ea539f)) (.fork
      (.leaf 0x6e2cb9d) (.leaf 0x33d8cec3388c5b))) (.fork (.fork (.fork (.leaf 0x124b23fc87d)
      (.leaf 0x592563d58c51e737b0de72ce09f427c89d3)) (.leaf 0x1f916e65b7f)) (.fork
      (.leaf 0x1a633f0cf5f) (.leaf 0x79690d3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c4def) (.leaf 0x2a10a7a26a099e)) (.leaf 0x14d34e05333)) (.fork (.fork
      (.leaf 0x3e74ba3) (.leaf 0x93b)) (.leaf 0x583160247a10943d00b43))) (.fork (.fork (.fork
      (.leaf 0x1d13) (.leaf 0x595963453f94d34cc10f737940f3)) (.leaf 0x2245594563d)) (.fork
      (.leaf 0x1657397cdf1) (.leaf 0x5a28949)))) (.fork (.fork (.fork (.fork (.leaf 0x595d651)
      (.leaf 0x4d9135a4751080)) (.leaf 0x1f9f540d4d3)) (.fork (.leaf 0x14d3337cc8d)
      (.leaf 0x891223a4e50f9f2e708f4))) (.fork (.fork (.fork (.leaf 0x23c92504901) (.leaf
      (words [0x42e88b452ce0a84, 0x112c43d8e5d37bcd, 0x9e1651593152a4f5, 0x68e6e243839dfc75,
      0x944a3c]))) (.leaf 0x251584660f1)) (.fork (.leaf 0x1a3b43bd0b3) (.leaf 0x58196045809600))))))

/-- A part of `db9_285`. -/
def db9_285_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4927) (.leaf 0x3468d102bf89aa))
      (.leaf 0x8e850fd)) (.fork (.fork (.leaf 0x124d29549d3) (.leaf 0xafd))
      (.leaf 0x58094ae42c8f5e32d88b9))) (.fork (.fork (.fork (.leaf 0x79f5e7b)
      (.leaf 0xde5274c9a821000f3)) (.leaf 0x250154454fd)) (.fork (.leaf 0x1f8933c4cdd)
      (.leaf 0x112e4491075)))) (.fork (.fork (.fork (.fork (.leaf 0x43ed0f7)
      (.leaf 0x59594fe47751d343d90753234bb121f484d)) (.leaf 0x1fcb4f5d387)) (.fork (.fork
      (.leaf 0x163b2e7cb47) (.leaf 0x1625)) (.leaf 0x1e3c73a0cff))) (.fork (.fork (.fork
      (.leaf 0x33dc8f9) (.leaf 0x14dd)) (.leaf 0x1f956915a27)) (.fork (.leaf 0x4e3cf95)
      (.leaf 0x69313583d7c8b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3400cfe33f0cfa)
      (.leaf 0x4cc91e94755077)) (.leaf 0x22814a45241)) (.fork (.fork (.leaf 0x25132a2ca61)
      (.leaf 0x1d335a4165158ed53c37bcbe927bc94b)) (.leaf 0x190e5ee93be39b8a71))) (.fork (.fork
      (.fork (.leaf 0x1915)
      (.leaf 0x88f610e73a163d53d53964cc5101394cde533e8cf22ce0a4b274c9a926848fb))
      (.leaf 0x210f59c5631)) (.fork (.leaf 0x153f3a6cde7) (.leaf 0x2a76a9b13d5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x152a54a15265491522) (.leaf 0x22457e4563253e11e643f0df13418d0434009ee))
      (.leaf 0x1e4153d54cd)) (.fork (.leaf 0xfeb350cc67) (.leaf 0x1652592133c3d04b44))) (.fork
      (.fork (.fork (.leaf 0x1fdd252c8e5) (.leaf 0x89b60ef7f1d63b54a94ff53e0b38))
      (.leaf 0x224583c60dd)) (.fork (.leaf 0x14cd434508b) (.leaf 0x2fc8be8)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cf8b3c2ce8b38)
      (.leaf 0x5a4168c54f153a4cf4de72fc0bee2d24b39)) (.leaf 0x15354a351e3)) (.fork (.fork
      (.leaf 0x5f54a91) (.leaf 0x14eb)) (.leaf 0x167e54a912e3f68933))) (.fork (.fork (.fork
      (.leaf 0x2506941250294024fe) (.leaf 0x892d4fe53f54e95374e5337949d326ac841))
      (.leaf 0x1cfd596d617)) (.fork (.leaf 0x23b3347cd01) (.leaf 0xe9a3a40dd9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4d6d359)
      (.leaf 0x53f14f553b94ec49351e84775081394c9ea27a09d326a899f21f4843)) (.leaf 0x16635445491))
      (.fork (.leaf 0x20e92ea4b95) (.leaf 0x88e20e47e40e53))) (.fork (.fork (.fork
      (.leaf 0x53c4901) (.leaf 0x169254f9142)) (.leaf 0x2a7174a5d1f)) (.fork (.leaf 0x83bcf91)
      (.leaf 0x54b1335))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d38f4c3d28f48)
      (.leaf 0x239988ee0e57e71f8158ed3903e2cdd933d8cf42e98a3527449ab267c8e0)) (.leaf 0x54b5337))
      (.fork (.fork (.leaf 0x14cb2dfcb39) (.leaf 0x14ff)) (.leaf 0x1b9c692125043f0ba7))) (.fork
      (.fork (.fork (.leaf 0x84840f5)
      (.leaf 0x22438439f9559f167658f14fe53d14dd47a11e643dce5d37c4a5f27d49a9))
      (.leaf 0x2507598d651)) (.fork (.leaf 0x7f34e91) (.leaf 0x1a3a49090ee3e68ba3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x63858dd) (.leaf 0x164353f14dd4e18b8e)) (.leaf 0x20eb53d54dd)) (.fork
      (.leaf 0x163d33c4c97) (.leaf 0xd1a3440c712bf89aa))) (.fork (.fork (.fork (.leaf 0xc9727bc9a9)
      (.leaf 0x211033a0b94)) (.leaf 0x251b89ae243)) (.fork (.leaf 0x1fa3441d0df)
      (.leaf 0x6f39bcc6f21bc6))))))

/-- A part of `db9_285`. -/
def db9_285_9 : Bank ℕ :=
  .fork db9_285_7 db9_285_8

/-- A part of `db9_285`. -/
def db9_285_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e5) (.leaf 0xbb32ea4b31))
      (.leaf 0x2243440d0f1)) (.fork (.fork (.leaf 0x448ca81) (.leaf 0x14e0535cb38))
      (.leaf 0x11ec478887d))) (.fork (.fork (.fork (.leaf 0x73c5cef)
      (.leaf 0x14eb3974de529749d326ac0f3)) (.leaf 0x227f54f54e9)) (.fork (.leaf 0x7494d39)
      (.leaf 0x94124fa4404a60)))) (.fork (.fork (.fork (.fork (.leaf 0x432d0c5) (.leaf
      (words [0xab23ec87c217c840, 0xcf9a394cde5292c9, 0x95950053d51dd474, 0x8890a23b83cdf9d5,
      0x224]))) (.leaf 0x1b934e6d369)) (.fork (.fork (.leaf 0x16312e5cb43) (.leaf 0x1cf1))
      (.leaf 0x161e585133a4798c99))) (.fork (.fork (.fork (.leaf 0xb9323ac84b)
      (.leaf 0x1f9559240f3)) (.leaf 0x1f9163c58d7)) (.fork (.leaf 0x11dd3cd4f21)
      (.leaf 0x20e47e40e53))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x32c4cab)
      (.leaf 0x3f08b492cfc9e4)) (.leaf 0x20e5492d239)) (.fork (.fork (.leaf 0x2243298ca49)
      (.leaf 0x23cd6e614b3524524c3cd8e913794be929649e7)) (.leaf 0x18dc5e2138c4390a41))) (.fork
      (.fork (.fork (.leaf 0x167b) (.leaf 0x14fd53d54e9534ce533794b38)) (.leaf 0x20eb5925631))
      (.fork (.leaf 0x53b4de5) (.leaf 0x23da8f4139f3400a58)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14da53614d653514d2)
      (.leaf 0x59254f9538539a4ccd25a496110343c907f3e78e553794afc29649d1267c0f3))
      (.leaf 0x1bad54254b9)) (.fork (.leaf 0xf1731bcc65) (.leaf 0x125449291d23c8487c))) (.fork
      (.fork (.fork (.leaf 0x1b9924048c5) (.leaf 0x20e72e4c8eb)) (.leaf 0x23cd7f45f95)) (.fork
      (.leaf 0x135142a5081) (.leaf 0x44190fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x298ca5d) (.leaf 0x949)) (.leaf 0x14d748bd1df)) (.fork (.fork (.leaf 0x163d29249ef)
      (.leaf 0x8a014e84ced0f6)) (.leaf 0x165a5418fb63438913))) (.fork (.fork (.fork
      (.leaf 0x8e6a398) (.leaf 0x8f5624583c5ba169114fd537524c48b4e533794cfa2d08a8b27949ab))
      (.leaf 0x1b8d58f560b)) (.fork (.leaf 0x2243342ccf1) (.leaf 0x2a76a489295)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a35289) (.leaf 0x58ed4f543dce532ea4afe23fc0f3))
      (.leaf 0x1617530d491)) (.fork (.leaf 0x1f912e9cb8f) (.leaf 0x53a14de53511dc379c9e4))) (.fork
      (.fork (.fork (.leaf 0x52c48bf) (.leaf 0x592563949051023974de52ce09d1))
      (.leaf 0x1e557405cc5)) (.fork (.leaf 0x7e44f87) (.leaf 0x167047b4dec3260b44))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x39cce6d) (.leaf 0x88f54f553b94ec29549e5))
      (.leaf 0x14e14e35333)) (.fork (.fork (.leaf 0x138b2e4cb2f) (.leaf 0xa62))
      (.leaf 0x6e09a2e48d90e23e38b93))) (.fork (.fork (.fork (.leaf 0x1faf)
      (.leaf 0x53710f737940f3)) (.leaf 0x227d5a1d63b)) (.fork (.leaf 0x6e44e19)
      (.leaf 0x5ee93be39b8a73)))) (.fork (.fork (.fork (.fork (.leaf 0x175a5d617565d51752)
      (.leaf 0x94a624553ad4dd535d0f6394cde53418cf02ea4afc274c9ab239087d212c0f3))
      (.leaf 0x1fcb54954d3)) (.fork (.leaf 0x14fd3414c8d) (.leaf 0x25128ef8fd9))) (.fork (.fork
      (.fork (.leaf 0xb8928d499f) (.leaf 0x846210e3398b92)) (.leaf 0x2a7d84ce11d)) (.fork
      (.leaf 0x1e7744bd0d5) (.leaf 0x62e18b662c98b0))))))

/-- A part of `db9_285`. -/
def db9_285_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268099e) (.leaf 0x3f0c9bc))
      (.leaf 0x251544a5101)) (.fork (.fork (.leaf 0x14b3284c9eb) (.leaf 0x14df3798a8b))
      (.leaf 0x162053310d03df08d7))) (.fork (.fork (.fork (.leaf 0x7f2dfc5)
      (.leaf 0x1656592564653f54f52d20b42)) (.leaf 0x179158ed5ef)) (.fork (.leaf 0x1fb53474ce3)
      (.leaf 0x191e64511ff)))) (.fork (.fork (.fork (.fork (.leaf 0x47511d2) (.leaf
      (words [0xf224248fb2394840, 0x8cf22e3cb3f298c9, 0x3f94eb4ead394441, 0x57e75f9559595025,
      0x24288ee12283ce0e, 0x8922]))) (.leaf 0x849d391)) (.fork (.leaf 0x6854b7b)
      (.leaf 0x1e7c74a128834dc93c))) (.fork (.fork (.fork (.leaf 0x437c8e5) (.leaf 0x14e93794a49))
      (.leaf 0x2399693da41)) (.fork (.leaf 0x15313f84f37) (.leaf 0x250a4f18fd12f38926))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34b8d2c) (.leaf 0x5a454cc523cf7d379cc97))
      (.leaf 0x252f4a5d25b)) (.fork (.fork (.leaf 0xd232f3cafd) (.leaf 0x1d25))
      (.leaf 0xa1c28489a1))) (.fork (.fork (.fork (.leaf 0x6e040f3) (.leaf 0x14913794c99319cb39))
      (.leaf 0x212d5a35633)) (.fork (.leaf 0x58ecded) (.leaf 0x59190f633e88ff)))) (.fork (.fork
      (.fork (.fork (.leaf 0x584560f) (.leaf 0x16164cf11e8)) (.leaf 0x1f8b53a54d3)) (.fork
      (.leaf 0x493cd01) (.leaf 0x7939e443df4b84))) (.fork (.fork (.fork (.leaf 0x2131252c8ef)
      (.leaf 0x20ef441d0e8)) (.leaf 0x23c184660e7)) (.fork (.leaf 0x161f433d093)
      (.leaf 0x527949c5269496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e64b93)
      (.leaf 0x544550952e94b3379cb45)) (.leaf 0x166b49bd1ed)) (.fork (.fork (.leaf 0x1a3b292ca0f)
      (.leaf 0x94a63cd74c165154f153954c8d002fa4a5f27c4946251093b)) (.leaf 0x5a4953e4508947)))
      (.fork (.fork (.fork (.leaf 0x2a7ea9f2a7aa9e2a76) (.leaf
      (words [0xf233c0ce82e5092a, 0x4f953938de533e8c, 0x8f5629494524148e, 0x388ee10e83a5f995,
      0x2277898a24]))) (.leaf 0x1e895a45625)) (.fork (.leaf 0x2bcf350cd39)
      (.leaf 0x5a396844cf4f4032609f0)))) (.fork (.fork (.fork (.fork (.leaf 0x4e8139e)
      (.leaf 0x20e57e61f967e0563b53e524d43dcaff274499f23fc8ee)) (.leaf 0x18d3534d4a9)) (.fork
      (.leaf 0x21332fccb99) (.leaf 0x22688451fc039e4a80))) (.fork (.fork (.fork (.leaf 0x58c48ed)
      (.leaf
      (words [0x8034b4a8424c8930, 0xd3d44e4133c43f50, 0x9e564958e9527534, 0xa8ed20ef7f11a765,
      0x23c48f0e3b]))) (.leaf 0x20e97e55f81)) (.fork (.leaf 0x8ec4fc7)
      (.leaf 0x22784e6cf9a33c8a4a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e54f8f) (.leaf
      (words [0x9f23ec8e1218484d, 0x49ea27a09d126ac9, 0x35d1e24780f92295, 0x659594f553b94dd5,
      0x83a60e]))) (.leaf 0x16354e3533d)) (.fork (.fork (.leaf 0x14dd2e64b3b) (.leaf 0x1639))
      (.leaf 0x1bbe69a911e3f28bd1))) (.fork (.fork (.fork (.leaf 0x24f5) (.leaf 0x58ed4e54e1933b))
      (.leaf 0x27cb5a1d669)) (.fork (.leaf 0x84ace9b) (.leaf 0x585933c47a0c97)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a3e68f1a3a68e1a36) (.leaf 0x20e57e81f9e594564853d10f23e10cf62bf08e7))
      (.leaf 0x210954454dd)) (.fork (.leaf 0x18b93314cb1) (.leaf 0x166459690932d089ee))) (.fork
      (.fork (.fork (.leaf 0xd372a3c9a9) (.leaf 0x163b53b14ea53894e02e78b38))
      (.leaf 0x250d8ee639b)) (.fork (.leaf 0x20e943e50e5) (.leaf 0x7eb1faa7ea1fa4))))))

/-- A part of `db9_285`. -/
def db9_285_12 : Bank ℕ :=
  .fork db9_285_10 db9_285_11

/-- A part of `db9_285`. -/
def db9_285_13 : Bank ℕ :=
  .fork db9_285_9 db9_285_12

/-- A part of `db9_285`. -/
def db9_285_14 : Bank ℕ :=
  .fork db9_285_6 db9_285_13

/-- A part of `db9_285`. -/
def db9_285_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218085e) (.leaf 0x8ef23ba8ee23b4))
      (.leaf 0x20ef44050e7)) (.fork (.fork (.leaf 0x394ca57) (.leaf 0x133c33ccb9e2d14b38))
      (.leaf 0x29219496511))) (.fork (.fork (.fork (.leaf 0x1b7e6df1b7a6de1b76)
      (.leaf 0x223b58ed4f44e1ce53274c9ab210c0f3)) (.leaf 0x211b54ad4dd)) (.fork
      (.leaf 0x1a69348ccbb) (.leaf 0x1bb46ea90bd28588c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f40fce3f30fca) (.leaf 0x3e749ab23e888721f084d210c0f3)) (.leaf 0x16494e8533d))
      (.fork (.fork (.leaf 0x15192f3cb3f) (.leaf 0x1656)) (.leaf 0xa2a28809d026ac840))) (.fork
      (.fork (.fork (.leaf 0x2a7b) (.leaf 0x1f9559916492bf80f3)) (.leaf 0x1cf75e9d76b)) (.fork
      (.leaf 0x89fce9b) (.leaf 0x73f0d13))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f68bd8)
      (.leaf 0x2fb0be22bf099e)) (.leaf 0x192d4a251fd)) (.fork (.fork (.leaf 0x1f8b292ca37)
      (.leaf 0x1fd27f31651592553344e4d00297c9eb24ec843)) (.leaf 0x52894984cc108837809e7))) (.fork
      (.fork (.fork (.leaf 0x14f3) (.leaf 0x223b53d54dd394cde527449ab)) (.leaf 0x1f91591d62f))
      (.fork (.leaf 0x4944e53) (.leaf 0x1a8c6a0935932e0a10)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f5d3d3) (.leaf 0x58ed4db2e60b43)) (.leaf 0x1a3153854af)) (.fork
      (.leaf 0x227d2fa4ba3) (.leaf 0xa6229609bd))) (.fork (.fork (.fork (.leaf 0x5a2c945)
      (.leaf 0x23993e548f9)) (.leaf 0x22817f65f89)) (.fork (.leaf 0x11d54205077)
      (.leaf 0x250693f11064410a62)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d09f227c09ee) (.leaf 0x59915103f00d18)) (.leaf 0x133b479d1d3)) (.fork (.fork
      (.leaf 0x14fd29749e5) (.leaf 0x20f158c14e8)) (.leaf 0x163053708ef))) (.fork (.fork (.fork
      (.leaf 0x2114844a110843a10c) (.leaf 0x898e10c58f551853f54d3440cfce394cde5339cb432bfc0f3))
      (.leaf 0x190d59955f7)) (.fork (.leaf 0x20e533fcced) (.leaf 0x226e899124133c8b9e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4819204) (.leaf
      (words [0x213404ce32e7cafd, 0x90773e70f9a3cdcf, 0xcdd24243dd0f043b, 0x553ad4ba52d94b04,
      0x6899a2259354f]))) (.leaf 0x89ed39b)) (.fork (.leaf 0x69f4be9) (.leaf 0x23e88f02398861)))
      (.fork (.fork (.fork (.leaf 0x123723ac87d) (.leaf 0x164958f563153f51e737b0de72ce09f127ac9d3))
      (.leaf 0x26816a3da5b)) (.fork (.leaf 0x176f3ddcf4f) (.leaf 0x69810b128308b8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37c0dee37b0dea) (.leaf 0x58594c24318f72))
      (.leaf 0x14cb4ddd331)) (.fork (.fork (.leaf 0x3e4cb97) (.leaf 0x946))
      (.leaf 0x52f14b24788b39))) (.fork (.fork (.fork (.leaf 0x1ceb)
      (.leaf 0x891150353752564950e5f2978a5c)) (.leaf 0x2245595d63b)) (.fork (.leaf 0x1655397cdef)
      (.leaf 0x168244c8fde34d893b)))) (.fork (.fork (.fork (.fork (.leaf 0x5925647)
      (.leaf 0x20e57e0563a43d8e533794d062e9cafd274c9ab2684901)) (.leaf 0x1f9153d54db)) (.fork
      (.leaf 0x148f325cc8d) (.leaf 0x891223a4e50f992e708f4))) (.fork (.fork (.fork
      (.leaf 0x23c124c48ff) (.leaf 0x16792ce0afe2a2ca59)) (.leaf 0x250b843e0f1)) (.fork
      (.leaf 0x179d43e509f) (.leaf 0x54d153254c152c))))))

/-- A part of `db9_285`. -/
def db9_285_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2428908) (.leaf 0x53414c64cd91e2))
      (.leaf 0x239944050f7)) (.fork (.fork (.leaf 0x123929049d3) (.leaf 0xb3b))
      (.leaf 0x15fa5298f5632b88af))) (.fork (.fork (.fork (.leaf 0x793de4d)
      (.leaf 0x8f6a3d65a3165753753333e48df133a8840)) (.leaf 0x23d154d54f9)) (.fork
      (.leaf 0x7a0cd41) (.leaf 0xa8429e89d326a099e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43cd0ed) (.leaf 0x89222428395f9d595963a54014f549352433e68e533794b3a292c9e726ac8fb))
      (.leaf 0x1f914e7d387)) (.fork (.fork (.leaf 0x163d2e74b43) (.leaf 0x1cee))
      (.leaf 0x78a9cd64e2923633b48ea))) (.fork (.fork (.fork (.leaf 0x33ac8f1) (.leaf 0x2ce00f3))
      (.leaf 0x1cdd68d5a17)) (.fork (.leaf 0x4e14f89) (.leaf 0x592133c3cfcb44))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x33d8cf433c8cf0) (.leaf 0x54c54a53cdccac)) (.leaf 0x89ad241))
      (.fork (.fork (.leaf 0x250b29eca5d) (.leaf 0x74cda8269f1690594553c3cd4e5d37bc9ef))
      (.leaf 0x63e17a44ea11003960a5f))) (.fork (.fork (.fork (.leaf 0x63740f5)
      (.leaf 0x14f55370e533794b38274c0f3)) (.leaf 0x20ef595d633)) (.fork (.leaf 0x15013974de7)
      (.leaf 0x27d49f293bf3f10d1c)))) (.fork (.fork (.fork (.fork (.leaf 0x540d4ff)
      (.leaf 0x89160e558a14f847990fc37c4d0b34109ee)) (.leaf 0x1d2954c54c3)) (.fork
      (.leaf 0xfd734bcc67) (.leaf 0x1650591933a3cfcb42))) (.fork (.fork (.fork
      (.leaf 0x1fc124b48e7) (.leaf 0x83bd64c591963c58e8b38)) (.leaf 0x223d83960dd)) (.fork
      (.leaf 0x148f424d089) (.leaf 0x1d284a34941)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bf8afc) (.leaf 0x23d744e50fd29609ef)) (.leaf 0x54651dd)) (.fork (.fork
      (.leaf 0x5d64a13) (.leaf 0x1e8553a1337)) (.leaf 0x166c546092b))) (.fork (.fork (.fork
      (.leaf 0x8f5e3d5) (.leaf
      (words [0x56274c9ab23ec841, 0xe503794cfc2960a, 0x3a539b492d2413e6, 0xd843969058f54f55,
      0x518944a39b891623, 0x2]))) (.leaf 0x1ce9591d617)) (.fork (.leaf 0x227734dccf1)
      (.leaf 0xbf22fa0b31)))) (.fork (.fork (.fork (.fork (.leaf 0x4d0533d) (.leaf
      (words [0x3023fc8fa239884d, 0xd073230a6324d09, 0x9351e343d8f95378, 0xe59214f453a548f4,
      0x2488909fca595164, 0x2518944a]))) (.leaf 0x165153f548f)) (.fork (.leaf 0x20df2e7cb95)
      (.leaf 0x7379cd47328e21))) (.fork (.fork (.fork (.leaf 0x53b48f9) (.leaf
      (words [0xef338ca5928dc8e7, 0xd09541f8f8b3cfcd, 0xcdd22e47a513c43c, 0x14e693984e093804,
      0x63d58c54fe53d149, 0x23d68a01fd07e55]))) (.leaf 0x252174a5cf7)) (.fork (.leaf 0x8394f91)
      (.leaf 0x2a6e4a24e8a34d8be2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c88f20)
      (.leaf 0x8395f9c53d54d34e413324378f9a3e28f883764b3a27949d126ac99f23ec8e0))
      (.leaf 0x15254f45331)) (.fork (.fork (.leaf 0x52acb3f) (.leaf 0xbf2))
      (.leaf 0x6e31a3849010ec3e60ba3))) (.fork (.fork (.fork (.leaf 0x843c0f3)
      (.leaf 0x1f9c7e5562c53f94f4537533043dcf8b2e888e0)) (.leaf 0x23cf5a2564b)) (.fork
      (.leaf 0x7e84e5f) (.leaf 0x6888b8d)))) (.fork (.fork (.fork (.fork (.leaf 0x5f8d7e1)
      (.leaf 0x59414fe53f1107)) (.leaf 0x20df53ad4e1)) (.fork (.leaf 0x163133a4c97)
      (.leaf 0x252a8f58feb2fb8946))) (.fork (.fork (.fork (.leaf 0xc6526f49a9)
      (.leaf 0x250f89ccfdb3e28e5d342cbb3)) (.leaf 0x250f8996243)) (.fork (.leaf 0x1f9143e50df)
      (.leaf 0x6df9b7c6de9b78))))))

/-- A part of `db9_285`. -/
def db9_285_17 : Bank ℕ :=
  .fork db9_285_15 db9_285_16

/-- A part of `db9_285`. -/
def db9_285_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23988e423888e0) (.leaf 0x23d62fb8946))
      (.leaf 0x2243441d0ed)) (.fork (.fork (.leaf 0xfe92a649bd) (.leaf 0x58ed4df535cb38))
      (.leaf 0xdf0379885f))) (.fork (.fork (.fork (.leaf 0x1cd27341cce7331cca)
      (.leaf 0x2399594164653f0afe)) (.leaf 0x225754454eb)) (.fork (.leaf 0x73e4d0b)
      (.leaf 0x8eca3a843dca58)))) (.fork (.fork (.fork (.fork (.leaf 0x42c90b0)
      (.leaf 0x163a492ce5f26ac87c217c84d21000f3)) (.leaf 0x69f535f)) (.fork (.fork
      (.leaf 0x16292e24b43) (.leaf 0x10d5)) (.leaf 0x14d053193364788c8f))) (.fork (.fork (.fork
      (.leaf 0xb09218484d) (.leaf 0x7e54b38274c0f3)) (.leaf 0x1e4d63fd8cb)) (.fork
      (.leaf 0x10e33e3cf17) (.leaf 0x63718d247f0dff))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x329cca3) (.leaf 0x64d19325a455fb)) (.leaf 0x1fdb4a4d22f)) (.fork (.fork
      (.leaf 0x21172a2ca3f) (.leaf 0x74cd690594153c37bc94b)) (.leaf 0x18d25df93824368a37))) (.fork
      (.fork (.fork (.leaf 0x1645) (.leaf 0x223b53f14f55375386394cde533d0b8e))
      (.leaf 0x20dd58ed639)) (.fork (.leaf 0x538cde5) (.leaf 0x8a022764e6cf9833c0a48)))) (.fork
      (.fork (.fork (.fork (.leaf 0x531d4c3) (.leaf 0x20ee53fd4e147891e039749ea27a09d1))
      (.leaf 0x1b8d53a54b7)) (.fork (.leaf 0x2a772fccbdb) (.leaf 0x110643f0f17))) (.fork (.fork
      (.fork (.leaf 0x1b8723bc8c9) (.leaf 0x594525547a4a5d27d09f2)) (.leaf 0x23c77f15f91)) (.fork
      (.leaf 0x128944d5077) (.leaf 0x3478d14)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2964a53) (.leaf 0x2528342ca63)) (.leaf 0x149f47dd1e3)) (.fork (.fork
      (.leaf 0x163328fc9ef) (.leaf 0x1f9553a0e55)) (.leaf 0x165654091063428909))) (.fork (.fork
      (.fork (.leaf 0x89ce26d) (.leaf 0x14fe534cde52ce09d326a00f3)) (.leaf 0x1a6f59cd605)) (.fork
      (.leaf 0x223b33eccf1) (.leaf 0x251a94412573978d0a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49b926c49a9268) (.leaf 0x20ee53fd4e139749e7)) (.leaf 0x15ef526d491)) (.fork
      (.leaf 0x1f912e9cb8b) (.leaf 0x13944e293804748dd9))) (.fork (.fork (.fork
      (.leaf 0x139f23fc887) (.leaf 0x891624088f964958f5631496d24d490d0f74364f89397cb3827488fb))
      (.leaf 0x23d56f6db99)) (.fork (.leaf 0x7934f81) (.leaf 0x1524477cde03230b38))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3974e5b) (.leaf 0xf9c3e48f88)) (.leaf 0x14df4e2d331))
      (.fork (.fork (.leaf 0x4a54bf3) (.leaf 0xa59)) (.leaf 0x1b7e68a90de3e28b8b))) (.fork (.fork
      (.fork (.leaf 0x7dfc0f3) (.leaf 0x59194dc3794c8f2ce00f3)) (.leaf 0x226d59e563d)) (.fork
      (.leaf 0x1a47394ce0f) (.leaf 0x17a64ea91023968a5d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5a25687) (.leaf 0x94a624583b94eb53854d343d8e533794d0633c0ba92bf09d326ac8ee21f484b))
      (.leaf 0x1fc554ad4d3)) (.fork (.leaf 0x14e133a4c8f) (.leaf 0x942a3b64f18fd12f38926))) (.fork
      (.fork (.fork (.leaf 0xb39279499f) (.leaf 0x89b226233c0b9c)) (.leaf 0x2913846e111)) (.fork
      (.leaf 0x1e4543f50d5) (.leaf 0x5d697585d59752))))))

/-- A part of `db9_285`. -/
def db9_285_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2524945) (.leaf 0x27d09ea))
      (.leaf 0x93fd107)) (.fork (.fork (.leaf 0x4f5ca89) (.leaf 0x14eb5384df1))
      (.leaf 0x161a53190ca3dd88cd))) (.fork (.fork (.fork (.leaf 0x7eddfb5)
      (.leaf 0x89921107ef0a7c)) (.leaf 0x27bd5495511)) (.fork (.leaf 0x1f9f341ccdf)
      (.leaf 0x59e166e47a4dea3258b42)))) (.fork (.fork (.fork (.fork (.leaf 0x44bd12b)
      (.leaf 0x22868a0139b)) (.leaf 0x210b4f0d391)) (.fork (.leaf 0x16852f94b45)
      (.leaf 0x1e7274793d234b4932))) (.fork (.fork (.fork (.leaf 0x3e7c8f9) (.leaf 0x212f))
      (.leaf 0x20f1693da2d)) (.fork (.leaf 0x14cd3df4f37) (.leaf 0x93f8fc5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3478d1c3468d18) (.leaf 0x169153310d0379cc99))
      (.leaf 0x946525b)) (.fork (.fork (.leaf 0xcfb2e9cafd) (.leaf 0x74a568654f153254b0de7))
      (.leaf 0x23088b821f084d))) (.fork (.fork (.fork (.leaf 0x1a7f)
      (.leaf 0x83b94f553ace533794b39)) (.leaf 0x211f59f5631)) (.fork (.leaf 0x58e4def)
      (.leaf 0x53488e5)))) (.fork (.fork (.fork (.fork (.leaf 0x15fc57e95f857d95f4)
      (.leaf 0x163a43dce53274c9ab21000f3)) (.leaf 0x1f81538d4d3)) (.fork (.leaf 0x113534e4c71)
      (.leaf 0x73e1cee3dccb78))) (.fork (.fork (.fork (.leaf 0x20f3242c8ed)
      (.leaf 0x20ef59e563a53d10e92ce0a59)) (.leaf 0x23c384660e5)) (.fork (.leaf 0x15ed4275093)
      (.leaf 0x342cd01)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e2cb89)
      (.leaf 0x6e81a4c4951100)) (.leaf 0x1647492d1e7)) (.fork (.fork (.leaf 0x647ca87)
      (.leaf 0x74cd690594564954f09f1251893a)) (.leaf 0x5a2153444e0941))) (.fork (.fork (.fork
      (.leaf 0x27c29f027be9ef27ba) (.leaf 0x20ee53fd331394cde5274c9ab)) (.leaf 0x1e4f595d625))
      (.fork (.leaf 0x291134b4d23) (.leaf 0x153654b1335)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e693984e59394) (.leaf 0x839563a53d54e94418e5f3794c8f2ce0afc))
      (.leaf 0x17a753fd49b)) (.fork (.leaf 0x21232f8cb93) (.leaf 0x22648441fbc39dca7c))) (.fork
      (.fork (.fork (.leaf 0x58b48e5) (.leaf
      (words [0x382bfca8427448e6, 0x8e5d3418b982e58b, 0xf510f243790dc3e2, 0x59e564c58a14d34,
      0x890dfc769d9a3]))) (.leaf 0x20e97e45f7f)) (.fork (.leaf 0x890cf9f)
      (.leaf 0x1fd84e0cf843370a34))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e2cf87)
      (.leaf 0x59593324cc10f62e9cb3a2cc4afd)) (.leaf 0x16334e2d33b)) (.fork (.fork
      (.leaf 0x14db2e3cb3f) (.leaf 0x9f3)) (.leaf 0x1bb6698926a3f08bc5))) (.fork (.fork (.fork
      (.leaf 0x23b7) (.leaf 0x37940f3)) (.leaf 0x25275a45657)) (.fork (.leaf 0x83d4e5d)
      (.leaf 0x69f0be7)))) (.fork (.fork (.fork (.fork (.leaf 0x68ada29)
      (.leaf 0x163b53d4f93394cba92bf00f3)) (.leaf 0x20ef540d4e1)) (.fork (.leaf 0x175b32ecca7)
      (.leaf 0x151054190892ce09e4))) (.fork (.fork (.fork (.leaf 0xd0529749a9)
      (.leaf 0x53d0cf32e78b38)) (.leaf 0x27c189c625d)) (.fork (.leaf 0x20e543f50e3)
      (.leaf 0x79d9e7479c1e6e))))))

/-- A part of `db9_285`. -/
def db9_285_20 : Bank ℕ :=
  .fork db9_285_18 db9_285_19

/-- A part of `db9_285`. -/
def db9_285_21 : Bank ℕ :=
  .fork db9_285_17 db9_285_20

/-- A part of `db9_285`. -/
def db9_285_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb) (.leaf 0x9492522948251e))
      (.leaf 0x84250e9)) (.fork (.fork (.leaf 0xf3f27bc9bd) (.leaf 0x843a0f1595d63b3398b922d20a63))
      (.leaf 0x9f427a8843))) (.fork (.fork (.fork (.leaf 0x6e65b97)
      (.leaf 0x9462512843964e58ed4f453a525643d8f9c2e78b382bfca63274c9ab)) (.leaf 0x2243540d4e9))
      (.fork (.leaf 0x732cce3) (.leaf 0x7ec1fa6437cb8828d08e0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x420107e) (.leaf
      (words [0xff23d8887217c84d, 0x4f9f33d0cf22e608, 0x3d54d3490d0f641d, 0xb595950253f94fd5,
      0x8e6e24b88f223]))) (.leaf 0x5a1d341)) (.fork (.fork (.leaf 0x153f2fccb3f) (.leaf 0x153d))
      (.leaf 0x10d44328c6f))) (.fork (.fork (.fork (.leaf 0xa4123b4843) (.leaf 0x7e55f8959200f3))
      (.leaf 0x239b5e9d79d)) (.fork (.leaf 0x252d3a6ce5d) (.leaf 0x74c92923504946))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fccbef) (.leaf 0xaf3553b4a3128a3facf7d3504c8d))
      (.leaf 0x1f8b490d22f)) (.fork (.fork (.leaf 0x20df292ca41)
      (.leaf 0x252874cd65154f153254b113627c4946251093b)) (.leaf 0x57e15ee4cf109437b09f5))) (.fork
      (.fork (.fork (.leaf 0x15f9) (.leaf 0x251b898e0f353f94f5534d0f73f38f87394cc65))
      (.leaf 0x1fd15a1562b)) (.fork (.leaf 0x14bb3864de5) (.leaf 0x7f61fce4e0cf843370a34)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52cd4af)
      (.leaf 0x20e57e61f967e0563b53e524d43f4aff274499f23fc8ee)) (.leaf 0x1a8554cd4b1)) (.fork
      (.leaf 0x23cd2f94ba9) (.leaf 0x3418cfc319cafe))) (.fork (.fork (.fork (.leaf 0x1a3523c48bf)
      (.leaf 0x946251283c565758ed23933a0ce62e50b922d20a63)) (.leaf 0x23bd7ef5f91)) (.fork
      (.leaf 0x1237438d075) (.leaf 0x23b18ea10fa43e0a58)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2874a17) (.leaf 0xb3d)) (.leaf 0x138d48e51d5)) (.fork (.fork
      (.leaf 0x57d49f1) (.leaf 0x88edf9553a14d73974a8b)) (.leaf 0x164653c90f633e88ff))) (.fork
      (.fork (.fork (.leaf 0x224088fa23c88ea238) (.leaf 0x892e0e543dd0de)) (.leaf 0x1a2f58cd601))
      (.fork (.leaf 0x20ef342cceb) (.leaf 0x8f0a3b84934e5033f0ba8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x493524b) (.leaf 0x53d524d47750f9)) (.leaf 0x27c34f5d3c3)) (.fork (.leaf 0x6f6cbef)
      (.leaf 0x3e78f943e28db9))) (.fork (.fork (.fork (.leaf 0x136f233c889)
      (.leaf 0x83ba0e9591963d53f933c493124147a50f743a0cec28fc9ef)) (.leaf 0x20f16e85b83)) (.fork
      (.leaf 0x73a4f77) (.leaf 0x89590f1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3950e523940e4e) (.leaf 0x1a58284c8bf)) (.leaf 0x14d34e1d335)) (.fork (.fork
      (.leaf 0x43c4ba3) (.leaf 0x1fd458ed3904cdcde7)) (.leaf 0x583160247a10943d00b49))) (.fork
      (.fork (.fork (.leaf 0x78b40f5) (.leaf 0x4ced080)) (.leaf 0x226359d563b)) (.fork
      (.leaf 0x16893a44df1) (.leaf 0x15ee4cf109437b09f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167459c967059b966c) (.leaf 0x58ad4d34e1933d)) (.leaf 0x1fb354454d3)) (.fork
      (.leaf 0x14d3338cc8f) (.leaf 0x94123b04f00fc3))) (.fork (.fork (.fork (.leaf 0x251f24ec909)
      (.leaf 0x8ee624358c55113f38ba22d14afd2a048e7)) (.leaf 0x251f848e0f1)) (.fork
      (.leaf 0x1b8543950bd) (.leaf 0x590964058f163a))))))

/-- A part of `db9_285`. -/
def db9_285_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b) (.leaf 0x2d20b3e))
      (.leaf 0x23bd44950fd)) (.fork (.fork (.leaf 0x12912a649d1) (.leaf 0x1605))
      (.leaf 0x15fe52a88bd))) (.fork (.fork (.fork (.leaf 0x7e29f88)
      (.leaf 0x14fd53754da5360e5d29749e727440f3)) (.leaf 0x251b54ad503)) (.fork
      (.leaf 0x1f9533f4cdf) (.leaf 0x549151a4774de03230b38)))) (.fork (.fork (.fork (.fork
      (.leaf 0x440d101) (.leaf 0x163a490ce5f27449a821f484d210c0f3)) (.leaf 0x20dd4e5538b)) (.fork
      (.leaf 0x16432e8cb49) (.leaf 0x1e4673c8d09))) (.fork (.fork (.fork (.leaf 0x3e248e5)
      (.leaf 0x1b85)) (.leaf 0x1fbf69bda2b)) (.fork (.leaf 0x4e6cf9d)
      (.leaf 0x1f9c4e00f852e208e0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3428d083418d04)
      (.leaf 0x25295e7953152994a24ea11e34400f373960d0532aca5f26a48a8)) (.leaf 0x8f15251)) (.fork
      (.fork (.leaf 0x2bcf2a6ca91) (.leaf 0x165158e9337)) (.leaf 0x192a5f591323a28a8f))) (.fork
      (.fork (.fork (.leaf 0x1a19) (.leaf 0x58796144ce91e6)) (.leaf 0x211159cd631)) (.fork
      (.leaf 0x16113864df1) (.leaf 0x52a88bd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x153454c953054b952c) (.leaf
      (words [0xfb23148c221f40f3, 0x4b9c2bf49e5274c8, 0xe70de53404cf233b, 0xc4cdd24247790f73,
      0x64d53d54bc52d933, 0x95b936e31a3068b1, 0x83]))) (.leaf 0x1e5b544d4cb)) (.fork
      (.leaf 0x10953264c71) (.leaf 0x1a4c69093583d748b8))) (.fork (.fork (.fork
      (.leaf 0x20e523fc8ed) (.leaf 0x594563b58ad4d853493904cf4b38)) (.leaf 0x239983ce0e5)) (.fork
      (.leaf 0x14dd438d08b) (.leaf 0x23bc8ee0fd1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d20b462d10b42) (.leaf 0x16885a116512f88941)) (.leaf 0x162948b51e7)) (.fork (.fork
      (.leaf 0x6304a27) (.leaf 0x59709f0)) (.leaf 0x5a1153044d0fe034e093b))) (.fork (.fork (.fork
      (.leaf 0x943e50d) (.leaf
      (words [0xe533e8cf22964a4b, 0x522d43f50f63938d, 0x3f94f45375251490, 0xb8439f9f7e71f955,
      0x890e23]))) (.leaf 0x1d2d5a2561b)) (.fork (.leaf 0x23d53504cfb) (.leaf 0x114244e1081))))
      (.fork (.fork (.fork (.fork (.leaf 0x4db936c) (.leaf 0x59595024418d0a))
      (.leaf 0x168d54e548f)) (.fork (.leaf 0x20e52ea4b99) (.leaf 0x89120f07e71254397ca5c))) (.fork
      (.fork (.fork (.leaf 0x54b4941) (.leaf
      (words [0xe734289f427c89d1, 0x913c441cf193974d, 0x3f94fc4cc51ec47a, 0x4594563d58c56295,
      0x94a20e97e5568]))) (.leaf 0x227179d5e3b)) (.fork (.leaf 0x83d4f95) (.leaf 0x5a2933f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3da0f66) (.leaf 0x8394f92))
      (.leaf 0x16034d6d33d)) (.fork (.fork (.leaf 0x14d32e3cb39) (.leaf 0x10f9))
      (.leaf 0x1ba269392564408bb1))) (.fork (.fork (.fork (.leaf 0x2247) (.leaf 0xde52ce00f3))
      (.leaf 0x250b59bd651)) (.fork (.leaf 0x8394e51) (.leaf 0x69392564408bb3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x193064b992c64a9928) (.leaf 0x224b88eccfb33d0cf2))
      (.leaf 0x20f1540d4dd)) (.fork (.leaf 0x165b343cc97) (.leaf 0x3f00fb63c5c9bc))) (.fork (.fork
      (.fork (.leaf 0xcdd28d49a9) (.leaf 0x226433c8b9e)) (.leaf 0x251b89ce24b)) (.fork
      (.leaf 0x1fc144950df) (.leaf 0x73c1cee73b1ce8))))))

/-- A part of `db9_285`. -/
def db9_285_24 : Bank ℕ :=
  .fork db9_285_22 db9_285_23

/-- A part of `db9_285`. -/
def db9_285_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ed) (.leaf 0x110043d907e))
      (.leaf 0x224344150f3)) (.fork (.fork (.leaf 0x11dd27949d1) (.leaf 0x2244535cb38))
      (.leaf 0x4ce933041f8887))) (.fork (.fork (.fork (.leaf 0x747dd1d) (.leaf 0x59214fe53d10f7))
      (.leaf 0x23b954754f5)) (.fork (.leaf 0x78cccf1) (.leaf 0x24fe93d1105)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43790dc43690d8) (.leaf 0x163a397c9a821f084d21000f3)) (.leaf 0x6f6d369))
      (.fork (.fork (.leaf 0x16352e54b45) (.leaf 0xd05)) (.leaf 0x18c462e8caf))) (.fork (.fork
      (.fork (.leaf 0xbb1242484b) (.leaf 0x1664592533c43dc0f3)) (.leaf 0x224b63fd8eb)) (.fork
      (.leaf 0x11fb3d4cf21) (.leaf 0x22568408e71))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3310cc23300cbe) (.leaf 0x16144310f70)) (.leaf 0x20ef4955239)) (.fork (.fork
      (.leaf 0x22772a3ca49) (.leaf 0x892a248594564058e8f983cd4ba0292c9e5))
      (.leaf 0x18e65e4939643b8a4b))) (.fork (.fork (.fork (.leaf 0x1769)
      (.leaf 0x165053d54dc394cde52ce0a4b274c0f3)) (.leaf 0x20e5591d635)) (.fork
      (.leaf 0x14f73954de5) (.leaf 0x252894793a93410a5c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53854df) (.leaf 0x839563a53d524d394cd0a2e98afd274c9ab21000f3))
      (.leaf 0x1ccf535d4c3)) (.fork (.leaf 0xf3f325cc65) (.leaf 0x125649311d43c8c87e))) (.fork
      (.fork (.fork (.leaf 0x1f9123fc8e3) (.leaf 0x8eea3b459c564929f8a7a29649f1))
      (.leaf 0x250d7ef5f9f)) (.fork (.leaf 0x138b438d07f) (.leaf 0x250a4f18fd02f3892d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a04a7b) (.leaf 0x1bb442f4a1828588c9))
      (.leaf 0x14e949051dd)) (.fork (.fork (.leaf 0x164d29649f5) (.leaf 0x164753a0cf7))
      (.leaf 0x16645440fc0346091d))) (.fork (.fork (.fork (.leaf 0x8ece3b1) (.leaf
      (words [0x33c0b4324b48fb, 0x50803e60e533794d, 0x4754e8448912043f, 0x38445f9159fd6745,
      0x250a8ee226]))) (.leaf 0x1b9f595d60f)) (.fork (.leaf 0x2243342ccf5)
      (.leaf 0x251093a2224840)))) (.fork (.fork (.fork (.fork (.leaf 0x4a5d293)
      (.leaf 0x163b49350f7394c9d3267c8ff21340f3)) (.leaf 0x1631538548f)) (.fork
      (.leaf 0x1fbd2f44b8b) (.leaf 0x58f963458a91e837c49f0))) (.fork (.fork (.fork
      (.leaf 0x534c8e7) (.leaf 0x3e00f76)) (.leaf 0x20f373ddcd9)) (.fork (.leaf 0x7e8cf89)
      (.leaf 0x899124133c8b9e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a40e8e3a30e8a)
      (.leaf 0xf9e3e50f8a)) (.leaf 0x14e54e45337)) (.fork (.fork (.leaf 0x13a12ea4b31)
      (.leaf 0x2520)) (.leaf 0x1b8868d10e83e50b95))) (.fork (.fork (.fork (.leaf 0x837c0f5)
      (.leaf 0x58f54eb5370de529780f3)) (.leaf 0x22875a4563b)) (.fork (.leaf 0x1e4d397ce2b)
      (.leaf 0x5f8913e3a58a99)))) (.fork (.fork (.fork (.fork (.leaf 0x5e4d791)
      (.leaf 0x2970a522678840)) (.leaf 0x1fd154c54d7)) (.fork (.leaf 0x152734bcc8f)
      (.leaf 0x25248f40fdf2fa0940))) (.fork (.fork (.fork (.leaf 0xb9d292499f)
      (.leaf 0x224389020f153f54f537c4d013388ba22e80b452a04a59)) (.leaf 0x23c189b623b)) (.fork
      (.leaf 0x1f9143f50d9) (.leaf 0x64e993864d1932))))))

/-- A part of `db9_285`. -/
def db9_285_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc) (.leaf 0xfe93f7cc65))
      (.leaf 0x252544e5107)) (.fork (.fork (.leaf 0x14d728dc9e7)
      (.leaf 0x8ee623e88f211183a964c590163a58d963053e14df4ce8cfe325cb8e29e88e6))
      (.leaf 0x58a14d44360f8433708e3))) (.fork (.fork (.fork (.leaf 0x837a0dc)
      (.leaf 0x59194fd53ad4d3394cde53404ced2bf8a4b27949d326a00f3)) (.leaf 0x17c159d55ef)) (.fork
      (.leaf 0x1fc734bccdf) (.leaf 0x1fc47ee922f3370b88)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47b11ea47a11e6) (.leaf 0x5244f3f3c5cc99)) (.leaf 0x223d4e85397)) (.fork
      (.leaf 0x68a4b8f) (.leaf 0x1e8674c92923504946))) (.fork (.fork (.fork (.leaf 0x43c48fb)
      (.leaf 0x592533c47a0de52ce09d3)) (.leaf 0x23cd6a05a45)) (.fork (.leaf 0x15f73d4cf3f)
      (.leaf 0x9478fdf2f8893a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3710dc2)
      (.leaf 0x169153310d0379cc67)) (.leaf 0xa9dd291)) (.fork (.fork (.leaf 0xd372f8cafd)
      (.leaf 0x4cf4946)) (.leaf 0xe183838b07))) (.fork (.fork (.fork (.leaf 0x1ba3)
      (.leaf 0x224b839510743d90de)) (.leaf 0x223d592d63b)) (.fork (.leaf 0x5904df1)
      (.leaf 0x5968fb63438913)))) (.fork (.fork (.fork (.fork (.leaf 0x162e58b162a58a1626)
      (.leaf 0x595910343d8d07)) (.leaf 0x1f9553dd4d3)) (.fork (.leaf 0x49b4d1f)
      (.leaf 0x7e71f924e00f872e208e0))) (.fork (.fork (.fork (.leaf 0x224524248f5)
      (.leaf 0x441d0fd)) (.leaf 0x23d784be0e9)) (.fork (.leaf 0x16354395095)
      (.leaf 0x53194c453094be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e8cb9d)
      (.leaf 0xb3e2ce8b38)) (.leaf 0x59dd1ed)) (.fork (.fork (.leaf 0x1b8d2924a17)
      (.leaf 0x94a652174c165154f153954c952c44d8cfb27ac94b251093b)) (.leaf 0xb5c2d489a1))) (.fork
      (.fork (.fork (.leaf 0x14ad) (.leaf
      (words [0xf233c0cde2e2892a, 0xcf8b3938de533e8c, 0x8f5633494524148b, 0x388ee10e83b5f955,
      0x2277898a24]))) (.leaf 0x1f8958f5629)) (.fork (.leaf 0x10813764dc5)
      (.leaf 0x5a496884d049f4)))) (.fork (.fork (.fork (.fork (.leaf 0x4f093c04ef93bc)
      (.leaf 0x591d24b43dcdef)) (.leaf 0x192d54c54a5)) (.fork (.leaf 0x22452ec4b9d)
      (.leaf 0x226c8461fc43a0ca84))) (.fork (.fork (.fork (.leaf 0x58ec8f5) (.leaf 0xbdb2f44aff))
      (.leaf 0x20f37e7df81)) (.fork (.leaf 0x8f24fe1) (.leaf 0x94813ab3418a5e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3e7cf99) (.leaf 0x83b9f9d534d3ab48dce5d2904a3526ac87c))
      (.leaf 0x163b4e6d33b)) (.fork (.fork (.leaf 0x14e52e64b3f) (.leaf 0x1331))
      (.leaf 0x6f51a804a211343f80be3))) (.fork (.fork (.fork (.leaf 0x251d)
      (.leaf 0x53d4e532ce00f3)) (.leaf 0x2a775a4d679)) (.fork (.leaf 0x8904e53)
      (.leaf 0x1e204e0122c337c8e0)))) (.fork (.fork (.fork (.fork (.leaf 0x694da4d)
      (.leaf 0x223b7e55f894904e53)) (.leaf 0x2107544d4e1)) (.fork (.leaf 0x192d34e4cad)
      (.leaf 0x166659710952d109f0))) (.fork (.fork (.fork (.leaf 0x37949e9) (.leaf 0x133c4ce9337))
      (.leaf 0x25298f56399)) (.fork (.leaf 0x20e543dd0e9) (.leaf 0x7f79fdc7f69fd8))))))

/-- A part of `db9_285`. -/
def db9_285_27 : Bank ℕ :=
  .fork db9_285_25 db9_285_26

/-- A part of `db9_285`. -/
def db9_285_28 : Bank ℕ :=
  .fork db9_285_24 db9_285_27

/-- A part of `db9_285`. -/
def db9_285_29 : Bank ℕ :=
  .fork db9_285_21 db9_285_28

/-- A part of `db9_285`. -/
def db9_285_30 : Bank ℕ :=
  .fork db9_285_14 db9_285_29

/-- A part of `db9_285`. -/
def db9_285_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210c841) (.leaf 0x8a1a2848a0227e))
      (.leaf 0x20ef441d0e5)) (.fork (.fork (.leaf 0x383ca11) (.leaf
      (words [0xa32e78b45298c8fb, 0xdef3468cf3338cb, 0xcf126c4204fba39c, 0x14f0d3974e513414,
      0x62954454e9535d49, 0x21fb47eb566558f5, 0x224584]))) (.leaf 0x2919948650b))) (.fork (.fork
      (.fork (.leaf 0x6a3da89) (.leaf 0x20e5592163b58a14f44e0133143d8f8b2e608e7))
      (.leaf 0x211b54954dd)) (.fork (.leaf 0x1a4f341ccb7) (.leaf 0x1bb46ea90bb28588c2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f1cfc1) (.leaf 0x83c5f9f7e04e5d29749d1))
      (.leaf 0x163b4e65341)) (.fork (.fork (.leaf 0x15112f14b39) (.leaf 0x11df))
      (.leaf 0xa2c28889d226a4842))) (.fork (.fork (.fork (.leaf 0x2923)
      (.leaf 0x83956294e093804cf10fc43690d841dca53274c0f3)) (.leaf 0x1cc35ddd767)) (.fork
      (.leaf 0x892ce5d) (.leaf 0x1cf64ea9256341c90a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f18bc4) (.leaf 0xd4334e4c67)) (.leaf 0x18f949551fb)) (.fork (.fork
      (.leaf 0x1f812904a37) (.leaf 0x7f49fcc7e416514cd913937bca5e)) (.leaf 0x120047d89d3))) (.fork
      (.fork (.fork (.leaf 0x537c0f3) (.leaf 0x14f5534ce533794b3827449ab)) (.leaf 0x1f95592562b))
      (.fork (.leaf 0x47b4def) (.leaf 0x193464a93513d48caa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f5d3d1) (.leaf 0x58ed4e52e38b3a2ce0afc)) (.leaf 0x1a23535d4b1)) (.fork
      (.leaf 0x226d2f64b9d) (.leaf 0xa5c29489bd2678840))) (.fork (.fork (.fork (.leaf 0x5a1c93f)
      (.leaf 0x4ccd07e)) (.leaf 0x22437e75f8b)) (.fork (.leaf 0x2bcf3facfe1) (.leaf 0x3f68fd0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e7) (.leaf 0x133c4cc9080))
      (.leaf 0x133147751d3)) (.fork (.fork (.leaf 0x14f529549e7)
      (.leaf 0x83d20f083b963b54090f233b4a63)) (.leaf 0x58d94e24398f9233a88eb))) (.fork (.fork
      (.fork (.leaf 0x210083fa0fc83ea0f8) (.leaf 0x2262891610e490ce5333c0b9c))
      (.leaf 0x18ef591d5f7)) (.fork (.leaf 0x20e533ecced) (.leaf 0x211e845123933b0b98)))) (.fork
      (.fork (.fork (.fork (.leaf 0x47fd1fb) (.leaf 0x20e5397cde533c8b3f274c8fb21f484d21000f3))
      (.leaf 0x225f4f0d39b)) (.fork (.leaf 0x6904ba7) (.leaf 0x23d08ea238087c2184840))) (.fork
      (.fork (.fork (.leaf 0x1225236487f) (.leaf 0x124a490ce5329509d3)) (.leaf 0x26776a15a5b))
      (.fork (.leaf 0x593cf3f) (.leaf 0x59710932d109f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x379cde3) (.leaf 0x27c29ef112f)) (.leaf 0x14b34d7d337)) (.fork (.fork
      (.leaf 0x3e24b8f) (.leaf 0x33ec946)) (.leaf 0x52e14ae477908a3cd8b39))) (.fork (.fork (.fork
      (.leaf 0x735c0f3) (.leaf 0x891610e58d54f553a94dd535cf92394cde52ce49a9))
      (.leaf 0x2245593d63b)) (.fork (.leaf 0x164f397cdef) (.leaf 0x59d8935)))) (.fork (.fork (.fork
      (.fork (.leaf 0x590d63b) (.leaf
      (words [0x8d2bf49d326ac8fb, 0xcf7e394cde533c0c, 0x8f54d352453903e7, 0xe8915e3878c96475,
      0x251]))) (.leaf 0x1f9553d54d7)) (.fork (.leaf 0x4e6ccf5) (.leaf 0x83c20e64e28f952e488ea)))
      (.fork (.fork (.fork (.leaf 0x239b242c901) (.leaf 0x890d679592164653490f72e88a8b29648fa))
      (.leaf 0x2511843e0ef)) (.fork (.leaf 0x166f447d093) (.leaf 0x548151e5471518))))))

/-- A part of `db9_285`. -/
def db9_285_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f9) (.leaf 0x595964c4d00b48))
      (.leaf 0x227944d50ef)) (.fork (.fork (.leaf 0x122f28dc9d3) (.leaf 0x37bcb38))
      (.leaf 0x52410943d00c98))) (.fork (.fork (.fork (.leaf 0x1e4e7931e4a7921e46)
      (.leaf 0x88f164953f94f44e693304930f9e3954de52e88b382974a54279c9ab23e80f3))
      (.leaf 0x23cf54cd4f7)) (.fork (.leaf 0x796cd1b) (.leaf 0xa8629f09d126a89a0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43a50e7) (.leaf 0x492c9d121f4843)) (.leaf 0x1f914e7d383)) (.fork
      (.fork (.leaf 0x163b2e84b43) (.leaf 0xc97)) (.leaf 0x78a9cd64e2923633a48ea))) (.fork (.fork
      (.fork (.leaf 0x338c8e5) (.leaf 0xb38274c0f3)) (.leaf 0x1b8d68e5a07)) (.fork
      (.leaf 0x12873f7cf21) (.leaf 0x53f13303cd4b38))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x33b4ce7) (.leaf 0x23cc791969154e54f443410ce3f08f37379cd393234b3e))
      (.leaf 0x2243495d241)) (.fork (.fork (.leaf 0x23c92a3ca59)
      (.leaf 0x74cda8269f1690594563b54f10e93cd4e5d37bc9ef)) (.leaf 0x63b979a4e790f63938a59)))
      (.fork (.fork (.fork (.leaf 0x18b5) (.leaf
      (words [0xfe2924a3726f49a9, 0xcde319cb8a2ce0a, 0x94cde533f8cfc33c, 0x3490d22d43d8fce3,
      0x63358ad5ef53d54d, 0x891610e58f5]))) (.leaf 0x20f1595d631)) (.fork (.leaf 0x1501397cde5)
      (.leaf 0x268099d93b33ee8d12)))) (.fork (.fork (.fork (.fork (.leaf 0x53fd4fd)
      (.leaf 0x7e45647590163a53d54ee53b14dd4e19341441d0f6394cb38)) (.leaf 0x1d0154254c3)) (.fork
      (.leaf 0xfcb348cc65) (.leaf 0x14fe53d13323cdcb3a))) (.fork (.fork (.fork
      (.leaf 0x1f9d24248e1) (.leaf 0x223d592163b)) (.leaf 0x27bd7f15fb1)) (.fork
      (.leaf 0x13c7447d07f) (.leaf 0x94623c44f50fda3f60934)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a40a8e) (.leaf 0x190b)) (.leaf 0x150d49951e3)) (.fork (.fork
      (.leaf 0x5d4ca0d) (.leaf 0x5941341)) (.leaf 0x167254791223f38927))) (.fork (.fork (.fork
      (.leaf 0x8f463cd) (.leaf 0x14fe53f54e8394cde52ce09d326a00f3)) (.leaf 0x1cd558cd617)) (.fork
      (.leaf 0x2263348ccf1) (.leaf 0xbec2f88b312bf099e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4cf533b) (.leaf 0x8395fa0592163b58a14f4535d24d48b4d0634048e0))
      (.leaf 0x163b53a5491)) (.fork (.leaf 0x1fdf2fccb8f) (.leaf 0x18ea63818d64800dff))) (.fork
      (.fork (.fork (.leaf 0x538c8f1)
      (.leaf 0x8f5a2807f4163d58c54fe53d14914e693984cdd13c43cd08941f8f1937bc8e7))
      (.leaf 0x23d174adcef)) (.fork (.leaf 0x1fcb3f6cf8b) (.leaf 0x250c495ce5a3418bb2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c60f16) (.leaf 0x3e4cb312c1c9a8267c88721f086121000f3))
      (.leaf 0x151d4f25333)) (.fork (.fork (.leaf 0x52acb39) (.leaf 0xbe9))
      (.leaf 0x1b9068f10f03e70b9f))) (.fork (.fork (.fork (.leaf 0x840c0f3) (.leaf
      (words [0x5f2970a4b26a48e0, 0xcba22e80b462988a, 0x3f94f453750f73e2, 0x988ed65158b162a5,
      0x239]))) (.leaf 0x23cd5a15649)) (.fork (.leaf 0x7e64e53) (.leaf 0x6838b79)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5eed7b9) (.leaf 0x224588ed64058e94f553a54d343d8e532d189ab212c843))
      (.leaf 0x20df53a54dd)) (.fork (.leaf 0x16293374c97) (.leaf 0x252e8f68fe92fc894a))) (.fork
      (.fork (.fork (.leaf 0xbe32a3c99f) (.leaf 0x211f69b167f595d63658c110639748e5))
      (.leaf 0x250d89a6243)) (.fork (.leaf 0x1f9143f50dd) (.leaf 0x69c1a6e69b1a68))))))

/-- A part of `db9_285`. -/
def db9_285_33 : Bank ℕ :=
  .fork db9_285_31 db9_285_32

/-- A part of `db9_285`. -/
def db9_285_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23608d6) (.leaf 0x64b17d844d0e8c))
      (.leaf 0x224143f50f3)) (.fork (.fork (.leaf 0xfdf2a3c9bd)
      (.leaf 0x163a58a54e8535d3864cf4def)) (.leaf 0xb482cf884d))) (.fork (.fork (.fork
      (.leaf 0x1be26f81bde6f71bda) (.leaf 0x223c592563d58c14f953ad4e14e693314930e553794a54))
      (.leaf 0x224353fd4ef)) (.fork (.leaf 0x73a4d01) (.leaf 0x896a25043ccb9e29288f6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x427909c)
      (.leaf 0x223b7e7163a58c14f553a94dc394ccf2279499f23ec85f)) (.leaf 0x1a454e8535b)) (.fork
      (.fork (.leaf 0x161b2decb49) (.leaf 0xe9b)) (.leaf 0x14ca53013304770c8f))) (.fork (.fork
      (.fork (.leaf 0xa8724cc843) (.leaf 0x17905e191f0)) (.leaf 0x1d2b64bd8c1)) (.fork
      (.leaf 0x10953d04f19) (.leaf 0x5e4178647c0df5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3264c97) (.leaf 0x79ed9325a45539528d4914a5d13442290773cfcf21379cc8d))
      (.leaf 0x1fb149a522d)) (.fork (.fork (.leaf 0x20ef2974a41) (.leaf 0x164f))
      (.leaf 0x18d65e093864378a35))) (.fork (.fork (.fork (.leaf 0x58d40f5)
      (.leaf 0x165654090f63414b38)) (.leaf 0x20dd58ed635)) (.fork (.leaf 0x534cde7)
      (.leaf 0x212a848138f)))) (.fork (.fork (.fork (.fork (.leaf 0x52f54bb)
      (.leaf 0xba22e808f72134843)) (.leaf 0x1b8753754b9)) (.fork (.leaf 0x29112f64bcf)
      (.leaf 0x44010f641f8f17))) (.fork (.fork (.fork (.leaf 0x1b7b238c8c5) (.leaf 0x20e74e2cb93))
      (.leaf 0x23c57f15f91)) (.fork (.leaf 0x12554405075) (.leaf 0x2a28a80)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2928a48) (.leaf 0x59314f843f0d00))
      (.leaf 0x13ab495d1d5)) (.fork (.fork (.leaf 0x162b28dc9f1) (.leaf 0x226284394e8535cce6))
      (.leaf 0x165053f11003410909))) (.fork (.fork (.fork (.leaf 0x89a6265)
      (.leaf 0x83c20df68c160a53f94f4534d39a3e54de52e7ca4b23c40f3)) (.leaf 0x1a615995601)) (.fork
      (.leaf 0x21113494ce9) (.leaf 0x945250a495ce583410bb0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x498525f) (.leaf 0x20ea83914f553914e2534d0fd43c80f3)) (.leaf 0xa47d3cd)) (.fork
      (.leaf 0x1f8b2e7cb8b) (.leaf 0x13964e313824750dd7))) (.fork (.fork (.fork
      (.leaf 0x138d23b4889) (.leaf 0x1f8149049d1)) (.leaf 0x23d56f75b97)) (.fork
      (.leaf 0x1e3b3e7cf81) (.leaf 0x9f39141))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3978e5c3968e58) (.leaf 0x1a6249a8fc2)) (.leaf 0x14dd4e3d331)) (.fork (.fork
      (.leaf 0x47b4b47) (.leaf 0xe52)) (.leaf 0x6de1a2448b10d83e10b8b))) (.fork (.fork (.fork
      (.leaf 0x1e73) (.leaf 0x165753f94d343d8de5341c0f3)) (.leaf 0x227159e563b)) (.fork
      (.leaf 0x68a4e0f) (.leaf 0x18ee4e790f63938a55)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5a25683) (.leaf 0x891223a534d0f641fce533794d0a2ea4b9c2ce4901212c0f3))
      (.leaf 0x1fbd54754d7)) (.fork (.leaf 0x14dd339cc8f) (.leaf 0x250e8ee93ca3f3492a))) (.fork
      (.fork (.fork (.leaf 0xafd26a499f) (.leaf 0x23d559416174d0507e3e20df12d088e5))
      (.leaf 0x27c18476109)) (.fork (.leaf 0x1e23436d0d1) (.leaf 0x5a216865a11682))))))

/-- A part of `db9_285`. -/
def db9_285_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944) (.leaf 0x1e7a4a1893a))
      (.leaf 0x23d744fd0f9)) (.fork (.fork (.leaf 0x4f2ca81) (.leaf 0x14eb53849e7))
      (.leaf 0x161453010c43dc08cd))) (.fork (.fork (.fork (.leaf 0x1fb67ed1fb27ec1fae)
      (.leaf 0x89b21187f10a84)) (.leaf 0x252d54f5503)) (.fork (.leaf 0x1f993404ce3)
      (.leaf 0x59e9670479cdec3260b44)))) (.fork (.fork (.fork (.fork (.leaf 0x4495121)
      (.leaf 0x890223e4935243294c9d3)) (.leaf 0x20f34ead38d)) (.fork (.leaf 0x16792f64b43)
      (.leaf 0x1e6874513c83494928))) (.fork (.fork (.fork (.leaf 0x3e748f9) (.leaf 0x211b))
      (.leaf 0x20df68eda31)) (.fork (.leaf 0x14a53d54f37) (.leaf 0x223c4e58f9f2e788f6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x344cd0f) (.leaf 0x57b933c4250def)) (.leaf 0x944d257))
      (.fork (.fork (.leaf 0xcf12e74afd) (.leaf 0x54f4be9)) (.leaf 0x23108ba21f884b))) (.fork
      (.fork (.fork (.leaf 0x1a57) (.leaf 0x595964658f54fd53d54d34cc8e533418b42))
      (.leaf 0x211d59e5631)) (.fork (.leaf 0x58c4ded) (.leaf 0x16284360f8433708e1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15f257c15ee57b15ea) (.leaf 0x909221c84b)) (.leaf 0x1f8153754d3))
      (.fork (.leaf 0x111f348cc6f) (.leaf 0x73e1cee3dc4b78))) (.fork (.fork (.fork
      (.leaf 0x20f124248eb) (.leaf 0x2245590163a53f14d34e411003410b98)) (.leaf 0x23c1846e0e5))
      (.fork (.leaf 0x153144d508b) (.leaf 0x59411024400d063410909)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e14b81) (.leaf 0x350cc652a3c9bd)) (.leaf 0x163d49051e7)) (.fork
      (.fork (.leaf 0x642ca73) (.leaf 0x1d335a41651592553c4cec9f1251893a)) (.leaf 0x168054b093f)))
      (.fork (.fork (.fork (.leaf 0x252e94b252a94a2526) (.leaf 0x224b540907e394cde5))
      (.leaf 0x1e4d5955623)) (.fork (.leaf 0x252134e4d07) (.leaf 0x54e152e4cccf3432309e4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e4538b) (.leaf 0x441d0f63418b38)) (.leaf 0x179953dd49b))
      (.fork (.leaf 0x21192f64b93) (.leaf 0x895a1027eb8e71))) (.fork (.fork (.fork
      (.leaf 0x58248c9) (.leaf 0x592563a58a510633ecb43)) (.leaf 0x291179c5e67)) (.fork
      (.leaf 0x890cf99) (.leaf 0x6f69367))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e28f883e18f84) (.leaf
      (words [0x5e23d88e1218484d, 0xcf433c8b8e2e30a, 0x3d90753e7ce5f33f, 0x14e413864e0d2564,
      0x64058e94dd535d3a, 0xedfa27e81f895959, 0x223c88]))) (.leaf 0x162f4e1d341)) (.fork (.fork
      (.leaf 0x14d32e2cb3f) (.leaf 0xdee)) (.leaf 0x1bac69612603ee0bbd))) (.fork (.fork (.fork
      (.leaf 0x23a3) (.leaf 0x890e10e83b5f9d7e5525a4960e5a3418cde2e28b88297c9d326a49a1))
      (.leaf 0x25255a25657)) (.fork (.leaf 0x83bce5b) (.leaf 0x69d912a3f58bd9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x68a5a27) (.leaf 0x54094f84cd8b3e)) (.leaf 0x20f153f54df)) (.fork
      (.leaf 0x168534e4c99) (.leaf 0x12684979077274087c))) (.fork (.fork (.fork
      (.leaf 0xcfb294c9a9) (.leaf 0x212684894e14cf4def25048f1)) (.leaf 0x25298a06245)) (.fork
      (.leaf 0x1fdf450d0df) (.leaf 0x7939e4c7921e46))))))

/-- A part of `db9_285`. -/
def db9_285_36 : Bank ℕ :=
  .fork db9_285_34 db9_285_35

/-- A part of `db9_285`. -/
def db9_285_37 : Bank ℕ :=
  .fork db9_285_33 db9_285_36

/-- A part of `db9_285`. -/
def db9_285_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x944250e943250a))
      (.leaf 0x83e50e9)) (.fork (.fork (.leaf 0xf3527949bd) (.leaf 0x83c163b43c8cf62bf8a63))
      (.leaf 0x9ee27909bc26a0843))) (.fork (.fork (.fork (.leaf 0x1b926e41b8e6e31b8a)
      (.leaf 0x223b58ece53274c9ab21000f3)) (.leaf 0x223d53d54eb)) (.fork (.leaf 0x1ba7342ccc5)
      (.leaf 0x1fb47ea90d92e308e4)))) (.fork (.fork (.fork (.fork (.leaf 0x3fa8fe8) (.leaf
      (words [0x7c218484d210c0f3, 0x8b8c26a08ea23848, 0x3713864e0cf952e3, 0xd7e4563b58d94e25,
      0x83a5f9]))) (.leaf 0x16794f4533b)) (.fork (.fork (.leaf 0x15392fb4b39) (.leaf 0x14cd))
      (.leaf 0xf803dd8c67))) (.fork (.fork (.fork (.leaf 0xa352384841) (.leaf 0x490d0773cfc0f3))
      (.leaf 0x20ed5e8578d)) (.fork (.leaf 0x250739cce5f) (.leaf 0x79e928634dc93a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fbcbed) (.leaf 0x5a454cc3df4f41379cc99))
      (.leaf 0x1f8148e522f)) (.fork (.fork (.leaf 0x1fdb2a6ca37) (.leaf 0x1a85693161154cd1e0))
      (.leaf 0x57d95ec4ce909237a89f1))) (.fork (.fork (.fork (.leaf 0x1537) (.leaf 0xde526a00f3))
      (.leaf 0x1fc559e5629)) (.fork (.leaf 0x14b1383cde5) (.leaf 0x7f61fce4e04f843370a34)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14b252c14ae52b14aa)
      (.leaf 0x224088fa0f47e4563b53d14e1493523743d8afc2960a56274c9a923a80f3))
      (.leaf 0x1a5954254af)) (.fork (.leaf 0x23c12f64ba7) (.leaf 0xd0a3400c65))) (.fork (.fork
      (.fork (.leaf 0x1a2d23bc8bf) (.leaf 0x1fb16899511535d4bc52e93bf4e0522e4368fc23f00f862f14b8f))
      (.leaf 0x23a97eadf91)) (.fork (.leaf 0x121142f5077) (.leaf 0x4969250)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x284ca0f) (.leaf 0x14ab)) (.leaf 0x138348bd1d5)) (.fork
      (.fork (.leaf 0x57c49f5) (.leaf 0x2243441d0f2)) (.leaf 0x58f14e843b0f9833c08fb))) (.fork
      (.fork (.fork (.leaf 0x2128849a124848a120) (.leaf 0x228189c62455a4163d49051ed2e74a53274c841))
      (.leaf 0x1a2758ad603)) (.fork (.leaf 0x20f3341cce9) (.leaf 0x23c68ef124b3950d00)))) (.fork
      (.fork (.fork (.fork (.leaf 0x490d241)
      (.leaf 0x14fe53753ab47a11de47751d54204df12e2cb3a27c09e5274c87d)) (.leaf 0x23c14f4539f))
      (.fork (.leaf 0x6e44ba3) (.leaf 0x33d8cec3388c5d))) (.fork (.fork (.fork
      (.leaf 0x1255242487d) (.leaf 0x595164e591963d57c924e4931241474d0f743b10e8394cdf02d089ef))
      (.leaf 0x20e96e5db81)) (.fork (.leaf 0x1cd33e2cf77) (.leaf 0x1fb0437cb8828d08e0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3800dfe) (.leaf 0x59f967447b0b48))
      (.leaf 0x14d34e1d333)) (.fork (.fork (.leaf 0x432cb79) (.leaf 0x1533))
      (.leaf 0x583960447a8b45))) (.fork (.fork (.fork (.leaf 0x1e1f) (.leaf 0x163d5370de52ce00f3))
      (.leaf 0x22435945643)) (.fork (.leaf 0x16873a3cdef) (.leaf 0x14a24cc108837809eb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x598565b) (.leaf 0x83ccb9523b484b)) (.leaf 0x1f9f53fd4d7))
      (.fork (.leaf 0x14d3338cc8d) (.leaf 0x24f48e80fbb))) (.fork (.fork (.fork
      (.leaf 0x23d525148ff) (.leaf 0x9455fc758c552a54a14d8534939a4cf4b38)) (.leaf 0x2521849e0ef))
      (.fork (.leaf 0x1b7943650bb) (.leaf 0x5891622587961c))))))

/-- A part of `db9_285`. -/
def db9_285_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930) (.leaf 0x192c3d50cac))
      (.leaf 0x8ec50fd)) (.fork (.fork (.leaf 0x1257297c9d3) (.leaf 0xb45))
      (.leaf 0x58194b232e88b9))) (.fork (.fork (.fork (.leaf 0x1e8a7a21e867a11e82)
      (.leaf 0x224353f54e1496925829749ea27a09d1)) (.leaf 0x25115485503)) (.fork
      (.leaf 0x1f913404cdd) (.leaf 0x13d64f311d3)))) (.fork (.fork (.fork (.fork (.leaf 0x43f50f9)
      (.leaf 0x8922242595950254014fe53a510633dc909)) (.leaf 0x7f4d387)) (.fork (.fork
      (.leaf 0x163b2e7cb49) (.leaf 0x161a)) (.leaf 0x7929cf64ea9256341c90a))) (.fork (.fork (.fork
      (.leaf 0xdd92224861) (.leaf 0x18dd)) (.leaf 0x1f9f693da27)) (.fork (.leaf 0x4e64f9d)
      (.leaf 0x6e613643da48c4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3404cfb) (.leaf
      (words [0x993234a992a449bf, 0xcf373c84de734d8c, 0xf08f7d3ddcf523cf, 0x9450d13343410743,
      0x68954e54c3528928, 0x99e8074919345a45, 0x94]))) (.leaf 0x8ed5251)) (.fork (.fork
      (.leaf 0x25292a64a5d) (.leaf 0x594563a4cdcdef)) (.leaf 0x190e5ee93be39b8a73))) (.fork (.fork
      (.fork (.leaf 0x1937) (.leaf 0x89154f5394cde533c8b38274c0f3)) (.leaf 0x210f59d5631)) (.fork
      (.leaf 0x1607383cdf1) (.leaf 0x57d08b3)))) (.fork (.fork (.fork (.fork (.leaf 0x54ad525)
      (.leaf 0x163a53d4e532e98afd274c9ab21000f3)) (.leaf 0x1e4953f54cb)) (.fork
      (.leaf 0x108b323cc71) (.leaf 0x17a85e78f492d408a8))) (.fork (.fork (.fork
      (.leaf 0x20e524048eb) (.leaf 0x226d59e163b)) (.leaf 0x224b83be0dd)) (.fork
      (.leaf 0x14d7436d08b) (.leaf 0x943125a4960e5a3418bb2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cfcb39) (.leaf 0x179c47dca59)) (.leaf 0x15f347dd1ed)) (.fork (.fork
      (.leaf 0x62c4a1d) (.leaf 0xb9d)) (.leaf 0x59e952644a8fd634b8937))) (.fork (.fork (.fork
      (.leaf 0x2510943a50c942a508) (.leaf 0x53f94f443dce5d3794b3826a00f3)) (.leaf 0x1d1559c5617))
      (.fork (.leaf 0x23c134b4cfb) (.leaf 0x114244e107f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4da13664d91362) (.leaf 0x43dce533794d0626a899f23fc8f821f4843))
      (.leaf 0x1679549548f)) (.fork (.leaf 0x20e52ea4b97) (.leaf 0x88f20e87e5124c3954a54))) (.fork
      (.fork (.fork (.leaf 0x54a4937) (.leaf
      (words [0xea2d24a4127ac9e8, 0xcf3f3c58d0733b0c, 0x4f1139441d0893e3, 0xe5a11503523d3314,
      0x251]))) (.leaf 0x20f77935e2f)) (.fork (.leaf 0x83dcf93) (.leaf 0x16844cecf4032609f0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d64f57) (.leaf 0x1f95592562e58b0a5527d09f2))
      (.leaf 0x54f5337)) (.fork (.fork (.leaf 0x14d32e2cb39) (.leaf 0x1101))
      (.leaf 0x1b98691124c43e0ba9))) (.fork (.fork (.fork (.leaf 0x84bc0f5)
      (.leaf 0x2399890e10e59f1676496925843d8e5a3938d062bf4a5f27d49a9)) (.leaf 0x250559a5657))
      (.fork (.leaf 0x7f74e9b) (.leaf 0x6e5924a43d8ba9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18fe63f18fa63e18f6) (.leaf 0x223d53d54e949411e247809ea27a09d1))
      (.leaf 0x20e953d54e1)) (.fork (.leaf 0x164f341cc97) (.leaf 0xe7239a0dc3))) (.fork (.fork
      (.fork (.leaf 0xcb528349a9) (.leaf 0x23d68ee5fbd4cdd1223f38de62e2cb3e2bf4a54250492a))
      (.leaf 0x251b89c6243)) (.fork (.leaf 0x7ead0df) (.leaf 0x7349cd07339cca))))))

/-- A part of `db9_285`. -/
def db9_285_40 : Bank ℕ :=
  .fork db9_285_38 db9_285_39

/-- A part of `db9_285`. -/
def db9_285_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23bc8eb) (.leaf 0xd4134dcc65))
      (.leaf 0x224344050f3)) (.fork (.fork (.leaf 0x44b4a8b) (.leaf 0x14d72e64b38))
      (.leaf 0x11e847790763c8887f))) (.fork (.fork (.fork (.leaf 0x73e5cf7)
      (.leaf 0x83c20e653f94f4534d39a3e54b382bfca3f26ac8ea)) (.leaf 0x239b53fd4f5)) (.fork
      (.leaf 0x78a4ced) (.leaf 0x94124fa440ca60)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43510d243410ce) (.leaf 0xba22e60b8e)) (.leaf 0x1ba14ea5363)) (.fork (.fork
      (.leaf 0x16332e4cb43) (.leaf 0xd01)) (.leaf 0x1624586934047b0c99))) (.fork (.fork (.fork
      (.leaf 0xba723fc84b) (.leaf 0x5991649585d4fe4d051e743dc0f3)) (.leaf 0x20e963c58dd)) (.fork
      (.leaf 0x11e93d04f23) (.leaf 0x224283b8e5d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32e8cb832d8cb4) (.leaf 0x251e54e54fd3234a5c)) (.leaf 0x20ef495d237)) (.fork (.fork
      (.leaf 0x22432974a4b)
      (.leaf 0x7e05b7a689962b53854b852b949148e4f863e14f363388ce032f8cb4325cb89))
      (.leaf 0x18e65e4939643b8a49))) (.fork (.fork (.fork (.leaf 0x168f) (.leaf 0x43510ca))
      (.leaf 0x20e55935633)) (.fork (.leaf 0x53b4de7) (.leaf 0x23d68f313a133f0a54)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14e453894e053794dc) (.leaf 0x84d21000f3)) (.leaf 0x1bdb54e54bb))
      (.fork (.leaf 0xf353234c65) (.leaf 0x125a4940f21))) (.fork (.fork (.fork
      (.leaf 0x1cc3235c8cd) (.leaf 0x341cbb32bf4a5f)) (.leaf 0x23d77f6df95)) (.fork
      (.leaf 0x136542f5081) (.leaf 0x1a6c4494fd1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29c8a70) (.leaf 0x3d04c9931949f1)) (.leaf 0x14df48dd1dd)) (.fork (.fork
      (.leaf 0x1647294c9ef) (.leaf 0x14e843f4cfa)) (.leaf 0x165a5418fb63438915))) (.fork (.fork
      (.fork (.leaf 0x8e9e3a5) (.leaf 0x89160f1394cde53374b432bfca8b)) (.leaf 0x1b9b593560f))
      (.fork (.leaf 0x2243342ccf3) (.leaf 0x251893c221c842)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a4d291) (.leaf 0x1f95592524d479cdef)) (.leaf 0x162b534d48f)) (.fork
      (.leaf 0x1f9d2ec4b89) (.leaf 0x58e96305898def))) (.fork (.fork (.fork (.leaf 0x534c8e1)
      (.leaf 0x592563253f524343dce5d37949d1)) (.leaf 0x1fd574b5cd3)) (.fork (.leaf 0x7e5cf8b)
      (.leaf 0x7f1122d3370b88))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x39e0e76)
      (.leaf 0x165654094fe440490b)) (.leaf 0x14dd4e2d337)) (.fork (.fork (.leaf 0x13972e7cb31)
      (.leaf 0xa5f)) (.leaf 0x6e11a3048e10e43e40b95))) (.fork (.fork (.fork (.leaf 0x1fcf)
      (.leaf 0x94923d08f22126848a12083a564b4cf4b9927c8940)) (.leaf 0x22815a4563b)) (.fork
      (.leaf 0x1ba53974e19) (.leaf 0x64a91323a28a8f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e0d77f) (.leaf 0x58e8e53274c9a821000f3)) (.leaf 0x1fc7549d4d7)) (.fork
      (.leaf 0x1513346cc8f) (.leaf 0x251e8f28fdf2f8893a))) (.fork (.fork (.fork
      (.leaf 0xb9328fc99f) (.leaf 0x8f560f14cc4f9d3e20df12d088e5)) (.leaf 0x239b890e23b)) (.fork
      (.leaf 0x1f8143950db) (.leaf 0x6449910643190a))))))

/-- A part of `db9_285`. -/
def db9_285_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26a89a8)
      (.leaf 0x5a3168a5a116824d04b49)) (.leaf 0x251b44bd107)) (.fork (.fork (.leaf 0x14d328dc9e5)
      (.leaf 0x223e88f20ea83a164058e963658c14df4ce8cfe33a0c972e648e6))
      (.leaf 0x58a14d44360f8433708e1))) (.fork (.fork (.fork (.leaf 0x1fd47f49fd07f39fcc)
      (.leaf 0x8e6e24588ecb9d)) (.leaf 0x179158ed5f3)) (.fork (.leaf 0x1fbd3494cdf)
      (.leaf 0x1fc67ef122d3378b8a)))) (.fork (.fork (.fork (.fork (.leaf 0x478d1dd) (.leaf
      (words [0x2133b4b9f2bf40f3, 0xd0773e70f9a3cdcf, 0xcdd24243c10ee438, 0xb53854ba52d94b04,
      0xa3068b163953d54e, 0x1]))) (.leaf 0x84c5391)) (.fork (.leaf 0x688cb8b)
      (.leaf 0x1e7c74a128834e493c))) (.fork (.fork (.fork (.leaf 0x43a48ef)
      (.leaf 0x592533c48e51e841d8de52ce09d3)) (.leaf 0x23b969b5a45)) (.fork (.leaf 0x153b3facf37)
      (.leaf 0x9448fd9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3508d40)
      (.leaf 0x169154f9142)) (.leaf 0xa47d28d)) (.fork (.fork (.leaf 0xd2d2f64afd)
      (.leaf 0x16482fbc946)) (.leaf 0xcbe32d0c6e3190aff))) (.fork (.fork (.fork (.leaf 0x1b8f)
      (.leaf 0x224553d54dc394cde534140f3)) (.leaf 0x223b593563b)) (.fork (.leaf 0x590cdef)
      (.leaf 0x53f91023418909)))) (.fork (.fork (.fork (.fork (.leaf 0x586d615) (.leaf
      (words [0x4b28b89ab26848be, 0x4cb832d8ba02bf4a, 0x8b135e38a8cf433b, 0xd6e49b8c68c1a2e6,
      0x7891cd]))) (.leaf 0x1f9153d54d3)) (.fork (.leaf 0x4964d0b)
      (.leaf 0x7e71f924e00f852e208e0))) (.fork (.fork (.fork (.leaf 0x223b23fc8f5)
      (.leaf 0x8f0567943d8b38)) (.leaf 0x23d584b60e7)) (.fork (.leaf 0x162b436d095)
      (.leaf 0x52c94b052b94aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e88ba02e78b9c) (.leaf 0x69610b3284c8bf)) (.leaf 0x59dd1e7)) (.fork (.fork
      (.leaf 0x1a4d2974a0d) (.leaf 0x94a5d30594553c54e4d002fa4a5f27c4946251093b))
      (.leaf 0x5a4953e450894b))) (.fork (.fork (.fork (.leaf 0x1499)
      (.leaf 0x14ff53713313974de533c89d321040f3)) (.leaf 0x1f7f58c562b)) (.fork
      (.leaf 0xfeb3a5cdbb) (.leaf 0x5a496884cf49f4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ead3a9) (.leaf 0x58ed4f543dce5334188ff21340f3)) (.leaf 0x18f953f54a3)) (.fork
      (.leaf 0x223d2ea4b9f) (.leaf 0x226e8469fc63a04a86))) (.fork (.fork (.fork (.leaf 0x58dc8f1)
      (.leaf 0x164958e933c2e60b382a2c8e5)) (.leaf 0x20ed7e45f81)) (.fork (.leaf 0x8eecfd1)
      (.leaf 0x8f513a133e8a52))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e54f93)
      (.leaf 0x3e489ab23ec87c218484d21000f3)) (.leaf 0x16314e35341)) (.fork (.fork
      (.leaf 0x14dd2e54b3f) (.leaf 0x1643)) (.leaf 0x1bca69d912a3f58bd9))) (.fork (.fork (.fork
      (.leaf 0x2509) (.leaf 0x53d4e532bf80f3)) (.leaf 0x291159e566f)) (.fork (.leaf 0x88fce53)
      (.leaf 0x6310caf)))) (.fork (.fork (.fork (.fork (.leaf 0x1a486919a446909a40)
      (.leaf 0x224588ee0e57e81f95593963b53d14e94e00f8b2e608e7)) (.leaf 0x210554454df)) (.fork
      (.leaf 0x632ccb1) (.leaf 0x166a59810932d209f4))) (.fork (.fork (.fork (.leaf 0xd412a649a9)
      (.leaf 0x14ea5380def2e78b38)) (.leaf 0x25218f26399)) (.fork (.leaf 0x20e543e50e7)
      (.leaf 0x7f01fbe7ef1fb8))))))

/-- A part of `db9_285`. -/
def db9_285_43 : Bank ℕ :=
  .fork db9_285_41 db9_285_42

/-- A part of `db9_285`. -/
def db9_285_44 : Bank ℕ :=
  .fork db9_285_40 db9_285_43

/-- A part of `db9_285`. -/
def db9_285_45 : Bank ℕ :=
  .fork db9_285_37 db9_285_44

/-- A part of `db9_285`. -/
def db9_285_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21fc87d) (.leaf 0x8f423ce8f323c8))
      (.leaf 0x20ef44050e9)) (.fork (.fork (.leaf 0x3974a61) (.leaf 0x22642e78b38))
      (.leaf 0x2a71a476913))) (.fork (.fork (.fork (.leaf 0x6dfdb7b)
      (.leaf 0x223b58ed4f43e4ce53274c9ab210c0f3)) (.leaf 0x211f54954dd)) (.fork
      (.leaf 0x1b8933b4cc5) (.leaf 0x1d0e74110c52de8a26)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f44fcd) (.leaf 0x83a564958e163658c0a5527d09f2)) (.leaf 0x16614ee5341)) (.fork
      (.fork (.leaf 0x15272f6cb3b) (.leaf 0x14ca)) (.leaf 0xb842de8aff))) (.fork (.fork (.fork
      (.leaf 0x9a12134843) (.leaf 0x7e556492ce00f3)) (.leaf 0x1d2b5f7576d)) (.fork
      (.leaf 0x23a739a4e53) (.leaf 0x79993c6348c926))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f9cbe3) (.leaf 0x2bcd3facd433194a8f)) (.leaf 0x1a394905205)) (.fork (.fork
      (.leaf 0x1f952954a37) (.leaf 0x1f916a09a7c594553344e4def3400a5e))
      (.leaf 0x52894984cc108837809eb))) (.fork (.fork (.fork (.leaf 0x1507)
      (.leaf 0x53d4de52ce09d126ac0f3)) (.leaf 0x1f9d5945629)) (.fork (.leaf 0x4964e5f)
      (.leaf 0x1a8669f135d)))) (.fork (.fork (.fork (.fork (.leaf 0x149e527149a5261496)
      (.leaf 0x163b5394b8e2ce0afc)) (.leaf 0x1a4753dd4b1)) (.fork (.leaf 0x22872fccba3)
      (.leaf 0xa5e29509bf2680842))) (.fork (.fork (.fork (.leaf 0x5a2c94b)
      (.leaf 0x7e7565137bca5d)) (.leaf 0x239b7e75f91)) (.fork (.leaf 0x11e7424d075)
      (.leaf 0x110243e1080)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27cc9f1)
      (.leaf 0x16512ce0a9b297ca522684946)) (.leaf 0x134f47ed1d3)) (.fork (.fork
      (.leaf 0x1503298c9eb) (.leaf 0x58c14e8)) (.leaf 0x58d14e04390f9033a08f1))) (.fork (.fork
      (.fork (.leaf 0x8456111) (.leaf 0x14fe53f54e8534ce533794b3827949d326a00f3))
      (.leaf 0x19395a455fb)) (.fork (.leaf 0x20ef341cce7) (.leaf 0x226e899124333c8b9e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4891222) (.leaf
      (words [0xd3268090923ec87d, 0xcb3f2ce89f027949, 0x7791dd43dcdf12e2, 0x495925449091e84,
      0x4dd535d3ab4e0533, 0x7df9159594f553ad, 0x89222427e]))) (.leaf 0x89fd39b)) (.fork
      (.leaf 0x6e04b99) (.leaf 0x2e88b982e38b09))) (.fork (.fork (.fork (.leaf 0x124123d487d)
      (.leaf 0x164958f563153f133a490d237474d0f7379ca5427ac9d3)) (.leaf 0x1f916e65b79)) (.fork
      (.leaf 0x1a073d9cf5d) (.leaf 0x6eb10bb28608c4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37bcded) (.leaf 0x598150c3ef0d14)) (.leaf 0x14d34e15331)) (.fork (.fork
      (.leaf 0x3e54b97) (.leaf 0x94b)) (.leaf 0x52e94b04780b3b))) (.fork (.fork (.fork
      (.leaf 0x1cff) (.leaf 0x14f537940f3)) (.leaf 0x2243593d63d)) (.fork (.leaf 0x164f3974df1)
      (.leaf 0x54b093f)))) (.fork (.fork (.fork (.fork (.leaf 0x5935649)
      (.leaf 0x891623b5959647590d64058e94f5537538643d8d062e9cba0294c9a1)) (.leaf 0x1f9d540d4d3))
      (.fork (.leaf 0x14a332acc8d) (.leaf 0x891a23c4e58f9b2e788f6))) (.fork (.fork (.fork
      (.leaf 0x23c925048ff) (.leaf 0x16783794a8b)) (.leaf 0x251984660ef)) (.fork
      (.leaf 0x1a0742ed0b1) (.leaf 0x57c95f057b95ec))))))

/-- A part of `db9_285`. -/
def db9_285_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247891c) (.leaf 0x15123f08d1a))
      (.leaf 0x8e850f7)) (.fork (.fork (.leaf 0x1243292c9d3) (.leaf 0xafe)) (.leaf 0x15f452808b3)))
      (.fork (.fork (.fork (.leaf 0x79a5e67) (.leaf 0x3794b38274c9a821000f3))
      (.leaf 0x23d954f54f7)) (.fork (.leaf 0x1f7f339ccdd) (.leaf 0xfda3f40f21)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43f10fa43e10f6)
      (.leaf 0x88f1f9c58e963053711dd474d0ef41d4e532ea48f621f484d)) (.leaf 0x1f9f4ead383)) (.fork
      (.fork (.leaf 0x163b2e84b45) (.leaf 0x1e4e)) (.leaf 0x1e327378cf5))) (.fork (.fork (.fork
      (.leaf 0x33d48f9) (.leaf 0xf3)) (.leaf 0x1cf7693da13)) (.fork (.leaf 0x4e1cf89)
      (.leaf 0x5e60f4d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33d4cf3) (.leaf
      (words [0xee2a64a2c27489a9, 0x8f373974cab3234b, 0x3e50d0433907f3d2, 0x15871539450d1004,
      0x7a65e9179d5a4565, 0x99e847a09e465f61, 0x94]))) (.leaf 0x22774a1d241)) (.fork (.fork
      (.leaf 0x25132a2ca5d) (.leaf 0x1651590964058e1636394cde7)) (.leaf 0x63e97a64ea91023968a63)))
      (.fork (.fork (.fork (.leaf 0x18fb) (.leaf 0x1f9153f54e943a0e533794cec))
      (.leaf 0x20ef5945639)) (.fork (.leaf 0x15353a44de7) (.leaf 0xa9eaa704f44fd634b8a86)))) (.fork
      (.fork (.fork (.fork (.leaf 0x545d511) (.leaf 0x14f553a524d394cde5294c9d3))
      (.leaf 0x1d3354ed4c3)) (.fork (.leaf 0xfe134e4c67) (.leaf 0x165659313403cfcb48))) (.fork
      (.fork (.fork (.leaf 0x1fcd24ec8e7) (.leaf 0x83bdf9558e8b382a2ca59)) (.leaf 0x223d83a60df))
      (.fork (.leaf 0x14a3429d089) (.leaf 0x74513c84f1892d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c20b06) (.leaf 0x341cafc)) (.leaf 0x547d1e3)) (.fork (.fork
      (.leaf 0x5e64a59) (.leaf 0x53a0947)) (.leaf 0x167c54a112c3f60931))) (.fork (.fork (.fork
      (.leaf 0x8f6e3d7) (.leaf 0x89154fe394cde52ce09d326a00f3)) (.leaf 0x1cf1593561b)) (.fork
      (.leaf 0x239b341ccfd) (.leaf 0xe963a30dd736e8c5c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4d4134e) (.leaf 0x58ece53274c9ab21f484d210c0f3)) (.leaf 0x165d5425491)) (.fork
      (.leaf 0x20e72e9cb93) (.leaf 0x1e3878b9e2438a4a2e))) (.fork (.fork (.fork (.leaf 0x53bc8f9)
      (.leaf 0x890d50053f14e9)) (.leaf 0x267774add03)) (.fork (.leaf 0x8394f95)
      (.leaf 0x15384cc4f3432309e4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cd8f34)
      (.leaf 0x3e4c9a8239487c218484d21000f3)) (.leaf 0x152b4f5d337)) (.fork (.fork
      (.leaf 0x52ecb3f) (.leaf 0x43e0de6)) (.leaf 0x1b96690924a43d8ba7))) (.fork (.fork (.fork
      (.leaf 0x846c0f5) (.leaf 0x3794b3829740f3)) (.leaf 0x23d55a35647)) (.fork (.leaf 0x7eace69)
      (.leaf 0x1a3a49090ee3e68b9f)))) (.fork (.fork (.fork (.fork (.leaf 0x634d8d1)
      (.leaf 0x223b53d54e9394ca4927a89e8)) (.leaf 0x20e953c54dd)) (.fork (.leaf 0x163533a4c99)
      (.leaf 0xd1a3440c6f2bf89aa))) (.fork (.fork (.fork (.leaf 0xc8d27949a9)
      (.leaf 0x224a892223e83bd64c591d64058e94fd53d54ee53b14d34378ce22d24afe))
      (.leaf 0x250b898e245)) (.fork (.leaf 0x1f9d44050d9) (.leaf 0x6e71b9a6e61b96))))))

/-- A part of `db9_285`. -/
def db9_285_48 : Bank ℕ :=
  .fork db9_285_46 db9_285_47

/-- A part of `db9_285`. -/
def db9_285_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e1) (.leaf 0x94624f0842))
      (.leaf 0x224344050ef)) (.fork (.fork (.leaf 0x434ca31) (.leaf 0x14df5358b38))
      (.leaf 0xdf03798861))) (.fork (.fork (.fork (.leaf 0x1ce67391ce27381cde)
      (.leaf 0x53ad4e14cc4e5d3794a5d274c0f3)) (.leaf 0x226554754eb)) (.fork (.leaf 0x740cd15)
      (.leaf 0x8eca3a843e4a58)))) (.fork (.fork (.fork (.fork (.leaf 0x431d0c5)
      (.leaf 0x890223e4934a5329249d1)) (.leaf 0x1b7b4e0d365)) (.fork (.fork (.leaf 0x162f2e3cb49)
      (.leaf 0x10ca)) (.leaf 0x1620585933c47a0c97))) (.fork (.fork (.fork (.leaf 0xb31222484d)
      (.leaf 0x1f952ce00f3)) (.leaf 0x1f9163d58d3)) (.fork (.leaf 0x11333f7cf17)
      (.leaf 0x1cd47328e21))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x32b4cab)
      (.leaf 0x16915a255313cdcbe9)) (.leaf 0x20df490d239)) (.fork (.fork (.leaf 0x223d2954a4b)
      (.leaf 0x23d533ec946)) (.leaf 0x18dc5e2138c4390a3f))) (.fork (.fork (.fork (.leaf 0x1667)
      (.leaf 0x150253d54d343d8e533794d0733e8b38)) (.leaf 0x20e75935631)) (.fork (.leaf 0x5374de7)
      (.leaf 0x23d48f2939f33e8a52)))) (.fork (.fork (.fork (.fork (.leaf 0x53354cb)
      (.leaf 0x53fd4e453894da53611e24780e5d27a89e827440f3)) (.leaf 0x1ba153f54b7)) (.fork
      (.leaf 0xdc531c4c5d) (.leaf 0x44090f84200f19))) (.fork (.fork (.fork (.leaf 0x1b9323ec8c9)
      (.leaf 0x4ead257242c887)) (.leaf 0x23c37f1df95)) (.fork (.leaf 0x133d4255081)
      (.leaf 0x2528940)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c)
      (.leaf 0x47b11e2)) (.leaf 0x14d348bd1dd)) (.fork (.fork (.leaf 0x163529049f1)
      (.leaf 0x22437e64cf633d0cec)) (.leaf 0x165253f9102341890b))) (.fork (.fork (.fork
      (.leaf 0x89e6277) (.leaf 0x892df9143dd0e8)) (.leaf 0x1b7d58bd60f)) (.fork
      (.leaf 0x22413404cf7) (.leaf 0xa9ba91a4a24e8a34d8be2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a3128a4a21286) (.leaf 0x163a26a084d21000f3)) (.leaf 0x15f5528d491)) (.fork
      (.leaf 0x1f912e9cb8d) (.leaf 0x4e693904e18dd9))) (.fork (.fork (.fork (.leaf 0x13a92424887)
      (.leaf 0x592563a4cf10f7394cb38)) (.leaf 0x25296f75ba1)) (.fork (.leaf 0x1f893e64f85)
      (.leaf 0x1670479cdec3260b44))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x397ce5d)
      (.leaf 0x8398f9d2cc48872134843)) (.leaf 0x14dd4e3d333)) (.fork (.fork (.leaf 0x133d2d14b31)
      (.leaf 0x1f90)) (.leaf 0x6de1a2448b10d83e10b8f))) (.fork (.fork (.fork (.leaf 0x1f9b)
      (.leaf 0x8e66243843967c59d964749692583968e4e3418cfa2ec89f5)) (.leaf 0x22775a1d63b)) (.fork
      (.leaf 0x6df4e19) (.leaf 0x17a64ea91023968a63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5a4d68d) (.leaf 0x590163a53d54e9534d3904cc4b44)) (.leaf 0x1fc754a54d3)) (.fork
      (.leaf 0x14eb33ccc8f) (.leaf 0x25188f113d43f54934))) (.fork (.fork (.fork
      (.leaf 0xb4327bc99f) (.leaf 0x89060ef59314fe53e10de3418d04)) (.leaf 0x291f84a6113)) (.fork
      (.leaf 0x1e4f441d0d5) (.leaf 0x5e8179e5e71798))))))

/-- A part of `db9_285`. -/
def db9_285_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c947) (.leaf 0xd43319c9ab))
      (.leaf 0x250d4485103)) (.fork (.fork (.leaf 0x52749eb) (.leaf 0x5924de6))
      (.leaf 0x161653090c63dc88cf))) (.fork (.fork (.fork (.leaf 0x7f05fbd) (.leaf 0x14f853d94f4))
      (.leaf 0x175358155ed)) (.fork (.leaf 0x1fad3454ce3) (.leaf 0x167e59d11e937c0b48)))) (.fork
      (.fork (.fork (.fork (.leaf 0x44e5133) (.leaf 0xcf633b0ce2)) (.leaf 0x848538b)) (.fork
      (.leaf 0x16932fccb49) (.leaf 0x1e7274793d234bc932))) (.fork (.fork (.fork (.leaf 0x43748e5)
      (.leaf 0x49051d33974de52ce09d3)) (.leaf 0x223d6915a3b)) (.fork (.leaf 0x14e93e64f35)
      (.leaf 0x250a4f18fcd2f38926))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x347cd1b)
      (.leaf 0x153e54f0d43323cc67)) (.leaf 0x25214a25257)) (.fork (.fork (.leaf 0xd0f2eecafd)
      (.leaf 0x133d3794946)) (.leaf 0xa1c284899f))) (.fork (.fork (.fork (.leaf 0x1b63)
      (.leaf 0x88ed63d53f14f5534d0f6394cd06)) (.leaf 0x211f59fd639)) (.fork (.leaf 0x58dcdf1)
      (.leaf 0x58e88f9)))) (.fork (.fork (.fork (.fork (.leaf 0x581d605)
      (.leaf 0x22456e79b8d595563d5839608540d4e952e94b8)) (.leaf 0x1f8153854d7)) (.fork
      (.leaf 0x47d4ca7) (.leaf 0x7921e3e4dd8f7d2df88d6))) (.fork (.fork (.fork
      (.leaf 0x211f24dc8f1) (.leaf 0x20ef44010f634b8b382a2ca59)) (.leaf 0x23c784660e5)) (.fork
      (.leaf 0x160342cd095) (.leaf 0x23d433e8a52)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e3cb8b) (.leaf 0x59dcdef)) (.leaf 0x165149551e7)) (.fork (.fork (.leaf 0x64cca99)
      (.leaf 0x1d335a4165154f09f1251893a)) (.leaf 0x5a4953e4508945))) (.fork (.fork (.fork
      (.leaf 0x2920a47a91ca46a918) (.leaf 0x83a54f953d14d34cd933247790f83794cfe33f0cfa))
      (.leaf 0x1e7b5a0d61f)) (.fork (.leaf 0x291d34e4d25) (.leaf 0x5a396844cecf4032609f0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e6d395) (.leaf 0x58e8e5326a484d210c0f3))
      (.leaf 0x18d3534d4a3)) (.fork (.leaf 0x212d2fb4b93) (.leaf 0x22628439fba39e4a7a))) (.fork
      (.fork (.fork (.leaf 0x58bc8e5) (.leaf 0x223c83bda4e534d39044090ee3e7cd062ce0aff27448fb))
      (.leaf 0x20e57e5df81)) (.fork (.leaf 0x22693f44f9f) (.leaf 0x1fd84e1cf843370a34))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3e50f923e40f8e) (.leaf 0x14dd4e5d3804cc90ef41d4dd9))
      (.leaf 0x16314e3d33d)) (.fork (.fork (.leaf 0x14df2e4cb39) (.leaf 0x11ed))
      (.leaf 0x1bbe69a911e3f28bcf))) (.fork (.fork (.fork (.leaf 0x23cb)
      (.leaf 0x1f9559254f85358e532bf80f3)) (.leaf 0x252f5a4d657)) (.fork (.leaf 0x83dce5d)
      (.leaf 0x53293304770c8d)))) (.fork (.fork (.fork (.fork (.leaf 0x68c5a2f)
      (.leaf 0x164858ed50253e14e54e18b3e)) (.leaf 0x20fd54254e1)) (.fork (.leaf 0x5db4ca7)
      (.leaf 0x1510541908b2ce09e4))) (.fork (.fork (.fork (.leaf 0xd2329ec9a9)
      (.leaf 0x163b2e78b45)) (.leaf 0x291989de265)) (.fork (.leaf 0x20e543dd0e5)
      (.leaf 0x7e61f967e51f90))))))

/-- A part of `db9_285`. -/
def db9_285_51 : Bank ℕ :=
  .fork db9_285_49 db9_285_50

/-- A part of `db9_285`. -/
def db9_285_52 : Bank ℕ :=
  .fork db9_285_48 db9_285_51

/-- A part of `db9_285`. -/
def db9_285_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23148c3) (.leaf 0x9f0a7c09ef27ba))
      (.leaf 0x211f44bd0e9)) (.fork (.fork (.leaf 0xf7d28b49bf) (.leaf 0x22642d14b38))
      (.leaf 0x2d10b3a2bf884b))) (.fork (.fork (.fork (.leaf 0x6eb5bab)
      (.leaf 0x224488e93943e78f9c2e708f4)) (.leaf 0x224353f54eb)) (.fork (.leaf 0x7354ced)
      (.leaf 0x841a0fc43a4b9429008ec)))) (.fork (.fork (.fork (.fork (.leaf 0x4229088)
      (.leaf 0x892e23b342ccfc33d0cf2)) (.leaf 0x1a2b4e1d35f)) (.fork (.fork (.leaf 0x5814b49)
      (.leaf 0x1688)) (.leaf 0x10d44328c71))) (.fork (.fork (.fork (.leaf 0xa5323fc841)
      (.leaf 0xf4132649f1)) (.leaf 0x25295f857a5)) (.fork (.leaf 0x10773c8cf19)
      (.leaf 0x14dc5348de5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3198c64)
      (.leaf 0x5a454cc3f84f7d379cc8d)) (.leaf 0x1f91492d22f)) (.fork (.fork (.leaf 0x20e5294ca41)
      (.leaf 0x74cd690594553c27c4946)) (.leaf 0x18c05db10c83880a23))) (.fork (.fork (.fork
      (.leaf 0x160d) (.leaf 0x88ed4fd53d54eb5370e533794b38274c0f3)) (.leaf 0x20dd58ed631)) (.fork
      (.leaf 0x534cde1) (.leaf 0x1fd67f31385)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14bc52e94b852d94b4) (.leaf 0x20e57e814d7495925448b110743d90f23e10d062e30b88))
      (.leaf 0x1b7b535d4b9)) (.fork (.leaf 0x250d2f44bb3) (.leaf 0xe5c3948db9))) (.fork (.fork
      (.fork (.leaf 0x1a4f242c8bb) (.leaf 0x16492d0cb38)) (.leaf 0x23bd7f05f99)) (.fork
      (.leaf 0x124143b5075) (.leaf 0x3f18fbc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x289ca23) (.leaf 0x168244c8fde34d893e)) (.leaf 0x1397490d1d5)) (.fork (.fork
      (.leaf 0x57ec9f5) (.leaf 0x14e85358e55)) (.leaf 0x164c53e10fc34008ff))) (.fork (.fork (.fork
      (.leaf 0x224a89222468912242) (.leaf 0x250e898e24583cd63d58acde5298ca4926a099e))
      (.leaf 0x1a455925603)) (.fork (.leaf 0x20ef341cced) (.leaf 0x8f023b64944e4e33e8ba6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x494524d) (.leaf 0x22433428cf7)) (.leaf 0x9f3d3bf)) (.fork
      (.leaf 0x6f84bf3) (.leaf 0x3e78f943e28dbb))) (.fork (.fork (.fork (.leaf 0x13792364889)
      (.leaf 0x5919631493124143d8b38292c9ef)) (.leaf 0x22456e85b8d)) (.fork (.leaf 0x73e4f77)
      (.leaf 0x8e810fb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3954e4f)
      (.leaf 0x523d093422cf3f)) (.leaf 0x14d34e0d337)) (.fork (.fork (.leaf 0x44e4be7)
      (.leaf 0x3974de7)) (.leaf 0x1b626838b79))) (.fork (.fork (.fork (.leaf 0x1e3d)
      (.leaf 0x25288f421248489648590d63553f54d34e3938a3794d042d10afe26848f1))
      (.leaf 0x226359bd63d)) (.fork (.leaf 0x16913a6cdef) (.leaf 0x63413804360a35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59e5677) (.leaf 0x891623d534d33743d8e533794d0a2ea49d3267c87d212c0f3))
      (.leaf 0x1fb754454d3)) (.fork (.leaf 0x14dd33a4c8d) (.leaf 0x24fe8ea8fc5))) (.fork (.fork
      (.fork (.leaf 0x25292514909) (.leaf 0x83b20ea7e5565158ed63358b962c53614d24e4133d33e8b38))
      (.leaf 0x252184960f3)) (.fork (.leaf 0x1ce743cd0cb) (.leaf 0x5959654594164e))))))

/-- A part of `db9_285`. -/
def db9_285_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493b) (.leaf 0x17e03d20ca0))
      (.leaf 0x23c744bd0fd)) (.fork (.fork (.leaf 0x4cd49eb) (.leaf 0x160f))
      (.leaf 0x58394ba33088c5))) (.fork (.fork (.fork (.leaf 0x7e55f91) (.leaf 0x9a821000f3))
      (.leaf 0x252354cd503)) (.fork (.leaf 0x1f913404ce1) (.leaf 0x152a54811dd3798b3e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4415103) (.leaf 0x223b4e69398490cba22e808f521f484d))
      (.leaf 0x20e74e7d38b)) (.fork (.leaf 0x16492ea4b45) (.leaf 0x1e5a7418d1d))) (.fork (.fork
      (.fork (.leaf 0x3e2c8e5) (.leaf 0x20df)) (.leaf 0x1fd36a15a29)) (.fork (.leaf 0x4f04fc7)
      (.leaf 0x7e40f89))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x342cd05) (.leaf
      (words [0x3e2a64a9128b09d2, 0xcd393264c8d2d10b, 0xe00f3f3cdcf19379, 0x3434107e41d0fc23,
      0x68954e54a247a514, 0x19d28749192a5a45, 0x25267a09e8079]))) (.leaf 0x23d14a35251)) (.fork
      (.fork (.leaf 0xcdd2e24afd) (.leaf 0x74cd65054f0946)) (.leaf 0x192a5f591323a28a91))) (.fork
      (.fork (.fork (.leaf 0x68b40f5) (.leaf 0x53d4e533794b38274c0f3)) (.leaf 0x211159c5635))
      (.fork (.leaf 0x58b4def) (.leaf 0x58510c43dc08cd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54d5533) (.leaf 0x23c18394ba72e2c9a1)) (.leaf 0x1e5b54454cd)) (.fork
      (.leaf 0x10bd3304c71) (.leaf 0x1a4c69093583d7c8b8))) (.fork (.fork (.fork
      (.leaf 0x20e523fc8ef) (.leaf 0x20ef7e54b382a2ca59)) (.leaf 0x239983be0e9)) (.fork
      (.leaf 0x14dd43a508b) (.leaf 0x192a44c8e8a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d24b43) (.leaf 0x1bac28608c4)) (.leaf 0x163148e51e7)) (.fork (.fork
      (.leaf 0x63dca5d) (.leaf 0x59456494d053362fa49f124f493a)) (.leaf 0x5a2153444e093b))) (.fork
      (.fork (.fork (.leaf 0x2524948a520947a51c) (.leaf 0x53f8de52ce09d326a00f3))
      (.leaf 0x1e2b58cd61f)) (.fork (.leaf 0x24fd3454d0b) (.leaf 0x12904a191d53c809d0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e193844e09380) (.leaf 0x58e8e5337949a926808ff21f4843))
      (.leaf 0x176b530d49b)) (.fork (.leaf 0x20f12ec4b93) (.leaf 0x225c8421fb449b0e6d))) (.fork
      (.fork (.fork (.leaf 0x54f494b) (.leaf 0x1fd84e10f843370a34)) (.leaf 0x23a57955e41)) (.fork
      (.leaf 0x21033f0cf95) (.leaf 0x5f813473d20ca0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ddcf71) (.leaf 0x223b595964058e939b43d8ba72ce8afd)) (.leaf 0x16114da5341)) (.fork
      (.fork (.leaf 0x14d32e34b3b) (.leaf 0xde6)) (.leaf 0x1ba069312544400bb3))) (.fork (.fork
      (.fork (.leaf 0x225b) (.leaf 0x25248f41fd52e3c8e7)) (.leaf 0x251559e5651)) (.fork
      (.leaf 0x83ace53) (.leaf 0x698926a3f08bc5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x193a64e193664d1932) (.leaf 0x7e61f96592163b53d53873e700f3)) (.leaf 0x20f3540d4dd))
      (.fork (.leaf 0x16653464c97) (.leaf 0x3f00fb63c649bc))) (.fork (.fork (.fork
      (.leaf 0xce728fc9a9) (.leaf 0x251e84b20f158ecdef2e58b3b2ce08f1)) (.leaf 0x251f89ee243))
      (.fork (.leaf 0x1fcb44bd0df) (.leaf 0x7411d027401cfc))))))

/-- A part of `db9_285`. -/
def db9_285_55 : Bank ℕ :=
  .fork db9_285_53 db9_285_54

/-- A part of `db9_285`. -/
def db9_285_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e88f823d88f4)
      (.leaf 0x2fb8be42bf89a0)) (.leaf 0x89750f3)) (.fork (.fork (.leaf 0x11e727bc9d1)
      (.leaf 0x891563153a4b38)) (.leaf 0x13404cd8887))) (.fork (.fork (.fork (.leaf 0x74cdd31)
      (.leaf
      (words [0xe723a887e212c840, 0x8b882974a5927d49, 0x938df133e8ce02e8, 0xa48dd0f63e54f883,
      0x4f4534d39a495d24, 0xc20e6595164e53f9, 0x239983]))) (.leaf 0x23b954654f9)) (.fork
      (.leaf 0x78e4cf7) (.leaf 0x27b09971123)))) (.fork (.fork (.fork (.fork (.leaf 0x437d0db)
      (.leaf 0x58b962c53a548f490d1e933d8cf428d49f427c89d126a0843)) (.leaf 0x1e414e85379)) (.fork
      (.fork (.leaf 0x16312e54b49) (.leaf 0x1e4d)) (.leaf 0x1a186838cb9))) (.fork (.fork (.fork
      (.leaf 0x32e48bf) (.leaf 0x16492ce00f3)) (.leaf 0x2507644d8ff)) (.fork (.leaf 0x120f3d9cf21)
      (.leaf 0x898a10e39e4a7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x337ccdd)
      (.leaf 0x7a29e803e00a30)) (.leaf 0x210549a5237)) (.fork (.fork (.leaf 0x23bd2a04a59)
      (.leaf 0x594563a3e14def)) (.leaf 0x63c179c4e810f83940a53))) (.fork (.fork (.fork
      (.leaf 0x5e1c0f3) (.leaf 0x58ad0db424ccdf)) (.leaf 0x20e95925635)) (.fork
      (.leaf 0x14f1394cde7) (.leaf 0x252e94913a93428a62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53ad4e9) (.leaf 0x20e5591d64058e94f553b94ec534d341441d0f6394cb38))
      (.leaf 0x1ced53d54c3)) (.fork (.leaf 0xf853374c65) (.leaf 0x14fc53c93303cd4b38))) (.fork
      (.fork (.fork (.leaf 0x1f9123fc8e5) (.leaf
      (words [0x5d27c493424048e7, 0xcfa2ec0ba92d08a, 0x7a4dec37a8d0a341, 0x159255284e112574,
      0xfd07e7df955a3165, 0x8e6623d83bd]))) (.leaf 0x25217f35f9d)) (.fork (.leaf 0x139543b507f)
      (.leaf 0x8f24941)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a28a882a18a84)
      (.leaf 0x1bb428748c9)) (.leaf 0x14f549351df)) (.fork (.fork (.leaf 0x167129f49f1)
      (.leaf 0x228178e1e327391ce2533129043cd0d53e7c944)) (.leaf 0x166a5458fc6347891d))) (.fork
      (.fork (.fork (.leaf 0x23c68f123c28f023be) (.leaf 0x7e4564d58f0de5)) (.leaf 0x1ba55955611))
      (.fork (.leaf 0x2243341ccf7) (.leaf 0x94a2500889)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ccd331) (.leaf 0x139a4e41386)) (.leaf 0x1635537548f)) (.fork (.leaf 0x1fc52f64b89)
      (.leaf 0x17965e3178247d8df5))) (.fork (.fork (.fork (.leaf 0x53748eb)
      (.leaf 0x20ef593164358cd4d341f8afe)) (.leaf 0x228174c5ce1)) (.fork (.leaf 0x1fad3ef4f8b)
      (.leaf 0x23c0492ce4e33e8ba6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a44e8d)
      (.leaf 0x3e4cb3126a099f23e488721f086121000f3)) (.leaf 0x14eb4e5d333)) (.fork (.fork
      (.leaf 0x13ab2eccb31) (.leaf 0x251f)) (.leaf 0x6e09a2e48d90e23e38b99))) (.fork (.fork (.fork
      (.leaf 0x83940f5) (.leaf 0x53ad4dc37940f3)) (.leaf 0x23995945647)) (.fork (.leaf 0x7e44e51)
      (.leaf 0x14b647710883cd0b3b)))) (.fork (.fork (.fork (.fork (.leaf 0x5e5d793)
      (.leaf 0x1f957e24e5329249d1)) (.leaf 0x1fd354cd4db)) (.fork (.leaf 0x15393504c8d)
      (.leaf 0x25208f30fe12f9093c))) (.fork (.fork (.fork (.leaf 0xba7294c99f)
      (.leaf 0x7f19fbc3378b8a)) (.leaf 0x23d58a0623b)) (.fork (.leaf 0x1f9143f50db)
      (.leaf 0x68a9a286899a22))))))

/-- A part of `db9_285`. -/
def db9_285_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27489d0) (.leaf 0x165a3ed8d0e))
      (.leaf 0x9eed12b)) (.fork (.fork (.leaf 0x14df28fc9e5) (.leaf 0x53a0de6))
      (.leaf 0x58a14d44360f8433708e7))) (.fork (.fork (.fork (.leaf 0x83a60e7)
      (.leaf 0x6e61a4449310f8)) (.leaf 0x18b158455fb)) (.fork (.leaf 0x20e53404ce9)
      (.leaf 0x211884392373398b92)))) (.fork (.fork (.fork (.fork (.leaf 0x47b51e9) (.leaf
      (words [0xfb21f484d21000f3, 0xcb3a298c9e5274c8, 0x794cf22e54b8f2cf, 0x6495124d49091d33,
      0xf9559594fd53d525, 0xa23b83ce0e57e75, 0x224889]))) (.leaf 0x22434ea5397)) (.fork
      (.leaf 0x68b4b95) (.leaf 0x1e8674c9292350c946))) (.fork (.fork (.fork (.leaf 0x450494b)
      (.leaf 0x4929243394ca5629509d3)) (.leaf 0x250d69b5a4f)) (.fork (.leaf 0x161f3decf3f)
      (.leaf 0x8f58fe92fb8946))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3798de43788de0)
      (.leaf 0x57c95f04cf509d424d07f)) (.leaf 0xa9dd297)) (.fork (.fork (.leaf 0xd432fbcaff)
      (.leaf 0x163b437ce553400946)) (.leaf 0x13644d691d44200b2f))) (.fork (.fork (.fork
      (.leaf 0x1bcb) (.leaf 0x891623d59314fc53d54ea5245398441d07f3e68f98394cde52e8cb3926a48fb))
      (.leaf 0x223f592563b)) (.fork (.leaf 0x164b3954def) (.leaf 0x5448fc2346891d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x163858d963458c9630) (.leaf
      (words [0x4b28b89ab26848be, 0xccb832d8ba02bf4a, 0x88935e38a8cf4338, 0xe734db926e31a266,
      0x1e2]))) (.leaf 0x1f9753d54d3)) (.fork (.leaf 0x4da4cc3) (.leaf 0x7e71f924e00f8b2e208e0)))
      (.fork (.fork (.fork (.leaf 0x226924b48fb) (.leaf 0x58c94d34cc4f9d)) (.leaf 0x250584260f7))
      (.fork (.leaf 0x164743dd093) (.leaf 0x53694d853594d2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ea0ba6) (.leaf 0x14b252c14ae)) (.leaf 0x16894a351ed)) (.fork (.fork
      (.leaf 0x1bcf2a2ca1d) (.leaf 0x7e414fc3e48de7)) (.leaf 0xcb032989ab))) (.fork (.fork (.fork
      (.leaf 0x14c1) (.leaf 0xde52ce09d326a00f3)) (.leaf 0x1f915925629)) (.fork (.leaf 0x4784de7)
      (.leaf 0x17e05f593473d20ca0)))) (.fork (.fork (.fork (.fork (.leaf 0x4f0d3bf)
      (.leaf 0x163b53d524d43d8e53274c9a9267c0f3)) (.leaf 0x1a0952e54af)) (.fork
      (.leaf 0x22432eccba3) (.leaf 0x22728479fca3a0ca8a))) (.fork (.fork (.fork (.leaf 0x58ec8fb)
      (.leaf 0x164958e933c2ce08e5)) (.leaf 0x223d7e45f89)) (.fork (.leaf 0x9414fc7)
      (.leaf 0x2a704f44fd634b8a86))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e7cf9d)
      (.leaf 0x4ead254477ce5d37949e526ac87c)) (.leaf 0x163b4e5533d)) (.fork (.fork
      (.leaf 0x14eb2e7cb3b) (.leaf 0x11e2)) (.leaf 0x1bd069f0be7))) (.fork (.fork (.fork
      (.leaf 0x267b) (.leaf 0x1f9553d40f3)) (.leaf 0x1a2b5e0d75b)) (.fork (.leaf 0x890ce5b)
      (.leaf 0x1ce24e5924233cc8f6)))) (.fork (.fork (.fork (.fork (.leaf 0x698da61)
      (.leaf 0x2518944a10e53f54e9478cde033d8cf42e78b38298ca4b274c9ab)) (.leaf 0x211154854dd))
      (.fork (.leaf 0x1a2b338ccbb) (.leaf 0x1a6069590b128308b8))) (.fork (.fork (.fork
      (.leaf 0x379c9e9) (.leaf 0x14d752994a248051e3)) (.leaf 0x291d8f363b9)) (.fork
      (.leaf 0x20ed43f50e9) (.leaf 0x892a2488912242))))))

/-- A part of `db9_285`. -/
def db9_285_58 : Bank ℕ :=
  .fork db9_285_56 db9_285_57

/-- A part of `db9_285`. -/
def db9_285_59 : Bank ℕ :=
  .fork db9_285_55 db9_285_58

/-- A part of `db9_285`. -/
def db9_285_60 : Bank ℕ :=
  .fork db9_285_52 db9_285_59

/-- A part of `db9_285`. -/
def db9_285_61 : Bank ℕ :=
  .fork db9_285_45 db9_285_60

/-- A part of `db9_285`. -/
def db9_285_62 : Bank ℕ :=
  .fork db9_285_30 db9_285_61

/-- A part of `db9_285`. -/
def db9_285_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2108840) (.leaf 0x89f227a89e2276))
      (.leaf 0x20ef44050e5)) (.fork (.fork (.leaf 0x37c49f3)
      (.leaf 0x1fad6961a546931a2658a53b33ee8def3448ce32d148bf)) (.leaf 0x27bb9456507))) (.fork
      (.fork (.fork (.leaf 0x6a15a83) (.leaf 0x20e57e7564858a14f44404f8433d88e7))
      (.leaf 0x211954a54dd)) (.fork (.leaf 0x1a493404cbb) (.leaf 0x1a6269610b328388ba)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f0cfc1) (.leaf 0x7e753ab3974de527449ab21f00f3))
      (.leaf 0x163b4e5d341)) (.fork (.fork (.leaf 0x14fd2ec4b39) (.leaf 0x11dd))
      (.leaf 0x1bda6a18bf1))) (.fork (.fork (.fork (.leaf 0x291b) (.leaf 0x18dc63491fc))
      (.leaf 0x1a4f5e9d757)) (.fork (.leaf 0x8924e5f) (.leaf 0x73a0cff))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ef0bba) (.leaf 0x168c5a116824d04b49)) (.leaf 0x17d94a251f3)) (.fork
      (.fork (.leaf 0x1f7f28fca35) (.leaf 0x252974c165154f153933ecbf227c4946251093b))
      (.leaf 0x120047d89d1))) (.fork (.fork (.fork (.leaf 0x53740f5)
      (.leaf 0x88ed4f5534ce533794b3827449ab)) (.leaf 0x1f91593562b)) (.fork (.leaf 0x47acdf1)
      (.leaf 0x193664b134f3d50cac)))) (.fork (.fork (.fork (.fork (.leaf 0x4f553d1)
      (.leaf 0x20e558ed4f54934e532bf09d1267c0f3)) (.leaf 0x1a2b534d4af)) (.fork
      (.leaf 0x22652f44b9f) (.leaf 0x89da1227f392863a44a8e))) (.fork (.fork (.fork
      (.leaf 0x593c90b) (.leaf 0x164958e8b38)) (.leaf 0x22457e75f89)) (.fork (.leaf 0x2bcd3fa4fdf)
      (.leaf 0x4509138)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5)
      (.leaf 0x5954def)) (.leaf 0x2a7f450d12f)) (.fork (.fork (.leaf 0x14eb292c9e7)
      (.leaf 0x88ed63053a0b99)) (.leaf 0x58d14e04390f9033a08eb))) (.fork (.fork (.fork
      (.leaf 0x83ce0f1) (.leaf 0x14fe53f54eb534ce533794afe27949d326a00f3)) (.leaf 0x18db58cd5f7))
      (.fork (.leaf 0x20e53404ceb) (.leaf 0x211a844123933a0b94)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48011fe47f11fa) (.leaf 0x2248890a0f683d20ee837564c538533243f10f32ce8afc))
      (.leaf 0x22514ed5397)) (.fork (.leaf 0x68f4ba3) (.leaf 0x23e88f0239885f))) (.fork (.fork
      (.fork (.leaf 0x1223235c87d) (.leaf 0x592563d58c54fd479d07737b0de72ce0a4927c49eb))
      (.leaf 0x26776a0da5b)) (.fork (.leaf 0x163b3e6cf3f) (.leaf 0x544108b2ce09e4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3794de3) (.leaf 0x54a95203798b3e))
      (.leaf 0x14914cf5333)) (.fork (.fork (.leaf 0x3e24b8d) (.leaf 0x163a3974de7))
      (.leaf 0x13684d78b31))) (.fork (.fork (.fork (.leaf 0x1ccd)
      (.leaf 0x250e942a39b89921107e7d647549d50353d524b3940e4e3794cfc33e8b3e))
      (.leaf 0x2243594563b)) (.fork (.leaf 0x164d3954df1) (.leaf 0x152644a8fd634b8931)))) (.fork
      (.fork (.fork (.fork (.leaf 0x590563b) (.leaf 0x8fa23c08e6)) (.leaf 0x1f9153e54d7)) (.fork
      (.leaf 0x4e64cf7) (.leaf 0x20ee8390f93))) (.fork (.fork (.fork (.leaf 0x239924248ff)
      (.leaf 0x4cf507e)) (.leaf 0x250f843e0ef)) (.fork (.leaf 0x598d095)
      (.leaf 0x540950053f94fc))))))

/-- A part of `db9_285`. -/
def db9_285_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f7) (.leaf 0x3414afe))
      (.leaf 0x227344bd0f3)) (.fork (.fork (.leaf 0x122d28d49d1) (.leaf 0x53a4b38))
      (.leaf 0x13404cd8889))) (.fork (.fork (.fork (.leaf 0x1e447909e4078f9e3c)
      (.leaf 0x7e7162c58a94fe53d14dd4cecf8b2e888e0)) (.leaf 0x23cd54c54f5)) (.fork
      (.leaf 0x7934d0b) (.leaf 0xa8429e89d126a099e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43a50e5) (.leaf 0x9a821f084d21000f3)) (.leaf 0x1f8b4e5d383)) (.fork (.fork
      (.leaf 0x163b2e7cb43) (.leaf 0x1ce9)) (.leaf 0x7889cce4e0922e338c8e2))) (.fork (.fork (.fork
      (.leaf 0x33848e7) (.leaf 0x479cb38274c0f3)) (.leaf 0x2bcf64cd92b)) (.fork
      (.leaf 0x126b3f0cf23) (.leaf 0x227684892863a44a8e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x33b0cea33a0ce6) (.leaf
      (words [0x993234b4928b09d1, 0xcf21379cd3632acc, 0xf08f7d3dc0f3f3cd, 0x34a2513343410743,
      0x6915a2553953d54c, 0x1d2473e1cee73a1, 0x7a]))) (.leaf 0x223d4935243)) (.fork (.fork
      (.leaf 0x23cd2a44a55) (.leaf 0x20ef7e59f907e2d63b58ad4f84e6cf9b))
      (.leaf 0x18f45e810fc3950a55))) (.fork (.fork (.fork (.leaf 0x17d7)
      (.leaf 0x59b963d58cd62b57bd22d3794cde2e28a8029e8a37)) (.leaf 0x20f1593d631)) (.fork
      (.leaf 0x15013974de5) (.leaf 0x252e94913ab3428a62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150254014fe53f14fa)
      (.leaf 0x5959647590163a53d54ee53b14dd4e1934149351e247810f6394cd0a2ce09d3))
      (.leaf 0x1cfb540d4c7)) (.fork (.leaf 0xf9933c4c65) (.leaf 0x14fc53c93303cdcb38))) (.fork
      (.fork (.fork (.leaf 0x1f9124048e7) (.leaf 0x5924b38)) (.leaf 0x25297f65f9d)) (.fork
      (.leaf 0x13ab440d081) (.leaf 0x8f1a3bc394cd00)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a2ca87) (.leaf 0x5444fc22d08aff)) (.leaf 0x14ff495d1df)) (.fork (.fork
      (.leaf 0x16852a449f1) (.leaf 0x1538530d297478c94b)) (.leaf 0x166a5458fc6347891f))) (.fork
      (.fork (.fork (.leaf 0x23d08f3a3cc8f2a3c8) (.leaf 0x892e23b7e44cfb33d0cec))
      (.leaf 0x1ccb58a5617)) (.fork (.leaf 0x2257347ccf3) (.leaf 0xbf22fa0b2f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4d0133e4cf133a) (.leaf
      (words [0x3023fc8fa23c084d, 0xd073230a6324d09, 0x9351e343d8f8b378, 0xe59214f453a548f4,
      0x248890a11e595164, 0x2518944a]))) (.leaf 0x163d53a548f)) (.fork (.leaf 0x1fdb2fbcb8b)
      (.leaf 0x18e663718d247f0dff))) (.fork (.fork (.fork (.leaf 0x538c8ef) (.leaf
      (words [0x5d37bcd0a2ce09d1, 0x524144f110741f8e, 0xa1165158c562953f, 0xb83a5fd07e7df8b5,
      0x25288f3623]))) (.leaf 0x23cf74adcef)) (.fork (.leaf 0x1fc13f44f8b)
      (.leaf 0x250c4954e5a3418bb2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a6ce97)
      (.leaf 0x892e23b342ccf433c8afc)) (.leaf 0x14fd4ea5331)) (.fork (.fork (.leaf 0x14912d14b3b)
      (.leaf 0x239a)) (.leaf 0x6e39a3a49090ee3e68b9f))) (.fork (.fork (.fork (.leaf 0x83ec0f3)
      (.leaf 0x163d3794b3829740f3)) (.leaf 0x23c759fd64d)) (.fork (.leaf 0x7e5ce55)
      (.leaf 0x160247a10943d00b49)))) (.fork (.fork (.fork (.fork (.leaf 0x5ea57a7)
      (.leaf 0x164353f14d34e40b98)) (.leaf 0x20dd53ad4dd)) (.fork (.leaf 0x5874c99)
      (.leaf 0x252a8f58fe92fb8946))) (.fork (.fork (.fork (.leaf 0xbdb2a1c9a1)
      (.leaf 0x59e4c972d0caff)) (.leaf 0x250d898e243)) (.fork (.leaf 0x1f9143e50dd)
      (.leaf 0x6971a5a6961a54))))))

/-- A part of `db9_285`. -/
def db9_285_65 : Bank ℕ :=
  .fork db9_285_63 db9_285_64

/-- A part of `db9_285`. -/
def db9_285_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23388cc) (.leaf 0xa9faa7ca9e2a76))
      (.leaf 0x223d43e50ef)) (.fork (.fork (.leaf 0xfcb29ec9bd) (.leaf 0x22645394b38))
      (.leaf 0x2d10b3a2bf884d))) (.fork (.fork (.fork (.leaf 0x6f65bd5) (.leaf 0x394c9a821000f3))
      (.leaf 0x224353f54ef)) (.fork (.leaf 0x73a4cfb) (.leaf 0x225689310f1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4255093) (.leaf 0x1f9d492ce5f3794cfc33c88f821f085f2134840))
      (.leaf 0x1a3f4e6d35f)) (.fork (.fork (.leaf 0x583cb49) (.leaf 0x1d29))
      (.leaf 0x14d053193364788c8d))) (.fork (.fork (.fork (.leaf 0xa7b249c841)
      (.leaf 0x7e4151153f93872d140f3)) (.leaf 0x1ba563f58b7)) (.fork (.leaf 0x10933cfcf17)
      (.leaf 0x163458a91e837c49f0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3260c96)
      (.leaf 0x64d192a3d48caa)) (.leaf 0x1f9f495d22f)) (.fork (.fork (.leaf 0x20f12974a3f)
      (.leaf 0x9485687594153137bc8fa)) (.leaf 0x18d25df93824368a35))) (.fork (.fork (.fork
      (.leaf 0x58c40f3) (.leaf 0x2510898e23b59d14fe53a10f73e60e533794cf02ce88fb))
      (.leaf 0x20dd58f5633)) (.fork (.leaf 0x536cde5) (.leaf 0x2130849938d3e48cea)))) (.fork (.fork
      (.fork (.fork (.leaf 0x52f54b9) (.leaf 0xe5326a484d210c0f3)) (.leaf 0x1b8553854b9)) (.fork
      (.leaf 0x25292fb4bb1) (.leaf 0xe5e3950dbb))) (.fork (.fork (.fork (.leaf 0x1b67233c8c5)
      (.leaf 0x83b964958ed5112d08afe)) (.leaf 0x23c37f15f91)) (.fork (.leaf 0x124d43e5077)
      (.leaf 0x2988a58)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a3e)
      (.leaf 0x43dd080)) (.leaf 0x13a949551d3)) (.fork (.fork (.leaf 0x162928d49ef)
      (.leaf 0x88edf9553a0e55)) (.leaf 0x164c53e10fc3400901))) (.fork (.fork (.fork
      (.leaf 0x8996263) (.leaf 0x53f94d3394cde52ce09d326a00f3)) (.leaf 0x1a595975603)) (.fork
      (.leaf 0x210b347cced) (.leaf 0x251a94412553978d0a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x496d257) (.leaf 0x224344190f3)) (.leaf 0xa4653cd)) (.fork (.leaf 0x1f812e54b8b)
      (.leaf 0x13944e293804748dd7))) (.fork (.fork (.fork (.leaf 0x138b23ac887)
      (.leaf 0x8f823b88e4)) (.leaf 0x23996e85b97)) (.fork (.leaf 0x1e313e54f81)
      (.leaf 0x9971123))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3954e53)
      (.leaf 0xd2f3494aff)) (.leaf 0x14dd4e35331)) (.fork (.fork (.leaf 0x47acb49) (.leaf 0xe5d))
      (.leaf 0x1b7e68a90de3e28b89))) (.fork (.fork (.fork (.leaf 0x1e5f)
      (.leaf 0x2243843967f595ce5d34289f5)) (.leaf 0x226d59fd63b)) (.fork (.leaf 0x1a2138b4e0f)
      (.leaf 0x5e4939643b8a4b)))) (.fork (.fork (.fork (.fork (.leaf 0x5a1d683)
      (.leaf 0x3794a4b279c9d3)) (.leaf 0x1fbd54854d3)) (.fork (.leaf 0x14df339cc8d)
      (.leaf 0x942a3b64f18fcd2f38926))) (.fork (.fork (.fork (.leaf 0x2a7f252c937)
      (.leaf 0x23d54cf10803e20df133e88e5)) (.leaf 0x27bd8466105)) (.fork (.leaf 0x73f50c5)
      (.leaf 0x59f967c59e1676))))))

/-- A part of `db9_285`. -/
def db9_285_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493f) (.leaf 0x29749bd2680842))
      (.leaf 0x23d544f50f7)) (.fork (.fork (.leaf 0x4da4a1b) (.leaf 0x8c7))
      (.leaf 0x58414bc33108c9))) (.fork (.fork (.fork (.leaf 0x1fac7ea9fa87e99fa4)
      (.leaf 0xde5325caff29ec9a9)) (.leaf 0x252754f5503)) (.fork (.leaf 0x1f9133fcce3)
      (.leaf 0x549151a478cde03230b38)))) (.fork (.fork (.fork (.fork (.leaf 0x449511f)
      (.leaf 0x394c9012134843)) (.leaf 0x20ef4ea538d)) (.fork (.leaf 0x16712f44b45)
      (.leaf 0x1e6674493c63494926))) (.fork (.fork (.fork (.leaf 0x3e548ef) (.leaf 0x2107))
      (.leaf 0x20dd68eda2d)) (.fork (.leaf 0x149b3d2cf37) (.leaf 0x8908f9d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3444d0f) (.leaf
      (words [0x993234a992a449bf, 0xcf213a58de734d8c, 0xf08f7d3ddcf3f3cd, 0x44a2514343410743,
      0x6915a25539530d4a, 0x9499e7b7491]))) (.leaf 0x943d25b)) (.fork (.fork (.leaf 0xce92e54aff)
      (.leaf 0x22817f71fda7e2563b54f90df)) (.leaf 0x19365f8913e3a58a9b))) (.fork (.fork (.fork
      (.leaf 0x1a43) (.leaf 0x14f5394cde52ce00f3)) (.leaf 0x211959fd631)) (.fork (.leaf 0x58c4deb)
      (.leaf 0x53310d03df08d9)))) (.fork (.fork (.fork (.fork (.leaf 0x54fd53d)
      (.leaf 0x839563a43dce53274c9ab21000f3)) (.leaf 0x1f7f53854d3)) (.fork (.leaf 0x10e533a4c71)
      (.leaf 0x1ba26e613643da48c4))) (.fork (.fork (.fork (.leaf 0x20e524048f1)
      (.leaf 0x223b83bd64c58e94f444010f62ce0afe)) (.leaf 0x23bd84560ed)) (.fork
      (.leaf 0x14f543e508b) (.leaf 0x164643d8cfa)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e14b7f) (.leaf 0x54e0f3432309eb)) (.leaf 0x163b490d1e7)) (.fork (.fork
      (.leaf 0x642ca71) (.leaf 0x165159254f84cece5d37bcd00)) (.leaf 0x5a2153444e093d))) (.fork
      (.fork (.fork (.leaf 0x9496521) (.leaf 0x14f5534ce533400cf6)) (.leaf 0x1e49594561f)) (.fork
      (.leaf 0x251f34dcd05) (.leaf 0x54f15324cc49e8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e4138e4e3138a) (.leaf 0x49350f6394cde526a487c2134843)) (.leaf 0x178d539549f))
      (.fork (.leaf 0x210f2f3cb93) (.leaf 0x225e8429fb649b8e6f))) (.fork (.fork (.fork
      (.leaf 0x58248c5) (.leaf 0x1f90592563a4418cfb2d0c8ef)) (.leaf 0x252d7a2de4d)) (.fork
      (.leaf 0x8904f9d) (.leaf 0x69f135d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e04f7d)
      (.leaf 0x88edfa27e81656590163a535d3a14e6d38344090f62e38b8c2ce8b31238484d))
      (.leaf 0x162b4e0d33d)) (.fork (.fork (.leaf 0x14d32e24b3f) (.leaf 0x107e))
      (.leaf 0x1baa695925e3ed8bbd))) (.fork (.fork (.fork (.leaf 0x2283) (.leaf
      (words [0xe627409aa26848e7, 0xb8f29789f527c89, 0xcf51003974d0633f, 0xf53e539a4e613844,
      0x651592d62b58114f, 0x65f9d7e55f896e81, 0x8e]))) (.leaf 0x251f5a0d651)) (.fork
      (.leaf 0x83bce59) (.leaf 0x6ef911e3f28bd1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a2a68a1a266891a22) (.leaf 0x83b20ea7e61f96592524d37bc0f3)) (.leaf 0x20ef540d4df))
      (.fork (.leaf 0x168334dcc97) (.leaf 0x126e4991075))) (.fork (.fork (.fork
      (.leaf 0xcf3292c9ab) (.leaf 0x212c83c563b538533d37bcb962cecb38)) (.leaf 0x25298a1e243))
      (.fork (.leaf 0x1fdb44fd0db) (.leaf 0x7911e427901e3e))))))

/-- A part of `db9_285`. -/
def db9_285_68 : Bank ℕ :=
  .fork db9_285_66 db9_285_67

/-- A part of `db9_285`. -/
def db9_285_69 : Bank ℕ :=
  .fork db9_285_65 db9_285_68

/-- A part of `db9_285`. -/
def db9_285_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8)
      (.leaf 0x941a50494024fe)) (.leaf 0x20f7441d0e9)) (.fork (.fork (.leaf 0xf23274c9bf)
      (.leaf 0x83c563353d14df52bcd042ce8b38)) (.leaf 0x9f427a8841))) (.fork (.fork (.fork
      (.leaf 0x6e25b87) (.leaf 0x9462512843964e58ed4e94cc0b38298ca4b274c9ab))
      (.leaf 0x212554c54e1)) (.fork (.leaf 0x1b9d3404cc5) (.leaf 0x7ec9fa84364b8a28d88e2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f80fde)
      (.leaf 0x593164a592163858d963048dd1dc474cb44294c9f427c89a821fc843)) (.leaf 0x16754f35341))
      (.fork (.fork (.leaf 0x15352fa4b3f) (.leaf 0x14f4)) (.leaf 0x3de8f703c80c67))) (.fork (.fork
      (.fork (.leaf 0xa192314843) (.leaf 0x47a4f4127c49d1)) (.leaf 0x20e95e75789)) (.fork
      (.leaf 0x24fb39a4e5d) (.leaf 0x74793d234bc932))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fc8bf02fb8bec) (.leaf 0x16915330f7d3d04de7350cc99)) (.leaf 0x1f7f48dd22d)) (.fork
      (.fork (.leaf 0x1fbd29f4a37) (.leaf 0x94a5d335a4165154f0cfb27c4946))
      (.leaf 0x15fc57c934037c09ef))) (.fork (.fork (.fork (.leaf 0x152f) (.leaf 0x53d4de526a00f3))
      (.leaf 0x1fbd59c562b)) (.fork (.leaf 0x13513804dd9) (.leaf 0x1e8a7a013793e00a30)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52a54a3) (.leaf
      (words [0xa9267c8ff23b887d, 0x924d43d8a5829589, 0xe0563b53e54f453a, 0xe8395fa07e61f967,
      0x890223]))) (.leaf 0x1a4f53fd4af)) (.fork (.leaf 0x23b92f44ba9) (.leaf 0x3418cfc3194afe)))
      (.fork (.fork (.fork (.leaf 0x1a2b239c8bf) (.leaf 0x1fa858a50df37bcd1b3380b8a28d88e2))
      (.leaf 0x23a97ea5f91)) (.fork (.leaf 0x120742cd077) (.leaf 0x94ba5243428a62)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x284ca0d) (.leaf 0x52acafe))
      (.leaf 0x138148b51d3)) (.fork (.fork (.leaf 0x152b2a2c9eb) (.leaf 0x1648535d0fd437ce55))
      (.leaf 0x163a53988f9))) (.fork (.fork (.fork (.leaf 0x847e119) (.leaf 0x94a23d42fb0944))
      (.leaf 0x1a0f585d605)) (.fork (.leaf 0x20ef342cce9) (.leaf 0x8f0a3b8492ce5033f0ba8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4909240) (.leaf
      (words [0xd323ec87d2134840, 0x4cf22cfc9f027949, 0x7a11dd474ce5337c, 0xb53754d74e193844,
      0xf9f7e4565653d54e, 0x22488909]))) (.leaf 0x239b4ead3a1)) (.fork (.leaf 0x6e2cba3)
      (.leaf 0xcf233a0cde31749aa))) (.fork (.fork (.fork (.leaf 0x124d240487f)
      (.leaf 0x592563a4cf11e82ce09d3)) (.leaf 0x1f9d6e85b79)) (.fork (.leaf 0x1a813f84f5f)
      (.leaf 0x1e544354b8028b08d8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37d8df4)
      (.leaf 0x1250493924c43dcf212950843)) (.leaf 0x14d34e15333)) (.fork (.fork (.leaf 0x3e7cba1)
      (.leaf 0x152d)) (.leaf 0x583960447a8b43))) (.fork (.fork (.fork (.leaf 0x1d27)
      (.leaf 0x165158d14fe534d33137940f3)) (.leaf 0x22435945641)) (.fork (.leaf 0x166939ccdef)
      (.leaf 0x14a24cc108837809e7)))) (.fork (.fork (.fork (.fork (.leaf 0x597565b)
      (.leaf 0x224553d54e94e69398496d240441d0f64200f982e8c8fb)) (.leaf 0x1fa353f54d3)) (.fork
      (.leaf 0x14d33384c8d) (.leaf 0x891a23c4e58f9f2e788f6))) (.fork (.fork (.fork
      (.leaf 0x23cd24f4901) (.leaf 0x846567859d9631)) (.leaf 0x2521848e0ef)) (.fork
      (.leaf 0x1a4543e50b3) (.leaf 0x584160e5829608))))))

/-- A part of `db9_285`. -/
def db9_285_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4929) (.leaf 0x33ecafe))
      (.leaf 0x8e9d0fd)) (.fork (.fork (.leaf 0x125529749d1) (.leaf 0xb43))
      (.leaf 0x58114b032e08b9))) (.fork (.fork (.fork (.leaf 0x7a05e7b)
      (.leaf 0x43d8e5d3794a5f27449ab210c0f3)) (.leaf 0x250d54754ff)) (.fork (.leaf 0x1f8b33cccdf)
      (.leaf 0x112e4491077)))) (.fork (.fork (.fork (.fork (.leaf 0x43f50f7) (.leaf 0x110743e10f6))
      (.leaf 0x7f35387)) (.fork (.fork (.leaf 0x163b2e74b49) (.leaf 0x1d2c))
      (.leaf 0x7931cf84960d05))) (.fork (.fork (.fork (.leaf 0xdd7221c85f) (.leaf 0x1635))
      (.leaf 0x1f9d693da23)) (.fork (.leaf 0x4e44f93) (.leaf 0x6e613643d9c8c4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x33f4cfb) (.leaf 0x192b54c533244d11334228f373a30de231c49eb))
      (.leaf 0x8ed524b)) (.fork (.fork (.leaf 0x251b2a2ca63) (.leaf 0x74cd69054f0946))
      (.leaf 0x190c5ee13bc39b0a73))) (.fork (.fork (.fork (.leaf 0x1929) (.leaf 0x16354394ce9))
      (.leaf 0x210f59cd631)) (.fork (.leaf 0x1605383cdef) (.leaf 0x52588a9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x54a5525) (.leaf 0x224588ed647590163a53d54dd4e1934143d8d06))
      (.leaf 0x1e4553e54d1)) (.fork (.leaf 0x10893234c6f) (.leaf 0x165659313403d04b48))) (.fork
      (.fork (.fork (.leaf 0x1fdf252c8e7) (.leaf 0x23c183bdfc77e5567958ed52a53e0b38))
      (.leaf 0x224983be0dd)) (.fork (.leaf 0x14d3437d08b) (.leaf 0xe5d2978a5c)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cecb39) (.leaf 0x48011f6)) (.leaf 0x153f4a5d1e3))
      (.fork (.fork (.leaf 0x62c4a17) (.leaf 0x14df)) (.leaf 0x16765488935))) (.fork (.fork (.fork
      (.leaf 0x941e505) (.leaf 0x14fe394cde52ce09d326a00f3)) (.leaf 0x1d05598561b)) (.fork
      (.leaf 0x23b93494cfd) (.leaf 0x113c44c907f3c58c6e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4d7d359) (.leaf 0x83954f543dd0f2422cde5)) (.leaf 0x16715475491)) (.fork
      (.leaf 0x20e52e9cb97) (.leaf 0x88ea0e67e4924a3954a52))) (.fork (.fork (.fork
      (.leaf 0x547c92d) (.leaf 0x251f5a11651540d341441cd0a2d24a62)) (.leaf 0x1fa37935e25)) (.fork
      (.leaf 0x83d4f93) (.leaf 0x15384cdcf3432309e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d64f55) (.leaf
      (words [0x9f238087c210c0f3, 0xba62e60b0726a09, 0xe40f8b3764cf633d, 0xb8395f9c58ed62c4,
      0x8e6623]))) (.leaf 0x54cd337)) (.fork (.fork (.leaf 0x14d12e14b3f) (.leaf 0x1102))
      (.leaf 0x1b96690924a43d8ba9))) (.fork (.fork (.fork (.leaf 0x84ac0f3)
      (.leaf 0x8e66243843967c59d965743d8e5d341ca5f27d49a9)) (.leaf 0x250559a5655)) (.fork
      (.leaf 0x7f4ce91) (.leaf 0x6e5924a43d8ba7)))) (.fork (.fork (.fork (.fork (.leaf 0x63d58f1)
      (.leaf 0x224588ed63d53f14f5)) (.leaf 0x20e553e54e1)) (.fork (.leaf 0x164733ecc97)
      (.leaf 0xd1e3450c71))) (.fork (.fork (.fork (.leaf 0xc9927c49ab)
      (.leaf 0x8ee60ee7e5164758d963053f54e45388e5d3388b8e2cecafe2950a52)) (.leaf 0x251b89b6243))
      (.fork (.leaf 0x7e950df) (.leaf 0x6f89be06f71bda))))))

/-- A part of `db9_285`. -/
def db9_285_72 : Bank ℕ :=
  .fork db9_285_70 db9_285_71

/-- A part of `db9_285`. -/
def db9_285_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ee23b08ea) (.leaf 0x4a5928c))
      (.leaf 0x2243441d0f1)) (.fork (.fork (.leaf 0x4494a7f) (.leaf 0x14d72e7cb38))
      (.leaf 0x11e647710743c8087f))) (.fork (.fork (.fork (.leaf 0x1cfa73e1cf673d1cf2)
      (.leaf 0x20f058d963453f94f4534d33b3e54ba223a80f3)) (.leaf 0x228154e54e9)) (.fork
      (.leaf 0x7894ce3) (.leaf 0x941a4fc4404a62)))) (.fork (.fork (.fork (.fork (.leaf 0x432d0c7)
      (.leaf 0x88edf9d53d51dd474cf9a397cde5292c9ab23ec87c217c840)) (.leaf 0x1b994e85365)) (.fork
      (.fork (.leaf 0x16312e64b43) (.leaf 0x23d0)) (.leaf 0x1620585933c47a0c99))) (.fork (.fork
      (.fork (.leaf 0xb9f23dc84d) (.leaf 0x7e540f3)) (.leaf 0x20e563d58dd)) (.fork
      (.leaf 0x11e73cfcf21) (.leaf 0x223a839924a3954a52))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32c4cad) (.leaf 0x23cc791969154e50d04338fc23cdcde734e4c8d2cf8b38))
      (.leaf 0x20e94935239)) (.fork (.fork (.leaf 0x22452974a49)
      (.leaf 0x23d65a4165d59454914e1cf363974de52518944)) (.leaf 0x18e45e4139443b0a49))) (.fork
      (.fork (.fork (.leaf 0x1681) (.leaf 0x163d53f14f5534d0f7394cd04)) (.leaf 0x20ed5925631))
      (.fork (.leaf 0x53bcde5) (.leaf 0x23d48f293a133e8a52)))) (.fork (.fork (.fork (.fork
      (.leaf 0x535d4d3) (.leaf 0x535d333477d0ef41fc9d1)) (.leaf 0x1bb554454b7)) (.fork
      (.leaf 0xf1931c4c67) (.leaf 0x125649311d43c8487e))) (.fork (.fork (.fork
      (.leaf 0x1ba124248c3) (.leaf 0x16492e4cb38)) (.leaf 0x23cd7f35f99)) (.fork
      (.leaf 0x135942c507f) (.leaf 0x8f6a3d03400a58)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x298ca5f) (.leaf 0x133f)) (.leaf 0x14dd48e51dd)) (.fork (.fork (.leaf 0x163b29249f1)
      (.leaf 0x14e8342ccf7)) (.leaf 0x16605430fbc3450913))) (.fork (.fork (.fork
      (.leaf 0x23a88e9a3a48e8a3a0) (.leaf 0x891610e83c551853f54e8537524c48b4e533794afe29489ab))
      (.leaf 0x1b97591d60b)) (.fork (.leaf 0x22433414cf3) (.leaf 0x251093a221c840)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a592944a49290) (.leaf 0x163b53d524d43dce532e988ff21340f3))
      (.leaf 0x161f532d48f)) (.fork (.leaf 0x1f912ea4b8f) (.leaf 0x53a94e053591de379c9e6))) (.fork
      (.fork (.fork (.leaf 0x52ec8c9)
      (.leaf 0x2242591963953f54f453b94ec490d1e24780e5d341c9ea27a09d1)) (.leaf 0x1f9f73ddccf))
      (.fork (.leaf 0x7e44f8b) (.leaf 0x64791ff))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x39cce6f) (.leaf 0x7e713803e28f882e208e0)) (.leaf 0x14dd4e45335)) (.fork (.fork
      (.leaf 0x138d2e54b31) (.leaf 0x125a)) (.leaf 0x6e09a2e48d90e23e38b95))) (.fork (.fork (.fork
      (.leaf 0x1fbb) (.leaf 0x837538b48dcf9d)) (.leaf 0x22775a0d63d)) (.fork (.leaf 0x1b9f3974e19)
      (.leaf 0x5f00a7f)))) (.fork (.fork (.fork (.fork (.leaf 0x176e5db176a5da1766)
      (.leaf 0x590163a53d54e953753864cc4b44)) (.leaf 0x1fcb549d4d3)) (.fork (.leaf 0x14ff341cc8f)
      (.leaf 0x945a3c24f48fdb2f68932))) (.fork (.fork (.fork (.leaf 0xb8b28dc9a1)
      (.leaf 0x890e24083c60ec53f54f537c4d073398ba22e80b452a04a59)) (.leaf 0x2399891623b)) (.fork
      (.leaf 0x1e8b450d0d5) (.leaf 0x63f98fc63e18f6))))))

/-- A part of `db9_285`. -/
def db9_285_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268499f) (.leaf 0x4d01336))
      (.leaf 0x251344bd103)) (.fork (.fork (.leaf 0x14bd28749eb)
      (.leaf 0x592163658c14f4537d3323e20de53388a81)) (.leaf 0x162053310d03df08d9))) (.fork (.fork
      (.fork (.leaf 0x7f2dfc7) (.leaf
      (words [0xfb23188c221f40f3, 0x4ba32bf49e5274c8, 0xe68de53404cf233b, 0x247790f743b8f9c3,
      0x4b652c133c4cdd24, 0x31a3059354f553ad, 0x83960dd6e]))) (.leaf 0x179758ed5ef)) (.fork
      (.leaf 0x1fb7347cce3) (.leaf 0x1fc47ee922d3370b88)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47891e047791dc) (.leaf 0x4e5938c4e091d4)) (.leaf 0x84ad391)) (.fork
      (.leaf 0x688cb89) (.leaf 0x1e7a749928634e493a))) (.fork (.fork (.fork (.leaf 0x439c8ef)
      (.leaf 0x11d33974de52ce09d3)) (.leaf 0x239b693da45)) (.fork (.leaf 0x15393fa4f35)
      (.leaf 0x23c24f48fd52f68932))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34e0d36)
      (.leaf 0x1684532d33047a50d443410ce3d00f213260c6f)) (.leaf 0xa46528d)) (.fork (.fork
      (.leaf 0xd252f44aff) (.leaf 0x591d33d2fbc946)) (.leaf 0xcc432e8afd))) (.fork (.fork (.fork
      (.leaf 0x6e140f5) (.leaf 0x2245843a0f358f563358ad4e9394cde52e24b39274c9a9))
      (.leaf 0x223b592563b)) (.fork (.leaf 0x5904def) (.leaf 0x59190f633e8901)))) (.fork (.fork
      (.fork (.fork (.leaf 0x585d615) (.leaf 0x1a4c4d608b8)) (.leaf 0x1f8b53ad4d7)) (.fork
      (.leaf 0x4944cff) (.leaf 0x1e4678f0f7f))) (.fork (.fork (.fork (.leaf 0x2133252c8f1)
      (.leaf 0x83bcb382a2ca59)) (.leaf 0x23cd84960e9)) (.fork (.leaf 0x16294365093)
      (.leaf 0x52a14a652914a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e64b95)
      (.leaf 0x54f153253d0f372cfc9e8)) (.leaf 0x59cd1ed)) (.fork (.fork (.leaf 0x1a492964a13)
      (.leaf 0x252974c165154e54f84cd8def3400a5f2744944)) (.leaf 0x168a54d8949))) (.fork (.fork
      (.fork (.leaf 0xaf3abcc) (.leaf 0x83c54fc53ad4d34cc52554778e5d3794cfa33c8a5c28fc9d021040f3))
      (.leaf 0x1f7f58cd629)) (.fork (.leaf 0xf193714dbb) (.leaf 0x5a416864cf49f2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ea93a8) (.leaf 0x10f7394c9a921f484d210c0f3)) (.leaf 0x18e553a54a3))
      (.fork (.leaf 0x223b2e9cb9d) (.leaf 0x226c8461fc43a04a84))) (.fork (.fork (.fork
      (.leaf 0x58c48f1) (.leaf 0x890964958e933c2e60b382a2c8e5)) (.leaf 0x20eb7e45f81)) (.fork
      (.leaf 0x8ed4fd1) (.leaf 0x8f5139f33e8a52))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e54f91) (.leaf 0x8e6623b7e4565654094ee47751d343a0f9a3764a53279c9ab242c8fb))
      (.leaf 0x16314e2d341)) (.fork (.fork (.leaf 0x14e12e54b3b) (.leaf 0x1641))
      (.leaf 0x1bc069b11203f30bd1))) (.fork (.fork (.fork (.leaf 0x2503)
      (.leaf 0x1f9159254f85380e533410cfa2d080f3)) (.leaf 0x27d55a4d669)) (.fork (.leaf 0x84c4e9b)
      (.leaf 0x585933c47a0c99)))) (.fork (.fork (.fork (.fork (.leaf 0x68f5a3b)
      (.leaf 0x20e5592162853d10f743c8f8433d88e7)) (.leaf 0x210b54454dd)) (.fork (.leaf 0x6304cb1)
      (.leaf 0x166659710932d109f0))) (.fork (.fork (.fork (.leaf 0xd392a449ab)
      (.leaf 0x58c54ef4e1933d)) (.leaf 0x25158f06399)) (.fork (.leaf 0x20e543dd0e7)
      (.leaf 0x7ed9fb47ec9fb0))))))

/-- A part of `db9_285`. -/
def db9_285_75 : Bank ℕ :=
  .fork db9_285_73 db9_285_74

/-- A part of `db9_285`. -/
def db9_285_76 : Bank ℕ :=
  .fork db9_285_72 db9_285_75

/-- A part of `db9_285`. -/
def db9_285_77 : Bank ℕ :=
  .fork db9_285_69 db9_285_76

/-- A part of `db9_285`. -/
def db9_285_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21f887c) (.leaf 0x8f1a3c48f0a3c0))
      (.leaf 0x20ef441d0e7)) (.fork (.fork (.leaf 0x394ca59) (.leaf 0x58c550253a533d3428b38))
      (.leaf 0x2a7794a651b))) (.fork (.fork (.fork (.leaf 0x6df5b7b)
      (.leaf 0x9462512843964e58ed4fd53a4b38298ca4b274c9ab)) (.leaf 0x211d54954dd)) (.fork
      (.leaf 0x1b7f338ccc5) (.leaf 0x1bb66eb10bd28608c4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f44fcb) (.leaf 0x83a564853894de537133c43e0cfc2e648ff)) (.leaf 0x16514ea533b))
      (.fork (.fork (.leaf 0x15252f64b39) (.leaf 0x1649)) (.leaf 0xb842de8afd))) (.fork (.fork
      (.fork (.leaf 0x99f212c841) (.leaf 0x164643d8b382bfca53274c0f3)) (.leaf 0x1d2b5f6d76d))
      (.fork (.leaf 0x8a14e9b) (.leaf 0x7968d1d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fa0be62f90be2) (.leaf 0x14cc4340f7c)) (.leaf 0x193b4a5d201)) (.fork (.fork
      (.leaf 0x1f91294ca37) (.leaf 0x1a8269f16905a2165144d8e9134009f124ec843))
      (.leaf 0x14a8527933637989e7))) (.fork (.fork (.fork (.leaf 0x14fb)
      (.leaf 0x53d54dd394cde527449ab)) (.leaf 0x1f91592562f)) (.fork (.leaf 0x4964e5d)
      (.leaf 0x1a8e6a1135932e8a12)))) (.fork (.fork (.fork (.fork (.leaf 0x524148e)
      (.leaf 0x8395f987e59f8158ed4f52bf0a55)) (.leaf 0x1a3b53ad4af)) (.fork (.leaf 0x22812fb4b9d)
      (.leaf 0xa5c29489bf2678840))) (.fork (.fork (.fork (.leaf 0x5a2c947)
      (.leaf 0x7e756514954def)) (.leaf 0x23997e7df91)) (.fork (.leaf 0x11dd4225075)
      (.leaf 0x3a68e90)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49ef)
      (.leaf 0x133a4cc107e)) (.leaf 0x133d47a51d5)) (.fork (.fork (.leaf 0x14ff297c9e7)
      (.leaf 0x163053a0f95)) (.leaf 0x58c94de4388f8e33988f1))) (.fork (.fork (.fork
      (.leaf 0x844610f) (.leaf 0x839564d58f0de5)) (.leaf 0x191159a55fb)) (.fork
      (.leaf 0x20ed3404ced) (.leaf 0x226c898924333c0b9c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x484120e) (.leaf
      (words [0x9c2d14afd23ec8c2, 0x8f213404ce32e80b, 0x3b90d941dcf9c3e6, 0x749091ea47750f74,
      0x4d752e94b652c133, 0x8964d58bd4f553ad, 0x6e31a2668]))) (.leaf 0x89fd397)) (.fork
      (.leaf 0x6a0cbe9) (.leaf 0x2e88b982e38b07))) (.fork (.fork (.fork (.leaf 0x123923b487f)
      (.leaf 0x591963d58c54fc4ce9243474d0f7394ca5427ac9d3)) (.leaf 0x1f896e2db7d)) (.fork
      (.leaf 0x5e7cf4f) (.leaf 0x69810b328308b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37bcdeb) (.leaf 0xc973234c65)) (.leaf 0x14d34e0d331)) (.fork (.fork
      (.leaf 0x3e4cb99) (.leaf 0x945)) (.leaf 0x52d94ac47710883cd0b3b))) (.fork (.fork (.fork
      (.leaf 0x1cf3) (.leaf 0x53d4e5337940f3)) (.leaf 0x224b594563b)) (.fork (.leaf 0x16573974def)
      (.leaf 0x168244c8fde34d893d)))) (.fork (.fork (.fork (.fork (.leaf 0x5935647) (.leaf
      (words [0x8d2bf49d326ac8fb, 0xcf7e394cde533c0c, 0x8f54dd52453863e7, 0xe8915e3878c96475,
      0x251]))) (.leaf 0x1f9d53fd4d3)) (.fork (.leaf 0x14913264c8f)
      (.leaf 0x891223a4e50f9b2e708f4))) (.fork (.fork (.fork (.leaf 0x23c324cc901)
      (.leaf 0x59e4b382a2ca59)) (.leaf 0x250d84460f3)) (.fork (.leaf 0x192b44cd0a7)
      (.leaf 0x54f953c54e9538))))))

/-- A part of `db9_285`. -/
def db9_285_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2450912) (.leaf 0x15102ce09e4))
      (.leaf 0x239b440d0f9)) (.fork (.fork (.leaf 0x124129249d1) (.leaf 0xb3f))
      (.leaf 0x15fa5298f5632b88b1))) (.fork (.fork (.fork (.leaf 0x1e627981e5e7971e5a) (.leaf
      (words [0xe7238087e212c840, 0x8afe2974a5927d49, 0x938df133a8ce72e8, 0x748b50f63e48f8b3,
      0x4fe53d14dd4e6925, 0x65f9c6e5d6545939, 0x8e]))) (.leaf 0x23d754ed4f5)) (.fork
      (.leaf 0x7a0cd43) (.leaf 0xa8a2a009d3)))) (.fork (.fork (.fork (.fork (.leaf 0x43cd0ef)
      (.leaf 0x1f9d58e924d490cf9a397cde52ea4a4b279c9ab23fc8fb)) (.leaf 0x1f9d4ea5381)) (.fork
      (.fork (.leaf 0x163b2e74b45) (.leaf 0xc98)) (.leaf 0x78d9ce24e5924233cc8f6))) (.fork (.fork
      (.fork (.leaf 0x33b48ef) (.leaf 0x274c0f3)) (.leaf 0x1cf16925a17)) (.fork (.leaf 0x4e14f8b)
      (.leaf 0x592133c3d04b44))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33dccf1)
      (.leaf 0x59214f443e0cfc)) (.leaf 0x89ad243)) (.fork (.fork (.leaf 0x25112a04a63)
      (.leaf 0x22488909f915945642590163a54088e4)) (.leaf 0x63e97a64ea91023968a5f))) (.fork (.fork
      (.fork (.leaf 0x18e7) (.leaf 0x1f9159594fd53a50f843d9080397ccec)) (.leaf 0x20f15945633))
      (.fork (.leaf 0x1503397cde7) (.leaf 0x2922a4613cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x544d511) (.leaf 0x224588ed647590163a53d54d34e4134143d8d06)) (.leaf 0x1d2d54d54c7))
      (.fork (.leaf 0xfdf34dcc65) (.leaf 0x1652592133c3cfcb44))) (.fork (.fork (.fork
      (.leaf 0x1fcb24dc8e7) (.leaf 0x8f0567959314fe2ce0aff)) (.leaf 0x223b83960df)) (.fork
      (.leaf 0x1491425508b) (.leaf 0x1d144f213c6348c92d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2bfcafd) (.leaf 0x59314fe4cc90fc2ce8afc)) (.leaf 0x54651e3)) (.fork (.fork
      (.leaf 0x5e64a53) (.leaf 0x53a1341)) (.leaf 0x59e952644a8fd634b8931))) (.fork (.fork (.fork
      (.leaf 0x8f6e3d5) (.leaf
      (words [0x94292892a2424841, 0x8e533794cf033a0b, 0x90d23743b10933f3, 0x558f562953a94dd4,
      0x898a245843a10]))) (.leaf 0x1ced5925617)) (.fork (.leaf 0x23993414cfb)
      (.leaf 0x3508d3831989aa)))) (.fork (.fork (.fork (.fork (.leaf 0x4d19344)
      (.leaf 0x20f47e4564858ed63253d14e149352373418d0123a80f3)) (.leaf 0x164f540d491)) (.fork
      (.leaf 0x20e52ea4b93) (.leaf 0x1e3878b9e24389ca2e))) (.fork (.fork (.fork (.leaf 0x53b48fb)
      (.leaf
      (words [0x5d37bcd0a2ce09d1, 0x513c441d0f341f8e, 0xa1163d58c562953f, 0xd8a0223b83a5f955,
      0x25288f5a3c]))) (.leaf 0x252374adcf9)) (.fork (.leaf 0x83b4f93) (.leaf 0xa9d9295))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c8cf21)
      (.leaf 0x239988ed63d3e7ce5f2e78afc294c9e726ac8fb)) (.leaf 0x15274f4d333)) (.fork (.fork
      (.leaf 0x52c4b3f) (.leaf 0x1693)) (.leaf 0x6e39a3a49090ee3e68ba3))) (.fork (.fork (.fork
      (.leaf 0x845c0f3) (.leaf 0x1f9553f94f4537539a4e290f63e48df1341ca5429489e726a48e7))
      (.leaf 0x23cf5a1d64d)) (.fork (.leaf 0x7e8ce5d) (.leaf 0x1b7848b10d83e10b8f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18b862d98b462c98b0) (.leaf 0x224588ed63d53f94fc))
      (.leaf 0x20e553d54dd)) (.fork (.leaf 0x1633339cc97) (.leaf 0x252e8f68feb2fc894a))) (.fork
      (.fork (.fork (.leaf 0xc6726fc9ab) (.leaf 0x7e54b3a2ce0a59)) (.leaf 0x2511898e243)) (.fork
      (.leaf 0x1f9943f50df) (.leaf 0x6e49b906e31b8a))))))

/-- A part of `db9_285`. -/
def db9_285_80 : Bank ℕ :=
  .fork db9_285_78 db9_285_79

/-- A part of `db9_285`. -/
def db9_285_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23948e1) (.leaf 0x94424e8840))
      (.leaf 0x224544050ed)) (.fork (.fork (.leaf 0xfeb2a6c9bf) (.leaf 0x163b537cb38))
      (.leaf 0xdee3790861))) (.fork (.fork (.fork (.leaf 0x1cdc7369cd87359cd4)
      (.leaf 0x5e5978c5e091f6)) (.leaf 0x226354654eb)) (.fork (.leaf 0x73f4d15)
      (.leaf 0x8ec23a643e4a56)))) (.fork (.fork (.fork (.fork (.leaf 0x42f10ba)
      (.leaf 0x8922242839565654094fe53f51dd474d0de3e68de5292c9e726ac8fb)) (.leaf 0x6a0d35f)) (.fork
      (.fork (.leaf 0x162b2e2cb45) (.leaf 0xe90)) (.leaf 0x161e585133a4798c97))) (.fork (.fork
      (.fork (.leaf 0xb2f221c84b) (.leaf 0x7e551e72ce00f3)) (.leaf 0x1e7b64b58c5)) (.fork
      (.leaf 0x10ed3e64f17) (.leaf 0x63718d247f0e01))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32c0cae32b0caa) (.leaf 0x64b528948011fa41d0e9134d89d1)) (.leaf 0x20dd4905237))
      (.fork (.fork (.leaf 0x223b294ca49) (.leaf 0x1d335a4165054f0946))
      (.leaf 0x18da5e1938a4388a3f))) (.fork (.fork (.fork (.leaf 0x1653)
      (.leaf 0x223b53d4e533794b38274c0f3)) (.leaf 0x20e75925631)) (.fork (.leaf 0x5394de5)
      (.leaf 0x8a0a2784e6cf9a33c8a4a)))) (.fork (.fork (.fork (.fork (.leaf 0x14d053394cc53294c8)
      (.leaf 0x53fd4d739749e7)) (.leaf 0x1b9953d54b9)) (.fork (.leaf 0xdb93194c5b)
      (.leaf 0x44010f641f8f19))) (.fork (.fork (.fork (.leaf 0x1b8923c48c9)
      (.leaf 0x16494cf12564378b932ce0944)) (.leaf 0x23c77f1df91)) (.fork (.leaf 0x133b424d07f)
      (.leaf 0x3428d00)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a55)
      (.leaf 0x2ce0aff27bc9ab)) (.leaf 0x14a948051e3)) (.fork (.fork (.leaf 0x163128fc9f1)
      (.leaf 0x890df9933c4cec)) (.leaf 0x165053f1100341090b))) (.fork (.fork (.fork
      (.leaf 0x227c89ea27889da274) (.leaf
      (words [0x26242890123ec8e3, 0xb9e2a2ca5e24d09, 0x904fd83e7ce5033b, 0x84cdd256495124d4,
      0xf917e25679547151, 0x6e262891623b8461, 0x94625158e]))) (.leaf 0x1a855a25607)) (.fork
      (.leaf 0x223d33f4cf3) (.leaf 0x945a50c496ce5a3418bb2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49bd269) (.leaf 0x4969258297c9d321f4843)) (.leaf 0x15f7528d48f)) (.fork
      (.leaf 0x1f952ea4b8b) (.leaf 0x13964e313824750dd9))) (.fork (.fork (.fork
      (.leaf 0x13a12404889) (.leaf 0x224563f18f6595d5f253f53a947710e341f8df027bc9eb))
      (.leaf 0x25156f25ba1)) (.fork (.leaf 0x1e7d3f84f7d) (.leaf 0x1524478cde03230b38))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x397ce5b) (.leaf 0x223b4e693982e88ba02cc48f5221c84d))
      (.leaf 0x14dd4e2d333)) (.fork (.fork (.leaf 0x4a5cbf1) (.leaf 0x1251))
      (.leaf 0x1b766888b8d))) (.fork (.fork (.fork (.leaf 0x1f93) (.leaf 0x16465370de52ce00f3))
      (.leaf 0x227359fd643)) (.fork (.leaf 0x1a853a44e0f) (.leaf 0x17a64ea91023968a5f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x16925a4168e5a3168a)
      (.leaf 0x239b891564058e94fc53d54d33418d042ea4b982d18afc)) (.leaf 0x1fc754954d3)) (.fork
      (.leaf 0x14e933c4c8d) (.leaf 0x945a3c24f48fd52f68932))) (.fork (.fork (.fork
      (.leaf 0xb3b279c9a1) (.leaf 0x20ef4cf0b452ce0a59)) (.leaf 0x291f849e113)) (.fork
      (.leaf 0x1e4d441d0d3) (.leaf 0x5db976c5da9766))))))

/-- A part of `db9_285`. -/
def db9_285_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c945) (.leaf 0xd063410d01))
      (.leaf 0x9415107)) (.fork (.fork (.leaf 0x525c9eb) (.leaf 0x37c4c99))
      (.leaf 0x161453010c43dc08cf))) (.fork (.fork (.fork (.leaf 0x1fc07ef9fbc7ee9fb8)
      (.leaf 0x891610e83cd63d58cd62b53a5491394cde533c0b9c2e24b442bfc9e5274c9a9))
      (.leaf 0x2bcf54ed531)) (.fork (.leaf 0x1fa3342cce3) (.leaf 0x59e967047a4dec3260b44)))) (.fork
      (.fork (.fork (.fork (.leaf 0x44bd12d) (.leaf 0x7f71fd87e54bf32e3c946))
      (.leaf 0x21114f2538d)) (.fork (.leaf 0x16892fa4b49) (.leaf 0x1e7074713d034bc930))) (.fork
      (.fork (.fork (.leaf 0x3f3c92d) (.leaf 0x20dc)) (.leaf 0x20f3693da31)) (.fork
      (.leaf 0x14d33e1cf35) (.leaf 0x250a4f18fcb2f38926))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x347cd19) (.leaf 0x5a454cc3df4de734dcc65)) (.leaf 0x251f4a1d255)) (.fork (.fork
      (.leaf 0xcfd2ea4aff) (.leaf 0x2518941)) (.leaf 0x8c822f884d))) (.fork (.fork (.fork
      (.leaf 0x1a87) (.leaf 0x20e559594fd53a4e5f3388afc)) (.leaf 0x211959e5633)) (.fork
      (.leaf 0x58c4df1) (.leaf 0x16284360f8433708e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1606581160258015fe)
      (.leaf 0x8395656591d64058e94f553b94ec534d1024378e533428b982d24afe)) (.leaf 0x1f8153954d3))
      (.fork (.leaf 0x113f350cc71) (.leaf 0x73e9cf03dccb7a))) (.fork (.fork (.fork
      (.leaf 0x20ef24248f1) (.leaf 0x14f42ce0afc)) (.leaf 0x23c584660e5)) (.fork
      (.leaf 0x160142c5093) (.leaf 0x495124a474887c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e3cb89) (.leaf 0x59414fc4400d04)) (.leaf 0x164949351e9)) (.fork (.fork
      (.leaf 0x647ca8b) (.leaf 0x251f8f5553954c4946)) (.leaf 0x5a4153c4500945))) (.fork (.fork
      (.fork (.leaf 0xa44a910) (.leaf 0x53314c24cc91de)) (.leaf 0x1e7159e561f)) (.fork
      (.leaf 0x291334bcd25) (.leaf 0x54e152e4cdcf3432309e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e5d395) (.leaf 0x7e4565653f54e94418e5f33b0afc)) (.leaf 0x17d954c549b)) (.fork
      (.leaf 0x21292fa4b99) (.leaf 0x22688451fc039dca80))) (.fork (.fork (.fork (.leaf 0x58b48e7)
      (.leaf
      (words [0x382bfca8427448e6, 0x8e5d3418b982e58b, 0x4190f243790dc3e2, 0x95931628534d3d44,
      0x7f1da7668c167]))) (.leaf 0x20e57e45f81)) (.fork (.leaf 0x22653f34f9b) (.leaf 0x7f31385)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e2cf89) (.leaf
      (words [0x382c1c8f6238484d, 0xccf433c8b8e2e30b, 0x3d90ef41d4f9f375, 0x14e293834e013304,
      0xfa059594dd535d3a, 0x2224288f223b7e89, 0x89]))) (.leaf 0x16314e2d33d)) (.fork (.fork
      (.leaf 0x14dd2e64b39) (.leaf 0x9f5)) (.leaf 0x1bb6698926a3f08bc7))) (.fork (.fork (.fork
      (.leaf 0x23bf) (.leaf 0x58ed4db4e4133b)) (.leaf 0x252d5a45657)) (.fork (.leaf 0x83d4e5f)
      (.leaf 0x6f68bf1)))) (.fork (.fork (.fork (.fork (.leaf 0x1a3468c9a3068b9a2c)
      (.leaf 0x591963b53d4e5326ac87e21000f3)) (.leaf 0x20f353fd4e1)) (.fork (.leaf 0x5d9cca7)
      (.leaf 0x151254210892ce89e6))) (.fork (.fork (.fork (.leaf 0xd07297c9ab)
      (.leaf 0x83c163b54090f23428a63)) (.leaf 0x27c389c625d)) (.fork (.leaf 0x20e743dd0e3)
      (.leaf 0x7a29e887a11e82))))))

/-- A part of `db9_285`. -/
def db9_285_83 : Bank ℕ :=
  .fork db9_285_81 db9_285_82

/-- A part of `db9_285`. -/
def db9_285_84 : Bank ℕ :=
  .fork db9_285_80 db9_285_83

/-- A part of `db9_285`. -/
def db9_285_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c623108c2)
      (.leaf 0x94ba52c94a2526)) (.leaf 0x211544950e9)) (.fork (.fork (.leaf 0xf4127c49bf)
      (.leaf 0x2264844151e54614d72a049eb)) (.leaf 0x2d08b382bf084b))) (.fork (.fork (.fork
      (.leaf 0x1ba66e91ba26e81b9e)
      (.leaf 0x210e8395f89547951853e54d7394cd003378cdc2e78b8a292c9d326ac99f))
      (.leaf 0x224553f54e9)) (.fork (.leaf 0x7344ce3) (.leaf 0x7ec9fa8437cb8a28d88e2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x420507f)
      (.leaf 0x223c7e754ea492ce5f3794cf223fc8f823ac87f217c84d)) (.leaf 0x5a45341)) (.fork (.fork
      (.leaf 0x15fd2d74b49) (.leaf 0x1690)) (.leaf 0x10ce431107e41d0c71))) (.fork (.fork (.fork
      (.leaf 0xa4b23dc843) (.leaf 0x53f524133c8b9e2ce00f3)) (.leaf 0x23d75f8d79d)) (.fork
      (.leaf 0x10753c84f17) (.leaf 0x74c9292350c946))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3170c5a) (.leaf 0x54f953c54c528c4a28f7d3504c8d)) (.leaf 0x1f91493522d)) (.fork
      (.fork (.leaf 0x20e52954a3f) (.leaf 0x6a09a7c5945533441c9eb)) (.leaf 0x18c05db10c83880a21)))
      (.fork (.fork (.fork (.leaf 0x15ff) (.leaf 0x162b534cf37337cc8f)) (.leaf 0x1fd95a35629))
      (.fork (.leaf 0x14bd3864de7) (.leaf 0x1fdc7f493833e20ce0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52cd4b1) (.leaf 0x163b49350f6394c9a9267c8ff210c0f3)) (.leaf 0x1a8554d54b3)) (.fork
      (.leaf 0x23d72fbcba9) (.leaf 0xd0a3400c67))) (.fork (.fork (.fork (.leaf 0x1a3d23e48bf)
      (.leaf 0x83d20ee7e4563b33ecb942e48b48)) (.leaf 0x23b97ef5f95)) (.fork (.leaf 0x12394395077)
      (.leaf 0xd0433e8afc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2874a19)
      (.leaf 0x23a543dce53)) (.leaf 0x139549051d3)) (.fork (.fork (.leaf 0x57d49f5)
      (.leaf 0x223b83a5f9559254e8535d10343f50ef437ce5d)) (.leaf 0x164853d10f833f08ff))) (.fork
      (.fork (.fork (.leaf 0x88f623b) (.leaf 0x14fe53f54e9534ce533794b482ce0afe24048ed))
      (.leaf 0x1a3958f5601)) (.fork (.leaf 0x20ef3414ced) (.leaf 0x23c68ef124d3950d00)))) (.fork
      (.fork (.fork (.fork (.leaf 0x494524b) (.leaf 0x58e8e5f26a084d21000f3)) (.leaf 0x9f3d3bd))
      (.fork (.leaf 0x6f6cbf3) (.leaf 0x3e70f923e20dbb))) (.fork (.fork (.fork
      (.leaf 0x1377235c887) (.leaf 0x4931241394ca562948a4b)) (.leaf 0x224b6e85b8b)) (.fork
      (.leaf 0x73bcf77) (.leaf 0x225043ccb9e29288f6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x394ce4f) (.leaf 0x161052f0cc423208c6)) (.leaf 0x14d34e05337)) (.fork (.fork
      (.leaf 0x44dcbe9) (.leaf 0x6e99a524969106)) (.leaf 0x6d99a1248690c63dc8b75))) (.fork (.fork
      (.fork (.leaf 0x1e37) (.leaf 0x94923d02fa0940)) (.leaf 0x226559d563b)) (.fork
      (.leaf 0x16913a64def) (.leaf 0x15ee4cf109437b09f5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167e59f167a59e1676) (.leaf 0x2d14afc)) (.leaf 0x1fb554454d3)) (.fork
      (.leaf 0x14d7337cc8f) (.leaf 0x941a3b24f08fc3))) (.fork (.fork (.fork (.leaf 0x252124f490b)
      (.leaf 0x16312ce0a59)) (.leaf 0x252184860f1)) (.fork (.leaf 0x1b9743dd0bb)
      (.leaf 0x593164a5921646))))))

/-- A part of `db9_285`. -/
def db9_285_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93b) (.leaf 0x2d70b52))
      (.leaf 0x23c144a50f7)) (.fork (.fork (.leaf 0x12932a6c9d3) (.leaf 0x1609))
      (.leaf 0x58414bc33108c3))) (.fork (.fork (.fork (.leaf 0x1f987e59f947e49f90)
      (.leaf 0x37949a821000f3)) (.leaf 0x252154c54ff)) (.fork (.leaf 0x1f9133ecce1)
      (.leaf 0x549951c4774de23238b3a)))) (.fork (.fork (.fork (.fork (.leaf 0x441d101)
      (.leaf 0x223b4e548f5)) (.leaf 0x20df4e5d38d)) (.fork (.leaf 0x16472e9cb43)
      (.leaf 0x1e5073f0d13))) (.fork (.fork (.fork (.leaf 0x3e248e7) (.leaf 0x1e2d))
      (.leaf 0x1fd36a15a23)) (.fork (.leaf 0x4edcfbd) (.leaf 0x1f9c4e00f872e208e0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x341cd05) (.leaf 0x74ad92a6304d3932b8caa))
      (.leaf 0x23cd4a2524d)) (.fork (.fork (.leaf 0xc8d2ce4afd) (.leaf 0x5a456503794946))
      (.leaf 0x192c5f611343a30a8f))) (.fork (.fork (.fork (.leaf 0x1a25)
      (.leaf 0x224553d4e533794b38274c0f3)) (.leaf 0x211159d5631)) (.fork (.leaf 0x161b3884def)
      (.leaf 0x58208c7)))) (.fork (.fork (.fork (.fork (.leaf 0x54cd531) (.leaf 0x211a7f18a86))
      (.leaf 0x1e5d54454cb)) (.fork (.leaf 0x10a932b4c71) (.leaf 0x1a52692135e3d748be))) (.fork
      (.fork (.fork (.leaf 0x20e924048ed)
      (.leaf 0x27bc94560ef7ea167859916514f4134144050f24204fdb3e2ce5d37bca8b))
      (.leaf 0x239b83be0e7)) (.fork (.leaf 0x14dd439d08b) (.leaf 0x943a3ba4f28fd03f3892a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d14b43)
      (.leaf 0x10883cd0de72d10b422ce0a1d)) (.leaf 0x162b48bd1e9)) (.fork (.fork (.leaf 0x6314a31)
      (.leaf 0x5a41141)) (.leaf 0x5a1953244d893b))) (.fork (.fork (.fork
      (.leaf 0x251a94625169452512) (.leaf 0x890e23b84394fe53d14dd535d24143d8e5d3794b38274c9ab))
      (.leaf 0x1e2158a561f)) (.fork (.leaf 0x24f93444d07) (.leaf 0x12964a311d3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4de1376) (.leaf 0x23c189ca0e554a1526540d4f5394cde53414ba92bfca8a))
      (.leaf 0x175752bd49b)) (.fork (.leaf 0x20ef2eccb93) (.leaf 0x891a0f27e79256397ca5e))) (.fork
      (.fork (.fork (.leaf 0x54cc941) (.leaf 0x1f9f58c54ff53e14d853493362e88b38))
      (.leaf 0x22817a15e35)) (.fork (.leaf 0x21013ef4f95) (.leaf 0x5f813453d20ca0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3dccf71) (.leaf 0x7e74b89238484d))
      (.leaf 0x16074d7d341)) (.fork (.fork (.leaf 0x14d32e24b3b) (.leaf 0x10fc))
      (.leaf 0x1ba6694925a4418bb1))) (.fork (.fork (.fork (.leaf 0x224d)
      (.leaf 0x1f9558b962c537539a4cccf8b2e20b442d088e0)) (.leaf 0x251159d5657)) (.fork
      (.leaf 0x8394e55) (.leaf 0x6ea925e3ed8bbd)))) (.fork (.fork (.fork (.fork (.leaf 0x64b592b)
      (.leaf 0x163a394c9a821000f3)) (.leaf 0x20f353f54dd)) (.fork (.leaf 0x1663347cc97)
      (.leaf 0xfc63ef0f17))) (.fork (.fork (.fork (.leaf 0xcdf28dc9ab) (.leaf 0x2ce0a59))
      (.leaf 0x251f89e6243)) (.fork (.leaf 0x1fc744ad0db) (.leaf 0x73e9cf873d9cf4))))))

/-- A part of `db9_285`. -/
def db9_285_87 : Bank ℕ :=
  .fork db9_285_85 db9_285_86

/-- A part of `db9_285`. -/
def db9_285_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ef) (.leaf 0x190c4f0ce73))
      (.leaf 0x224b441d0f3)) (.fork (.fork (.leaf 0x11df279c9d3) (.leaf 0x535cb38))
      (.leaf 0x4cf13324200887))) (.fork (.fork (.fork (.leaf 0x1d2c74a9d287499d24) (.leaf
      (words [0xe723a887e212c843, 0x8b882974a5927d49, 0xe54f883938df12e8, 0x34e1d25748dd0f63,
      0x657591d4fe53d14d, 0x239983c20e66e5d]))) (.leaf 0x23b554754f9)) (.fork (.leaf 0x78cccf7)
      (.leaf 0x940a4f8441cbb2297890a)))) (.fork (.fork (.fork (.fork (.leaf 0x437d0d9)
      (.leaf 0x58e89a821f084d21000f3)) (.leaf 0x6f85369)) (.fork (.fork (.leaf 0x16312e4cb49)
      (.leaf 0x1e47)) (.leaf 0x1a20685935e32d48be))) (.fork (.fork (.fork (.leaf 0xbb3242c84d)
      (.leaf 0x59250f62ce00f3)) (.leaf 0x239963e58ef)) (.fork (.leaf 0x12073d7cf23)
      (.leaf 0x898a10e39dca7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3388ce03378cdc)
      (.leaf
      (words [0x2c274493e23348b2, 0xcbe62e00b7e2de8a, 0xc84e9134d8d0632a, 0x343550c541d0f7d3,
      0x256478d1d444d113, 0xc549c5259289496d, 0x74adcf163f18f654, 0xa68e81e4d7911e3e, 0x23])))
      (.leaf 0x20f3495d239)) (.fork (.fork (.leaf 0x22812a64a49) (.leaf 0x5a4165137949f02518944))
      (.leaf 0x18ea5e5939a43c8a4b))) (.fork (.fork (.fork (.leaf 0x177d) (.leaf 0x33c8ce833789aa))
      (.leaf 0x20e55935635)) (.fork (.leaf 0x14f9394cde5) (.leaf 0x252a94813a93418a5e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14ee53b14ea53a14e6) (.leaf 0x124c43dce5321f8843))
      (.leaf 0x1ce353ad4c3)) (.fork (.leaf 0xf413264c67) (.leaf 0x125a4940f23))) (.fork (.fork
      (.fork (.leaf 0x1f9524048e3) (.leaf 0x23ba8ed223d8441f952a04a59)) (.leaf 0x25157f15f9d))
      (.fork (.leaf 0x138d4395081) (.leaf 0x251e2f8893a)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a04a7d) (.leaf 0x23208be)) (.leaf 0x14eb490d1df)) (.fork (.fork
      (.leaf 0x165129749ef) (.leaf 0x7a11d304a40944)) (.leaf 0x16665448fc2346891d))) (.fork (.fork
      (.fork (.leaf 0x23bc8eea3b88eda3b4) (.leaf
      (words [0xe534b4ce22d2092d, 0x512244810df41fcd, 0x8f563858c151d48b, 0x47e4567959d16565,
      0x22638445fc]))) (.leaf 0x1ba5595d60f)) (.fork (.leaf 0x22433414cf7)
      (.leaf 0x251893c2224842)))) (.fork (.fork (.fork (.fork (.leaf 0x4cd93344cc9330)
      (.leaf 0x163b27449a8210c0f3)) (.leaf 0x1633537d48f)) (.fork (.leaf 0x1fb92f44b8f)
      (.leaf 0x17905e1977c47c0df5))) (.fork (.fork (.fork (.leaf 0x53648e7)
      (.leaf 0x1cec592563d58510f73974de52ce09d1)) (.leaf 0x223d73b5ce3)) (.fork (.leaf 0x7e84f8b)
      (.leaf 0x899124333c8b9e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a44e8b)
      (.leaf 0x7e5564958b962c2954a3527d09f2)) (.leaf 0x14e94e55331)) (.fork (.fork
      (.leaf 0x13a92ec4b2f) (.leaf 0x1f9e)) (.leaf 0x1b8068b0b97))) (.fork (.fork (.fork
      (.leaf 0x839c0f3) (.leaf 0x890e10e83c60e97e6525a4960e5a3418ce82e50b92297c9d326a49a1))
      (.leaf 0x22815a3563d)) (.fork (.leaf 0x7e44e4f) (.leaf 0x5f8913e3a58a9b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e5d791) (.leaf 0x14eb394cde52744843)) (.leaf 0x1fcd54cd4db)) (.fork
      (.leaf 0x153134e4c8f) (.leaf 0x251e8f28fe12f8893a))) (.fork (.fork (.fork
      (.leaf 0xb9f292c9a1) (.leaf 0xb452ce0a59)) (.leaf 0x23cd89e623d)) (.fork
      (.leaf 0x1f9143dd0db) (.leaf 0x6859a146849a0e))))))

/-- A part of `db9_285`. -/
def db9_285_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0x5a4553054b0de7))
      (.leaf 0x252f450d107)) (.fork (.fork (.leaf 0x14dd29049e5)
      (.leaf 0x223e88f164c590163a58d9630537d33a4cc8ba3)) (.leaf 0x162653488e5))) (.fork (.fork
      (.fork (.leaf 0x20ec83aa0e8839a0e4) (.leaf 0x6e31a4c534d240474d0ec394cde52d24afe29249d3))
      (.leaf 0x18b3582d5f7)) (.fork (.leaf 0x20e53404ce7) (.leaf 0x1fc67ef122f3378b8a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x47b51e7) (.leaf 0x4774f373c8cf19)) (.leaf 0x22454ea5395))
      (.fork (.leaf 0x68b4b93) (.leaf 0x1e8474c1290350c944))) (.fork (.fork (.fork
      (.leaf 0x43cc8f9) (.leaf 0x592563d53f51e743dd0e841dcde729249eb)) (.leaf 0x24f96965a4f))
      (.fork (.leaf 0x160b3d9cf3f) (.leaf 0x9478fe12f8893a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3760dd6) (.leaf 0x5a454cc4340de7)) (.leaf 0xa9dd293)) (.fork (.fork
      (.leaf 0xd392f94aff) (.leaf 0x23c9)) (.leaf 0xe183838b09))) (.fork (.fork (.fork
      (.leaf 0x1bb7) (.leaf 0x14f55370e5337940f3)) (.leaf 0x223d593563b)) (.fork
      (.leaf 0x164b394cdef) (.leaf 0x5968fb63438915)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58ad629) (.leaf 0x7e45656591d64058e94f553b94ec5375386441d0f643a0e532e38afe))
      (.leaf 0x1f9553e54d3)) (.fork (.leaf 0x4d7ccb9) (.leaf 0x1f9a7e40f89))) (.fork (.fork (.fork
      (.leaf 0x224324248f7) (.leaf 0x167943d8b382a2ca59)) (.leaf 0x24f983f60f3)) (.fork
      (.leaf 0x163d43b5093) (.leaf 0x53414ce53314ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e8cb9f) (.leaf 0x13404cf133a)) (.leaf 0x59f51ed)) (.fork (.fork
      (.leaf 0x1ba7298ca1d) (.leaf 0x7e4553344e50fd379ca5e)) (.leaf 0xcb032989a9))) (.fork (.fork
      (.fork (.leaf 0x14b5) (.leaf 0x1f9d53f14eb53753314954e5d3794cfa33c8a5c28d49d021040f3))
      (.leaf 0x1f8b58ed629)) (.fork (.leaf 0x4784de5) (.leaf 0x17e05f593453d20ca0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f0d3bd) (.leaf 0x43dce5326a484d210c0f3)) (.leaf 0x193554e54a3))
      (.fork (.leaf 0x22432ec4b9f) (.leaf 0x226e8469fc63a0ca86))) (.fork (.fork (.fork
      (.leaf 0x58ec8f7) (.leaf 0x58ad0de43710953374c99)) (.leaf 0x212d7f65f7f)) (.fork
      (.leaf 0x93fcfc7) (.leaf 0xa4613cb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e7cf9b)
      (.leaf 0x14d34eace5d37949e527449ab21f00f3)) (.leaf 0x163d4e5533b)) (.fork (.fork
      (.leaf 0x14e92e74b39) (.leaf 0x133b)) (.leaf 0x1bd86a1128c44e0be3))) (.fork (.fork (.fork
      (.leaf 0x252b) (.leaf 0x890c8f9)) (.leaf 0x1a155db5759)) (.fork (.leaf 0x890ce59)
      (.leaf 0x1e204e0122c338c8e0)))) (.fork (.fork (.fork (.fork (.leaf 0x1a5c6969a586959a54)
      (.leaf 0x22628438a7a)) (.leaf 0x2111547d4dd)) (.fork (.leaf 0x683ccb5)
      (.leaf 0x166a59810952d209f4))) (.fork (.fork (.fork (.leaf 0x37949eb)
      (.leaf 0x163154094e94ce93303428b38)) (.leaf 0x29138f0e3b9)) (.fork (.leaf 0x20e543e50e9)
      (.leaf 0x890223e88f223a))))))

/-- A part of `db9_285`. -/
def db9_285_90 : Bank ℕ :=
  .fork db9_285_88 db9_285_89

/-- A part of `db9_285`. -/
def db9_285_91 : Bank ℕ :=
  .fork db9_285_87 db9_285_90

/-- A part of `db9_285`. -/
def db9_285_92 : Bank ℕ :=
  .fork db9_285_84 db9_285_91

/-- A part of `db9_285`. -/
def db9_285_93 : Bank ℕ :=
  .fork db9_285_77 db9_285_92

/-- A part of `db9_285`. -/
def db9_285_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213084a) (.leaf 0x8ea23a68e923a0))
      (.leaf 0x20f3440d0e5)) (.fork (.fork (.leaf 0x3864a1b)
      (.leaf 0x1a4c544550953d54e94e6d34143bd0813f0cdef2e8cb4523ec8c9)) (.leaf 0x291d948650d)))
      (.fork (.fork (.fork (.leaf 0x6a3da8d) (.leaf 0x9462512843965758ed4e94cc0b38298ca4b274c9ab))
      (.leaf 0x211b54a54dd)) (.fork (.leaf 0x1a53342ccbb) (.leaf 0x1bb66eb10bb28608c4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f1cfc3) (.leaf 0x13ab3974de527449ab21f00f3))
      (.leaf 0x16434e6d341)) (.fork (.fork (.leaf 0x151d2f44b3b) (.leaf 0x1341))
      (.leaf 0xa3028989a9))) (.fork (.fork (.fork (.leaf 0x2a6d) (.leaf 0x58a4cdd28d49f1))
      (.leaf 0x1cf15e8576f)) (.fork (.leaf 0x8974e73) (.leaf 0x7918d09))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f40bce) (.leaf 0x94b5e847a09e4d)) (.leaf 0x18ff496d201)) (.fork
      (.fork (.leaf 0x1f892924a35) (.leaf 0x7f49fcc6e8165154cd13937bca5e))
      (.leaf 0x14a8527933637989e5))) (.fork (.fork (.fork (.leaf 0x14e7)
      (.leaf 0x14f5534cde52ce09d126ac0f3)) (.leaf 0x1f91592562d)) (.fork (.leaf 0x493ce53)
      (.leaf 0x193664b13513d50cac)))) (.fork (.fork (.fork (.fork (.leaf 0x4f553d3)
      (.leaf 0x58ed4f549350f6394c9a9267c0f3)) (.leaf 0x1a29536d4b1)) (.fork (.leaf 0x22772f8cb9d)
      (.leaf 0xa5e29509bd2680842))) (.fork (.fork (.fork (.leaf 0x5a1c941)
      (.leaf 0x59314fe41f8b43)) (.leaf 0x22797f45f8b)) (.fork (.leaf 0x11d341fd075)
      (.leaf 0x3970e52)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e9)
      (.leaf 0x5444fc22ce4aff)) (.leaf 0x1333477d1d5)) (.fork (.fork (.leaf 0x14f929649eb)
      (.leaf 0x163053a0b99)) (.leaf 0x58c94de4388f8e33988ed))) (.fork (.fork (.fork
      (.leaf 0x210a84221068412102) (.leaf 0x7e7563d394cde5339cb432bfca8b)) (.leaf 0x18ff595d5fd))
      (.fork (.leaf 0x20e533f4ced) (.leaf 0x226c898924133c0b9c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48051fd) (.leaf 0x7e75f91537524d4774e5f2ce08ff)) (.leaf 0x22634f1d395)) (.fork
      (.leaf 0x6954bbd) (.leaf 0x23e08ee2390861))) (.fork (.fork (.fork (.leaf 0x122d238487d)
      (.leaf 0x83ba0e953f924348dd0f741d4cec29509d3)) (.leaf 0x26816a35a5b)) (.fork
      (.leaf 0x16833f7cf3f) (.leaf 0x59710952d109f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x379cde5) (.leaf 0x2cf8b3a27949ab)) (.leaf 0x14bd4da5337)) (.fork (.fork
      (.leaf 0x3e2cb8d) (.leaf 0x394c946)) (.leaf 0x52e94b04780b39))) (.fork (.fork (.fork
      (.leaf 0x1cdf) (.leaf 0x224b7e4510743d90e8)) (.leaf 0x2245595563b)) (.fork
      (.leaf 0x16553974def) (.leaf 0x152644a8fd634b8937)))) (.fork (.fork (.fork (.fork
      (.leaf 0x164c59296485919644)
      (.leaf 0x891623b5959647590d64058e94f5534d39043d8d062e9cba0294c9a1)) (.leaf 0x1f9153d54d9))
      (.fork (.leaf 0x4f04d1f) (.leaf 0x83ca0e84e30f952e508ec))) (.fork (.fork (.fork
      (.leaf 0x23b924a4901) (.leaf 0x20f153f14d34400f9d3410b38)) (.leaf 0x251184460ef)) (.fork
      (.leaf 0x167944a5093) (.leaf 0x54a95285499524))))))

/-- A part of `db9_285`. -/
def db9_285_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008fe) (.leaf 0x37b8de4))
      (.leaf 0x2287450d0f3)) (.fork (.fork (.leaf 0x123728fc9d1) (.leaf 0xb38))
      (.leaf 0x15ea52588a9))) (.fork (.fork (.fork (.leaf 0x7935e49)
      (.leaf 0x14d33794b38274c9a821000f3)) (.leaf 0x23cf54cd4f9)) (.fork (.leaf 0x79bcd2f)
      (.leaf 0xa8a2a009d1)))) (.fork (.fork (.fork (.fork (.leaf 0x43c90f043b90ec)
      (.leaf 0x14f853d924d3794a552744843)) (.leaf 0x1f954e85383)) (.fork (.fork
      (.leaf 0x163b2e8cb43) (.leaf 0x1e49)) (.leaf 0x1e287350ceb))) (.fork (.fork (.fork
      (.leaf 0x33ac8ef) (.leaf 0x11e727440f3)) (.leaf 0x1cd368ada17)) (.fork (.leaf 0x12933facf23)
      (.leaf 0x53f13303cdcb38))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33b4ce9)
      (.leaf 0x494124c29509d1)) (.leaf 0x22434955243)) (.fork (.fork (.leaf 0x23d52a64a53)
      (.leaf 0x1d336a09a7c5a4165158ed53c3cd4e5d37bc9ef)) (.leaf 0x63e97a64ea91023968a5d))) (.fork
      (.fork (.fork (.leaf 0x18bb) (.leaf 0x89154f55370e533794b38274c0f3)) (.leaf 0x20ef593d633))
      (.fork (.leaf 0x15033974de5) (.leaf 0x27d49f293bd3f10d1c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x540d4fd) (.leaf 0x58e94f5394cd0a2e98afd274c9ab21000f3)) (.leaf 0x1d1554754c3))
      (.fork (.leaf 0xfcd3494c67) (.leaf 0x150253e13363cdcb3e))) (.fork (.fork (.fork
      (.leaf 0x1f9f242c8e3) (.leaf 0x20ef5931646590d633534cafe)) (.leaf 0x223b839e0dd)) (.fork
      (.leaf 0x13d344ad081) (.leaf 0x74a128d34dc941)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a68a98) (.leaf 0x168c54e953054b1337379cbee2d24b39)) (.leaf 0x151349ad1df)) (.fork
      (.fork (.leaf 0x5d4ca13) (.leaf 0x7a154e8532d337)) (.leaf 0x167254791223f38929))) (.fork
      (.fork (.fork (.leaf 0x23da8f623d68f523d2) (.leaf 0x53f94e8394cde52ce09d326a00f3))
      (.leaf 0x1ce158f5615)) (.fork (.leaf 0x226d34b4cf1) (.leaf 0xbee2f90b312bf89a0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4d0533b)
      (.leaf 0x8f060e57e0564858ed4f453a51e743d8e5333e8c8c2ea49f1267c8ff21f484d))
      (.leaf 0x164953d5491)) (.fork (.leaf 0x20dd2e74b93) (.leaf 0x18e663718d247f0e01))) (.fork
      (.fork (.fork (.leaf 0x53948ef) (.leaf 0x54094fe53e14f44cd907e)) (.leaf 0x23cf74adcf1))
      (.fork (.leaf 0x8394f8f) (.leaf 0x250c496ce5a3418bb2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c64f17) (.leaf 0x4ea4b2f221c84d)) (.leaf 0x15214f35337)) (.fork (.fork
      (.leaf 0x52acb3b) (.leaf 0x23cd)) (.leaf 0x1b8a68d8ba1))) (.fork (.fork (.fork
      (.leaf 0x841c0f5) (.leaf 0x58f4de52ce00f3)) (.leaf 0x23cf5a1d64b)) (.fork (.leaf 0x7e84e5d)
      (.leaf 0x1b7848b10d83e10b8b)))) (.fork (.fork (.fork (.fork (.leaf 0x17dc5f697d85f597d4)
      (.leaf 0x595964058e94f553a94e9534d1e24780e5327449ab212c843)) (.leaf 0x20dd53a54df)) (.fork
      (.leaf 0x162b337cc99) (.leaf 0x25288f50feb2fb0944))) (.fork (.fork (.fork
      (.leaf 0xbef2a6c9a1) (.leaf 0x7f29a6c59fd657590163a58d963044191033974a8a))
      (.leaf 0x250f898e243)) (.fork (.leaf 0x1f9143dd0df) (.leaf 0x6a11a826a01a7c))))))

/-- A part of `db9_285`. -/
def db9_285_96 : Bank ℕ :=
  .fork db9_285_94 db9_285_95

/-- A part of `db9_285`. -/
def db9_285_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23648d7) (.leaf 0x64317b84ef0e6c))
      (.leaf 0x2243440d0ed)) (.fork (.fork (.leaf 0xfe12a449bf) (.leaf 0x8990b38))
      (.leaf 0xdee379085f))) (.fork (.fork (.fork (.leaf 0x7311cc2)
      (.leaf 0x164958f54eb4cc4e5d37940f3)) (.leaf 0x225954454e9)) (.fork (.leaf 0x73bcd01)
      (.leaf 0x8ec23a643dca56)))) (.fork (.fork (.fork (.fork (.leaf 0x42a10a6) (.leaf
      (words [0xf62384887217c84d, 0x8b8e2e30b3823fc8, 0x3d90ef41d4f9f33c, 0x953754d74e193844,
      0x656590163a53d54e, 0xa23c88edfa27e81, 0x8e6e24889]))) (.leaf 0x1a4d4ea5359)) (.fork (.fork
      (.leaf 0x161d2e14b45) (.leaf 0x1ced)) (.leaf 0x14cc53093324778c8f))) (.fork (.fork (.fork
      (.leaf 0xa992514841) (.leaf 0x1f954e1cb38274c0f3)) (.leaf 0x1d2b64c58c1)) (.fork
      (.leaf 0x10bd3da4f19) (.leaf 0x5e4178647c0df7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x329cca1) (.leaf 0x57d4def)) (.leaf 0x1fd94a4522d)) (.fork (.fork
      (.leaf 0x20f3297ca41) (.leaf 0x74cd690594153c27c494b)) (.leaf 0x18d05df13804360a37))) (.fork
      (.fork (.fork (.leaf 0x163f) (.leaf 0x223b53f54f553a0e533794b38274c0f3))
      (.leaf 0x20dd58ed637)) (.fork (.leaf 0x5364de7) (.leaf 0x227e89d1399)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14c653114c253014be) (.leaf 0x88ed39a4e60ba22e808f521f484d))
      (.leaf 0x1b8953954bd)) (.fork (.leaf 0x29132f6cbd1) (.leaf 0x44090f84200f17))) (.fork (.fork
      (.fork (.leaf 0x1b7d23948c9) (.leaf
      (words [0x3627d09f22518944, 0x4d073378bef2e24a, 0x4fd0de4370f86397, 0x74cc125547a51dc4,
      0xfd058a5539524538, 0x1]))) (.leaf 0x23c57f1df91)) (.fork (.leaf 0x1257440d077)
      (.leaf 0x1a7644a8fd6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2960a562950a52)
      (.leaf 0x94a251e3410a5c)) (.leaf 0x13bf49ad1d5)) (.fork (.fork (.leaf 0x163129049ef)
      (.leaf 0x53a14d733c4a8b)) (.leaf 0x165253f91023418909))) (.fork (.fork (.fork
      (.leaf 0x227289c226e89b226a) (.leaf 0x14fe534d2413974de52ce09d326ac0f3))
      (.leaf 0x1a6d59c5603)) (.fork (.leaf 0x211934b4ce7) (.leaf 0x945a50c495ce5a3418bb2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4995261) (.leaf 0x224383aa0e47e59f9059314f537940f3))
      (.leaf 0xa9f53d7)) (.fork (.leaf 0x1f912ea4b89) (.leaf 0x4e693904e18dd7))) (.fork (.fork
      (.fork (.leaf 0x139523d4887) (.leaf 0x1657594164654454fd496d24a47a11e747790f74364f89397c9d2))
      (.leaf 0x23d76f6db97)) (.fork (.leaf 0x791cf7d) (.leaf 0x15244774de03230b38))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3974e59) (.leaf 0x889218484d)) (.leaf 0x14dd4e45331))
      (.fork (.fork (.leaf 0x47dcb51) (.leaf 0xe55)) (.leaf 0x1b7c68a10dc3e20b8b))) (.fork (.fork
      (.fork (.leaf 0x1e87) (.leaf 0x20f153f54e13794a5d)) (.leaf 0x227359e563b)) (.fork
      (.leaf 0x68cce0f) (.leaf 0x18ee4e790f63938a59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5a1d685) (.leaf 0x10f6394cde53428afc274c9a821000f3)) (.leaf 0x1fc554a54d3)) (.fork
      (.leaf 0x14dd33b4c8f) (.leaf 0x25088ed0fcf))) (.fork (.fork (.fork (.leaf 0xaff26ac9a1)
      (.leaf 0x164c53f94f841f8d00)) (.leaf 0x27c1847610b)) (.fork (.leaf 0x1e3b43cd0d5)
      (.leaf 0x5a496905a3168a))))))

/-- A part of `db9_285`. -/
def db9_285_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945) (.leaf 0x15fc57d89f5))
      (.leaf 0x93ed107)) (.fork (.fork (.leaf 0x4f54a8b)
      (.leaf 0x59c54e13974df133c8ce8325ca3f26a49a1)) (.leaf 0x161653090c63dc88cd))) (.fork (.fork
      (.fork (.leaf 0x7ed5fb3) (.leaf 0x163d58ccde5325cb892bfca8b)) (.leaf 0x252f54fd503)) (.fork
      (.leaf 0x1f9d3414cdd) (.leaf 0x167e59d11e737c0b48)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44b912c44a9128) (.leaf 0x49351d3441d0f6)) (.leaf 0x20ef4ead391)) (.fork
      (.leaf 0x16832f8cb43) (.leaf 0x1e7074713d034b4930))) (.fork (.fork (.fork (.leaf 0x3e748fb)
      (.leaf 0x2121)) (.leaf 0x20e96915a31)) (.fork (.leaf 0x14b93da4f37) (.leaf 0x8e80fbb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3454d0f) (.leaf 0x5a454cc4340de73264c8d))
      (.leaf 0x944d25b)) (.fork (.fork (.leaf 0xcf32e7caff) (.leaf 0x54f4946))
      (.leaf 0x8c822f884b))) (.fork (.fork (.fork (.leaf 0x1a6b) (.leaf 0x53d54eb534ce533794b39))
      (.leaf 0x211f59e5631)) (.fork (.leaf 0x58dcdef) (.leaf 0x16284360f8433708e3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x57cd5ef) (.leaf 0x6899a225e0d7563794ce33308cb12d24afd28388c5))
      (.leaf 0x1f81537d4d3)) (.fork (.leaf 0x113334dcc6f) (.leaf 0x73e9cf03dc4b7a))) (.fork (.fork
      (.fork (.leaf 0x20ef24248ed) (.leaf 0x83bd67958e94f443a4b382bf8a59)) (.leaf 0x23c1847e0e5))
      (.fork (.leaf 0x153944f5089) (.leaf 0x165044091003418d04)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e38b8c2e28b88) (.leaf 0x2ce4afe)) (.leaf 0x163b49051e9)) (.fork
      (.fork (.leaf 0x647ca85) (.leaf 0x1254440d07f297c841)) (.leaf 0x5a0952e44c8fde34d8941)))
      (.fork (.fork (.fork (.leaf 0x94be529) (.leaf 0x150253f14e9534d331394cde5274c9ab))
      (.leaf 0x1e4d5955625)) (.fork (.leaf 0x25293504d05) (.leaf 0x54f15324ccc9e8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e4538d) (.leaf 0x839565653f54e94418e5f3388afc))
      (.leaf 0x17a153e549f)) (.fork (.leaf 0x21172f6cb99) (.leaf 0x22628439fba39dca7a))) (.fork
      (.fork (.fork (.leaf 0x583c8c9)
      (.leaf 0x224383c5fc459e564c58c9628534d0e23e38d2d2d20b382a108f1)) (.leaf 0x20dd7e25f7f))
      (.fork (.leaf 0x890cf9b) (.leaf 0x1fd84e04f843370a34))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e2cf85) (.leaf 0x4e5d38a4e010ef41d4dd7)) (.leaf 0x16314e4533b)) (.fork (.fork
      (.leaf 0x14d32e34b3f) (.leaf 0x1081)) (.leaf 0x1bb469812683f00bc5))) (.fork (.fork (.fork
      (.leaf 0x23ab) (.leaf
      (words [0xe627409aa26848e7, 0xcb4429789f527c89, 0xe10e5d3418cfc2e3, 0xc58114ff53e54f44,
      0x64e593163d58b962, 0xe23b7e75f955951, 0x89]))) (.leaf 0x25295a35651)) (.fork
      (.leaf 0x83bce5f) (.leaf 0x69d912a3f58bdb)))) (.fork (.fork (.fork (.fork (.leaf 0x68ada27)
      (.leaf 0x163b53d5387394cba92bf00f3)) (.leaf 0x20ef53f54e1)) (.fork (.leaf 0x168d3504c97)
      (.leaf 0x126e4991077))) (.fork (.fork (.fork (.leaf 0xcfd29549ab)
      (.leaf 0x8959fb66e8566258ed4fd53593c0441d0de39c0def3470b9e2ce0afe23d88f4))
      (.leaf 0x265d89a6251)) (.fork (.leaf 0x20e543e50e3) (.leaf 0x7989e607971e5a))))))

/-- A part of `db9_285`. -/
def db9_285_99 : Bank ℕ :=
  .fork db9_285_97 db9_285_98

/-- A part of `db9_285`. -/
def db9_285_100 : Bank ℕ :=
  .fork db9_285_96 db9_285_99

/-- A part of `db9_285`. -/
def db9_285_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9) (.leaf 0x946a5189452512))
      (.leaf 0x83fd0e9)) (.fork (.fork (.leaf 0xf37279c9bf) (.leaf 0x1633537cce7))
      (.leaf 0x9f027989be26a8843))) (.fork (.fork (.fork (.leaf 0x1b9c6e69b986e59b94)
      (.leaf 0x54495082ce89e6)) (.leaf 0x224353fd4e9)) (.fork (.leaf 0x1bab343ccbf)
      (.leaf 0x1fb47ea90db2e308e4)))) (.fork (.fork (.fork (.fork (.leaf 0x41d9074)
      (.leaf 0x26a087c218484d21000f3)) (.leaf 0x167f4f5d341)) (.fork (.fork (.leaf 0x153b2fbcb3b)
      (.leaf 0x1333)) (.leaf 0x10d0431908041d8c6f))) (.fork (.fork (.fork (.leaf 0xa3f23ac841)
      (.leaf 0x133d47a5075)) (.leaf 0x22435e9d797)) (.fork (.leaf 0x25273a6ce5d)
      (.leaf 0x79e928634e493a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fccbed)
      (.leaf 0xaf34feb3f7ca8f)) (.leaf 0x1f89490522d)) (.fork (.fork (.leaf 0x20dd2924a3f)
      (.leaf 0x252974cd690594553c27c4946)) (.leaf 0x57e15ee4cf109437b09f1))) (.fork (.fork (.fork
      (.leaf 0x15eb) (.leaf 0x88ee10e59594fd53d54ee53b14eb47891e0394cde02ce0a4b27a89e8274c9a9))
      (.leaf 0x1fcd5a25629)) (.fork (.leaf 0x14b3383cde7) (.leaf 0x1fdc7f493813e20ce0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52c54af) (.leaf 0x58ed4f449350f6394c9a9267c8ff21f40f3))
      (.leaf 0x1a6d54754af)) (.fork (.leaf 0x23c32f6cba9) (.leaf 0x3410cfa319cafc))) (.fork (.fork
      (.fork (.leaf 0x1a3323bc8bf) (.leaf 0x5924f8b2d0cb38)) (.leaf 0x23bb7ef5f91)) (.fork
      (.leaf 0x122d4365075) (.leaf 0x23a88e990f92960a56)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2870a1a2860a16) (.leaf 0x8bd)) (.leaf 0x138b48dd1d3)) (.fork (.fork
      (.leaf 0x57d49ef) (.leaf 0x53a10f243b4e55)) (.leaf 0x58f94ea43b8f9a33c88fb))) (.fork (.fork
      (.fork (.leaf 0x213284c212e84b212a) (.leaf 0x14fe534ce533794b3827949d326a00f3))
      (.leaf 0x1a2358a5607)) (.fork (.leaf 0x20ef341cceb) (.leaf 0x8f023b64934e4e33e8ba6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x494124e493124a) (.leaf 0x4cc5080)) (.leaf 0x8f2539f)) (.fork
      (.leaf 0x6e7cbb3) (.leaf 0x3e70f923e20db9))) (.fork (.fork (.fork (.leaf 0x1257242c87f)
      (.leaf 0x20ee83a4e5d341ccec292ca3f)) (.leaf 0x20e76e5db83)) (.fork (.leaf 0x1ce73e7cf77)
      (.leaf 0x225043bcb9e29288f6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38b0e2a38a0e26)
      (.leaf 0x580d0952d10a0e28309f022e88b8)) (.leaf 0x14d74e0d333)) (.fork (.fork
      (.leaf 0x4354b83) (.leaf 0x1687)) (.leaf 0x584160647b0b45))) (.fork (.fork (.fork
      (.leaf 0x78a40f3) (.leaf 0x8e6623b594163c53f94fd53e54f4534d1ed43dce5d37989ea27a09a9))
      (.leaf 0x225d599563b)) (.fork (.leaf 0x16873a44def) (.leaf 0x15ee4cf109437b09ef)))) (.fork
      (.fork (.fork (.fork (.leaf 0x166a59a16665991662)
      (.leaf 0x89160df53a54d34e1d0f6394cde53428b982e549d3267c8ee21f484b)) (.leaf 0x1fa954254d7))
      (.fork (.leaf 0x14d33374c8f) (.leaf 0x94123b04f00fc1))) (.fork (.fork (.fork
      (.leaf 0x251524c4909) (.leaf 0xb382a2ca59)) (.leaf 0x252184a60ef)) (.fork
      (.leaf 0x1b83438d0bb) (.leaf 0x58b962c58a9628))))))

/-- A part of `db9_285`. -/
def db9_285_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x3c5cc9931c4c67)) (.leaf 0x23b944850f9)) (.fork (.fork (.leaf 0x12892a449d3)
      (.leaf 0x11eb)) (.leaf 0x58194b232e88bb))) (.fork (.fork (.fork (.leaf 0x7e01f7e)
      (.leaf 0xe5d3794a5f27449ab210c0f3)) (.leaf 0x251554954fd)) (.fork (.leaf 0x1f913404cdf)
      (.leaf 0x13d64f311d5)))) (.fork (.fork (.fork (.fork (.leaf 0x44191044409100)
      (.leaf 0x163a49352433e68e5f2ea4a4b279c9ab21f484d210c0f3)) (.leaf 0x7f75387)) (.fork (.fork
      (.leaf 0x163b2e84b49) (.leaf 0x0)) (.leaf 0x7931cf84960d07))) (.fork (.fork (.fork
      (.leaf 0xe0122c4861) (.leaf 0x1a2d)) (.leaf 0x1fad6975a2b)) (.fork (.leaf 0x4e64f9f)
      (.leaf 0x7918f7f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3404cfd)
      (.leaf 0x44f11323c58c6e)) (.leaf 0x8eed251)) (.fork (.fork (.leaf 0x2bcd2a64a8f)
      (.leaf 0x59454fe4cc8de5)) (.leaf 0x19145f00a7f))) (.fork (.fork (.fork (.leaf 0x1a11) (.leaf
      (words [0x3f292c9d326a48f6, 0x4de53404cf3338cb, 0x2453964cc522d43f, 0x758a550353d54d75,
      0x88f5fb4595564]))) (.leaf 0x211159bd631)) (.fork (.leaf 0x160f3864def)
      (.leaf 0x14a442a0f5432b08b5)))) (.fork (.fork (.fork (.fork (.leaf 0x54ad527) (.leaf 0x14f1))
      (.leaf 0x1e4d540d4cf)) (.fork (.leaf 0x1093325cc6f) (.leaf 0x17a25e60f4d))) (.fork (.fork
      (.fork (.leaf 0x20e723fc8eb) (.leaf 0x595964c2ce0afc)) (.leaf 0x227984960df)) (.fork
      (.leaf 0x14df438d089) (.leaf 0x94ba3da2fc894a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cfcb3b) (.leaf 0x1a4e4959102)) (.leaf 0x15fd48051ed)) (.fork (.fork
      (.leaf 0x62dca1d) (.leaf 0x16905a1933b)) (.leaf 0x5a0952e44c8fde34d893b))) (.fork (.fork
      (.fork (.leaf 0x944650b)
      (.leaf 0x898a24388ee10e7e7df956915647494524148b50fd3938de533e8cf03378a59))
      (.leaf 0x1d295a15617)) (.fork (.leaf 0x23c334bccfd) (.leaf 0x113c44c90813c58c6e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4da5365)
      (.leaf 0x165653d54ee53b124d47750f6394c9ea27a09d326a499f)) (.leaf 0x168554c5491)) (.fork
      (.leaf 0x20e52e9cb99) (.leaf 0x890a0ee7e68e5d))) (.fork (.fork (.fork (.leaf 0x54b493d)
      (.leaf 0x5a2153444e093e)) (.leaf 0x2263799de35)) (.fork (.leaf 0x83bcf95)
      (.leaf 0x16844cf4f4032609f0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d78f5c)
      (.leaf 0xf9326a087c218484d21000f3)) (.leaf 0x15ef4d1d33d)) (.fork (.fork
      (.leaf 0x14d32e34b39) (.leaf 0x1107)) (.leaf 0x1ba069312544400bb1))) (.fork (.fork (.fork
      (.leaf 0x2239) (.leaf 0x23ba8ed164958a51ed37b0c982e20b4429649f5)) (.leaf 0x250759ad657))
      (.fork (.leaf 0x8394e4f) (.leaf 0x69392564408bb1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1912644190e643190a) (.leaf 0x224588ed64058e94f553a54dd4e18b8e))
      (.leaf 0x20e553d54e5)) (.fork (.leaf 0x16513414c97) (.leaf 0xe7239a0dc5))) (.fork (.fork
      (.fork (.leaf 0xcc128649ab) (.leaf 0xcfc2ce0a59)) (.leaf 0x251589b6245)) (.fork
      (.leaf 0x7ed50df) (.leaf 0x7399ce47389ce0))))))

/-- A part of `db9_285`. -/
def db9_285_103 : Bank ℕ :=
  .fork db9_285_101 db9_285_102

/-- A part of `db9_285`. -/
def db9_285_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48eb) (.leaf 0xe532e9c99f212c843))
      (.leaf 0x2243440d0f3)) (.fork (.fork (.leaf 0x44bca89) (.leaf 0x14d74cf4b38))
      (.leaf 0x11ec478887f))) (.fork (.fork (.fork (.leaf 0x1d047409d0073f9cfc)
      (.leaf 0x20f083a564958d94fe53d14d34cc0f9533e8ba223a80f3)) (.leaf 0x23a554254f5)) (.fork
      (.leaf 0x78bcced) (.leaf 0x941a4fc440ca62)))) (.fork (.fork (.fork (.fork (.leaf 0x43550d1)
      (.leaf 0x88f1f9c58e963053d54dc4e59337394cba923d885f)) (.leaf 0x1bcf4f5d369)) (.fork (.fork
      (.leaf 0x16312e64b45) (.leaf 0xd0a)) (.leaf 0x18ca63011fe32ac8b2))) (.fork (.fork (.fork
      (.leaf 0xba9240484d) (.leaf 0x59916494cf11e843dc0f3)) (.leaf 0x224563e58e5)) (.fork
      (.leaf 0x11f13d24f21) (.leaf 0x20f27e79256397ca5e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb5) (.leaf 0x1e487905e3e49591d43df4f212df88d9)) (.leaf 0x20f14955237)) (.fork
      (.fork (.leaf 0x226329eca49) (.leaf 0x594562b53854d33e18f363864df132f8a4b27a89e8))
      (.leaf 0x18e45e4139443b0a4b))) (.fork (.fork (.fork (.leaf 0x1755) (.leaf
      (words [0xf233c0c972e788fb, 0x91014204e533794c, 0x87d5284f41396490, 0xd8439e3473b9ce85,
      0x89b223]))) (.leaf 0x20e7591d633)) (.fork (.leaf 0x14f7394cde5)
      (.leaf 0x23da8f413a13400a58)))) (.fork (.fork (.fork (.fork (.leaf 0x53854dd) (.leaf
      (words [0xd323ec87e212c0f3, 0x4cf22ea4afd27949, 0x3dd0e4394cde5340, 0xc83954f549091de4,
      0x226]))) (.leaf 0x1be354f54bb)) (.fork (.leaf 0xf37323cc67) (.leaf 0x125449291d23c8c87c)))
      (.fork (.fork (.fork (.leaf 0x1f9124048e1) (.leaf 0x165149551ec47a8a5d27d09f2))
      (.leaf 0x24f97ea5f9f)) (.fork (.leaf 0x136d431507f) (.leaf 0x8e85080)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a00a7e29f0a7a) (.leaf 0x54e953854c152c4cdcde7))
      (.leaf 0x14e148e51df)) (.fork (.fork (.leaf 0x164929549f1) (.leaf 0x58694c64328f76))
      (.leaf 0x16605430fbc3450915))) (.fork (.fork (.fork (.leaf 0x8ea63a5)
      (.leaf 0x8445f9159fd671595951d4200de52d2092d)) (.leaf 0x1ba1594560b)) (.fork
      (.leaf 0x2243341ccf5) (.leaf 0x94a2500887)))) (.fork (.fork (.fork (.fork (.leaf 0x4a5d291)
      (.leaf 0x20ec83a9f987e5964949351e737bc0f3)) (.leaf 0x162b535d491)) (.fork
      (.leaf 0x1f9f2eccb8b) (.leaf 0x58f163258a11e637c49ee))) (.fork (.fork (.fork
      (.leaf 0x534c8e3) (.leaf 0x1e4458514cc4960f773414b84)) (.leaf 0x20f173ddcd5)) (.fork
      (.leaf 0x7e84f89) (.leaf 0x7f1122f3370b88))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a08e80) (.leaf 0x16484cf0b44)) (.leaf 0x14dd4e35337)) (.fork (.fork
      (.leaf 0x139f2e9cb2f) (.leaf 0x1257)) (.leaf 0x1b8668c90e63e48b95))) (.fork (.fork (.fork
      (.leaf 0x1fd7) (.leaf
      (words [0xe32e38a8129649f5, 0x522d441d0f3323cb, 0x4d551853e54d34cf, 0x273e1672594563d5,
      0x3b4843a0e978e1e3, 0x94863cf8eea]))) (.leaf 0x22815a4d63b)) (.fork (.leaf 0x1be33a6ce19)
      (.leaf 0x64a91323a28a91)))) (.fork (.fork (.fork (.fork (.leaf 0x5e35789)
      (.leaf 0x14f553ad1e24780e5329509ea27a09d1)) (.leaf 0x1fcd54cd4d7)) (.fork
      (.leaf 0x152534b4c8d) (.leaf 0x25208f30fdf2f9093c))) (.fork (.fork (.fork
      (.leaf 0xb9529049a1) (.leaf 0x8f553333e20df133e88e5)) (.leaf 0x23b9899623d)) (.fork
      (.leaf 0x1f9143e50d9) (.leaf 0x64c192e64b192a))))))

/-- A part of `db9_285`. -/
def db9_285_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26ac9a9) (.leaf 0x37c0de6))
      (.leaf 0x252144d5103)) (.fork (.fork (.leaf 0x14d328d49e7)
      (.leaf 0x88fa23c83aa0e8590163a58d9630537d33a33f8c972e648e6))
      (.leaf 0x58a94d64368f8633788e1))) (.fork (.fork (.fork (.leaf 0x1fde7f71fda7f61fd6)
      (.leaf 0x2978a542680842)) (.leaf 0x179d59255ef)) (.fork (.leaf 0x1fc534b4cdd)
      (.leaf 0x1fca7f0122d3388b8e)))) (.fork (.fork (.fork (.fork (.leaf 0x478d1df) (.leaf
      (words [0xfd23ec8c221f40f3, 0x4ced2e80b9c2d14a, 0xe70f9a3c88de5340, 0x247790f743b90e33,
      0x4ba52d94b04cdd24, 0xb164d58e54f55385, 0x6e31a3068]))) (.leaf 0x223b4e7d395)) (.fork
      (.leaf 0x688cb8f) (.leaf 0x1e8474c12903504944))) (.fork (.fork (.fork (.leaf 0x43c48f9)
      (.leaf 0x16494cf11e841d8de52ce09d3)) (.leaf 0x23c369dda45)) (.fork (.leaf 0x15ef3d2cf41)
      (.leaf 0x23c24f48fdb2f68932))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36e8db8)
      (.leaf 0x5a454cc4340de7323cc67)) (.leaf 0xa9cd28d)) (.fork (.fork (.leaf 0xd2f2f6caff)
      (.leaf 0x5920946)) (.leaf 0xcc432e8aff))) (.fork (.fork (.fork (.leaf 0x1b95)
      (.leaf 0x89154f55370e5337940f3)) (.leaf 0x223d591d63b)) (.fork (.leaf 0x58ecdf1)
      (.leaf 0x53f9102341890b)))) (.fork (.fork (.fork (.fork (.leaf 0x16245889620587961c)
      (.leaf 0x839563a44090f6394cd072e9ca53274c9ab268487e212c0f3)) (.leaf 0x1f9553c54d3)) (.fork
      (.leaf 0x496cd09) (.leaf 0x7e79f944e08f852e288e2))) (.fork (.fork (.fork
      (.leaf 0x223d24048f7) (.leaf 0x23c6890e0f17f1d6794f511063974b382a108fa))
      (.leaf 0x23d584ae0e9)) (.fork (.leaf 0x1633438d093) (.leaf 0x52f14ba52e14b6)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e7cb9d) (.leaf 0x94a2518944)) (.leaf 0x59dd1e9))
      (.fork (.fork (.leaf 0x1a712a04a13) (.leaf 0x252183bd53153d49eb)) (.leaf 0xb5c2d4899f)))
      (.fork (.fork (.fork (.leaf 0x14a1) (.leaf 0x7e554f953d14dd4cd933247790f83794cfe33f0cfa))
      (.leaf 0x1f8158d562b)) (.fork (.leaf 0x107f375cdc3) (.leaf 0x168a5a0133f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ee13b64ed13b2) (.leaf 0x58ed4f449350f7394caff274499f23fc0f3))
      (.leaf 0x190d54454a3)) (.fork (.leaf 0x22432eccb9d) (.leaf 0x22728479fca3a04a8a))) (.fork
      (.fork (.fork (.leaf 0x58e48ef) (.leaf 0x592563a4cf0b382a2c8e5)) (.leaf 0x20f17e75f7f))
      (.fork (.leaf 0x8f24fdf) (.leaf 0x94813a93418a5e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e78f9c3e68f98) (.leaf 0x3e248fa238087c2184840)) (.leaf 0x16394e45341)) (.fork
      (.fork (.leaf 0x14dd2e5cb3f) (.leaf 0x1655)) (.leaf 0x1bca69d912a3f58bdb))) (.fork (.fork
      (.fork (.leaf 0x2517) (.leaf 0x7e554f52d0c0f3)) (.leaf 0x2a6f5a0d679)) (.fork
      (.leaf 0x88fce55) (.leaf 0x6838cb9)))) (.fork (.fork (.fork (.fork (.leaf 0x693da4d)
      (.leaf 0x20e57e5564858ed4f443dcf84394c9d3239c843)) (.leaf 0x210354454e1)) (.fork
      (.leaf 0x18f93414cab) (.leaf 0x166459690952d089ee))) (.fork (.fork (.fork
      (.leaf 0xd432a6c9ab) (.leaf 0x223a58f54e94d0133c3e7cb9c2ce08f4)) (.leaf 0x25218f3639b))
      (.fork (.leaf 0x20e543f50e7) (.leaf 0x7f51fd27f41fcc))))))

/-- A part of `db9_285`. -/
def db9_285_106 : Bank ℕ :=
  .fork db9_285_104 db9_285_105

/-- A part of `db9_285`. -/
def db9_285_107 : Bank ℕ :=
  .fork db9_285_103 db9_285_106

/-- A part of `db9_285`. -/
def db9_285_108 : Bank ℕ :=
  .fork db9_285_100 db9_285_107

/-- A part of `db9_285`. -/
def db9_285_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2220886) (.leaf 0x8f6a3d88f5a3d4))
      (.leaf 0x20ef440d0e9)) (.fork (.fork (.leaf 0x3974a63)
      (.leaf 0x20fc83a5a3043e50f23e40e532e648ec)) (.leaf 0x9ee27909bc26a0841))) (.fork (.fork
      (.fork (.leaf 0x6dfdb7d) (.leaf 0x12504938a55274c843)) (.leaf 0x211f549d4dd)) (.fork
      (.leaf 0x1b9333dccc5) (.leaf 0x1e5a79410d3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f68fd83f58fd4) (.leaf 0x8e6624b7e458ef595d64757d14e152714964e311e34390a3f23fc861))
      (.leaf 0x166b4f0d341)) (.fork (.fork (.leaf 0x152d2fa4b39) (.leaf 0x1336))
      (.leaf 0x3de8f703c80c65))) (.fork (.fork (.fork (.leaf 0x9d121f4841)
      (.leaf 0x7e4164843dc0f3)) (.leaf 0x1f955e7577f)) (.fork (.leaf 0x23cf3a44e53)
      (.leaf 0x79993c63494926))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be3)
      (.leaf 0x16915330fe13df4de7350cc65)) (.leaf 0x1cc5489521b)) (.fork (.fork
      (.leaf 0x1f9d2974a35) (.leaf 0x1a8269f168859455334e6138e3400a5e27c493e))
      (.leaf 0x529149a4cc908a37889eb))) (.fork (.fork (.fork (.leaf 0x151b) (.leaf 0x14f4394cde5))
      (.leaf 0x1fb15995629)) (.fork (.leaf 0x496ce5d) (.leaf 0x1bda6f41367)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14a852994a452894a0) (.leaf 0x163b53d50f6394c9a9267c8ff210c0f3))
      (.leaf 0x1a4753e54b1)) (.fork (.leaf 0x23992ec4ba7) (.leaf 0xa6229609bf))) (.fork (.fork
      (.fork (.leaf 0x5a4494b) (.leaf 0x20ef7e64d063404cf6)) (.leaf 0x239b7e7df95)) (.fork
      (.leaf 0x11e94255077) (.leaf 0x3978e54)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d49f1) (.leaf 0x3860e0e)) (.leaf 0x135948151d3)) (.fork (.fork
      (.leaf 0x15212a049eb) (.leaf 0x16314e45337)) (.leaf 0x59014ec43c0f9c33d08f5))) (.fork (.fork
      (.fork (.leaf 0x211e847211a8462116) (.leaf 0x53f94fd534ce533794b3827949d326a00f3))
      (.leaf 0x193b5a455fb)) (.fork (.leaf 0x20ef342cce7) (.leaf 0x227289a124333d8ba2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x48b922c) (.leaf 0x54f153853d4bf32cfc946)) (.leaf 0x8a1539b))
      (.fork (.leaf 0x6e1cb99) (.leaf 0xcf233a0cde316c9aa))) (.fork (.fork (.fork
      (.leaf 0x124323dc87f) (.leaf 0x20e9591963d58c54d853491e743d907e37b0b3829509f1))
      (.leaf 0x1f916e65b7d)) (.fork (.leaf 0x6904f5d) (.leaf 0x6eb10bd28608c4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37c4ded) (.leaf 0xd39319c9ab)) (.leaf 0x14d34e1d331)) (.fork
      (.fork (.leaf 0x3e74ba1) (.leaf 0x940)) (.leaf 0x14b452a8b3d))) (.fork (.fork (.fork
      (.leaf 0x1d07) (.leaf 0x14eb5370de52ce00f3)) (.leaf 0x2243595d63d)) (.fork
      (.leaf 0x16553974df1) (.leaf 0x168244c8fde34d8941)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16565951652594164e) (.leaf 0x163a394cafd274c9ab21000f3)) (.leaf 0x1f9f53f54d3))
      (.fork (.leaf 0x52fcc8f) (.leaf 0x224288e0f9d))) (.fork (.fork (.fork (.leaf 0x23c924ec901)
      (.leaf 0x23c6890dfc7592152a54a11dc43dcde72e88a8429649e4)) (.leaf 0x251b84660ef)) (.fork
      (.leaf 0x1a3143950b3) (.leaf 0x57f15fa57d95f4))))))

/-- A part of `db9_285`. -/
def db9_285_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926) (.leaf 0xfc03ed89bc))
      (.leaf 0x8e850f9)) (.fork (.fork (.leaf 0x124b294c9d1) (.leaf 0xb48))
      (.leaf 0x57e14a442a0f5432b08b5))) (.fork (.fork (.fork (.leaf 0x1e7679d1e7279c1e6e)
      (.leaf 0x59416464ce8b42)) (.leaf 0x23db54f54f7)) (.fork (.leaf 0x1f8133a4cdf)
      (.leaf 0xfda3f40f23)))) (.fork (.fork (.fork (.fork (.leaf 0x43e50f7)
      (.leaf 0x8395f9c58e94e94e6124d490d0ef394cba923d887d21340f3)) (.leaf 0x1fb14ef5381)) (.fork
      (.fork (.leaf 0x163b2e8cb45) (.leaf 0x1d2b)) (.leaf 0x78d9ce24e5924233dc8f6))) (.fork (.fork
      (.fork (.leaf 0x33d48fb) (.leaf 0xf4)) (.leaf 0x1f8b68eda27)) (.fork (.leaf 0x4e3cf93)
      (.leaf 0x69313583d748b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33dccf3) (.leaf
      (words [0xee2a64a2c27489a9, 0x8f373974cab3234b, 0x3410ce42a50773d2, 0x947ed1d3450d1004,
      0x79d5a45651587153, 0x9e465f617a65e91, 0x9499e847a]))) (.leaf 0x22794a25243)) (.fork (.fork
      (.leaf 0x25132a2ca5f) (.leaf 0x227c7f79d335a4165158ed53c5408f3737bc9ef))
      (.leaf 0x190c5ee13bc39b0a71))) (.fork (.fork (.fork (.leaf 0x190f)
      (.leaf 0x58f54fc43dce533794d04)) (.leaf 0x21055995633)) (.fork (.leaf 0x153d3a6cde5)
      (.leaf 0xa9e2a6e4f4cfd434b0a84)))) (.fork (.fork (.fork (.fork (.leaf 0x1520547951c5469518)
      (.leaf 0x20e558e94f5394cde5342cba62bf89d326ac843)) (.leaf 0x1e3353ad4cb)) (.fork
      (.leaf 0xfe93504c65) (.leaf 0x1650591933a3d04b42))) (.fork (.fork (.fork
      (.leaf 0x1fd525048e7) (.leaf 0x20ef7f11f95592163b53f90f7)) (.leaf 0x224383be0dd)) (.fork
      (.leaf 0x14cb433d089) (.leaf 0x94823cc2f9093c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cc0b2e) (.leaf 0x1b9649290f6)) (.leaf 0x54a51e3)) (.fork (.fork (.leaf 0x5e7ca59)
      (.leaf 0x14e8)) (.leaf 0x167c54a112c3f60933))) (.fork (.fork (.fork
      (.leaf 0x24fc93ea4f893da4f4) (.leaf 0x892d50253a54dd4904e5337949d326ac842))
      (.leaf 0x1cf55945615)) (.fork (.leaf 0x23a93454d01) (.leaf 0xe9a3a40dd7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4d7935c4d69358) (.leaf 0x26a084d21000f3)) (.leaf 0x1665544548f))
      (.fork (.leaf 0x20e52e9cb95) (.leaf 0x78c9e287878e2b))) (.fork (.fork (.fork
      (.leaf 0x53c48ff) (.leaf 0x83a563d58c4e5d341c9ef)) (.leaf 0x27cb74add0f)) (.fork
      (.leaf 0x83bcf8f) (.leaf 0x15384cccf3432309e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d00f3e) (.leaf 0x89ca11e7f28a8a)) (.leaf 0x54b5331)) (.fork (.fork
      (.leaf 0x14c72decb3f) (.leaf 0x1cf073b0d01)) (.leaf 0x1b98691124c43e0ba7))) (.fork (.fork
      (.fork (.leaf 0x848c0f3) (.leaf 0x1fc43370b88)) (.leaf 0x24f7596d651)) (.fork
      (.leaf 0x7ed4e71) (.leaf 0x6e28ba1)))) (.fork (.fork (.fork (.fork (.leaf 0x63758db)
      (.leaf 0x590d4dd4e19331)) (.leaf 0x20e953e54dd)) (.fork (.leaf 0x163b33ccc97)
      (.leaf 0xd1e3450c6f))) (.fork (.fork (.fork (.leaf 0xc8f279c9ab) (.leaf 0x14f52ce0a59))
      (.leaf 0x251989b6243)) (.fork (.leaf 0x1f9f440d0db) (.leaf 0x6e99ba46e81b9e))))))

/-- A part of `db9_285`. -/
def db9_285_111 : Bank ℕ :=
  .fork db9_285_109 db9_285_110

/-- A part of `db9_285`. -/
def db9_285_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e3) (.leaf 0x2524946))
      (.leaf 0x2243441d0ef)) (.fork (.fork (.leaf 0x43f4a57) (.leaf 0x537cb38))
      (.leaf 0x11e847790763c8887d))) (.fork (.fork (.fork (.leaf 0x1cf073b9cec73a9ce8)
      (.leaf 0x14eb4cc4e5d3794a5d274c0f3)) (.leaf 0x226d54954e9)) (.fork (.leaf 0x7494d37)
      (.leaf 0x23aa8e810fb)))) (.fork (.fork (.fork (.fork (.leaf 0x43250c5)
      (.leaf 0x89222427e7565654014f5534d1dd474cf9a394cde5292c9e726ac8fb)) (.leaf 0x1b894e45369))
      (.fork (.fork (.leaf 0x16312e54b43) (.leaf 0x23cf)) (.leaf 0x1624586934047b0c97))) (.fork
      (.fork (.fork (.leaf 0xb75233484b) (.leaf 0x2bfca5426a00f3)) (.leaf 0x1f9163bd8d7)) (.fork
      (.leaf 0x113f3facf19) (.leaf 0x1e3278a0e2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32bccab) (.leaf 0x1e847a09691530d14343410ce424d0893f08f773cdcdef3264b48))
      (.leaf 0x20e54935237)) (.fork (.fork (.leaf 0x2243297ca49) (.leaf
      (words [0xf12e249f5279c8e5, 0x53874cc92393974d, 0xa4d65d5945611538, 0xd6f69b986a09a7c5,
      0x94a63c]))) (.leaf 0x18da5e1938a4388a41))) (.fork (.fork (.fork (.leaf 0x166d)
      (.leaf 0x892d4f5534ce533418d04)) (.leaf 0x20e95935631)) (.fork (.leaf 0x538cde7)
      (.leaf 0x23d68f3139f33f0a54)))) (.fork (.fork (.fork (.fork (.leaf 0x53454cd)
      (.leaf 0x20e658cd4e14e29333496925847891e0440d07f3e54afc27949d1267c8ea))
      (.leaf 0x1ba7540d4bd)) (.fork (.leaf 0xe97350cc5d) (.leaf 0x110643f0f19))) (.fork (.fork
      (.fork (.leaf 0x1b9723fc8c3) (.leaf 0x16494e84b932ce08ed)) (.leaf 0x23c97f4df95)) (.fork
      (.leaf 0x1345427507f) (.leaf 0xd0633f0afe)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x297ca5d) (.leaf 0x168b)) (.leaf 0x14d348b51df)) (.fork (.fork (.leaf 0x163b292c9ef)
      (.leaf 0x53a0e55)) (.leaf 0x16565409106342890b))) (.fork (.fork (.fork
      (.leaf 0x22868a122828a0227e) (.leaf 0x843a0f17e7d50253ad4d24904e5337949d326ac841))
      (.leaf 0x1b8758e560f)) (.fork (.leaf 0x2243341ccf1) (.leaf 0x2a72a4792893a38be6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4a35287) (.leaf 0x8395f8153d4e53379cba92e88b3f))
      (.leaf 0x160b52dd48f)) (.fork (.leaf 0x1f912ea4b8d) (.leaf 0x53994dc5348de5))) (.fork (.fork
      (.fork (.leaf 0x13ab242c889) (.leaf 0x592563953f54df477d1023974de52ce0a35))
      (.leaf 0x252f6f8dba7)) (.fork (.leaf 0x7e44f85) (.leaf 0x167047a4dec3260b44))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x39c8e7039b8e6c) (.leaf 0xf9323d4861))
      (.leaf 0x14dd4e45333)) (.fork (.fork (.leaf 0x13832e2cb31) (.leaf 0xe5e))
      (.leaf 0x6de9a2648b90da3e18b8f))) (.fork (.fork (.fork (.leaf 0x1fa7)
      (.leaf 0x5370de52ce00f3)) (.leaf 0x22795a1d63b)) (.fork (.leaf 0x6e2ce19)
      (.leaf 0x5ee93be39b8a71)))) (.fork (.fork (.fork (.fork (.leaf 0x5a4d691)
      (.leaf 0x163a534d0f6394cd0b3418ba92bf09d326ac87d212c0f3)) (.leaf 0x1fc754ad4d3)) (.fork
      (.leaf 0x14f533f4c8f) (.leaf 0x25188f113d43f5c934))) (.fork (.fork (.fork
      (.leaf 0xb4527c49a1) (.leaf 0x83bcb452ce0a59)) (.leaf 0x2a7d84c611d)) (.fork
      (.leaf 0x79850d5) (.leaf 0x5f717da5f617d4))))))

/-- A part of `db9_285`. -/
def db9_285_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c949) (.leaf 0x59411073418d04))
      (.leaf 0x25114495107)) (.fork (.fork (.leaf 0x529c9eb) (.leaf 0x8f093d23f60fd62f68932))
      (.leaf 0x161a53190ca3dd88cf))) (.fork (.fork (.fork (.leaf 0x7f1dfc5)
      (.leaf 0x210e54094eb534d24141f8e533794cf22e30b492bf8a53)) (.leaf 0x179158f55ed)) (.fork
      (.leaf 0x1fb3346ccdf) (.leaf 0x59e967047b4dec3260b44)))) (.fork (.fork (.fork (.fork
      (.leaf 0x450914044f913c) (.leaf 0x224b88ee0e5342ccf433c8ce2)) (.leaf 0x8485391)) (.fork
      (.leaf 0x5d64b53) (.leaf 0x1e7a749928634dc93a))) (.fork (.fork (.fork (.leaf 0x43748e7)
      (.leaf 0x14fd53ad4e4538924348dd1e24780e5d)) (.leaf 0x22456935a39)) (.fork (.leaf 0x53c4f37)
      (.leaf 0x8ed0fcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3490d22)
      (.leaf 0xc8f31c4c67)) (.leaf 0x25294a45255)) (.fork (.fork (.leaf 0xd1b2f1caff)
      (.leaf 0x16504cf4946)) (.leaf 0xa1628309d026f09a1))) (.fork (.fork (.fork (.leaf 0x1b77)
      (.leaf 0x89154f55371107394cde533b40f3)) (.leaf 0x21255a15635)) (.fork (.leaf 0x58ecdeb)
      (.leaf 0x14ea43b8f9a33c88fb)))) (.fork (.fork (.fork (.fork (.leaf 0x1610583960c5829608)
      (.leaf 0x1b926e30ba3)) (.leaf 0x1f8953ad4d3)) (.fork (.leaf 0x47fccb1)
      (.leaf 0x7931e423df4b82))) (.fork (.fork (.fork (.leaf 0x212925048f1)
      (.leaf 0x83bd0f63418b382a2ca59)) (.leaf 0x23c7846e0e5)) (.fork (.leaf 0x160b42ed093)
      (.leaf 0x8f5a3cc33f0a54)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e60b962e50b92) (.leaf 0xa9dd294)) (.leaf 0x165b497d1e7)) (.fork (.fork
      (.leaf 0x1a392924a0d) (.leaf 0x251f24ec843)) (.leaf 0x5a4153c4500947))) (.fork (.fork (.fork
      (.leaf 0x2a74a9caa70a9baa6c) (.leaf 0x89a21147f00a80)) (.leaf 0x1e895a45623)) (.fork
      (.leaf 0x2bcd3504d37) (.leaf 0x5a416864cec9f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e6d397) (.leaf 0x163b53fd4f549350f7394c8ff21340f3)) (.leaf 0x18d3535d4a5)) (.fork
      (.leaf 0x212b2fccb95) (.leaf 0x22648441fbc39e4a7c))) (.fork (.fork (.fork (.leaf 0x58c48eb)
      (.leaf 0x88edf945931628534d33c43d90de4370f8a3e20e5d33ecb982ce0a8b27448e6))
      (.leaf 0x20e57e65f81)) (.fork (.leaf 0x22733f6cf9f) (.leaf 0x89f9399))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3e4cf8f) (.leaf
      (words [0x3a2ce0b31238484d, 0x4cf433c8b8e2e30b, 0xe0133043d9075376, 0x653754d74e853834,
      0x24288edfa27e8165, 0x8922]))) (.leaf 0x16314e4533d)) (.fork (.fork (.leaf 0x14dd2e5cb3b)
      (.leaf 0x1637)) (.leaf 0x1bc069b11203f30bcf))) (.fork (.fork (.fork (.leaf 0x23d3)
      (.leaf 0x1f9553d4e532bf80f3)) (.leaf 0x27c159f566b)) (.fork (.leaf 0x849ce91)
      (.leaf 0x53293304770c8f)))) (.fork (.fork (.fork (.fork (.leaf 0x68d5a2f)
      (.leaf 0x163b53d4e5326ac87e21000f3)) (.leaf 0x210754454dd)) (.fork (.leaf 0x17a13404ca7)
      (.leaf 0x1512542108b2ce89e6))) (.fork (.fork (.fork (.leaf 0xd2f2a1c9ab)
      (.leaf 0x164c590964058a54eb535d1dc379ccf633d0b9e2ce09e4)) (.leaf 0x2a778a06271)) (.fork
      (.leaf 0x20e543f50e5) (.leaf 0x7e89fa07e79f9c))))))

/-- A part of `db9_285`. -/
def db9_285_114 : Bank ℕ :=
  .fork db9_285_112 db9_285_113

/-- A part of `db9_285`. -/
def db9_285_115 : Bank ℕ :=
  .fork db9_285_111 db9_285_114

/-- A part of `db9_285`. -/
def db9_285_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c3) (.leaf 0xa48291ea472918))
      (.leaf 0x212944e50e9)) (.fork (.fork (.leaf 0xf9929249bd) (.leaf 0x22642ce0a8b))
      (.leaf 0xb482cf884b))) (.fork (.fork (.fork (.leaf 0x6f05bbf)
      (.leaf 0x88e963b53d0f93394ccfb2ea4b9c2d24b3a29509d326ac901212c0f3)) (.leaf 0x2243540d4eb))
      (.fork (.leaf 0x736cced) (.leaf 0x896a25043bcb9e29288f6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x422d089) (.leaf 0x14fc4cc0b38)) (.leaf 0x1a354e4535f)) (.fork (.fork
      (.leaf 0x5824b45) (.leaf 0x14c2)) (.leaf 0x14ca53013304770c8d))) (.fork (.fork (.fork
      (.leaf 0xa552404843) (.leaf 0x7e55380479cb38274c0f3)) (.leaf 0x1b8d63958b3)) (.fork
      (.leaf 0x10893cd4f17) (.leaf 0x14e853791dc379c9e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31c0c6e) (.leaf 0x47a4f3f3c84f17)) (.leaf 0x1f95493522f)) (.fork (.fork
      (.leaf 0x20e92954a41) (.leaf 0x5940def297c843)) (.leaf 0x18ca5dd90d238a8a2b))) (.fork (.fork
      (.fork (.leaf 0x1621) (.leaf 0x223b53f14f5534ce533794b38)) (.leaf 0x20dd5905631)) (.fork
      (.leaf 0x534cde3) (.leaf 0x7f61fce4e1cf843370a34)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52ed4b7) (.leaf 0x33f4afc)) (.leaf 0x1b7d534d4b9)) (.fork (.leaf 0x25152f64bb1)
      (.leaf 0xe5e3950db9))) (.fork (.fork (.fork (.leaf 0x1a8525048bf)
      (.leaf 0x164658ed0f72e64b42)) (.leaf 0x23c17f1df91)) (.fork (.leaf 0x124343bd077)
      (.leaf 0x69b11253f44bcf)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28d8a34)
      (.leaf 0x14fe4408d06)) (.leaf 0x139f492d1d3)) (.fork (.fork (.leaf 0x1607284c9f5)
      (.leaf 0x14e843c8e55)) (.leaf 0x164653c90f633e8901))) (.fork (.fork (.fork (.leaf 0x894e251)
      (.leaf 0x27bc89c625d44b1128)) (.leaf 0x1a495935607)) (.fork (.leaf 0x20f7342cced)
      (.leaf 0x8f0a3b84944e5033f0ba8)))) (.fork (.fork (.fork (.fork (.leaf 0x49692584959254)
      (.leaf 0x20ea83914f553914e2534cd0133d80f3)) (.leaf 0x9f3d3c3)) (.fork (.leaf 0x1cf72eccb77)
      (.leaf 0x43c90e84378dc3))) (.fork (.fork (.fork (.leaf 0x13812384887)
      (.leaf 0x591963d58c54ff4ce924c49050f7394c9eb)) (.leaf 0x22716f1db93)) (.fork
      (.leaf 0x1d053ef4f77) (.leaf 0x93f9105))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x394ce51) (.leaf 0x3234c65279c9a9)) (.leaf 0x14d34e15337)) (.fork (.fork
      (.leaf 0x4504bf3) (.leaf 0x166459689ee)) (.leaf 0x6de9a2648b90da3e18b89))) (.fork (.fork
      (.fork (.leaf 0x1e4b) (.leaf 0x164358d54fe534d10743d8de52ce00f3)) (.leaf 0x226b59e563b))
      (.fork (.leaf 0x16933a6cdf1) (.leaf 0x63413804360a37)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59f5679) (.leaf 0x7e7cb8b238c84b)) (.leaf 0x1fb3544d4d7)) (.fork
      (.leaf 0x14dd33acc8d) (.leaf 0x942a3b64f18fcb2f38926))) (.fork (.fork (.fork
      (.leaf 0x2921250492d) (.leaf 0xde72ce0a59)) (.leaf 0x252984ce0ef)) (.fork
      (.leaf 0x1cf143f50cb) (.leaf 0x59a96685991662))))))

/-- A part of `db9_285`. -/
def db9_285_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0xb442ce8afe))
      (.leaf 0x23c944e50f9)) (.fork (.fork (.leaf 0x4cdc9e9) (.leaf 0xd07))
      (.leaf 0x58414bc33108c5))) (.fork (.fork (.fork (.leaf 0x1fa27e81f9e7e71f9a)
      (.leaf 0x5244f37325cc8f)) (.leaf 0x252554d5503)) (.fork (.leaf 0x1f9133ecce3)
      (.leaf 0x549151a477cde03230b38)))) (.fork (.fork (.fork (.fork (.leaf 0x441d103)
      (.leaf 0x58e924327449a821f484d210c0f3)) (.leaf 0x20e54e7d38d)) (.fork (.leaf 0x16512ec4b43)
      (.leaf 0x1e6674493c6348c926))) (.fork (.fork (.fork (.leaf 0x3e4c8ef) (.leaf 0x20e5))
      (.leaf 0x1fd369f5a2b)) (.fork (.leaf 0x148f3cfcf35) (.leaf 0x1f9c4e00f8b2e208e0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x342cd07) (.leaf 0xfeb3a5cd43)) (.leaf 0x24fd499525b))
      (.fork (.fork (.leaf 0xcdf2e2caff) (.leaf 0x1d3354f0946)) (.leaf 0x192c5f611343a30a91)))
      (.fork (.fork (.fork (.leaf 0x68bc0f3) (.leaf 0x14f553ace5337949d1)) (.leaf 0x211759e5631))
      (.fork (.leaf 0x58bcdef) (.leaf 0x58510c43dc08cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x153e54f153a54e1536) (.leaf 0x17532840a0e)) (.leaf 0x1e7154954cb)) (.fork
      (.leaf 0x10d93374c6f) (.leaf 0x1a52692135e3d7c8be))) (.fork (.fork (.fork
      (.leaf 0x20e524048ef) (.leaf 0x83bdf9959314f843c8d063410b38)) (.leaf 0x239b83ce0e9)) (.fork
      (.leaf 0x14e943b5089) (.leaf 0x17ba4ef8e6e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d24b45) (.leaf 0x544550952f14ba28748c9)) (.leaf 0x163348dd1e7)) (.fork (.fork
      (.leaf 0x63dca63) (.leaf 0x16905944bf32518944)) (.leaf 0x5a0952e44c8fde34d893d))) (.fork
      (.fork (.fork (.leaf 0x948651f) (.leaf 0x224b53d54d343dce53)) (.leaf 0x1e3558f561f)) (.fork
      (.leaf 0x250d3494d07) (.leaf 0x12964a311d5)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d381)
      (.leaf 0x239958e94fc49350f7394cde52ea48ff21f0843)) (.leaf 0x177f535d49b)) (.fork
      (.leaf 0x20ef2ec4b95) (.leaf 0x225e8429fb649b8e6d))) (.fork (.fork (.fork (.leaf 0x57ec8b5)
      (.leaf 0x164958e933c43dcb38)) (.leaf 0x2507798de4f)) (.fork (.leaf 0x21153f44f95)
      (.leaf 0x64b134f3d50cac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e00f7e3df0f7a)
      (.leaf
      (words [0x8c2c1c8f6238484d, 0x90753e7cdd72e38b, 0xe413864e0d38043d, 0x58e94dd535d3a14,
      0x23b7e89fa0595964, 0x88f2]))) (.leaf 0x161f4ddd33b)) (.fork (.fork (.leaf 0x14d32e3cb3b)
      (.leaf 0x10f7)) (.leaf 0x1ba269392564408bb3))) (.fork (.fork (.fork (.leaf 0x226f)
      (.leaf 0x6949a484d788be)) (.leaf 0x251b59fd657)) (.fork (.leaf 0x83ace55)
      (.leaf 0x698926a3f08bc7)))) (.fork (.fork (.fork (.fork (.leaf 0x6821a06)
      (.leaf 0x7e61f96592163b53d53863e4c0f3)) (.leaf 0x20f753f54dd)) (.fork (.leaf 0x16713494c99)
      (.leaf 0xfc63ef0f19))) (.fork (.fork (.fork (.leaf 0xce929049ab)
      (.leaf 0x14f433f4cf32e78b38)) (.leaf 0x251f89f6243)) (.fork (.leaf 0x1fd544e50df)
      (.leaf 0x74b1d2a74a1d24))))))

/-- A part of `db9_285`. -/
def db9_285_118 : Bank ℕ :=
  .fork db9_285_116 db9_285_117

/-- A part of `db9_285`. -/
def db9_285_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f5) (.leaf 0x94b24f093a))
      (.leaf 0x2263447d0ed)) (.fork (.fork (.leaf 0x11e927c49d3) (.leaf 0x163153a4b38))
      (.leaf 0x4ce933041f8889))) (.fork (.fork (.fork (.leaf 0x1e3078b9e2c78a9e28)
      (.leaf 0x53f5331495d1dd)) (.leaf 0x23bd54854f9)) (.fork (.leaf 0x790cd01)
      (.leaf 0x27ca99d91332f9893e)))) (.fork (.fork (.fork (.fork (.leaf 0x43a10e643910e2)
      (.leaf 0x58ed24327449a8210c0f3)) (.leaf 0x1f814e35383)) (.fork (.fork (.leaf 0x16312e5cb49)
      (.leaf 0xcfa)) (.leaf 0x7881ccc4e0122c337c8e0))) (.fork (.fork (.fork (.leaf 0x330c8c9)
      (.leaf 0x59240f3)) (.leaf 0x2a6f64b591f)) (.fork (.leaf 0x122d3e14f21)
      (.leaf 0x8469fc63a04a86))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x338ccdd)
      (.leaf 0x7939e4c7919cf8587d4fc4961100)) (.leaf 0x8435237)) (.fork (.fork
      (.leaf 0x23c12a14a53) (.leaf 0x16513e14def)) (.leaf 0x18f45e810fc3950a53))) (.fork (.fork
      (.fork (.leaf 0x179b) (.leaf 0x47749e7274c9bf)) (.leaf 0x20e5591d639)) (.fork
      (.leaf 0x14f7394cde7) (.leaf 0x252894793ab3410a5c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14f853d94f453c94f0) (.leaf 0x20e558e94f5394cd0a2e98afd274c9ab21000f3))
      (.leaf 0x1cef53e54c5)) (.fork (.leaf 0xf8f339cc65) (.leaf 0x14fe53d13323cd4b3a))) (.fork
      (.fork (.fork (.leaf 0x1f9124048e5) (.leaf 0x20ef592563b495cbb02ea0b982bf8a8b))
      (.leaf 0x251f7f35f9f)) (.fork (.leaf 0x139743bd081) (.leaf 0x944ca8b)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a1ca85) (.leaf 0x2870a12)) (.leaf 0x14f949451e3))
      (.fork (.fork (.leaf 0x16752a049f5) (.leaf 0x53a0cf7)) (.leaf 0x16645440fc0346091f))) (.fork
      (.fork (.fork (.leaf 0x8f163c1)
      (.leaf 0x224553f94fd53a14dd493124348b4e533794cde2ce0a5226ac0f3)) (.leaf 0x1ba7595d611))
      (.fork (.leaf 0x22433424cf7) (.leaf 0xbec2f88b2f2bf099e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4cdd331) (.leaf 0x8395f987e59f81592163b53d524d479cba927c499f))
      (.leaf 0x1631537d491)) (.fork (.leaf 0x1fc72f6cb8b) (.leaf 0x17905e1977c47c0df7))) (.fork
      (.fork (.fork (.leaf 0x53748ed) (.leaf 0x592564358cd4fd440907e3974de52ce09d1))
      (.leaf 0x239b73ddced)) (.fork (.leaf 0x1fb53f1cf89) (.leaf 0x23c04934e4e33e8ba6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a44e8f)
      (.leaf 0x83960dd595964058e94e953793984e590e241f8f8e2e4cb452ce08eb)) (.leaf 0x14ef4e6d337))
      (.fork (.fork (.leaf 0x13c72f3cb2f) (.leaf 0x2399)) (.leaf 0x6e11a3048e10e43e40b99))) (.fork
      (.fork (.fork (.leaf 0x83bc0f3) (.leaf 0x14dc37940f3)) (.leaf 0x23b959c5649)) (.fork
      (.leaf 0x7e44e55) (.leaf 0x52a8b3d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17a05e7979c5e69798) (.leaf 0x88f54f553a525047891e0292c9d1)) (.leaf 0x1fd554d54db))
      (.fork (.leaf 0x153b350cc8f) (.leaf 0x25248f40fe12fa0940))) (.fork (.fork (.fork
      (.leaf 0xbb1297499f) (.leaf 0x7f2dfbc2e28b88)) (.leaf 0x2507897e24b)) (.fork
      (.leaf 0x1f9543e50db) (.leaf 0x68f9a3c68e9a38))))))

/-- A part of `db9_285`. -/
def db9_285_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x274c9d1) (.leaf 0x59a95163f18d1e))
      (.leaf 0x9eed12f)) (.fork (.fork (.leaf 0x14e129049e7) (.leaf 0x14d7394cdef3414a8b))
      (.leaf 0x58a94d64368f8633788e7))) (.fork (.fork (.fork (.leaf 0x20f683d20f283c20ee)
      (.leaf 0x59194fe53f54eb534ce533794afe27949d326a00f3)) (.leaf 0x18b758455fb)) (.fork
      (.leaf 0x20e933f4ce9) (.leaf 0x211a844123733a0b94)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47d91f447c91f0) (.leaf 0x52451e847791dd41d89e5274c87d)) (.leaf 0x22434ea5399))
      (.fork (.leaf 0x68b4b99) (.leaf 0x23d08ea238087c217c840))) (.fork (.fork (.fork
      (.leaf 0x11d3221c87d) (.leaf 0x83bc8ef)) (.leaf 0x251f69f5a4f)) (.fork (.leaf 0x162b3e1cf41)
      (.leaf 0x8f58feb2fb8946))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3794de1)
      (.leaf 0xf3f3c5cc65)) (.leaf 0xa9f5297)) (.fork (.fork (.leaf 0xdd72cbcb07)
      (.leaf 0xe5325188fa)) (.leaf 0x13684d78b2f))) (.fork (.fork (.fork (.leaf 0x1bd1)
      (.leaf 0x1fb458a54d7532d491424cce3323cb442d08b3a27d49e6)) (.leaf 0x2241592563b)) (.fork
      (.leaf 0x164d394cdef) (.leaf 0x5448fc2346891f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58d5633) (.leaf 0x163a394cd07274c9ab21000f3)) (.leaf 0x1f9953d54d3)) (.fork
      (.leaf 0x4e14ce3) (.leaf 0x83c20e64e28f8f2e488ea))) (.fork (.fork (.fork
      (.leaf 0x227324dc8fb) (.leaf 0x23c359e54f43410b382a2ca59)) (.leaf 0x250b84460ef)) (.fork
      (.leaf 0x164943e5095) (.leaf 0x53b94ec53a94e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea4ba7) (.leaf 0x16925a4168c)) (.leaf 0x16934a5d1ed)) (.fork (.fork
      (.leaf 0x1e4d298ca2f) (.leaf 0x7e4553954cd139379cbf22978a54)) (.leaf 0xf583d389bf))) (.fork
      (.fork (.fork (.leaf 0x14c9) (.leaf 0x88ed4f553ace5337949d1)) (.leaf 0x1f915935629)) (.fork
      (.leaf 0x478cde5) (.leaf 0x17e25f613473d28ca2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f353c7) (.leaf 0x124d47a510743d8d06)) (.leaf 0x1a27535d4af)) (.fork
      (.leaf 0x22592f14b9d) (.leaf 0x227c84a1fd44a30e8b))) (.fork (.fork (.fork (.leaf 0x59048fb)
      (.leaf 0x592563a4cf0b38)) (.leaf 0x223b7e45f8b)) (.fork (.leaf 0x949cfeb)
      (.leaf 0xa9d93d5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ef4fb7)
      (.leaf 0x4eace5d37949e527449ab21f00f3)) (.leaf 0x163b4e6d33d)) (.fork (.fork
      (.leaf 0x14ef2e8cb3f) (.leaf 0x1651)) (.leaf 0x6f71a884a4113c3fa0bef))) (.fork (.fork (.fork
      (.leaf 0x27b1) (.leaf 0x53d40f3)) (.leaf 0x1a355e25753)) (.fork (.leaf 0x890ce5f)
      (.leaf 0x78c8cf5)))) (.fork (.fork (.fork (.fork (.leaf 0x1a7069b9a6c69a9a68)
      (.leaf 0xa41274c8f023b8843)) (.leaf 0x210f54654e1)) (.fork (.leaf 0x1a3533b4cbb)
      (.leaf 0x1a6269610b128388ba))) (.fork (.fork (.fork (.leaf 0x37bc9f3) (.leaf 0x14914254c99))
      (.leaf 0x2a798f563c1)) (.fork (.leaf 0x20ef440d0e3) (.leaf 0x897a25c8962256))))))

/-- A part of `db9_285`. -/
def db9_285_121 : Bank ℕ :=
  .fork db9_285_119 db9_285_120

/-- A part of `db9_285`. -/
def db9_285_122 : Bank ℕ :=
  .fork db9_285_118 db9_285_121

/-- A part of `db9_285`. -/
def db9_285_123 : Bank ℕ :=
  .fork db9_285_115 db9_285_122

/-- A part of `db9_285`. -/
def db9_285_124 : Bank ℕ :=
  .fork db9_285_108 db9_285_123

/-- A part of `db9_285`. -/
def db9_285_125 : Bank ℕ :=
  .fork db9_285_93 db9_285_124

/-- A part of `db9_285`. -/
def db9_285_126 : Bank ℕ :=
  .fork db9_285_62 db9_285_125

/-- The clauses of the refutation of the board 9_285. -/
def db9_285 : Bank ℕ :=
  db9_285_126

end RACatalog.S4N0.RA2997
