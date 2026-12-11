/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_6 of $2963_{3013}$

The board of the chart 6 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_6.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_6. -/
def board6_6 : Board :=
  ⟨34,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0x820a0c6318c6318, 0x7bdef7ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bdeb5ad, 0x3def7bdef7bdef7b,
        0x7ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bdeb5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef7ad6b, 0xf7bdef7bdef7bde,
        0x844902906d6b5ad, 0x88417bdef7bdef21, 0x5ad6b404427bdef0, 0x4211ef7a4894832b,
        0x22105ef7bdef7bc8, 0x4190ad6b5ad0f7bc, 0x10847bdef7bde44a, 0x408417bdef7bdef2,
        0x210520ca48b5ad6b, 0x84211ef7bdef7bc2, 0xd6b5ad0f7bdef7bc, 0x88417bde9065244a,
        0x210847bdef7bdef0, 0x12248b5ad6b43def, 0x22105ef7bc420832, 0xc64211ef7bdef7bc,
        0x411789ef23def7b, 0xfffffffffffffff9, 0xf7bdef1bffffffff, 0xffffe20889e27bc8,
        0xffffffffffffffff, 0x85ef23def7bc6fff, 0xffffffffff844427, 0xf1bfffffffffffff,
        0xffffc2f791ef7bde, 0xffffffffffe42083, 0xbdef7bc6ffffffff, 0x904117ffff13de47,
        0xffffffffffffffff, 0x4f791ef7bdef1bff, 0xfffffe20889ffffc, 0xbc6fffffffffffff,
        0x7ffff0bde47bdef7, 0xfffffffffff84442, 0xef7bdef1bfffffff, 0x3ffffffffc5ef23d,
        0xfffffffffffe4208, 0x7bc8f7bdef7bc6ff, 0xf904117ffffffff2, 0xef1bffffffffffff,
        0xffffc9ef23def7bd, 0xffffffe20889ffff, 0x7bdef7bc6fffffff, 0x27ffffffff17bc8f,
        0xffffffffffff8444, 0xde47bc2f7bdef1bf, 0x83ffffffffffffff, 0x7bc6ffffffffe420,
        0xffffff791ef13def, 0xff904117ffffffff, 0xc4f7bdef1bffffff, 0xfffffffffffde47b,
        0xfffffffe20889fff, 0xf791ef0bdef7bc6f, 0x427fffffffffffff, 0xdef1bffffffff844,
        0xffffffc8f785ef7b, 0x83fffffffffffff, 0x27bdef7bc6fffe42, 0xffffffffffff23de,
        0xfff904117fffffff, 0xfc8f789ef7bdef1b, 0xffffffffffffffff, 0xf7bc6fffe20889ff,
        0xfffffff23de17bde, 0x4427ffffffffffff, 0xbc4f7bdef1bfff84, 0xfffffffffffd1ef0,
        0x2083ffffffffffff, 0xf47bc4f13def7bc6, 0xffffffffffffffff, 0xbdef184117ffffff,
        0xffffffd1ef13c2f7, 0xffffffffffffffff, 0x889f]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x1e80000000000, 0x0, 0x0, 0x78400000, 0x0, 0x0, 0x1e02, 0x0, 0x780004000000000,
        0x0, 0x0, 0x1e000020000, 0x0, 0x1400000000000000, 0x380000])⟩

/-- A part of `db6_6`. -/
def db6_6_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f007a) (.leaf 0x6f79bd46f288c4)) (.fork
      (.leaf 0x83e4d0f) (.leaf 0xe523940b03))) (.fork (.fork (.leaf 0x69dc8bb) (.leaf
      (words [0xbe2e80a922908916, 0xce3b34e8d2f341cb, 0x3c5fc43ee4f9b3a2, 0xc8926116844a0f48,
      0x28489c226c893a24, 0x9251a945a5128f42, 0xa47a68094]))) (.leaf 0x1a4f4e9d35f))) (.fork (.fork
      (.fork (.leaf 0x84060ff) (.leaf 0x8e7a39c8e6a396)) (.leaf 0x4364f85)) (.fork (.fork
      (.leaf 0x10df2e3cb1d) (.leaf 0x36f8b8a2c1c07b)) (.leaf 0x8ed6397)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3954e4f) (.leaf 0x2eb0b8e)) (.leaf 0x138b38ecdd7)) (.fork (.fork
      (.leaf 0x128b2a4c9d5) (.leaf 0x38d8dbf2c349af)) (.leaf 0x8ef5fb9))) (.fork (.fork (.fork
      (.leaf 0x1645041c0a5) (.leaf 0xfb83444cd632e0c612eec915)) (.leaf 0x43450b3)) (.fork (.fork
      (.leaf 0x224b2edcb9f) (.leaf 0xb0726a08470534139)) (.leaf 0x4f9129044f0d40))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cd4b2f) (.leaf 0x12e)) (.fork (.leaf 0x292b351cd25)
      (.leaf 0x226b))) (.fork (.fork (.leaf 0x2a1499f)
      (.leaf 0x29229f3a7c33f10e8e36e4d0f2c34b0224a0914)) (.leaf 0x4f153b1))) (.fork (.fork (.fork
      (.leaf 0x22840a5) (.leaf 0x2960a3a26bc846)) (.leaf 0x224f3edcf99)) (.fork (.fork
      (.leaf 0x6944bb7) (.leaf 0xe50316807b)) (.leaf 0x9f06667)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49e5273) (.leaf 0x21197f21fc62a28a8828fca3b)) (.leaf 0x83e4e3b)) (.fork (.fork
      (.leaf 0x8e94a55) (.leaf 0xe502c1c9a9211c099023c07b)) (.leaf 0x252384a60f5))) (.fork (.fork
      (.fork (.leaf 0x227c847) (.leaf 0xa455fdc7ee0f8a3e20e8f3944c612f54b0d))
      (.leaf 0x27c144b5119)) (.fork (.fork (.leaf 0xe97351cc61) (.leaf 0xe833940e332c0c9c3267c13b))
      (.leaf 0xbd02f18bbc2ec8b07)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27349c7)
      (.leaf 0x36e0c5a2c1885e)) (.fork (.leaf 0x3494d07) (.leaf 0x43d8a5327449bd))) (.fork (.fork
      (.leaf 0x945c90b) (.leaf 0x13dc44d0d38)) (.leaf 0x21174f4d38b))) (.fork (.fork (.fork
      (.leaf 0x8ece3b1) (.leaf 0x6f54145)) (.leaf 0x737cf99)) (.fork (.fork (.leaf 0x4decb35)
      (.leaf 0x23b88990fd03eb8f983944d283418c612eb4b8c2c1cafd26a49a5)) (.leaf 0x292b8f663bb))))
      (.fork (.fork (.fork (.fork (.leaf 0x437d0db) (.leaf 0x1e33)) (.leaf 0x69a4e0b)) (.fork
      (.fork (.leaf 0x692ca13) (.leaf 0x21017ed1fb23924d263420c5b)) (.leaf 0x29137f1dfbd))) (.fork
      (.fork (.fork (.leaf 0x3cc0e9) (.leaf 0x1a683edcdb92ef4915)) (.leaf 0x227d44d50f3)) (.fork
      (.fork (.leaf 0x2f54bb7) (.leaf 0x43d8dcf36fcb8a274c9c3)) (.leaf 0x43f10f243a10de))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3444d0f)
      (.leaf 0x292ba46a9109f5cfcb3f00fae36e0d4734a4d06)) (.fork (.leaf 0x43fcdc5) (.leaf 0x27c5)))
      (.fork (.fork (.leaf 0x27449c7) (.leaf
      (words [0x4c28dc9e02778920, 0x4a922a28a872948a, 0xec8ba92e58b8c2c3, 0x3470c5b2f44bb72,
      0xdda3740dc63510d3, 0x18e50393ce473770, 0x4e590f63f44f8a3a, 0x8e8a2528429fb6])))
      (.leaf 0x78d5ce1))) (.fork (.fork (.fork (.leaf 0x10ff044407d)
      (.leaf 0x7f71fd27f21fbe7ed1faa7e81e247341b7c68a18d45e0162c536138448c10dc)) (.leaf 0x99c4fb9))
      (.fork (.fork (.leaf 0x1f9f2edcb8f) (.leaf 0x2cd0b02)) (.leaf 0xa48e911)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17e65f917e25f817de) (.leaf 0x43c90f043b90ec)) (.leaf 0x23d33a6ce53))
      (.fork (.fork (.leaf 0xd132efcb03) (.leaf 0x1645)) (.leaf 0x8936247))) (.fork (.fork (.fork
      (.leaf 0x4424913) (.leaf 0x29234f1927e36f8d222c34b022774927)) (.leaf 0x22454955241)) (.fork
      (.fork (.leaf 0x68cccbb) (.leaf 0x3a0ce523940bbf2e28b03267c13b))
      (.leaf 0x899a25c894a2483914a4c))))))

/-- A part of `db6_6`. -/
def db6_6_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c623108c2)
      (.leaf 0x94b25229460faf2ed090c)) (.fork (.leaf 0x89d4d37) (.leaf
      (words [0xbf2edcb952c989a8, 0xd12342cd08316cb, 0xebce3b3730dc3347, 0x844911224388fc43,
      0x23a64e1927])))) (.fork (.fork (.leaf 0x83e4913) (.leaf 0x3a38e8a3714a922a389dd))
      (.leaf 0x1fc14f25387))) (.fork (.fork (.fork (.leaf 0x897e25d) (.leaf 0x4dac08f))
      (.leaf 0x4e0cf87)) (.fork (.fork (.leaf 0x111d2f54b1d)
      (.leaf 0x2262373cd0a3420b9f2c1c9d226b89a4)) (.leaf 0x26798f363a9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ebcfad) (.leaf 0xddb3738b342c349c2217c084)) (.leaf 0x13eb3a6cdd9)) (.fork
      (.fork (.leaf 0x13db2a3c9db) (.leaf 0x138026a08470534139026407b)) (.leaf 0x252f7f7df9f)))
      (.fork (.fork (.fork (.leaf 0x3840cd) (.leaf 0x26673a58e903714dbe3184a9e2a5099e))
      (.leaf 0x1fdb450d0df)) (.fork (.fork (.leaf 0x239f2edcba9)
      (.leaf 0x8ec9fb23e90e523940db93518d1b3460d062ec8bad2ea09c3)) (.leaf 0x1e4673c9b9e6928bb5)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2efcbbd) (.leaf 0xfc7)) (.fork (.leaf 0x3734dc3)
      (.leaf 0x13ad))) (.fork (.fork (.leaf 0x37749df) (.leaf 0x27bb9448fc534bcd223410b032a7ca98))
      (.leaf 0x64ed53f))) (.fork (.fork (.fork (.leaf 0x351c14f) (.leaf 0x127849b92644968dcf))
      (.leaf 0x23bd3f3cfa7)) (.fork (.fork (.leaf 0x7894b8f) (.leaf 0xe503184b8a2c089a9))
      (.leaf 0x99ee679)))) (.fork (.fork (.fork (.fork (.leaf 0x13b84ed93b44ec93b0)
      (.leaf 0x9f06118845a109)) (.leaf 0x22773a2ce45)) (.fork (.fork (.leaf 0x9f0ca8b) (.leaf
      (words [0x32948a42271807b, 0xcdc92cd4b1b2c1cb, 0xeb0fa33e2ce5138e, 0xa3f10fc03ee8fb03,
      0x23644310e33f38fc, 0x23a84ee9]))) (.leaf 0x27cb849e109))) (.fork (.fork (.fork
      (.leaf 0xe0f22ec865) (.leaf
      (words [0xfd2958a38276c90a, 0x8bb72ec8b1d2c34a, 0x73cdc536f8d47342, 0x43f14f923e2cdd73,
      0x120445910c43b90e, 0xf93ad4e793804a4d, 0x26817e]))) (.leaf 0x1f9b495522f)) (.fork (.fork
      (.leaf 0x496cd0b) (.leaf 0xa45266c8f163b18e6a3963a0ca88))
      (.leaf 0x4f313c24ee13ae375c9e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x295ca53) (.leaf 0x226a8458d31)) (.fork (.leaf 0x267b3504d11) (.leaf 0xe35))) (.fork
      (.fork (.leaf 0xa45c92d) (.leaf 0x13dc44f0e29387cdbe351ccd832e0b1a2bf4a912a289c723748c2))
      (.leaf 0x239f4ead3a5))) (.fork (.fork (.fork (.leaf 0x9a0667d) (.leaf 0xa464145))
      (.leaf 0x1fbd3f34f87)) (.fork (.fork (.leaf 0x13c32f1cb35) (.leaf 0x7e68fae2c1c07b))
      (.leaf 0xa456513)))) (.fork (.fork (.fork (.fork (.leaf 0x44d5133) (.leaf 0x1b8f))
      (.leaf 0x7e6ce31)) (.fork (.fork (.leaf 0x1fd52a44a3b) (.leaf 0x13ea3a6cdcf3714d46))
      (.leaf 0x8e5e0f5))) (.fork (.fork (.fork (.leaf 0x4c4113)
      (.leaf 0x27ba36f8d242eecafd24a0914)) (.leaf 0x23db450d0f9)) (.fork (.fork (.leaf 0xa43cbd1)
      (.leaf 0x3168b0226a0138)) (.leaf 0x8eb22588411fb0346c91c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x373cdcd) (.leaf 0xa4ae921a4567d79a00d47)) (.fork (.leaf 0x122738b4dd1)
      (.leaf 0x0))) (.fork (.fork (.leaf 0x44249cd) (.leaf 0x23a47ea0914)) (.leaf 0x8935fab)))
      (.fork (.fork (.fork (.leaf 0x1361033408f) (.leaf 0x7f01fb84f313c44e1cbd52e3cb35))
      (.leaf 0xa4a4fd1)) (.fork (.fork (.leaf 0x20f12ec4b93) (.leaf 0x2253443d0ec))
      (.leaf 0x4ea12544400fac3410909)))) (.fork (.fork (.fork (.fork (.leaf 0x1fa27e81f9e7e71f9a)
      (.leaf 0x6e99ba46e89ba0)) (.leaf 0x9f04e85)) (.fork (.fork (.leaf 0xe552ea4b0d) (.leaf
      (words [0xbe2e84b962a28865, 0x4f913a0ce452f20b, 0x44e10b3f10fba3ee, 0x6899a26389221308,
      0x6829a0266e946a27, 0x2916a44a90e9f52]))) (.leaf 0x267789f6253))) (.fork (.fork (.fork
      (.leaf 0x1393) (.leaf 0x38dcb8f2c089a5)) (.leaf 0x25214a3525b)) (.fork (.fork
      (.leaf 0x1e593444cd9) (.leaf 0xe833940b03267c13b)) (.leaf 0xa4827cc99e25243a34a94))))))

/-- A part of `db6_6`. -/
def db6_6_2 : Bank ℕ :=
  .fork db6_6_0 db6_6_1

/-- A part of `db6_6`. -/
def db6_6_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x228089da26c3e64b9c))
      (.fork (.leaf 0x84c4d47) (.leaf 0xe833764dbf3184bbf2c0c13b))) (.fork (.fork
      (.leaf 0x1e5524548d9) (.leaf
      (words [0x8a2a20a4c2480916, 0xce452ef8ba12e70a, 0x914fc43ee4f9b3a0, 0x6899a25689322488,
      0x680946a518945a27, 0x2916a4527d49f46]))) (.leaf 0x1fa14eb5385))) (.fork (.fork (.fork
      (.leaf 0x84a6127) (.leaf 0x43fc07d)) (.leaf 0x477cf37)) (.fork (.fork (.leaf 0x11052edcb1f)
      (.leaf 0x3f00e33316cba92e4cb8f2c1c9a9267807b)) (.leaf 0x252b8f5e39b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a6ce97) (.leaf 0x12933a68e98373cd463510c5b)) (.leaf 0x4eecdd9)) (.fork
      (.fork (.leaf 0x139b292c9e1) (.leaf 0xe9a34cc9a8211c14d)) (.leaf 0x7f05f9b))) (.fork (.fork
      (.fork (.leaf 0x18f904440b7) (.leaf
      (words [0x8829549162430908, 0x8bb02ea0ba02a28a, 0xe60f843a0cd072ef, 0xc83c5fa03ee8fad3,
      0x39c8a1226a893a24, 0x5a5128f5a3cc8ece, 0xa45a68094a251a94]))) (.leaf 0x1fb544650dd)) (.fork
      (.fork (.leaf 0x225f2f24ba1) (.leaf 0xa4725203a38a90)) (.leaf 0x19325f7968a54d8a9d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e88ba02e78b9c) (.leaf 0x2243)) (.fork
      (.leaf 0xf8738dcdbf) (.leaf 0x138))) (.fork (.fork (.leaf 0x29349af) (.leaf 0x27ba4474dbe))
      (.leaf 0x27d74f953bb))) (.fork (.fork (.fork (.leaf 0x2cac087) (.leaf 0x8e91fa8344c914))
      (.leaf 0x23973eccfa5)) (.fork (.fork (.leaf 0x6e6cbad) (.leaf 0x10cd)) (.leaf 0xa47e671))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x83f8bbf2e5c847))
      (.leaf 0x21313a6ce3f)) (.fork (.fork (.leaf 0x9454a85)
      (.leaf 0x3f38fc43f00fba3ec0f8538ccdc93460b1b26f407b)) (.leaf 0x266d8476101))) (.fork (.fork
      (.fork (.leaf 0x2f1491d) (.leaf 0x13b33ee8dc73448915)) (.leaf 0x44cd129)) (.fork (.fork
      (.leaf 0x440cd07) (.leaf 0x23967e68fa9394ce4938f4d0a316cba92c1cb032690865))
      (.leaf 0x44891184439104370c9ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28dca35) (.leaf 0xf983910b9c29200ff)) (.fork (.leaf 0x252b351cd0b) (.leaf 0xb03)))
      (.fork (.fork (.leaf 0x99f4913) (.leaf 0x27d29ef8fc12f1891e)) (.leaf 0x22594ef5395))) (.fork
      (.fork (.fork (.leaf 0x946e519) (.leaf 0x9454139)) (.leaf 0x1f9b3eccf87)) (.fork (.fork
      (.leaf 0x13ad2edcb33) (.leaf
      (words [0x7267891f2454091, 0xd122f24bb02cc0b, 0xee8e513734d29347, 0x4ee13a54968fc43,
      0x3b88ec239c899211, 0x2]))) (.leaf 0x9a0e527)))) (.fork (.fork (.fork (.fork
      (.leaf 0x440d101) (.leaf 0x1d11)) (.leaf 0x1d1f3a0ce1f)) (.fork (.fork (.leaf 0x2964a3b)
      (.leaf 0x3924dda36fcc5b2e58b0728d89d326a4099023c07b)) (.leaf 0x8936101))) (.fork (.fork
      (.fork (.leaf 0x41c0fd) (.leaf 0x27ba3f34fb736e4b20247c913)) (.leaf 0x23af445d0f9)) (.fork
      (.fork (.leaf 0x999cbbf) (.leaf 0xe99351814d)) (.leaf 0x2396890a0ee7e68d09))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x34ccd2f) (.leaf
      (words [0x72bf4a992694914, 0xd11341cbc42cc4b, 0xee4e9b3920e3e349, 0x64e5938c3f30fcb3,
      0x3b484c21127f71fd, 0x427d799fe3db8eea, 0xa4ae91aa4]))) (.fork (.leaf 0x448cdc7)
      (.leaf 0xfcf))) (.fork (.fork (.leaf 0x10e929049cd)
      (.leaf 0x13c64ef93a84e7938043f8fcd3764bb32ea0b2f2c349dc27689cc2724915)) (.leaf 0x83e5fad)))
      (.fork (.fork (.fork (.leaf 0x11f902dc087) (.leaf 0x3f30d242f40928)) (.leaf 0x9f54fc5))
      (.fork (.fork (.leaf 0x1fb92f54b8d) (.leaf 0x3770dda3734dc6)) (.leaf 0x3768dd0371885f))))
      (.fork (.fork (.fork (.fork (.leaf 0x6f2dbc9) (.leaf 0x4e193844e09380)) (.leaf 0x94bce99))
      (.fork (.fork (.leaf 0xdd92cd4b0d)
      (.leaf 0x224c3f14fba3a58e3d36f8ba12c98b022a38a8a29009a9219407b)) (.leaf 0x252f8a16249)))
      (.fork (.fork (.fork (.leaf 0x496490f) (.leaf
      (words [0xa5248091f245490c, 0x49ca27209c326a49, 0xedcbb02c84b07274, 0xa3184bd12f24bbe2,
      0xdc5351cd243438d0, 0x18e8b3a0cdd7373c, 0x3ed8fb23e90f9b3e, 0xe44360fc43ee8fb9,
      0x925644490f643b90, 0xe9927e49f1275497, 0x67ef9fb84f313ae4, 0x68099fe52b8eea26,
      0x2920a452]))) (.leaf 0x23974955251)) (.fork (.fork (.leaf 0x1a8b351ccbb) (.leaf
      (words [0x3e28e0a3627249bd, 0x8d243470bc42908a, 0xe28f8838f4e33349, 0xd3f00fb73e88f8e3,
      0x25e83d20f04e58fc, 0x23b289a2]))) (.leaf 0x8ef23b28ea239e3954a58))))))

/-- A part of `db6_6`. -/
def db6_6_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d)
      (.leaf 0x9f527ca9f00fc32f20920)) (.fork (.leaf 0x8ed4d29)
      (.leaf 0x7f7dfd04f913d33a0ce3736fcb07))) (.fork (.fork (.leaf 0x227f) (.leaf 0x9f3cfc4))
      (.leaf 0x20fb4ecd38b))) (.fork (.fork (.fork (.leaf 0x8a16281) (.leaf 0x53f4099))
      (.leaf 0x4f34fd1)) (.fork (.fork (.leaf 0x12472e7cb2b) (.leaf 0x38ccb8a2c1c07b))
      (.leaf 0x27cd8f3e3b1)))) (.fork (.fork (.fork (.fork (.leaf 0x3f3cfcb)
      (.leaf 0xa5828e89e027709a9)) (.leaf 0x5f7ce95)) (.fork (.fork (.leaf 0x5a1ca93)
      (.leaf 0x26a4847053c139023c07b)) (.leaf 0x26817f7dfab))) (.fork (.fork (.fork
      (.leaf 0x1cf304440d7) (.leaf 0x291b3a28d23)) (.leaf 0x212144d50e3)) (.fork (.fork
      (.leaf 0x23b52f4cba9) (.leaf 0x23d144cd0f72a48a5629509c7))
      (.leaf 0x2960a4e2910a3a26bc846))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3298ca43288ca0) (.leaf 0x3f40fce3f04fba)) (.fork (.leaf 0x10dd38d4dc9)
      (.leaf 0xa58))) (.fork (.fork (.leaf 0x27849c3) (.leaf 0x38dcc612c34b02270c85f))
      (.leaf 0x20fb695da2f))) (.fork (.fork (.fork (.leaf 0x24407d) (.leaf 0x89922463914a4a))
      (.leaf 0x9464fb1)) (.fork (.fork (.leaf 0x79acbd3) (.leaf 0xe503184b8a28d89a9))
      (.leaf 0x9f167bf)))) (.fork (.fork (.fork (.fork (.leaf 0x4f5d3d1) (.leaf 0xcd83358cd4))
      (.leaf 0x8ed4e4f)) (.fork (.fork (.leaf 0x2cacb03) (.leaf
      (words [0x72c0ca52271807b, 0xcf8b3944dc92e74b, 0xf00fba3ec0fac3e8, 0xe4430fce3f28fc43,
      0x4f0939a4e5122]))) (.leaf 0x84ce11f))) (.fork (.fork (.fork (.leaf 0x3eec917)
      (.leaf 0x23cb8f1a3c43a2ce833950e52)) (.leaf 0x1fdf4a5d22f)) (.fork (.fork (.leaf 0x4eecd1b)
      (.leaf 0x27d69f2e2848974fc43e6cba0)) (.leaf 0x7f01fb67eb1fa238c4a3a)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a6ca99) (.leaf 0xe8)) (.fork (.leaf 0x27cf3504d1b)
      (.leaf 0xbac))) (.fork (.fork (.leaf 0x2cf49a5)
      (.leaf 0x27ce9eea6703f2cfc43f00dbe2f5492c24a0915)) (.leaf 0x23d94fa53a5))) (.fork (.fork
      (.fork (.leaf 0x9f567d3) (.leaf 0x13be4458fc2346891f)) (.leaf 0x20f73eccf91)) (.fork (.fork
      (.leaf 0x5a04b43) (.leaf 0xe502c1c07b)) (.leaf 0x949e513)))) (.fork (.fork (.fork (.fork
      (.leaf 0x493524b) (.leaf 0x83ed3bc4e9139e38f4e332cd09e0276808f)) (.leaf 0x7ee4e37)) (.fork
      (.fork (.leaf 0x294ca49) (.leaf 0xb0727449a9211c099023c07b)) (.leaf 0x8ef6115))) (.fork
      (.fork (.fork (.leaf 0x27c90514127) (.leaf 0x27ba36f8d242f489282450913))
      (.leaf 0x252f44fd107)) (.fork (.fork (.leaf 0xe293364c61)
      (.leaf 0x8eea3b48e9a39c8e5a0f93ea4dbf3428d082ea4b072c0c9a4)) (.leaf 0x23ca89da1227f38d37)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x38d4e31) (.leaf 0xa4ae921a454b07))
      (.leaf 0x127d3a04dcd)) (.fork (.fork (.leaf 0x11432a7c9c9)
      (.leaf 0x210883f8e3d3498d1c341cbb72ea8ba02e30a42)) (.leaf 0x8a1dfdf))) (.fork (.fork (.fork
      (.leaf 0x13d304ec091) (.leaf 0x22573f04e33)) (.leaf 0x4ea50ff)) (.fork (.fork
      (.leaf 0x21092f24b97) (.leaf 0x178458c0a43)) (.leaf 0x4f0126c4460fc4347091d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1fca7f21fc67f11fc2) (.leaf 0x7f51fd27f41fce)) (.leaf 0xa484e8f))
      (.fork (.fork (.leaf 0x3ec4bb7) (.leaf 0x9ee9fda3f14fba3e14dbe351cd323488d042e28a37))
      (.leaf 0x27d18a06259))) (.fork (.fork (.fork (.leaf 0x4f2c92d) (.leaf
      (words [0xa5249c920245408e, 0xcb1c2c08a5629509, 0xf24bbb2edcb9c2e3, 0xa3718dbe3500bd12,
      0xe9a3a2ce8638ccdd, 0xd8f983e38f8b3e18, 0x4360fc43ee8fb93e, 0x3644f10e443710da,
      0x21307f6d39649f92, 0xf467be9eea6808ec, 0x29239]))) (.leaf 0x267f4a5d265)) (.fork (.fork
      (.leaf 0x7eb4d13) (.leaf
      (words [0x3828d89c926f4916, 0x4bc42ef8a4c2908a, 0x8ccd363498d1c344, 0xe3e28f883914e3d3,
      0xfcd3f00fba3e88f8, 0xd1fbc7ed1fa04e58, 0x8482118845a11083, 0xce8eca3a8893a248, 0x9a023])))
      (.leaf 0xd4234e0d2e))))))

/-- A part of `db6_6`. -/
def db6_6_5 : Bank ℕ :=
  .fork db6_6_3 db6_6_4

/-- A part of `db6_6`. -/
def db6_6_6 : Bank ℕ :=
  .fork db6_6_2 db6_6_5

/-- A part of `db6_6`. -/
def db6_6_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x7f59fcc7f08f89)) (.fork
      (.leaf 0x844cd27) (.leaf 0xe3d))) (.fork (.fork (.leaf 0x73548cd) (.leaf
      (words [0xc324809162430908, 0xbad2e28a912a289, 0x41cbd12ef8bb52ec, 0x838f8e34351cd193,
      0xfc43ee4fad3a0ce4, 0x5a0f87f21f9a43d8, 0x9f5268099fe51a94, 0xa45a7d6])))
      (.leaf 0x1e6d4f2d37b))) (.fork (.fork (.fork (.leaf 0x8456111) (.leaf 0x42f407d))
      (.leaf 0x4424fb9)) (.fork (.fork (.leaf 0x10ed2e74b1b)
      (.leaf 0xa4925288f6e2764a4113c38ccc612e3cb072c08a58269407b)) (.leaf 0x25198f1639f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a1ce85) (.leaf 0x4e58fa23e38f8727249bd))
      (.leaf 0x13a13954ddd)) (.fork (.fork (.leaf 0x138728e49df) (.leaf 0xe3636fcb0d))
      (.leaf 0x7eb5f9b))) (.fork (.fork (.fork (.leaf 0x1799041c0af)
      (.leaf 0x8ea624e8930bbf2e30afd)) (.leaf 0x1f9b441d0db)) (.fork (.fork (.leaf 0x224d2efcb9f)
      (.leaf 0x4360e51373cdbf)) (.leaf 0x18ce5de96265348a39))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e38b8c2e28b88) (.leaf 0x2107)) (.fork (.leaf 0x351cd33) (.leaf 0xdc4))) (.fork
      (.fork (.leaf 0x326c9af) (.leaf 0x9f3a7ba3f40dbe24b0928)) (.leaf 0x26774f853b7))) (.fork
      (.fork (.fork (.leaf 0x2784091) (.leaf 0x1e3c7878cd7)) (.leaf 0x22673f44f9d)) (.fork (.fork
      (.leaf 0x69c4bd3) (.leaf 0xb21)) (.leaf 0x9f3e67f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a5d293) (.leaf 0x949e0fe7f48bbf2e5c847)) (.leaf 0x844ce3f)) (.fork (.fork
      (.leaf 0x23cd2a44a55) (.leaf 0x9a9211c099023c07b)) (.leaf 0x844e0f9))) (.fork (.fork (.fork
      (.leaf 0x2a2c847) (.leaf 0xe9834c8d0b3184bb62ec085f)) (.leaf 0x27d344f5113)) (.fork (.fork
      (.leaf 0x3f2cd23) (.leaf 0x8f01f9a44a90ec3ea4e833948e503938e3e38c8bb02c0ca84270c9a4))
      (.leaf 0x3488d183438d0431849a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27849db) (.leaf 0xf483280b4c22900af)) (.fork (.leaf 0x252134e4d07)
      (.leaf 0x3a3ca8f))) (.fork (.fork (.leaf 0x949c90d) (.leaf 0xd4634c8b02))
      (.leaf 0x22454ea5395))) (.fork (.fork (.fork (.leaf 0x8f3e3cb) (.leaf 0x7f5c14f))
      (.leaf 0x794cfb7)) (.fork (.fork (.leaf 0x13972e7cb31)
      (.leaf 0x1fa84958e50373cd243444bd02ea09dd270c07b)) (.leaf 0x99c6525)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43cd0ed) (.leaf 0xe23)) (.leaf 0x1b8d3914e13)) (.fork (.fork
      (.leaf 0x7954a2d) (.leaf 0x224483da0f483c13a8495110444010fe4394d083410b03))
      (.leaf 0x292b7f75fbf))) (.fork (.fork (.fork (.leaf 0x1fd7053c0e9)
      (.leaf 0xfb736f8d242ef4b0224a007b)) (.leaf 0x239b440d0f9)) (.fork (.fork (.leaf 0x94acbb3)
      (.leaf
      (words [0x612c1cb032a78a98, 0xe9b3504d323438c, 0xf28fc43ee8fb03eb, 0xe99fa66a94a0fce3,
      0x29249f4a7b]))) (.leaf 0x1b946e29b806dd8cc3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x349cd23) (.leaf 0x267f8f6dfdc7f593964e3129349092383ee4dd9373cd112cc4afd2694914))
      (.fork (.leaf 0x443cdc9) (.leaf 0x2272))) (.fork (.fork (.leaf 0x10d928d49c7)
      (.leaf 0x9e027789d127309ca)) (.leaf 0x239b793de45))) (.fork (.fork (.fork
      (.leaf 0x112b04ec07d) (.leaf 0x3e38e3a2e48a3e)) (.leaf 0x9eecfc3)) (.fork (.fork
      (.leaf 0x1fb72f24b8d) (.leaf 0x13c44e98ddb)) (.leaf 0xa48e921)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a666991a626981a5e) (.leaf 0x4991262497925c)) (.leaf 0x946ce85)) (.fork (.fork
      (.leaf 0x34f4b03) (.leaf 0x1917)) (.leaf 0x251989ce249))) (.fork (.fork (.fork
      (.leaf 0x448c92d) (.leaf
      (words [0x612f24b212694920, 0x8dcf3714d473464c, 0xf0cfa43e6cf8a3e1, 0x949bd11743b90e43,
      0x9f367c199fd3b]))) (.leaf 0x227b4a2d245)) (.fork (.fork (.leaf 0x1a5d3444cbb) (.leaf
      (words [0x112e28b03247c865, 0xcd4134c8d2f3470d, 0xf04fb93e44f8736f, 0xa4e5d38744b912a3,
      0xfd27f21fc67eb5fa, 0x72249842e10883fd, 0x8f123b08e9a27689, 0xa47a7d49a0a3c6])))
      (.leaf 0x8eea3b08e9a39c393ca56))))))

/-- A part of `db6_6`. -/
def db6_6_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2434909)
      (.leaf 0x9a0a67899b8fb92f00918)) (.fork (.leaf 0x8e7cd09) (.leaf 0xe8336fcbbf2c0c13b)))
      (.fork (.fork (.leaf 0x892c90f) (.leaf 0xa49266a99a0fb93a38db93518d242a78928))
      (.leaf 0x1fdd4fa5387))) (.fork (.fork (.fork (.leaf 0x89c626d) (.leaf 0x4ec408f))
      (.leaf 0x4eacfaf)) (.fork (.fork (.leaf 0x44a4b1b) (.leaf
      (words [0x5b2ea4b9f2c1c9a4, 0xe4e3920e343428c, 0xe68fb03eb8fa9394, 0x48e5a26689921127,
      0x8eea3b]))) (.leaf 0x27bd8f063ad)))) (.fork (.fork (.fork (.fork (.leaf 0x3eecfb7)
      (.leaf 0x842a1087ed1fb24458dc92f20bc42e3cb21)) (.leaf 0x58c4e3b)) (.fork (.fork
      (.leaf 0x5364a39) (.leaf 0x13804360f8b3a5cd432c9c9d3270c14f)) (.leaf 0x7f05fad))) (.fork
      (.fork (.fork (.leaf 0x1bcb04ec0cd) (.leaf 0x3e2ce3228e0a34270c9a5)) (.leaf 0x20ff443d0e7))
      (.fork (.fork (.leaf 0x23a72efcbad)
      (.leaf 0x7ef9fb83940dda36fcd463490d193184bd02ed8b072bf09a9)) (.leaf 0x79d9d226f39a7a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f54bcf) (.leaf 0xa4ae921a4567d79f363d78eb8fc3))
      (.fork (.leaf 0x4294dc5) (.leaf 0x840))) (.fork (.fork (.leaf 0x3954a57)
      (.leaf 0x9f4267699b13b83ee8e962ee8a9f278008f)) (.leaf 0x6e2da3f))) (.fork (.fork (.fork
      (.leaf 0x3a1c13b) (.leaf 0x7ec1fa638cca34)) (.leaf 0x8f6cfa7)) (.fork (.fork
      (.leaf 0x791cbb7) (.leaf 0x23c38e6dd1e6f29a506929a4034bcd0b3358cbb)) (.leaf 0xa48e7d5))))
      (.fork (.fork (.fork (.fork (.leaf 0x4f053bd) (.leaf 0xb282c98b24)) (.leaf 0x8e5ce55)) (.fork
      (.fork (.leaf 0xa48ca9b) (.leaf 0x2c1c9e0211c099023c07b)) (.leaf 0x29158476115))) (.fork
      (.fork (.fork (.leaf 0x2484865) (.leaf
      (words [0x912958a38276c90a, 0xcbb02c74b0d2bf4a, 0x4c8d0a2f44bc72ed, 0x53a3ce833740dbe3,
      0xee4390f9c3e48e9, 0x7938049f91164431, 0x4f193c44ebd3ac4e, 0xea4f913dd4f453cc,
      0x1fdc7f59fbe7ee13, 0x47a3d88f4a3ba8ed, 0x94b25289]))) (.leaf 0x1fab498d233)) (.fork (.fork
      (.leaf 0x4a4cd43) (.leaf
      (words [0xd4274092a24a0920, 0xcd1c3460bc62f109, 0x410fc43f00dcf370, 0x4450d12444611064,
      0x7be4f0125a496125, 0x2]))) (.leaf 0x5f117ba5ec17a6)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a2ca85) (.leaf 0x106)) (.fork (.leaf 0x27bf34bcd1b) (.leaf 0xe46))) (.fork
      (.fork (.leaf 0xafd26a499f) (.leaf 0x1d326f78e9738a8e203830db934cccb82bf48d9))
      (.leaf 0x23bb4f2d3a3))) (.fork (.fork (.fork (.leaf 0x9f367c5) (.leaf 0x139643b8f9a))
      (.leaf 0x7f4cf8b)) (.fork (.fork (.leaf 0x4f84b35) (.leaf 0xd0b2c1c9a9269407b))
      (.leaf 0xa48e52f)))) (.fork (.fork (.fork (.fork (.leaf 0x48bd22d)
      (.leaf 0x20fb6e04bbf2e5cb8b)) (.leaf 0x7eace37)) (.fork (.fork (.leaf 0x83e4a43) (.leaf
      (words [0xd127349a9210014d, 0x4b202a28a3828d89, 0x714db93518d322ea, 0x49f913c4360f8b3,
      0x5127f79fd64f9138, 0xa43a]))) (.leaf 0x8eb6103))) (.fork (.fork (.fork (.leaf 0x266704e411d)
      (.leaf 0xfb636e4d242ee8b03270c9a824a0914)) (.leaf 0x251f44d50ff)) (.fork (.fork
      (.leaf 0x36e4c5b) (.leaf 0x38c8dd92e28a562950a3828d89a9)) (.leaf 0x8eda2628439fba3494926)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x383ce0d) (.leaf 0x292ba4869153a6c914))
      (.leaf 0x124b393cdcd)) (.fork (.fork (.leaf 0x44749cd) (.leaf 0xe363768dbf2eccb0d27709af))
      (.leaf 0x8995fbd))) (.fork (.fork (.fork (.leaf 0x13a70444091)
      (.leaf 0x8ee225783fa0f47ea9fa038f4e3334a0d2626bc928)) (.leaf 0x4d6d0b3)) (.fork (.fork
      (.leaf 0x20f92eecb95) (.leaf 0x210944650e2)) (.leaf 0x4ed92624438fba3448913)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1fb67ed1fb27ec1fae) (.leaf 0x7961e567951e52)) (.leaf 0x9f54e99))
      (.fork (.fork (.leaf 0x3e24b8d) (.leaf 0x351c9c326a09a5)) (.leaf 0x27c189ce25d))) (.fork
      (.fork (.fork (.leaf 0x4edc917)
      (.leaf 0xa44e7ba43b8fb93ed8e8b3a0cdbe351cd242f48bd12eecbb7249c915)) (.leaf 0x49cd25d)) (.fork
      (.fork (.leaf 0x1e87351ccd9) (.leaf 0xfca3eb0fa53a0ce52393ce47316cbbf2e2cb032a189a8267813b))
      (.leaf 0xa4a27d49a0252c3a5ca9c))))))

/-- A part of `db6_6`. -/
def db6_6_9 : Bank ℕ :=
  .fork db6_6_7 db6_6_8

/-- A part of `db6_6`. -/
def db6_6_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c841) (.leaf 0x23d68f323c23e94ba8))
      (.fork (.leaf 0x895cd1b) (.leaf
      (words [0xf342091f245890c, 0xcdcf370cd1c3448d, 0x388fc43ee8faf38e, 0x649e112444891064,
      0xfb64ed93b44e4138, 0x92246845211283d9, 0x8ec63a68e])))) (.fork (.fork (.leaf 0x7ec491d)
      (.leaf 0x29239f5a7d49ef51083f10e9a3a34e8636f8d472f44a99249c85f)) (.leaf 0x1fa94ee5387)))
      (.fork (.fork (.fork (.leaf 0x892e245) (.leaf 0x47a40a5)) (.leaf 0x496cfb3)) (.fork (.fork
      (.leaf 0x110f2efcb21) (.leaf 0x23ae8958d1d)) (.leaf 0x8ed63a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3e44f8f) (.leaf 0x48bd0d83e2ca372770847)) (.leaf 0x13d13a04dd7)) (.fork (.fork
      (.leaf 0x4ed49dd) (.leaf 0xe9a36f8bd22ef8b032a289c30534139)) (.leaf 0x25197f25fa1))) (.fork
      (.fork (.fork (.leaf 0x1a2d03d40c1) (.leaf 0x99a20f23f3cfb93ec8e333444bbe2ec0b8f2c08a55))
      (.leaf 0x1fb944950db)) (.fork (.fork (.leaf 0x89acba1) (.leaf
      (words [0x4828d89a92480840, 0x8ba82e80b922a68a, 0x42cc612ef0bba2ea, 0x636fcd463510d2f3,
      0xe4f391ce36373cdc, 0x64fc13e94f8f3a0c, 0x7f49fc84ed924043, 0x7489b22467f7dfdc,
      0x266a948a3a68e7e2, 0xa4ae91c9f5]))) (.leaf 0x38b0e223860e0e36f8b07))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2eccbb1) (.leaf 0x1faf)) (.fork (.leaf 0xfa93944dbf) (.leaf 0xfa5)))
      (.fork (.fork (.leaf 0xd372a3c9a9) (.leaf 0x9f3a7be3f14d322a28139)) (.leaf 0x29234f953cd)))
      (.fork (.fork (.fork (.leaf 0x32740a5) (.leaf 0x24b090e2194846)) (.leaf 0x23ad3f04fa3))
      (.fork (.fork (.leaf 0x7354b95) (.leaf 0x13a9)) (.leaf 0xa4ae683)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e8539f) (.leaf 0x13dc3a40e8e3a28dc52a38145)) (.leaf 0x895ce45)) (.fork
      (.fork (.leaf 0x99bca8b) (.leaf 0x2c1c9e027509bd2694099023c07b)) (.leaf 0x8456103))) (.fork
      (.fork (.fork (.leaf 0x344c917) (.leaf 0x139e4e010ee4390f923e2cdd736f8b1d2c34afd29589c9))
      (.leaf 0x4f05267)) (.fork (.fork (.leaf 0x4484d25)
      (.leaf 0x23ae840911243e50d93924e372f24ba82e74a34)) (.leaf 0x49e126e499125a37349d6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x290ca3f) (.leaf 0xfcc3490bd024a012f))
      (.fork (.leaf 0x266b34bcd11) (.leaf 0x9c2))) (.fork (.fork (.leaf 0x9f34923)
      (.leaf 0x27ba3f38dbe3490928)) (.leaf 0x226d4f45395))) (.fork (.fork (.fork (.leaf 0x99b6669)
      (.leaf 0x99fc14f)) (.leaf 0x1fa73edcf85)) (.fork (.fork (.leaf 0x13b92ef4b35)
      (.leaf 0x22628438fd03494b03)) (.leaf 0x9f36525)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4465115) (.leaf 0x1a55)) (.leaf 0x7984e2d)) (.fork (.fork (.leaf 0x7ee4a37)
      (.leaf 0x139e43d8e33373cdbf)) (.leaf 0x8976103))) (.fork (.fork (.fork (.leaf 0x23a10474107)
      (.leaf 0x137a4d710c642f0dd13714db92c74b0d2bf49af)) (.leaf 0x23b5448d0f9)) (.fork (.fork
      (.leaf 0x9ef4bc5) (.leaf 0x3e94e8336fcd2e3184b072c0c138)) (.leaf 0x8e9a25283f9faa3444916)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36fcdb9) (.leaf 0xa4867c699ca2778914e903914a8e))
      (.fork (.leaf 0x113f3a5cdc5) (.leaf 0x267a))) (.fork (.fork (.leaf 0x10f929649cd)
      (.leaf 0x2ccc08f)) (.leaf 0x8465fc5))) (.fork (.fork (.fork (.leaf 0x127f04ec087)
      (.leaf 0x210949b5236)) (.leaf 0xa464fcb)) (.fork (.fork (.leaf 0x7f44b8b)
      (.leaf 0x4ef13b2375c9da)) (.leaf 0x4e312384390f90)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e447909e4078f9e3c) (.leaf 0x68f9a3c68e9a38)) (.leaf 0x99e4e8f)) (.fork (.fork
      (.leaf 0x38acb0d) (.leaf 0x23b28ec239c8e5a25683d0fc03eb8d253460d062f24bba2e84b932c1c99e))
      (.leaf 0x89a6255))) (.fork (.fork (.fork (.leaf 0x127b) (.leaf
      (words [0xc8270c91c2454840, 0xcbb72c98b212c309, 0x51cd242f48bd12ee, 0x63a2ce833770db93,
      0xe44360fb93ed8f8, 0x5938c44490f643b9, 0x4f313be4ef13a64e, 0x27ba]))) (.leaf 0x23d14a3524d))
      (.fork (.fork (.leaf 0x739cccd) (.leaf
      (words [0x32a48a8626a013b, 0xcbba2edcb8b2c1cb, 0x91ce3234e4d12316, 0xc3a2ce833948e4f3,
      0x1434364fc13ed8fa, 0xd93a54e352784901, 0x83e1fd27eb1f9a4e, 0xa489a225c8932120,
      0xa52c949a3b48e9a3, 0xa47]))) (.leaf 0x290e9eea6669448e85))))))

/-- A part of `db6_6`. -/
def db6_6_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b492b)
      (.leaf 0xa4a291ea450fcd2f4892a)) (.fork (.leaf 0x8f4cd41)
      (.leaf 0x3ec0fae3e2ce3b3474d0a3420c5b2ef8bad2c1cb03269090c))) (.fork (.fork (.leaf 0x23bf)
      (.leaf 0x9f327ca9f1a7c4)) (.leaf 0x21034f0538d))) (.fork (.fork (.fork (.leaf 0x8ea63a3)
      (.leaf 0x5ec40af)) (.leaf 0x69a4fcd)) (.fork (.fork (.leaf 0x125f2eecb25)
      (.leaf 0x22568910fb23ec0fae3460d0a3420b03)) (.leaf 0x29178f0e3b5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x10ac42a90a842990a4) (.leaf 0x3e90e502eb49a5)) (.leaf 0x38b4e0f)) (.fork
      (.fork (.leaf 0x6354a39) (.leaf 0x64c95364f413424ce0e9a3a18dda36fc9af2104139026407b))
      (.leaf 0x27c37f1dfb7))) (.fork (.fork (.fork (.leaf 0x1e3f041c0df) (.leaf 0x251d))
      (.leaf 0x2253443d0f3)) (.fork (.fork (.leaf 0x8f34ba9)
      (.leaf 0x94663c68f1224a891a11883da0f27e84d2f)) (.leaf 0x3950e4a3900e36316c864))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3428d083418d04) (.leaf
      (words [0x2f2f44b0d2bf4a4c, 0x9fb87eb1faa3f34d, 0xed226684020fe7ef, 0xba45666f8f6e3ba8,
      0x292]))) (.fork (.leaf 0x10f13924dc9) (.leaf 0xe97))) (.fork (.fork (.leaf 0xfa3294c9bd)
      (.leaf 0xf8b391ce3136fcb342c34a37)) (.leaf 0x69b5a59))) (.fork (.fork (.fork
      (.leaf 0x10bd033407d) (.leaf 0x8eb23a23954a52)) (.leaf 0x949cfb3)) (.fork (.fork
      (.leaf 0x1f9b2edcb8b) (.leaf
      (words [0x9c2a48a8828d0920, 0xcd1b343cbba2ea8a, 0xa0ce3136fcd3934b, 0x83f04fa53e3ce953,
      0x2468465fdf7f49fc, 0x9a39f89d22588922, 0x99e266f948a3ca8e, 0x1ea4527d69f5267c, 0xa4a29])))
      (.leaf 0x9f4e7c5)))) (.fork (.fork (.fork (.fork (.leaf 0x153e54f153a54e1536)
      (.leaf 0xf923e40f8e)) (.leaf 0x23cb3a2ce4f)) (.fork (.fork (.leaf 0x2e34b03) (.leaf 0x14e7))
      (.leaf 0x8ece257))) (.fork (.fork (.fork (.leaf 0x10d7) (.leaf 0x4a4cdcf36f8d472c3485f))
      (.leaf 0x210949b523b)) (.fork (.fork (.leaf 0x328cc8f) (.leaf
      (words [0xbe2e80a842930916, 0xce83391cd2f3444b, 0x4291084388fba3e6, 0xc7ea912e44a91154,
      0x1207f49fd07f21fa, 0x9a28689b225c894a, 0x948a5208ed63a88e, 0x9a0252f])))
      (.leaf 0x845210a84020f638eca44)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c34b07) (.leaf 0x292ba46a9109f5e7cd9f04fd03f30fc434a4d1e2470111)) (.fork
      (.leaf 0x291334ccd29) (.leaf 0xe84))) (.fork (.fork (.leaf 0xb9328fc99f)
      (.leaf 0x9f3a6713f2cfc436f8d252f5492c24a0915)) (.leaf 0x25214f6d3a7))) (.fork (.fork (.fork
      (.leaf 0xa48691b) (.leaf 0x1cd46e00b97)) (.leaf 0x21153f44f91)) (.fork (.fork
      (.leaf 0x68d4b97) (.leaf 0x3f04e502f1cb8a270c07b)) (.leaf 0x94a651f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12644989260497925c) (.leaf 0x843a0f683c0fcc3498d24342cd062e5c90a))
      (.leaf 0x1fd53a34e37)) (.fork (.fork (.leaf 0x226d2a14a49)
      (.leaf 0xdb92c1cb0327749d327409a92100138023c07b)) (.leaf 0x840e0f7))) (.fork (.fork (.fork
      (.leaf 0x2925053412f) (.leaf 0xe8634c8d2c26bc139)) (.leaf 0x266d44b5111)) (.fork (.fork
      (.leaf 0x3474c61) (.leaf
      (words [0xc424a89282480916, 0x4dc3346cd112f18b, 0xe38f8a3914e3d376, 0x443f10de3f0cfc03,
      0x236450d124441910, 0x13ac4e693964929, 0x892a0f67ed1fb24f, 0x9efa3b08e9a268])))
      (.leaf 0x23d88a121307f70d41))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38fce3d)
      (.leaf 0xa4ae3b47f71fd67ef9fb83940e4836fcc5b2ea0b0d29089c3)) (.leaf 0x4ce4dd7)) (.fork (.fork
      (.leaf 0x124b294c9d1) (.leaf 0x3944dbf2c34a36)) (.leaf 0x8e95fa9))) (.fork (.fork (.fork
      (.leaf 0x14e703fc099) (.leaf 0x23b3447110843f90f83e90fa23940dda3740db83168bc82eb4b02))
      (.leaf 0x4f0d11b)) (.fork (.fork (.leaf 0x8464b93) (.leaf 0x49651003eb0d04243090a))
      (.leaf 0x4f292764488fce3498929)))) (.fork (.fork (.fork (.fork (.leaf 0x7f75fdb)
      (.leaf 0x84ca13084ba12c)) (.leaf 0x3a5ce83)) (.fork (.fork (.leaf 0x2cc4b1d)
      (.leaf 0x29229ee8fce3ee8fb03a58e9436e4d472ef8916)) (.leaf 0x292b8a16267))) (.fork (.fork
      (.fork (.leaf 0x23648bb) (.leaf 0x266d8f123a689cdfc87ea8d2f3444916)) (.leaf 0x29234a4d277))
      (.fork (.fork (.leaf 0x7f04d27) (.leaf
      (words [0xd424a89202458915, 0x8a9e2a70a4228e09, 0x498d1c3444bc42ef, 0xf370cdbf3504d393,
      0xfc03914e3d38c4dc, 0xd124441910443b0, 0x4e1d27e49f125845, 0x2083d9fb47ec93c0,
      0x23a68e5e268893a1, 0xf527be9a023ce8ec, 0x27d69]))) (.leaf 0x44f913444a8b1c))))))

/-- A part of `db6_6`. -/
def db6_6_12 : Bank ℕ :=
  .fork db6_6_10 db6_6_11

/-- A part of `db6_6`. -/
def db6_6_13 : Bank ℕ :=
  .fork db6_6_9 db6_6_12

/-- A part of `db6_6`. -/
def db6_6_14 : Bank ℕ :=
  .fork db6_6_6 db6_6_13

/-- A part of `db6_6`. -/
def db6_6_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0x1fda7f41fc63e14b8a))
      (.fork (.leaf 0x840cd19) (.leaf 0xe53))) (.fork (.fork (.leaf 0x6e048c3)
      (.leaf 0x27cd9f063c48ec21308471fc87ed0f9134bcd192e58920)) (.leaf 0x1a714f2d35d))) (.fork
      (.fork (.fork (.leaf 0x2114844a110843a10c) (.leaf 0x8f1a3c48f0a3c0)) (.leaf 0x43fcfaf))
      (.fork (.fork (.leaf 0x10df2e2cb21)
      (.leaf 0x224c3ed8d0e341cbce2f10bbc2ee8baa2e84b932e30b072bf499e)) (.leaf 0x8ed639f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a18e843a08e80) (.leaf 0x292ba4863b88ed1fc12f48b8f))
      (.leaf 0x1397391cdd9)) (.fork (.fork (.leaf 0x12972a7c9d3) (.leaf 0xe3528d8a34))
      (.leaf 0x8f5dfdb))) (.fork (.fork (.fork (.leaf 0x168505140a5) (.leaf 0xd242f4c928))
      (.leaf 0x1f9b440d0d9)) (.fork (.fork (.leaf 0x224d2ef4b9d)
      (.leaf 0x210a842210083f9fb47ec9faa7ea0e3a2f20bbe2e58b8f2cd0a3e))
      (.leaf 0x10a4426909042189cb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d20b462d10b42)
      (.leaf 0x23b7)) (.fork (.leaf 0x2927351cd29) (.leaf 0x90d))) (.fork (.fork (.leaf 0x27349af)
      (.leaf 0x29229f3a6704f10fd03f38fc436f8d0f342cbce2c34b0224b0928242c864))
      (.leaf 0x26674f453b5))) (.fork (.fork (.fork (.leaf 0x246411d) (.leaf 0x493122e))
      (.leaf 0x22573f04f9b)) (.fork (.fork (.leaf 0x69a4bd1) (.leaf 0x7b)) (.leaf 0x9f1e673))))
      (.fork (.fork (.fork (.fork (.leaf 0x128c4a292884a19284) (.leaf 0xb2b)) (.leaf 0x840ce3b))
      (.fork (.fork (.leaf 0x8ed4a55) (.leaf
      (words [0xca26a484004e008f, 0x8a4a2920a4227749, 0xe74b972c1cb02295, 0xb3a68e943944dbe2,
      0x13f43f50e33f10f8, 0x293c04ed93a14e55, 0x7f7d3eb4f]))) (.leaf 0x84260f9))) (.fork (.fork
      (.fork (.leaf 0x28d4841) (.leaf 0x9f5a7cc9f08fc4)) (.leaf 0x27c544cd117)) (.fork (.fork
      (.leaf 0xcd3) (.leaf
      (words [0x113428d082c0c865, 0xf993e44e5534e4d, 0xf813c34e2d3873f1, 0xc84ca1207ea9fa04,
      0x3ce89da25d893a24, 0x267794be]))) (.leaf 0x3488d183438d04316c9a8)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x274c9d1) (.leaf 0x3730b242740087)) (.fork (.leaf 0x251334bcd0b)
      (.leaf 0x49f90d93e2ce98373cc5b2c1cb032a209de269485e))) (.fork (.fork (.leaf 0x948490b)
      (.leaf 0x29209f326789490e8b)) (.leaf 0x21234f6d38b))) (.fork (.fork (.fork (.leaf 0x8f1e3c1)
      (.leaf 0x74cc14f)) (.leaf 0x78f4fa5)) (.fork (.fork (.leaf 0x138b2e4cb2f)
      (.leaf 0x8e58fae3168b072c0807b)) (.leaf 0x8f5e3c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43a50e3) (.leaf 0x1e67)) (.leaf 0x3874e13)) (.fork (.fork (.leaf 0x1a772a1ca0f)
      (.leaf 0x23a483e1fa84e951104438fba3924e313498d08316cbc82ef8b8b2cd4a34))
      (.leaf 0x29217f45fc1))) (.fork (.fork (.fork (.leaf 0x1fa504740e9)
      (.leaf 0x1a4f4ee93b04df137a3740dbe3428b322c0885f023c07b)) (.leaf 0x2397441d0f7)) (.fork
      (.fork (.leaf 0x944cbb7) (.leaf 0x3e90e833940dbf3168b03270c865)) (.leaf 0x4e793944e29380)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x346cd19) (.leaf 0xa4ae7d49a0252c3a68a9c)) (.fork
      (.leaf 0x4424dc5) (.leaf 0xf93))) (.fork (.fork (.leaf 0x425c9cd)
      (.leaf 0x3e28e3a38c4dbf2f1cb932e3cb342c34a37)) (.leaf 0x78d5e2b))) (.fork (.fork (.fork
      (.leaf 0x1117049c07d) (.leaf 0x38a0cd428b08d8)) (.leaf 0x9a04fbb)) (.fork (.fork
      (.leaf 0x1fad2efcb8d) (.leaf 0xdc63710dc2)) (.leaf 0xa4ae917)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a3e68f1a3a68e1a36) (.leaf 0x48c923048b922c)) (.leaf 0x944ce81)) (.fork (.fork
      (.leaf 0xd252f54b03) (.leaf 0xad)) (.leaf 0x897e24b))) (.fork (.fork (.fork (.leaf 0x444c91f)
      (.leaf 0x11124420dbe2c9cb212c34927)) (.leaf 0x225d49b5245)) (.fork (.fork
      (.leaf 0x1a4b341ccbb) (.leaf 0x23b48eca3b089720f67ed13c04e5cfc038f4d243470d083418c5b2f10865))
      (.leaf 0x899a25c894a248391ca4c))))))

/-- A part of `db6_6`. -/
def db6_6_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23748d7)
      (.leaf 0x9a0a67899b8fb72f00918)) (.fork (.leaf 0x8e5cd07) (.leaf
      (words [0xb22e74b952c989a8, 0x8d0b3420c5b2efcb, 0x8ecdcc370cd1c344, 0x444890e23f10faf3,
      0x8e9938649e112])))) (.fork (.fork (.leaf 0x211b)
      (.leaf 0x9f3a7ba3f10dbe3490bd226a4928248091c)) (.leaf 0x1fd34f7d387))) (.fork (.fork (.fork
      (.leaf 0x89a6263) (.leaf 0x4e5c091)) (.leaf 0x4e84fa5)) (.fork (.fork (.leaf 0x11232f54b1f)
      (.leaf 0x895a24c7e68fae3940e4e3920e34342cc5b2c0c865)) (.leaf 0x8ede3ad)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3eccfaf) (.leaf 0x122e3e2ce4738dcc5b2e3cb2a2c34a37))
      (.leaf 0x534ce33)) (.fork (.fork (.leaf 0x13eb2a7c9dd)
      (.leaf 0x4d093383a18dda36fcb0726bc8410534139026407b)) (.leaf 0x7ec5fa7))) (.fork (.fork
      (.fork (.leaf 0x1b95041c0cd) (.leaf 0x23a37879a223edcfa83e98c612ee8915))
      (.leaf 0x20f3441d0e9)) (.fork (.fork (.leaf 0x239d2ed4bad)
      (.leaf 0x8e6e2487e81f9a3e2cd062ed0bb22eb4b9d)) (.leaf 0x1e5a7419bb26978bc9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f24bc7) (.leaf 0x292ba4869158f5ce50351cb0c)) (.fork
      (.leaf 0x4244dc3) (.leaf 0x13a2))) (.fork (.fork (.leaf 0x38fca43)
      (.leaf 0x267d99a4d36343cafc)) (.leaf 0x224b5e9578f))) (.fork (.fork (.fork (.leaf 0x38640cd)
      (.leaf 0x1d0673f0e21)) (.leaf 0x23bd3f34fa9)) (.fork (.fork (.leaf 0x78f4bad)
      (.leaf 0x20f23940d0b3184b8a2cd0b0728d89a9)) (.leaf 0xa4767c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ee53b5) (.leaf 0x9d427489d0)) (.leaf 0x8e5ce4f)) (.fork (.fork (.leaf 0x9f4ca9b)
      (.leaf 0xb0727809c3211c099023c07b)) (.leaf 0x27d184b6105))) (.fork (.fork (.fork
      (.leaf 0x38c485f) (.leaf 0x94663d88ef23b28ea0f983e48f8e3e10e8f3940db92ea8ba8))
      (.leaf 0x1fa7497d22d)) (.fork (.fork (.leaf 0x49d4d25) (.leaf 0x8ec225c8421fb43470920))
      (.leaf 0x4f313c24ee13ae37649e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2964a57) (.leaf 0x21208458f93)) (.fork (.leaf 0x2681351cd13) (.leaf 0xe3a))) (.fork
      (.fork (.leaf 0xa494927) (.leaf
      (words [0x224b0928245490c, 0x8d183418bd52ee8b, 0xf00e9a3768dbe34c, 0x4448110843f8fc33,
      0x27ce4f1127]))) (.leaf 0x23b14f053a5))) (.fork (.fork (.fork (.leaf 0x9f0e7bd)
      (.leaf 0x23807a)) (.leaf 0x1fbd3f44f8b)) (.fork (.fork (.leaf 0x13c92f54b35)
      (.leaf 0x3184b072c0807b)) (.leaf 0xa486525)))) (.fork (.fork (.fork (.fork (.leaf 0x44fd13d)
      (.leaf 0x1bad)) (.leaf 0x7e6ce37)) (.fork (.fork (.leaf 0x2924a3f)
      (.leaf 0x49310f836e4b8b29589dd27449a92100138023c07b)) (.leaf 0x8e8e0f9))) (.fork (.fork
      (.fork (.leaf 0x251f050c111) (.leaf 0x2a189c326a0847)) (.leaf 0x4485103)) (.fork (.fork
      (.leaf 0xa484bd5) (.leaf 0x9f127ba99c26663f38fb03a54db9)) (.leaf 0x23aa895a1027eb8d1d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3774dd9) (.leaf 0xbcb)) (.leaf 0x123738ecdcd))
      (.fork (.fork (.leaf 0x444c9cd) (.leaf 0x23963718dc436fcbd52e3cb8a2c34a36))
      (.leaf 0x895dfb5))) (.fork (.fork (.fork (.leaf 0x138d03d4091)
      (.leaf 0x895dfa73f40fca3e88f8e)) (.leaf 0x4955101)) (.fork (.fork (.leaf 0x20f52edcb97)
      (.leaf 0x4e30f90)) (.leaf 0x4ea92564408fae341890b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ea5fa7) (.leaf 0x78c1e2e78b1e2a)) (.leaf 0x9f14e8d)) (.fork (.fork
      (.leaf 0x2f4cb0d) (.leaf
      (words [0x72c08a5628e007b, 0x4dbe2ea4b932e3cb, 0xee8f8b3a58e4538f, 0xb4934fce3f10fc03,
      0x39c8e5a2567e6938, 0x23ba8ed23b08e9a]))) (.leaf 0x8996257))) (.fork (.fork (.fork
      (.leaf 0x4e9c90f) (.leaf
      (words [0xc324709152194840, 0x8bb72ea0b312c849, 0x6e4d473428bd22ef, 0xa3ee4f863770dcf3,
      0x29349990e53f10fb, 0x693d24ef93bc4e59, 0x94ae26a89993dc4f, 0x9a0267f])))
      (.leaf 0x252f4a4d25b)) (.fork (.fork (.leaf 0x1e6d3494cd9) (.leaf
      (words [0x932c1cb032678865, 0xd06316cbc42ec0b, 0xf00e5238f4d1c342, 0x67ee1fb47e68fd03,
      0x23b48ec20f]))) (.leaf 0xa4a27d49a0252c3a54a9c))))))

/-- A part of `db6_6`. -/
def db6_6_17 : Bank ℕ :=
  .fork db6_6_15 db6_6_16

/-- A part of `db6_6`. -/
def db6_6_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4ec139) (.leaf 0x228689f22723e6cba2))
      (.fork (.leaf 0x8934d0f) (.leaf 0x10d93e2ce3e316c9de27289a9))) (.fork (.fork
      (.leaf 0x79f48d9) (.leaf 0x9ee8e8c36f8d242f48928)) (.leaf 0x1fa34ead387))) (.fork (.fork
      (.fork (.leaf 0x84ce131) (.leaf 0x445c07d)) (.leaf 0x48e4f91)) (.fork (.fork
      (.leaf 0x11092ef4b1b) (.leaf 0x8ed224c7e693a1448911c44110fe3ec0fae3ea4e503938d25342807b))
      (.leaf 0x252f8f6639d)))) (.fork (.fork (.fork (.fork (.leaf 0x3e2cf85)
      (.leaf 0x4364fa8391ce323718dc42cd0b2a2c34a37)) (.leaf 0x4f2cddb)) (.fork (.fork
      (.leaf 0x13a529549e1) (.leaf 0x4f410a642690904220dbf34ccb242c1c9a9211c14d026408f))
      (.leaf 0x25157f25f9b))) (.fork (.fork (.fork (.leaf 0x193505340b7)
      (.leaf 0x44790d83f28f843488a55249c08f)) (.leaf 0x1fb9448d0d9)) (.fork (.fork
      (.leaf 0x22672f4cba1) (.leaf 0x99f267799a23cf8e9a3a43ee4bba)) (.leaf 0xcd83338cc432e8afd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eacba9) (.leaf 0xfbd)) (.fork
      (.leaf 0xf993914db9) (.leaf 0x2667))) (.fork (.fork (.leaf 0xd2d2a149a9)
      (.leaf 0x3a5cc612a7814d)) (.leaf 0x29214f7d3cb))) (.fork (.fork (.fork (.leaf 0x2e640f5)
      (.leaf 0x22568408d1d)) (.leaf 0x239f3ebcfa9)) (.fork (.fork (.leaf 0x6eccbc5) (.leaf 0x10a5))
      (.leaf 0xa48e681)))) (.fork (.fork (.fork (.fork (.leaf 0x4e5d395) (.leaf 0x126b))
      (.leaf 0x8934e45)) (.fork (.fork (.leaf 0x94a4a99) (.leaf 0xfc13e14e333724d0e2c6ca34271807b))
      (.leaf 0x26778486101))) (.fork (.fork (.fork (.leaf 0x335c8dd) (.leaf
      (words [0x2270c99e24a0915, 0x8d112f48bbe2ec0b, 0x500d3834b0d29346, 0xc3ee4fb63a30db93,
      0x67899da66894913b, 0x2926a49291e9f16]))) (.leaf 0x4e2d237)) (.fork (.fork (.leaf 0x4434d11)
      (.leaf 0x20f03e44d0b316cbb02eb4b9d2c1cb0329549a4)) (.leaf 0x4489118443910437149ca))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca37) (.leaf 0xfb23428bb62438111))
      (.fork (.leaf 0x34a4d15) (.leaf 0x36fcb0c))) (.fork (.fork (.leaf 0x9efc91f)
      (.leaf 0x13dc3a38e8a3714a8e)) (.leaf 0x225d4f05399))) (.fork (.fork (.fork
      (.leaf 0x252e94b252a94a2526) (.leaf 0x999c139)) (.leaf 0x1f9b3ebcf8b)) (.fork (.fork
      (.leaf 0x13b52ef4b31) (.leaf 0x3eb8b07269407b)) (.leaf 0x9ef6513)))) (.fork (.fork (.fork
      (.fork (.leaf 0x444510b) (.leaf 0x1a43)) (.leaf 0x1e413944e29)) (.fork (.fork
      (.leaf 0x7ea4a37) (.leaf 0x4e00e4838f8dc936fcc5b2c1cb0328d89d327349a9026407b))
      (.leaf 0x895e103))) (.fork (.fork (.fork (.leaf 0x226104bc0ff) (.leaf 0x3edcdb92eec915))
      (.leaf 0x23af446d0fd)) (.fork (.fork (.leaf 0x99ecbbb)
      (.leaf 0x4f4ce853a08db93184b03270c99f2194138)) (.leaf 0x8e9a25283f9faa343c916))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3514d41) (.leaf 0x292ba4869159f5e680351c914)) (.fork
      (.leaf 0x112f3a0cdc9) (.leaf 0x252f))) (.fork (.fork (.leaf 0x10f3292c9cd)
      (.leaf 0x4ef90fe3f34fb73a10ddc3768dd93718bb32cbcb0d28d89dc2730915)) (.leaf 0x8415fb1)))
      (.fork (.fork (.fork (.leaf 0x12530444087) (.leaf 0x10d93ea0e4738c8dc63710b342c34a37))
      (.leaf 0xa454fcf)) (.fork (.fork (.leaf 0x1fb92f4cb8f) (.leaf 0x44191044409100))
      (.leaf 0x4e0122c4360f84)))) (.fork (.fork (.fork (.fork (.leaf 0x747dd1d)
      (.leaf 0x4f593d44f493d0)) (.leaf 0x99bce85)) (.fork (.fork (.leaf 0x2d5cb07)
      (.leaf 0x9998fd03f38fc43f00fbb3ec0fac36f8d0f2f20b072c08a8a)) (.leaf 0x895e253))) (.fork
      (.fork (.fork (.leaf 0x499c91f) (.leaf
      (words [0xa92694920247c915, 0xc9e0274c9ca27209, 0xf24bbe2eb4b212c1, 0xc3464d123438bd12,
      0xdd7373cdc5351cd1, 0x6cf863a2ce3e38d0, 0x4360fba3ee4fb63e, 0x7e49f125e43d90e4,
      0x93bc4ee93ae4e312, 0x4923ba7e693cc4ef, 0xe9eea68099fe52b9, 0x29209f467b])))
      (.leaf 0x23b549e524b)) (.fork (.fork (.leaf 0x6e4ccc3)
      (.leaf 0x8ed23a689a20f67ee1f9a3ed8e52391ce3238c0d243448d083418c5b2ee8865))
      (.leaf 0xa4427bc99a25143a0ca84))))))

/-- A part of `db6_6`. -/
def db6_6_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927)
      (.leaf 0xa4a291ea450fcb2f4892a)) (.fork (.leaf 0x8f14d33) (.leaf
      (words [0xd024a89282480916, 0xd112f18bc427509, 0x73cdc33498d24347, 0x23f10fc0391ce3b3,
      0x143449110644110e, 0xa93c049692584951, 0x892a11483d9fb47e, 0xbe8ec23ae8e9a39c, 0x27]))))
      (.fork (.fork (.leaf 0x8eb491d) (.leaf 0xe8e3a30e8a)) (.leaf 0x21014edd38f))) (.fork (.fork
      (.fork (.leaf 0x8e7e39d) (.leaf 0x59740a5)) (.leaf 0x692cfaf)) (.fork (.fork
      (.leaf 0x12552ec4b25) (.leaf 0xfb03eb8d253428d082c0ca49)) (.leaf 0x27d78f5e3b3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f44fcf) (.leaf 0x842526d48e1236)) (.leaf 0x647ce83)) (.fork
      (.fork (.leaf 0x5e7ca57) (.leaf 0x842a10884020fe7ed1fb27ea9fa84390e3a2f20bbe2e58b8f2cd0a3e))
      (.leaf 0x7ee5fb7))) (.fork (.fork (.fork (.leaf 0x1d2905140d7) (.leaf 0x144))
      (.leaf 0x2249441d0f1)) (.fork (.fork (.leaf 0x23b52f4cbad) (.leaf
      (words [0x72c0c9c326a099f, 0xcdbf342cb8a2c68b, 0x929a404e9113c436, 0xb7931e4678f1a506,
      0x23d68f3239]))) (.leaf 0xbac2e88b982e38b03))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb9) (.leaf 0x94625169448bb1243090a)) (.fork (.leaf 0x10e938fcdc7)
      (.leaf 0xa3b))) (.fork (.fork (.leaf 0xf8f28fc9bd)
      (.leaf 0xfa83e10e3c38c8dd93718c5b2eb4b342c34a37)) (.leaf 0x23bd69b5a49))) (.fork (.fork
      (.fork (.leaf 0x109b02bc07b) (.leaf 0x22568930e49)) (.leaf 0x9494fb1)) (.fork (.fork
      (.leaf 0x2ea4b8b) (.leaf
      (words [0xa82e80a922a20a4c, 0x4e83391cd2f2ea8b, 0xf29fc43f04fa53a3, 0x8895a24c89222467,
      0x3c28e7e27489b225, 0x527d699b25228f2e, 0xa4ae91ea4]))) (.leaf 0x9f3e7bd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13ea4fa13e64f913e2) (.leaf 0xe163850e12)) (.leaf 0x8ed4e55)) (.fork
      (.fork (.leaf 0xcad2d74b03) (.leaf 0x99023c07b)) (.leaf 0x8e8e24f))) (.fork (.fork (.fork
      (.leaf 0x3f4492b) (.leaf
      (words [0xdb243013b023c07d, 0xcbb22c34a992a109, 0x488d0e3428bc72ed, 0xb3a0cdda36f8d473,
      0xe43f28fc43ed8e8, 0x291099a13d143b9]))) (.leaf 0x20f3496d23d)) (.fork (.fork
      (.leaf 0x4f1cd23) (.leaf 0x8ef23ba3f30bd52eb4b03)) (.leaf 0x1fb87eb9fa47e68e35)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9d) (.leaf 0xb99)) (.fork
      (.leaf 0x290f34ccd25) (.leaf 0x13a1))) (.fork (.fork (.leaf 0x28449a5)
      (.leaf 0xb352bf49e027789a9)) (.leaf 0x25194f553ad))) (.fork (.fork (.fork (.leaf 0xa44e911)
      (.leaf 0xcd832e8afd)) (.leaf 0x21033f0cf8f)) (.fork (.fork (.leaf 0x688cb8b)
      (.leaf 0x3358cb83168b0626a085e)) (.leaf 0x949e519)))) (.fork (.fork (.fork (.fork
      (.leaf 0x125a49612564951252) (.leaf 0x20fb83cdfa944090fc4390d0e2efcb9f2e5cb21))
      (.leaf 0x1fcb3a0ce37)) (.fork (.fork (.leaf 0x895ca49) (.leaf 0x36e4d412c0c9a92194138))
      (.leaf 0x8f6e133))) (.fork (.fork (.fork (.leaf 0x291104e412f) (.leaf 0x291c3a3cd23))
      (.leaf 0x447510b)) (.fork (.fork (.leaf 0x3924c61) (.leaf
      (words [0x922a20a4c267c13b, 0xb9c2e3cb352c1ca, 0x4d8d1c3428ba92e8, 0x33914e3d3764dbf3,
      0xfaf3e44f8a3a0ce5, 0x927c48d914343dc, 0x84821187ee1f9a4e, 0x288f1a3c389da132, 0x9f525])))
      (.leaf 0x23ce89ea1267f48d39))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38dce35)
      (.leaf 0x3ea4e502ea09c3)) (.leaf 0x12913a54dcd)) (.fork (.fork (.leaf 0x122d28d49d1)
      (.leaf 0x3e94e3638d0dc63710dbf)) (.leaf 0x8e6df9f))) (.fork (.fork (.fork (.leaf 0x28c099)
      (.leaf 0x225738ccb03)) (.leaf 0x4ebd107)) (.fork (.fork (.leaf 0x21152f54b95)
      (.leaf 0x109a42409cb)) (.leaf 0x4f0926e4468fc6347891f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1fd47f49fd07f39fcc) (.leaf 0x842a1088412102)) (.leaf 0xa4a4e99)) (.fork (.fork
      (.leaf 0x3f3cbd3) (.leaf 0x8ef610f69c1a6e68c4bad)) (.leaf 0x291589ce267))) (.fork (.fork
      (.fork (.leaf 0x229c893) (.leaf
      (words [0x72bf4916244890f, 0xcbb22eb4b9e2e30b, 0x910d11341cbd22ee, 0x67e80fb93e60e993,
      0x1047f49fd07ea9fa, 0xe22868a1226a891a, 0x268299]))) (.leaf 0x27d74a4d26f)) (.fork (.fork
      (.leaf 0x7ee4d25) (.leaf
      (words [0xa92930a38247c916, 0xcd1c3448d063410b, 0x914e3638c8dcf36f, 0x8493511843b0fb23,
      0xf9e7e693b64e1d27, 0x9a2547ef9fb87ea9, 0x226889]))) (.leaf 0x3a60e8e3a10db9))))))

/-- A part of `db6_6`. -/
def db6_6_20 : Bank ℕ :=
  .fork db6_6_18 db6_6_19

/-- A part of `db6_6`. -/
def db6_6_21 : Bank ℕ :=
  .fork db6_6_17 db6_6_20

/-- A part of `db6_6`. -/
def db6_6_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x212c848a1183e44b92))
      (.fork (.leaf 0x8474d31) (.leaf 0x2265892d78f))) (.fork (.fork (.leaf 0x78dc8d9)
      (.leaf 0x3940bac2ea0a54)) (.leaf 0x4e85383))) (.fork (.fork (.fork (.leaf 0x847e11d)
      (.leaf 0x439407d)) (.leaf 0x444cfc5)) (.fork (.fork (.leaf 0x10fd2eb4b1d)
      (.leaf 0xfa436fcbad2e289a5)) (.leaf 0x25238f4639d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a3ce8d) (.leaf 0xa4ae9218ed1fbf3e28e50316cba92c34a42)) (.leaf 0x4ec4dd7)) (.fork
      (.fork (.leaf 0x138d29049dd) (.leaf 0x38d8bac2c34a54)) (.leaf 0x7ecdf9f))) (.fork (.fork
      (.fork (.leaf 0x17d905140af) (.leaf
      (words [0x34270c9a52480840, 0x4b9c2958a5228e0a, 0xa0ce3d3464bc92e8, 0xe8405fb43eb4f983,
      0x3b089da25684c210, 0x467c89f1a7c499a2, 0xa4529109f]))) (.leaf 0x1fab44450dd)) (.fork (.fork
      (.leaf 0x22572f24b9d) (.leaf
      (words [0xf3184ba0247c915, 0x4fc43ee8f9b373cd, 0x9e125a490113243a, 0x48961faa4f013b64,
      0x9f2e66f8e9a28]))) (.leaf 0x63e17a459414fc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e60b962e50b92) (.leaf 0x11b)) (.fork (.leaf 0x3774dbf) (.leaf 0xd2f))) (.fork
      (.fork (.leaf 0xcd528c49af) (.leaf 0x9eea6663a38e863714dbe277899e24b49282428139))
      (.leaf 0x27bd4f453bd))) (.fork (.fork (.fork (.leaf 0x2a2c13b) (.leaf 0x23a889521007eb0d0f))
      (.leaf 0x89d4f99)) (.fork (.fork (.leaf 0x6e1cb97) (.leaf 0x10ef)) (.leaf 0x9f5e67b))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e0d381)
      (.leaf 0x225384010da3e18e4538ccdd23720dbf343cbbf2cd09e0)) (.leaf 0x21213a34e3b)) (.fork
      (.fork (.leaf 0x23d72a7ca59) (.leaf 0xb02211c099023c07b)) (.leaf 0x266984660fb))) (.fork
      (.fork (.fork (.leaf 0xb89) (.leaf
      (words [0x22a28a8826f0916, 0x4bd22ef8bb02c84b, 0xa30db934e0d29344, 0xa3f00fb93ed8e983,
      0x676949251e3f38fc, 0x9a924a48a7c099e2, 0xa4]))) (.leaf 0x291b44d511d)) (.fork (.fork
      (.leaf 0x4344cd5) (.leaf
      (words [0x922a20a4c267c13b, 0x4ba02e70b352c1ca, 0x764dbf34d8d0a2ea, 0x13a0ce533914e3d3,
      0x14343dcfaf3ea4f9, 0x821187e6927c48d9, 0x8f1a3c389da13284, 0x9f52528])))
      (.leaf 0xfce3f10fba3ec0db9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2848a102838a0c) (.leaf 0xe2c3360a3023700df)) (.fork (.leaf 0x252f351cd07)
      (.leaf 0xfb836f89de27289a9245885f))) (.fork (.fork (.leaf 0x999c913) (.leaf 0x1bde6f288c4))
      (.leaf 0x22534edd399))) (.fork (.fork (.fork (.leaf 0x8f6e3d9) (.leaf 0x8a0c14f))
      (.leaf 0x3e3cf85)) (.fork (.fork (.leaf 0x13a12eb4b35)
      (.leaf 0x3944d0a3418c5b2c1c9a9267807b)) (.leaf 0x99ee52d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43f50f7) (.leaf 0x1ccb)) (.leaf 0x1cd738ece1d)) (.fork (.fork (.leaf 0x1e872a6ca2d)
      (.leaf 0xe5138f8e342930a4226a40a5)) (.leaf 0x7f6dfc7))) (.fork (.fork (.fork
      (.leaf 0x2107049c0f5) (.leaf 0x27ba3edcdbe3490bbd2c08928)) (.leaf 0x23a744450fb)) (.fork
      (.fork (.leaf 0x2f14bbb) (.leaf 0x3f38fc43ee8fb03ea4e833770d2e3184b8f2c1cb0326f4138))
      (.leaf 0x8e6a24683c9f9e341490a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a4d27)
      (.leaf 0xa4ae921a45667f4958fb93a6cdcc351cd112c9cb0c2450087)) (.fork (.leaf 0x446cdc7)
      (.leaf 0x1396))) (.fork (.fork (.leaf 0x10df28dc9cd) (.leaf 0x3edcdd92ef4ba92c34a36245408f))
      (.leaf 0x83cdf9b))) (.fork (.fork (.fork (.leaf 0x23c085) (.leaf 0x3eb8d062ec890a))
      (.leaf 0x9f14fc1)) (.fork (.fork (.leaf 0x1fb92f4cb8b) (.leaf 0x4f9414d))
      (.leaf 0x2cb8b242c68afc)))) (.fork (.fork (.fork (.fork (.leaf 0x1b886e19b846e09b80)
      (.leaf 0x4a3128a4a21286)) (.leaf 0x949ce97)) (.fork (.fork (.leaf 0xdc72c7cb0d)
      (.leaf 0x1799)) (.leaf 0x252389ee249))) (.fork (.fork (.fork (.leaf 0x122b) (.leaf
      (words [0xd127349a92694920, 0xcb8f2c84b072c089, 0x438c612f44bc92ed, 0x23e90f86373cd193,
      0xe44360fc33ee4fb, 0xd3a649b50f643b9, 0x8e59fbe4f]))) (.leaf 0x2397496524d)) (.fork (.fork
      (.leaf 0x1a713494cbb) (.leaf
      (words [0x326a099f247c13b, 0x8d06316cbba2e28b, 0x8f4d393488d12342, 0xc3e1ce8b3a0ce533,
      0x1224418fb63ec8fa, 0xa13b64e5d2764491, 0x89621147f19faa7e, 0x169a0a3ae899a25c, 0xa47a9])))
      (.leaf 0x8eea3b08e9a39c3944a56))))))

/-- A part of `db6_6`. -/
def db6_6_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913)
      (.leaf 0x9f527ca9f00fc12f20920)) (.fork (.leaf 0x8ec4d1f) (.leaf 0x3ebcdbf2ef8b07))) (.fork
      (.fork (.leaf 0x8994929) (.leaf 0xa4927d099f25283a58a9f)) (.leaf 0x4e95391))) (.fork (.fork
      (.fork (.leaf 0x89ee277) (.leaf 0x4f1c08f)) (.leaf 0x4eecfc1)) (.fork (.fork
      (.leaf 0x12372e4cb25) (.leaf 0x3eb8e33348cb8a2c1c07b)) (.leaf 0x27c38f163b1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3f14fc1) (.leaf 0x123648b8f843914e372e3cb0d28dc087))
      (.leaf 0x5a4ce9b)) (.fork (.fork (.leaf 0x54dca9f) (.leaf 0xdbe2c34b032194847))
      (.leaf 0x26777f4dfab))) (.fork (.fork (.fork (.leaf 0x1ccb03a40d7) (.leaf 0x944ce84))
      (.leaf 0x210944650e7)) (.fork (.fork (.leaf 0x23b32f24bab) (.leaf 0x3940c5a2c0c9a9))
      (.leaf 0xa542928a4028d89a9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3180c5a)
      (.leaf 0x9f5e7ca9f023d63f0ce983a18d322f10921)) (.fork (.leaf 0x10d938c4dc3) (.leaf 0xa53)))
      (.fork (.fork (.leaf 0x3a64a9f) (.leaf 0xe843a08b07)) (.leaf 0x791da4b))) (.fork (.fork
      (.fork (.leaf 0x3e7c0ff) (.leaf 0x2114842a10083d8e3b)) (.leaf 0x3f0cfaf)) (.fork (.fork
      (.leaf 0x795cbbf) (.leaf 0x3940d0b3184b8a28d89a9)) (.leaf 0xa4a67cf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f2d3c7) (.leaf 0xbac2ea8ba8)) (.leaf 0x8e9ce55)) (.fork (.fork
      (.leaf 0x2a6ca87) (.leaf 0x4e40f8a3e20ba92e28b072784099023c07b)) (.leaf 0x292384c6111)))
      (.fork (.fork (.fork (.leaf 0x3a5485f)
      (.leaf 0x27d69f527bd4f453c24ee927e3f10dd836f8d472c349d0)) (.leaf 0x1fbd49d522f)) (.fork
      (.fork (.leaf 0x4e9cd0b) (.leaf 0xe833948e502c0c9c3267c13b))
      (.leaf 0x7999e5c7949e4838a4a2a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a44a8f) (.leaf 0xba3)) (.fork (.leaf 0x27c734dcd19) (.leaf 0x9a4))) (.fork (.fork
      (.leaf 0xb25274499f)
      (.leaf 0xa495a4a4f10e9a3a60e8638a8e0c36e4d33342cafd2a78a86270c92c24a090b))
      (.leaf 0x23c54f553a5))) (.fork (.fork (.fork (.leaf 0x27d69f527d29f427ce)
      (.leaf 0x4ee12644440913)) (.leaf 0x3e64f8f)) (.fork (.fork (.leaf 0x2d74b3f)
      (.leaf 0xb07269407b)) (.leaf 0xa4ae527)))) (.fork (.fork (.fork (.fork
      (.leaf 0x123c48e923848d9234) (.leaf 0x48e0e372e3cb8a2c089a5)) (.leaf 0x7ee4e31)) (.fork
      (.fork (.leaf 0x21192a14a3f) (.leaf 0x3f10e8536e4b032a7c9e02194138)) (.leaf 0x8ed610f)))
      (.fork (.fork (.fork (.leaf 0x267f053c11d) (.leaf 0x4a4527e3730a99)) (.leaf 0x252344e5105))
      (.fork (.fork (.leaf 0x3234c5b) (.leaf 0x3940e323764ba82950a4828e0a3628d09a9))
      (.leaf 0x23c089b21187f10d2f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38b4e29)
      (.leaf 0x292ba4869158f5ce9b)) (.leaf 0x4974dcf)) (.fork (.fork (.leaf 0x11332a3c9c7)
      (.leaf 0x8eea3b48ec239c8e58fa43940e3638d0dbf2ec8b0d2954864)) (.leaf 0x89cdfcb))) (.fork
      (.fork (.fork (.leaf 0x13bf049c091) (.leaf 0x139e3e88e4f3770dda3734dc6)) (.leaf 0x4e350e5))
      (.fork (.fork (.leaf 0x21032f24b93) (.leaf 0x10e843990e2)) (.leaf 0x4ed92624438fba3448915))))
      (.fork (.fork (.fork (.fork (.leaf 0x7ed5fb3) (.leaf 0x7eb1faa7ea1fa6)) (.leaf 0xa454e85))
      (.fork (.fork (.leaf 0x3e74ba1) (.leaf
      (words [0x962e4cb8c2c1cb02, 0xd253460bba2ea4b, 0xf10fc03a58dd7350, 0x683d127e493513c3,
      0x3db8ec239c8e5a25, 0x9f2a7c09efa]))) (.leaf 0x27cb89f625d))) (.fork (.fork (.fork
      (.leaf 0x4f0c921) (.leaf 0xa48d22f43bcf8a38c8d222e28b022a449e0249c13b))
      (.leaf 0x26774a2d263)) (.fork (.fork (.leaf 0x7e84d09) (.leaf 0xe833948e502c0c13b))
      (.leaf 0x2a68a902a189bd))))))

/-- A part of `db6_6`. -/
def db6_6_24 : Bank ℕ :=
  .fork db6_6_22 db6_6_23

/-- A part of `db6_6`. -/
def db6_6_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a88a822988a4)
      (.leaf 0x94aa5209458fad2ec890a)) (.fork (.leaf 0x899cd29)
      (.leaf 0x23ad895cfc13ea0fa6346891f))) (.fork (.fork (.leaf 0x1fcd) (.leaf
      (words [0xd29089c9248091f, 0xce543734dc536f8b, 0x390fc43e48e8d3a0, 0x4a5929344a90ee4,
      0x3e04f013a74e7938, 0x623d28449fdc7f59, 0xa4525188f]))) (.leaf 0x1fb54f05387))) (.fork (.fork
      (.fork (.leaf 0x895624f) (.leaf 0x4a24145)) (.leaf 0x49d4fcd)) (.fork (.fork
      (.leaf 0x11132f14b21) (.leaf 0x27d4849e118845a1093f04920)) (.leaf 0x266f8f163a7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3e94fa3) (.leaf 0x493522d3e2ce4738fce312ca8b0d28dc9d1))
      (.leaf 0x13db3a2cdd7)) (.fork (.fork (.leaf 0x4f0c9e1)
      (.leaf 0x4508e862c80a9e2a289cd270c139)) (.leaf 0x25237f55fa1))) (.fork (.fork (.fork
      (.leaf 0x1a5504740c1) (.leaf
      (words [0xbc267892a24a0920, 0x4bc42ed8b0229549, 0x6e4d243428d04318, 0x63a18e843a0ce553,
      0xfba3ec8fa33e2ce9, 0x1fb83f38fcc3f00, 0x99c266a8f5a3bd7f, 0x267a]))) (.leaf 0x1fc744ad0db))
      (.fork (.fork (.leaf 0x23972ec4ba9) (.leaf 0x25223940dbf342cc612c1cb0326a49a4))
      (.leaf 0x13744da93604d58b33))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2edcbb5)
      (.leaf 0x23da8f58d47)) (.fork (.leaf 0x3f3cdbf) (.leaf 0xdcc))) (.fork (.fork
      (.leaf 0x371c9cd) (.leaf 0x27cf2a70a9a)) (.leaf 0x4f9d3d3))) (.fork (.fork (.fork
      (.leaf 0x345411d) (.leaf 0x3f40fb236fc9c2)) (.leaf 0x23b53f44fa3)) (.fork (.fork
      (.leaf 0x73f4bbd) (.leaf 0x1339)) (.leaf 0x9a0e667)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ae4eb13aa4ea13a6) (.leaf 0x1261)) (.leaf 0x899ce49)) (.fork (.fork
      (.leaf 0x99fca9b) (.leaf 0x13c24ee8fce3f10fc03ee8fb03e14e333724b352c6cb0726f407b))
      (.leaf 0x27c1847e109))) (.fork (.fork (.fork (.leaf 0x371c865) (.leaf 0x3ea4bad2c349c3))
      (.leaf 0x193b4a5d1fd)) (.fork (.fork (.leaf 0x44d4d39)
      (.leaf 0x3e2ce833948e50393ce4738d0e3238c0d2f3420bce2efcb03270c9a4))
      (.leaf 0x49e126e499125a373c9d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2934a49) (.leaf 0x3a28d362a38145)) (.fork (.leaf 0x267734ecd13) (.leaf 0x9e1)))
      (.fork (.fork (.leaf 0xa43c927) (.leaf
      (words [0x2270c9a82194847, 0x8dc536e4d322ee8b, 0xec0fb63a38e2a376, 0xa99ea67094493b24,
      0xa43a7b]))) (.leaf 0x23974eb53a1))) (.fork (.fork (.fork (.leaf 0x267899da67499ca670)
      (.leaf 0x9f3c14d)) (.leaf 0x1fb33f0cf87)) (.fork (.fork (.leaf 0x13c12f24b33)
      (.leaf 0x1f9a3eb8e502c1c07b)) (.leaf 0x9f5e527)))) (.fork (.fork (.fork (.fork
      (.leaf 0x11244489120447911c) (.leaf 0xa1d)) (.leaf 0x38ece31)) (.fork (.fork
      (.leaf 0x1fc72a2ca3b) (.leaf 0x3708dbf316c9a9211c099023c07b)) (.leaf 0x89c6117))) (.fork
      (.fork (.fork (.leaf 0x23c104e4107)
      (.leaf 0x1d326f793b34de935c43490b442b8dd93744db9350cd1132e0b0d2bf4a9b))
      (.leaf 0x23b544850fd)) (.fork (.fork (.leaf 0x9f14bc9) (.leaf 0xe503168b03))
      (.leaf 0x8eb22588411fb0346491c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x371cdc5)
      (.leaf 0x292ba4869159f5e6803940d47)) (.fork (.leaf 0x375cdcd) (.leaf 0x290e))) (.fork (.fork
      (.leaf 0x43fc9cd) (.leaf
      (words [0x202c349e126bc07b, 0x8c5b2eccb302c90b, 0xf34e863764dbf351, 0x24f4125844111023,
      0x252f945d3d]))) (.leaf 0x8925f9b))) (.fork (.fork (.fork (.leaf 0x1339029408f)
      (.leaf 0x842511943910e2)) (.leaf 0xa48cfcb)) (.fork (.fork (.leaf 0x7f5cb8f)
      (.leaf 0x122c4360f84)) (.leaf 0x4e6924643c8f9e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e627981e5e7971e5a) (.leaf 0x6999a646989a60)) (.leaf 0x9a04e9b)) (.fork (.fork
      (.leaf 0xe3f2e5cb0d) (.leaf
      (words [0x22a28a40277407b, 0x4ba12e4cb262c1cb, 0x8f4dbe3488d042ea, 0x43f00fbb3ea4e963,
      0x3a68e723968958fc, 0x8eea3b48ec2]))) (.leaf 0x266d89ce253))) (.fork (.fork (.fork
      (.leaf 0x4dac8cd) (.leaf 0x13964e30f863a68e863738db92ea0b212774864)) (.leaf 0x251749fd257))
      (.fork (.fork (.leaf 0x1e4b341ccd5) (.leaf 0xdbf2e2cb0d)) (.leaf 0xa4827cc99e25243a2ca94))))))

/-- A part of `db6_6`. -/
def db6_6_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9a9) (.leaf 0x2190846)) (.fork
      (.leaf 0x8f64d47) (.leaf 0x3a0cdbf2c1cb03269013b))) (.fork (.fork (.leaf 0x247c90b)
      (.leaf 0x54b4099)) (.leaf 0x210b4f0538f))) (.fork (.fork (.fork (.leaf 0x23b28ec23ae8eb23aa)
      (.leaf 0x63e40b7)) (.leaf 0x6ea4fb7)) (.fork (.fork (.leaf 0x12752f44b27)
      (.leaf 0x1fb17ea9fa83f04fb93e20f86)) (.leaf 0x29218f363bd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x434d0d1) (.leaf 0xde)) (.leaf 0x692ce0f)) (.fork (.fork (.leaf 0x64cca9f)
      (.leaf 0x38c8dcd36fcc5b27449a9211c099023c07b)) (.leaf 0x27d77f7dfb3))) (.fork (.fork (.fork
      (.leaf 0x1e5b049c0df) (.leaf 0x1d29)) (.leaf 0x226544850ef)) (.fork (.fork (.leaf 0x8f6cbad)
      (.leaf 0x25198f1a3c48925fca7f20d2f)) (.leaf 0x3e90f9a3e40f86))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3424d07) (.leaf 0xd293464d083418c5b)) (.fork (.leaf 0x10fd3954dc5)
      (.leaf 0xa4b))) (.fork (.fork (.leaf 0x3f2c9bd) (.leaf 0xf8b38d8dbf2c34a37))
      (.leaf 0x6e2db81))) (.fork (.fork (.fork (.leaf 0x10e503d407d) (.leaf 0x8a1a27c89c8f9b))
      (.leaf 0x999cfb9)) (.fork (.fork (.leaf 0x1fa32ed4b8d)
      (.leaf 0x1fd27f41fc544f10d92c68a9228ec9c7)) (.leaf 0xa48690f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16925a4168e5a3168a) (.leaf 0x42d90b442c90ae)) (.leaf 0x23d33a54e51)) (.fork (.fork
      (.leaf 0xd072edcb03) (.leaf 0x152d)) (.leaf 0x8f0626d))) (.fork (.fork (.fork
      (.leaf 0x43fc909) (.leaf
      (words [0x1d2c349c9243090a, 0xce8336f8d472edcb, 0x3b90e43ec0f8b3a2, 0xc4e792934a191044,
      0x25234f553a]))) (.leaf 0x21274a2d23b)) (.fork (.fork (.leaf 0x17d734dcca1)
      (.leaf 0x3a0ce502c0c9c3267c13b)) (.leaf 0x845210a84020f638f4a44)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c84b1d) (.leaf 0x268299e266e3ee811d)) (.fork
      (.leaf 0x2923351cd23) (.leaf 0x251b))) (.fork (.fork (.leaf 0xba929649a5)
      (.leaf 0x27ce9ee8fd036f892c24a0915)) (.leaf 0x4efd3b1))) (.fork (.fork (.fork
      (.leaf 0xa4ae925) (.leaf 0x7951a583ee0bbb)) (.leaf 0x8484f91)) (.fork (.fork
      (.leaf 0x692cbb1) (.leaf 0xd0e3358cb83184bbd2ee8915)) (.leaf 0x9eee667)))) (.fork (.fork
      (.fork (.fork (.leaf 0x49b5269) (.leaf 0x20fe38e8d0e2efcb97)) (.leaf 0x3914e3b)) (.fork
      (.fork (.leaf 0x22852a7ca4d) (.leaf
      (words [0x2a24989202470916, 0xcb022a28a4c28f89, 0x460bb42ea8ba12e3, 0x538f4e333494d1c3,
      0xfc43f00fb93a0ce4, 0xc13c0490112a43b4, 0x892211484120f683, 0xba8ec23ac89da24e,
      0x29169f52680946a3]))) (.leaf 0x251984760f5))) (.fork (.fork (.fork (.leaf 0x267c841)
      (.leaf 0x3e2cb8a2c349c3)) (.leaf 0x2681450d10f)) (.fork (.fork (.leaf 0xe8734bcc61) (.leaf
      (words [0x3824a89202458915, 0xd112f18bc42908a, 0x8f4e33370cd36349, 0x33f00fba3a2ce453,
      0x124441910443b0fc, 0x13974e1d22e450d, 0x8e5e2688481fb44f, 0xbe99de3ce8ec23a6, 0xa4827])))
      (.leaf 0x9282478914242885f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3924e47)
      (.leaf 0x23b2897a10a7ed8d1c)) (.leaf 0x138338ccdd9)) (.fork (.fork (.leaf 0x499c9d1)
      (.leaf 0xe363718dc436fcb0d29509af)) (.leaf 0x8ed5fbf))) (.fork (.fork (.fork
      (.leaf 0x1537053c099) (.leaf 0x4f113b04e98ddb27789dc)) (.leaf 0x427d08b)) (.fork (.fork
      (.leaf 0x8484b97) (.leaf 0x5e91650)) (.leaf 0x4f5928244b8d32)))) (.fork (.fork (.fork (.fork
      (.leaf 0x83de0f1) (.leaf 0x89a22668992262)) (.leaf 0x10b1)) (.fork (.fork (.leaf 0x42bcb21)
      (.leaf 0x27c44e813803a0cdcf3714db93518ba92c98a9e277407b)) (.leaf 0x8ec6397))) (.fork (.fork
      (.fork (.leaf 0x1a4f243c8bf) (.leaf 0x10f63e88f87)) (.leaf 0x4a1d27d)) (.fork (.fork
      (.leaf 0x7f74d47) (.leaf 0xe833940b8a2c0c13b)) (.leaf 0x4f913da4f40b2e))))))

/-- A part of `db6_6`. -/
def db6_6_27 : Bank ℕ :=
  .fork db6_6_25 db6_6_26

/-- A part of `db6_6`. -/
def db6_6_28 : Bank ℕ :=
  .fork db6_6_24 db6_6_27

/-- A part of `db6_6`. -/
def db6_6_29 : Bank ℕ :=
  .fork db6_6_21 db6_6_28

/-- A part of `db6_6`. -/
def db6_6_30 : Bank ℕ :=
  .fork db6_6_14 db6_6_29

/-- A part of `db6_6`. -/
def db6_6_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x7a11e7a79c08d6)) (.fork
      (.leaf 0x83fcd13) (.leaf 0xe50))) (.fork (.fork (.leaf 0x6a048bb)
      (.leaf 0xf863950c612e3cb8a2c089a5)) (.leaf 0x1a594ed535b))) (.fork (.fork (.fork
      (.leaf 0x8426105) (.leaf 0x8eca3b08eba3ac)) (.leaf 0x43b4f99)) (.fork (.fork
      (.leaf 0x10db2e3cb21) (.leaf 0xdbe2c1c07b)) (.leaf 0x8ee639b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3954e51) (.leaf 0x3924a4a)) (.leaf 0x139138f4ddd)) (.fork (.fork
      (.leaf 0x12912a649d1) (.leaf 0x4f113a63770dd62cd4b0d)) (.leaf 0x8f0dfc7))) (.fork (.fork
      (.fork (.leaf 0x1667049c0a5) (.leaf 0x8e91fa83448914)) (.leaf 0x438d0d9)) (.fork (.fork
      (.leaf 0x22492edcba1) (.leaf 0x37649df)) (.leaf 0x4fa92964508d46))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2cf8b3c2ce8b38) (.leaf 0x210d)) (.fork (.leaf 0x2923350cd29)
      (.leaf 0xdd1))) (.fork (.fork (.leaf 0x2a7c9a5) (.leaf
      (words [0xc324b0928242c864, 0xcd0b2f38b022a189, 0x8a8e203830db934c, 0x83f38fcb3f10e9a3,
      0x67099993c4447510, 0xa48a7ce99ea]))) (.leaf 0x4f2d3b1))) (.fork (.fork (.fork
      (.leaf 0x23240cd) (.leaf 0x3950e363184864)) (.leaf 0x22573f0cf99)) (.fork (.fork
      (.leaf 0x696cbbf) (.leaf 0xe3e26a407b)) (.leaf 0x9f16677)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12824a0127e49f127a) (.leaf 0x85)) (.leaf 0x83fce3f)) (.fork (.fork (.leaf 0x8ebca55)
      (.leaf 0x21023494bc62f10bba2ec0b9d2e5cb072678926)) (.leaf 0x252f84c60f5))) (.fork (.fork
      (.fork (.leaf 0xa0f22fc847) (.leaf
      (words [0x56276c9d327309ca, 0xcd402f54b0d2a64a, 0xe70f923a3cdbe351, 0xe4e0127e43b90e43,
      0x9158ed1fb84f9139, 0x2]))) (.leaf 0x27c344b5119)) (.fork (.fork (.leaf 0xe9b350cc61)
      (.leaf 0x99b6118845a0ff)) (.leaf 0x2f50bca2f00bb62c1c9a4)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27349c9) (.leaf 0x3720b20273007b)) (.fork (.leaf 0x251734bcd07)
      (.leaf 0x3a0cdbf2c0c13b))) (.fork (.fork (.leaf 0x944c90f) (.leaf 0x79f1a80))
      (.leaf 0x211f4f5d38d))) (.fork (.fork (.fork (.leaf 0x23c68f123c28f023be) (.leaf 0x747c13b))
      (.leaf 0x741cfc1)) (.fork (.fork (.leaf 0x13872e3cb31)
      (.leaf 0xa4a29227f7cfae3e60f8b3944d47342cc612eb4b8c2c1cafd26a49a5)) (.leaf 0x292b8f5e3bd))))
      (.fork (.fork (.fork (.fork (.leaf 0x10e843990e443890e0) (.leaf 0x1e49))
      (.leaf 0x1a773a0ce0b)) (.fork (.fork (.leaf 0x698ca0f) (.leaf 0x7ed4e4938c4a34))
      (.leaf 0x29177f1dfc1))) (.fork (.fork (.fork (.leaf 0x4240eb) (.leaf 0x1e7d4df137a34e007a))
      (.leaf 0x2283450d0f3)) (.fork (.fork (.leaf 0x944cbb3) (.leaf 0xd2f3184b0326bc13b))
      (.leaf 0x493124248e122e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x344cd11)
      (.leaf 0xa4866779478e9034f0d383464d13316ca8e)) (.fork (.leaf 0x4414dc9) (.leaf 0xa48)))
      (.fork (.fork (.leaf 0x421c9cd) (.leaf
      (words [0x4928dc9e02778920, 0xb0d2a48a8a2a1ca, 0xedcbb22ea4b962e3, 0xf3510d1c316cbd12,
      0xe473768dd03718db, 0x590f63f30f8a3a18, 0x894a1168429fb64e, 0x23a2]))) (.leaf 0x737dcd5)))
      (.fork (.fork (.fork (.leaf 0x110d047407d) (.leaf 0xdcc2c909d0)) (.leaf 0x99e4fbb)) (.fork
      (.fork (.leaf 0x1fa32eccb8f) (.leaf 0x44fc14f)) (.leaf 0xa48e915)))) (.fork (.fork (.fork
      (.fork (.leaf 0x193a64e193664d1932) (.leaf 0x44b912c44a9128)) (.leaf 0x23d73a6ce55)) (.fork
      (.fork (.leaf 0xd1d2f24b03) (.leaf 0x165d)) (.leaf 0x895e249))) (.fork (.fork (.fork
      (.leaf 0x443c917) (.leaf
      (words [0xc42ef8bb7249c08f, 0x8d473438bd22f44b, 0xf10fb63a2ce8336f, 0x84ec125c43b90e43,
      0xa44e66]))) (.leaf 0x2253498d245)) (.fork (.fork (.leaf 0x691ccbb)
      (.leaf 0xfc13eb0dbf2ef8b07)) (.leaf 0x898a258893a244391ca48))))))

/-- A part of `db6_6`. -/
def db6_6_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23708da23608d6)
      (.leaf 0x949a51c9448fb1)) (.fork (.leaf 0x8a14d47) (.leaf 0xfaf3a0cdbf2efcb03269013b)))
      (.fork (.fork (.leaf 0x8444929) (.leaf 0x2a78a8f2a289c3)) (.leaf 0x1fcb4f55385))) (.fork
      (.fork (.fork (.leaf 0x8996263) (.leaf 0x4e0408f)) (.leaf 0x4e34f91)) (.fork (.fork
      (.leaf 0x11252f54b1d) (.leaf 0x38ccd292e28b0726a407b)) (.leaf 0x26838f6e3a5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3eccfad) (.leaf 0x48b8f8b391ce37316cb962e3cb2a2c34a37))
      (.leaf 0x13e73a6cddd)) (.fork (.fork (.leaf 0x13e52a649db)
      (.leaf 0xdbf2958a5228e0a34270c9a5)) (.leaf 0x252f7f75fa1))) (.fork (.fork (.fork
      (.leaf 0x1b8503d40cd) (.leaf 0x99ecd323444b02)) (.leaf 0x43e50e5)) (.fork (.fork
      (.leaf 0x23972eccbad) (.leaf 0xdcf36e4d442cd4b0727749a9)) (.leaf 0x7951d006eb1a583ee0bbd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f1cbc5) (.leaf 0x27d49f2a7c03f0ce983a58b0d))
      (.fork (.leaf 0x3774dc9) (.leaf 0x13a5))) (.fork (.fork (.leaf 0x38d4a3b)
      (.leaf 0x27c536f8d322a7ca9226bc138)) (.leaf 0x224b594563b))) (.fork (.fork (.fork
      (.leaf 0x374c087) (.leaf 0x1a686928e0d)) (.leaf 0x23b93f44fa9)) (.fork (.fork
      (.leaf 0x78c4b97) (.leaf 0x83c8e5038f4dc5342cc612e28b3428d89a9)) (.leaf 0xa4567bb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4edd3b3) (.leaf 0x9162450912)) (.leaf 0x22813a54e45)) (.fork
      (.fork (.leaf 0x9f3ca99) (.leaf 0x2c1c9a5211c099023c07b)) (.leaf 0x27cd849e109))) (.fork
      (.fork (.fork (.leaf 0xe292374865) (.leaf
      (words [0x5628e09db243090a, 0xcbb22c74b0d2bf4a, 0x718dbe351cd0a2ed, 0x3e48e8f3768dd03,
      0x10c43b90e43f14fb, 0x7938049f91204459, 0x94b23ba7ef93ad4e, 0x2681]))) (.leaf 0x1f9b496d22f))
      (.fork (.fork (.leaf 0x4984d11) (.leaf
      (words [0x2f2a28a882908920, 0xfc13ee4e8338ecd, 0x44a0fe83d9fc87ed, 0x68972256894e1148,
      0x3d08f2a3a98e6a39, 0x5a9149f52682946a, 0xa4]))) (.leaf 0x4f213be4ed13aa37649dc)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x295ca55) (.leaf 0x23d27f58d45)) (.fork
      (.leaf 0x267f350cd11) (.leaf 0xe49))) (.fork (.fork (.leaf 0xa474929)
      (.leaf 0x7a193dc44f0e283350cb72c68a912a28a88271c8d8)) (.leaf 0x23a74edd3a5))) (.fork (.fork
      (.fork (.leaf 0x27c29f027be9ef27ba) (.leaf 0xa48c14f)) (.leaf 0x1fb93f2cf8b)) (.fork (.fork
      (.leaf 0x13c52f54b31) (.leaf 0x23b08eb93ac4ea124d4468fc03764d232f24b342cc099f24a0865))
      (.leaf 0xa46e51d)))) (.fork (.fork (.fork (.fork (.leaf 0x44e5135) (.leaf 0x1b85))
      (.leaf 0x7e84e35)) (.fork (.fork (.leaf 0x1fdb2a7ca3b)
      (.leaf 0x210e373cd0a3420b952c1c9d226a49a4)) (.leaf 0x8e6e0f3))) (.fork (.fork (.fork
      (.leaf 0x251504e4111) (.leaf 0x13b04420fb62ee8917)) (.leaf 0x445d103)) (.fork (.fork
      (.leaf 0xa464bcf) (.leaf 0x29229eea51a94625148e913d34eb13a64e14fcf3e2ce3336f8a3828d0916))
      (.leaf 0x8ec225c8421fb4346c920))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3770dda3760dd6) (.leaf 0x292ba4869159f5cd47)) (.leaf 0x122f38ccdcf)) (.fork (.fork
      (.leaf 0x444c9c7) (.leaf 0x8e963963f30dbf3448d08316cbb32e38b0d)) (.leaf 0x8955fad))) (.fork
      (.fork (.fork (.leaf 0x1377037c08f) (.leaf 0x20f138ccdc93474d07)) (.leaf 0x49050ed)) (.fork
      (.fork (.leaf 0x20f72edcb95) (.leaf 0x114244e112e)) (.leaf 0x4eb925a4418fb23428909)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7e8dfa1) (.leaf 0x7371cda7359cd4)) (.leaf 0x9f0ce85)) (.fork
      (.fork (.leaf 0x2efcb0d) (.leaf
      (words [0x8a28f89dd245407b, 0x4b932e3cb072c08a, 0x914e3d36f8d252ea, 0x3ee8fb13e2ce963,
      0xf9a4e2d24d3f10fc, 0xc23a68e723968959, 0x8eea3b48e]))) (.leaf 0x267789d6255))) (.fork (.fork
      (.fork (.leaf 0x4e9c909) (.leaf 0x99b626a894d3d24edd395)) (.leaf 0x252b4a4d257)) (.fork
      (.fork (.leaf 0x1e653494cd7) (.leaf
      (words [0x842920a362678928, 0x8bb72e7cb072a70a, 0x498d12316cbce2ee, 0x33948e3e34d8d2f3,
      0x13c43b0fc13ed8e8, 0xd93974a4d27c48b5, 0x89321188409faa4e, 0xb08ea23a68e5a258,
      0x27d29efa66a8f123, 0xa44]))) (.leaf 0xa4927d099f25283a54a98))))))

/-- A part of `db6_6`. -/
def db6_6_33 : Bank ℕ :=
  .fork db6_6_31 db6_6_32

/-- A part of `db6_6`. -/
def db6_6_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x228089da26c3e6cb9c))
      (.fork (.leaf 0x8924d0b) (.leaf 0xe8336fcc612efcb0326a413b))) (.fork (.fork
      (.leaf 0x1e5d24748d7) (.leaf 0x266a3a38e8c36e4d462eecb02)) (.leaf 0x1fa34eb5385))) (.fork
      (.fork (.fork (.leaf 0x84c612d) (.leaf 0x443407d)) (.leaf 0x48bcf87)) (.fork (.fork
      (.leaf 0x11052ed4b21) (.leaf 0x8eca2568930fae3940e4e342cc5b2c0c865)) (.leaf 0x25278f5e39d))))
      (.fork (.fork (.fork (.fork (.leaf 0x3e28f883e18f84) (.leaf 0x7ef4fa82ea4b0d2c0c9bd))
      (.leaf 0x4f04ddd)) (.fork (.fork (.leaf 0x13a129549dd) (.leaf
      (words [0x884218d412c6c0a5, 0x9098425909042310, 0x2990a442890a0426, 0xc54e1536450d0aa4,
      0x7de5a496905a2953, 0xe193464c97e65f91, 0x64]))) (.leaf 0x7ee5fa1))) (.fork (.fork (.fork
      (.leaf 0x192905140b7) (.leaf
      (words [0x8a2a20a552694908, 0xba02e50b072bf4a, 0x41cbd22ef8bb22ec, 0x63e60e8338f4e3a3,
      0xfa03ee8fad3ea0fa, 0xaa24e89320f683c9, 0x8f323b38e7228489, 0x28946a516944a3d6,
      0x29169a025]))) (.leaf 0x1fb3446d0df)) (.fork (.fork (.leaf 0x22652f44b9f) (.leaf
      (words [0xaa2a48a88248090c, 0xcd3934bcd1b2ed0b, 0xebcfa53a60e8e3a0, 0x27f29fc47ed0fc13,
      0x25889322488919fd, 0x8a3d88f3a39f89b2, 0xa47a9149f5a66c94]))) (.leaf 0x23708d223208be)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e84b9d) (.leaf 0x919)) (.fork
      (.leaf 0xf8f38ecdb9) (.leaf 0x1383))) (.fork (.fork (.leaf 0x34149a9)
      (.leaf 0xdbe34dcd322a7ca9126bc99f211c138)) (.leaf 0x27d34fad3c3))) (.fork (.fork (.fork
      (.leaf 0x2d240a5) (.leaf 0x8eb9fb2346c91e)) (.leaf 0x23973ebcfa9)) (.fork (.fork
      (.leaf 0x6e9cbb5) (.leaf 0x1135)) (.leaf 0xa486679)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e4538d) (.leaf 0x9d7)) (.leaf 0x8924e49)) (.fork (.fork (.leaf 0x949ca9b) (.leaf
      (words [0x1b2c1c9bd267807b, 0xd0e2ee8ba92e4cb, 0xea4f8538ccdc9349, 0xc3f38fc43ee8fb03,
      0x8ef23ba8e7a39]))) (.leaf 0x2677849e0ff))) (.fork (.fork (.fork (.leaf 0x32e48bf) (.leaf
      (words [0x9e24a0915210007b, 0x8a8a27749ca270c9, 0xf48bbe2ec0b022a3, 0x34e0d2c34a4d112,
      0xe983a30dda36e4d4, 0xc91123f00fb93ed8, 0x99a252494793bc44, 0xc29f027be99e2676,
      0xa924a47a7d69f4a7, 0xa49]))) (.leaf 0x450d12f)) (.fork (.fork (.leaf 0x4424d0f)
      (.leaf 0xfa93a0ce502c0c9c3267c13b)) (.leaf 0x4479114442910037149c6)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x28eca35) (.leaf 0xfa83950bac2960107)) (.fork (.leaf 0x3464d0f)
      (.leaf 0xb34))) (.fork (.fork (.leaf 0x249c91d) (.leaf 0x2922a438fcf))
      (.leaf 0x22574f05397))) (.fork (.fork (.fork (.leaf 0x948651f) (.leaf 0x949c14f))
      (.leaf 0x1fa33eccf87)) (.fork (.fork (.leaf 0x13ab2edcb35)
      (.leaf 0x7e693804360e5138f8dbf3428c5b26a485e)) (.leaf 0x9eee519)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1110443910c4429108) (.leaf 0xcb)) (.leaf 0x1e3138f4e2d)) (.fork (.fork
      (.leaf 0x7e6ca39) (.leaf 0x13803920e3e3724dbf316cb8b2c1cb0328d89d327349a9026407b))
      (.leaf 0x894e0f9))) (.fork (.fork (.fork (.leaf 0x225104740ff)
      (.leaf 0x3ee0d113184bbb2c0c915)) (.leaf 0x23b144650fb)) (.fork (.fork (.leaf 0x99d4bbd)
      (.leaf 0x112a3a10dbe3518d2e3184138)) (.leaf 0x8e8a24e83e9fa6343c912))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x34e4d37) (.leaf 0x292ba4869159f5e67f3ee4e9b351c914)) (.fork
      (.leaf 0x448cdc9) (.leaf 0xe98))) (.fork (.fork (.leaf 0x10ef292c9c9)
      (.leaf 0x4ed4ddc3764bc52cd0b30)) (.leaf 0x840dfb3))) (.fork (.fork (.fork
      (.leaf 0x124303fc087) (.leaf 0x9a0a67899b8fba)) (.leaf 0xa43cfcb)) (.fork (.fork
      (.leaf 0x1fb92f3cb8f) (.leaf 0x112444691104418dc3)) (.leaf 0x135c48210b432e08bb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1cdc7369cd87359cd4) (.leaf 0x4e693984e59394))
      (.leaf 0x99b4e85)) (.fork (.fork (.leaf 0xddd2cc4b0d) (.leaf
      (words [0x4028f89dd26a407b, 0xcb262c1cb022a28a, 0x8ccdbe2e84b932e3, 0xa3ea4e963914e3d3,
      0x3b08e9a39c8e58fb, 0x8f6e3ba8ed2]))) (.leaf 0x897e24d))) (.fork (.fork (.fork
      (.leaf 0x498c917) (.leaf
      (words [0xc826a49a5248091f, 0xb212bf4a3827289, 0x464bc92ea8b922e3, 0x83e18e513910d1c3,
      0xde4360fc43ee4f9, 0x193c34e850f64391, 0x7ea9e4273b9b9a69, 0xba8ec1fb47ec9fac,
      0x23d88ef23]))) (.leaf 0x23a9499524d)) (.fork (.fork (.leaf 0x6e24cc3) (.leaf
      (words [0xc42ef89d426a0865, 0x8d243470d0e316cb, 0x8f4e3638c8d3934d, 0x644110ec3f00e8b3,
      0x27c4961143449110, 0xd13c04e5d38749f9, 0x8e5e26889721207e, 0x808f3a3b28ec23a6,
      0x29209efa6]))) (.leaf 0xa44a7be99aa5163a04a86))))))

/-- A part of `db6_6`. -/
def db6_6_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248491f) (.leaf 0x9f3a7c49ee8fc5))
      (.fork (.leaf 0x8eecd29) (.leaf 0x3a0cdbf3168b03))) (.fork (.fork (.leaf 0x8e5c90f)
      (.leaf 0xa922a40a8e)) (.leaf 0x20ff4edd38f))) (.fork (.fork (.fork
      (.leaf 0x239e8e7239a8e62396) (.leaf 0x589c0a5)) (.leaf 0x6904fa5)) (.fork (.fork
      (.leaf 0x12512eb4b27) (.leaf 0x8ed23963eb8fa93938d263488b8a2c1c07b)) (.leaf 0x27d78f6e3af))))
      (.fork (.fork (.fork (.fork (.leaf 0x3f3cfcd) (.leaf 0x844210e2f4cb97)) (.leaf 0x633ce33))
      (.fork (.fork (.leaf 0x5a44a9f) (.leaf 0x13803a1cdbf293007b)) (.leaf 0x7ee5fb3))) (.fork
      (.fork (.fork (.leaf 0x1d1104bc0d7) (.leaf 0x3edce8634c8c612ef4b032a78912))
      (.leaf 0x43dd0ed)) (.fork (.fork (.leaf 0x23b92f44ba9) (.leaf
      (words [0x54274c9ca270c865, 0xcb8a2c68b032958a, 0x4a90db3ea4dbf342, 0x4f913a449f913c4,
      0xd1e6f29a506929a4, 0x3239b7931e4678f1, 0x8f5a3d28f]))) (.leaf 0xbaa2e80b962e30afd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x32e8cb832d8cb4)
      (.leaf 0x13a849651003eb0d04243090a)) (.fork (.leaf 0x10e538f4dc5) (.leaf 0x9c9))) (.fork
      (.fork (.leaf 0xf8728ec9c3) (.leaf 0xe373168b0d2c0885f)) (.leaf 0x239b694da49))) (.fork
      (.fork (.fork (.leaf 0x1087026407d) (.leaf 0x8992246391ca4a)) (.leaf 0x944cfb3)) (.fork
      (.fork (.leaf 0x79b4bd3) (.leaf 0x8ec8fc13ea0fa63954e5036fcba8)) (.leaf 0x9f167c3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4f753db) (.leaf 0xd1c3468d18)) (.leaf 0x8eece53)) (.fork (.fork
      (.leaf 0xc8f2cfcb03) (.leaf 0xb07211c099023c07b)) (.leaf 0x8e5e249))) (.fork (.fork (.fork
      (.leaf 0x3f3c92b) (.leaf 0x1fcf7f29fc83a2ce8338d8e34)) (.leaf 0x494523d)) (.fork (.fork
      (.leaf 0x4f14d25) (.leaf
      (words [0x12343cb032a10a4c, 0xcd3934bcd283470d, 0xa0ce4738c8e3036f, 0x23f04fb93e6cf8f3,
      0x12e44a911244210e, 0x953954a4d25a48bd, 0x7e693e04ee53b64e, 0x527f49fd07f21fb8,
      0xa3978a1a27489b22, 0xefa3ba8eca3b08e9, 0x292ba4727d49])))
      (.leaf 0x7ef9fb47ea9fa038cca38)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a74a9b) (.leaf 0xf4)) (.fork (.leaf 0x27cf351cd1b) (.leaf 0x23db))) (.fork (.fork
      (.leaf 0x2d449a5) (.leaf
      (words [0xde24b0928245490c, 0x8cb82f54bba2c089, 0x6f8d383460d0632e, 0xa3880e163830dda3,
      0xfe3f2cfc43a30e2, 0x313c449d11204421, 0xa46a7ce9f]))) (.leaf 0x4f0d3af))) (.fork (.fork
      (.fork (.leaf 0x9f5e7d5) (.leaf 0x13c4447092b)) (.leaf 0x20fb3edcf8f)) (.fork (.fork
      (.leaf 0x64b4b59) (.leaf 0x2c1c07b)) (.leaf 0x94be513)))) (.fork (.fork (.fork (.fork
      (.leaf 0x494524b) (.leaf 0x894d3b8498d24243d90d828fc9ca2720913)) (.leaf 0x1fc73a0ce33))
      (.fork (.fork (.leaf 0x8934a49) (.leaf 0xdb93504b032a1c9a92194138)) (.leaf 0x8f46129)))
      (.fork (.fork (.fork (.leaf 0x27d3053c127) (.leaf 0x9ee8dbe3490bd22efcb0226a0928))
      (.leaf 0x444d10d)) (.fork (.fork (.leaf 0x38d4c61)
      (.leaf 0x8ed5fb54ed93ac4e693984e5938c4e0924a48d90de3e28dd9)) (.leaf 0x23d089f21287f50d37)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x38d4e33) (.leaf 0x3e2ce322e289c3))
      (.leaf 0x12873a2cdcd)) (.fork (.fork (.leaf 0x11432a6c9cd) (.leaf
      (words [0x922900a3626bc920, 0xcbb72ec8baa2e80b, 0x764d26316cbd12f1, 0x43e18e4938d8e323,
      0x8ec8fc]))) (.leaf 0x8e5dfa1))) (.fork (.fork (.fork (.leaf 0x13e5053408f)
      (.leaf 0x895cf8538ccb03)) (.leaf 0x4eb50ff)) (.fork (.fork (.leaf 0x210f2f3cb93)
      (.leaf 0x17d45a00a93)) (.leaf 0x4ef926a4458fc2346891f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7f25fc5) (.leaf 0x83da0f483ca0f0)) (.leaf 0xa48ce97)) (.fork (.fork
      (.leaf 0x3eecbbf) (.leaf 0x27ba7f68fce3ee8fb03e14dbe351cd323488d042e28a37))
      (.leaf 0x291189b6263))) (.fork (.fork (.fork (.leaf 0x13d9)
      (.leaf 0x1fd27f41fca7f20fa43e38e8b3a0ce553184bad2ea0afd2a44a36)) (.leaf 0x27c14a0d26d))
      (.fork (.fork (.leaf 0x7edcd1d) (.leaf
      (words [0xd424a89202458915, 0x8a9e2a70a4228e09, 0x498d1c3444bc42ef, 0x3373cdc336fcd413,
      0xec3f00e4538f4e3, 0xf114344911064411, 0x4f013974e1d27e49, 0xa68e5e2688481fb4,
      0x27be9a023ce8ec23, 0x27d69f5]))) (.leaf 0x3a50e8a3a00db92c1885e))))))

/-- A part of `db6_6`. -/
def db6_6_36 : Bank ℕ :=
  .fork db6_6_34 db6_6_35

/-- A part of `db6_6`. -/
def db6_6_37 : Bank ℕ :=
  .fork db6_6_33 db6_6_36

/-- A part of `db6_6`. -/
def db6_6_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0x2130849a11c3e3cb96))
      (.fork (.leaf 0x8454d27) (.leaf 0x23b5))) (.fork (.fork (.leaf 0x787c8d9) (.leaf
      (words [0xc324809162430908, 0x4bb02e28a912a289, 0x41cc612f44bbe2ed, 0x93eb4e833950d473,
      0xf87e690f63f10fb, 0x5268099fe51a945a, 0xa45a7d69f]))) (.leaf 0x4e2d381))) (.fork (.fork
      (.fork (.leaf 0x8476119) (.leaf 0x433407d)) (.leaf 0x442cfb7)) (.fork (.fork
      (.leaf 0x10f32e7cb21) (.leaf 0x9efa66a3a0cdcf34bcd072c0ca8627489ae)) (.leaf 0x25258f2e397))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a34e8b) (.leaf
      (words [0x4227789d427249bd, 0xcbd12ea4b0d2a28a, 0x920e4438d0dd9316, 0xa3ee4f8a3a18e523,
      0xfdc7f493cc4f113a, 0x292b8eed]))) (.leaf 0x4e9cdd7)) (.fork (.fork (.leaf 0x138728dc9e1)
      (.leaf 0x36f8cd632e0b0d26a0865)) (.leaf 0x7ed5f9b))) (.fork (.fork (.fork
      (.leaf 0x17bb049c0af) (.leaf 0xa4726748e7dfa63ee4fb038ccbd32e3cb02295492c))
      (.leaf 0x1f9f441d0df)) (.fork (.fork (.leaf 0x22552efcba1) (.leaf 0x4ed0fb83440916))
      (.leaf 0x18e25e3963a5398a4d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e3cb8b)
      (.leaf 0x113)) (.fork (.leaf 0x370cdb9) (.leaf 0xd32))) (.fork (.fork (.leaf 0x32bc9af)
      (.leaf 0x27ba3f40dbe24b0928)) (.leaf 0x26794f753b9))) (.fork (.fork (.fork (.leaf 0x29140f5)
      (.leaf 0x23967e68d09)) (.leaf 0x89c4f9d)) (.fork (.fork (.leaf 0x6e04b93) (.leaf 0x1117))
      (.leaf 0x9f4e67b)))) (.fork (.fork (.fork (.fork (.leaf 0x137c4de93784dd9374)
      (.leaf 0x9ef8d333494d1b3184bbf)) (.leaf 0x21173a0ce3b)) (.fork (.fork (.leaf 0x23d72a6ca55)
      (.leaf 0x36f8099023c07b)) (.leaf 0x8456101))) (.fork (.fork (.fork (.leaf 0x2a64841)
      (.leaf 0x9ee8dbe3490bd22ee8928)) (.leaf 0x291544b5123)) (.fork (.fork (.leaf 0x42dccbb)
      (.leaf
      (words [0x262c0ca8824a8920, 0x4f913a0cd2f34a0d, 0x461f9b3f10fc13e6, 0x8eea3b089722568,
      0x9149f5a7d499b23c, 0xa4ae]))) (.leaf 0x3f28fc03ed8fac36e49bc)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27849dd) (.leaf 0xe0a32d8a0e22e80c1)) (.fork
      (.leaf 0x2527351cd07) (.leaf 0x36fcb03))) (.fork (.fork (.leaf 0x2474913)
      (.leaf 0xe9a3a18dbf2c30864)) (.leaf 0x224f4ecd395))) (.fork (.fork (.fork
      (.leaf 0x23da8f623d68f523d2) (.leaf 0x84bc14f)) (.leaf 0x7994fcd)) (.fork (.fork
      (.leaf 0x13a12ea4b31) (.leaf 0x3eb8c5a2c1c07b)) (.leaf 0x99ee527)))) (.fork (.fork (.fork
      (.fork (.leaf 0x10fc43e90f843d90f4) (.leaf 0x1ce9)) (.leaf 0x1bcb3a0ce15)) (.fork (.fork
      (.leaf 0x1e732a1ca2d) (.leaf 0x13803940e4838c8c5b2920a3627449a9210007b))
      (.leaf 0x292b7f6dfc1))) (.fork (.fork (.fork (.leaf 0x20ef04440f5)
      (.leaf 0x9ee93a844590fe3f34fb736e4b35247c913)) (.leaf 0x23a944250f7)) (.fork (.fork
      (.leaf 0x949cbb7) (.leaf 0x34d8a93)) (.leaf 0x1e3c78c9e287878cd7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x349cd25) (.leaf 0x292ba4869159f5e6803a68d47)) (.fork (.leaf 0x444cdc5)
      (.leaf 0x138d))) (.fork (.fork (.leaf 0x10df28ec9c9) (.leaf
      (words [0xde27509cc2728928, 0xb0d2930a3727809, 0xea8ba92e58b8c2cd, 0x23420bd52f40bb32,
      0xfa2391cddc3764d1, 0x721007eb13be43d8, 0x23a889]))) (.leaf 0x23c379cde41))) (.fork (.fork
      (.fork (.leaf 0x113d053407b) (.leaf 0x3e90e502ea0a54)) (.leaf 0x9f0cfc5)) (.fork (.fork
      (.leaf 0x1fb72f1cb8f) (.leaf 0x125c4420917)) (.leaf 0x27709d22720841)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6a05a7f) (.leaf 0x49e127649d1272)) (.leaf 0x9494e8f)) (.fork (.fork
      (.leaf 0xdc32c6cb07) (.leaf 0xae)) (.leaf 0x252389d6247))) (.fork (.fork (.fork
      (.leaf 0x1131) (.leaf
      (words [0xa5248091f245490c, 0x8bb02c849d1270c9, 0x184bc92ef8bb72ec, 0x73490d193438d0a3,
      0xe83375cdcf3714d4, 0xc8fa43e6cf863a2c, 0x3f0cfba3ee4fb63e, 0x56446911243b90e4,
      0x927e49f127549792, 0xe693cc4f093ae4e9, 0x49a0267f8999fb87, 0xa48291])))
      (.leaf 0x22874a4d247)) (.fork (.fork (.leaf 0x1a693494cbb) (.leaf
      (words [0x3828d89d426f413b, 0xcbba2e28b032930a, 0x504d123428d06316, 0xa3a0ce4e38f4e333,
      0xd83ed8fa23e44f8, 0x9a24a7f19faa4419, 0x8f1a3c48ed63b08e, 0x29169a0a3ce])))
      (.leaf 0x8eda3ac8e8a3983944a52))))))

/-- A part of `db6_6`. -/
def db6_6_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90d)
      (.leaf 0x9f427c69ef0fc12f1091c)) (.fork (.leaf 0x8ea4d13) (.leaf 0x3a0cdbf2efcb03))) (.fork
      (.fork (.leaf 0x895c91d) (.leaf 0x27ca9f0267c3ee0e983a58c612eecb03248091c245414d))
      (.leaf 0x4e5538b))) (.fork (.fork (.fork (.leaf 0x89ce271) (.leaf 0x4eec08f))
      (.leaf 0x4ec4fb7)) (.fork (.fork (.leaf 0x2cbcb25) (.leaf 0x3f38fca3ee8fb33e44e3f2e4cb07))
      (.leaf 0x27c18f163b1)))) (.fork (.fork (.fork (.fork (.leaf 0x3f18fc43f08fc0)
      (.leaf 0xf8b3914e372e3cb0d2c0ca37)) (.leaf 0x5a04e8b)) (.fork (.fork (.leaf 0x54cca93)
      (.leaf 0xe9a3a34e8636e4b0c2c08a8e26f0840)) (.leaf 0x26737f3dfa7))) (.fork (.fork (.fork
      (.leaf 0x1bdf053c0cd) (.leaf 0x8e91e3c6900fb83444c612ef4b8b)) (.leaf 0x210544550e3)) (.fork
      (.fork (.leaf 0x23af2f1cba9) (.leaf 0x1fbe7ee0e503768d463490d193184bd02ed8b9d2e54b072bf09a9))
      (.leaf 0x7a19d326f79a8a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f54bd1) (.leaf
      (words [0xbf2f24ba12e3c922, 0x213284c1fb63f0cd, 0xa1228289aa266899, 0x59f5e7c89efa7bd8,
      0x291]))) (.fork (.leaf 0x10af382cdc7) (.leaf 0xfa8))) (.fork (.fork (.leaf 0x3a14a8b)
      (.leaf 0x9f38fc534c8a982a1c9c3)) (.leaf 0x7355a2f))) (.fork (.fork (.fork (.leaf 0x3a6c14f)
      (.leaf 0x7ec1fa638dca34)) (.leaf 0x8f64fa9)) (.fork (.fork (.leaf 0x7934bb7)
      (.leaf 0x23d18f053e044f0e333768dd0373cdc636fcb1a)) (.leaf 0xa4967d1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f0d3c1) (.leaf 0xb962e50b92)) (.leaf 0x8e9ce53)) (.fork (.fork
      (.leaf 0xa494a99) (.leaf 0x4e4138a3ea4f852e28b072784099023c07b)) (.leaf 0x291f849e115)))
      (.fork (.fork (.fork (.leaf 0x3a1c865) (.leaf 0x4e9c90c)) (.leaf 0x1fb749bd22f)) (.fork
      (.fork (.leaf 0x4d84cc3) (.leaf
      (words [0xd024a89282480916, 0x4bc62f10bbe27509, 0x6fcd393470d18344, 0x391ce3b373cdc33,
      0x14344911064410fc, 0xf927c49692584951, 0x7f49faa4f0139a49, 0xae897624a84520f6,
      0x9efa6808ec23]))) (.leaf 0x1bbc6ec9ba86e78e17)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a2ca87) (.leaf 0xfe)) (.fork (.leaf 0x27c534e4d19) (.leaf 0x3a0c9a8)))
      (.fork (.fork (.leaf 0xb1d27349a5) (.leaf 0x6e35a3c68e8e48384ce0f)) (.leaf 0x23bb4f2d3a5)))
      (.fork (.fork (.fork (.leaf 0x9f367c9) (.leaf 0x13a643f890d)) (.leaf 0x7f5cf8b)) (.fork
      (.fork (.leaf 0x4facb35) (.leaf 0x342cb07269407b)) (.leaf 0xa49e52b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x48cd22d) (.leaf 0x83f8bbf2e5cb8b)) (.leaf 0x7edce35)) (.fork (.fork
      (.leaf 0x840ca43) (.leaf
      (words [0xd127349a9210014d, 0xb032a28a3828d89, 0xe2cdc536e4d322eb, 0x44e0127e44f10d83,
      0x90e9449fde7f593e, 0x2]))) (.leaf 0x8ece103))) (.fork (.fork (.fork (.leaf 0x2675051411d)
      (.leaf 0xa4427ba4f70fbb3a10db934a4d072f48bba2c84b022a389282450913)) (.leaf 0x252144d5103))
      (.fork (.fork (.leaf 0x374cc61) (.leaf 0xfa93940b0326a485e))
      (.leaf 0x8eea2668449fbe349492a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3888e203878e1c) (.leaf 0x99de27b893a24c)) (.leaf 0x12513954dcf)) (.fork (.fork
      (.leaf 0x112b2a1c9c9) (.leaf 0xe5438d8864)) (.leaf 0x89a5fb9))) (.fork (.fork (.fork
      (.leaf 0x13b50474091) (.leaf 0x92a24a090c2428841)) (.leaf 0x4df50d5)) (.fork (.fork
      (.leaf 0x21012efcb97) (.leaf 0x13864e11382)) (.leaf 0x4ec925e4428fb63438915)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7ed5fb1) (.leaf 0x79b1e6a79a1e64)) (.leaf 0x9f5ce99)) (.fork (.fork
      (.leaf 0x3e2cb8d) (.leaf 0xfba36f8bac2e28b072c0807b)) (.leaf 0x27c189c625f))) (.fork (.fork
      (.fork (.leaf 0x4eec91f) (.leaf 0xa48d22f43bcf8a3488b8a2c08a9128dc9e0249c13b))
      (.leaf 0x266d4a0d263)) (.fork (.fork (.leaf 0x7e6cd07) (.leaf
      (words [0xd424a89202458915, 0x8a562950a4c29089, 0x490d0e2f18bc42ef, 0xf370cdbf34e4d263,
      0xfc0393ce4738ecdc, 0xd12444191044388, 0x4961254492d23245, 0xa54e3527e49f125a,
      0x1faa4f213c44f013, 0x3d1fd27ed9fb47ec, 0xe8e7224a89220f68, 0x7be9a023bb8ec23a, 0x2])))
      (.leaf 0xa4927d099f25283a6ca98))))))

/-- A part of `db6_6`. -/
def db6_6_40 : Bank ℕ :=
  .fork db6_6_38 db6_6_39

/-- A part of `db6_6`. -/
def db6_6_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x219485f) (.leaf 0x8f4a3c88ef8fa7))
      (.fork (.leaf 0x897cd1d) (.leaf 0x3ebce8336fcbbf2c0c9c3269013b))) (.fork (.fork
      (.leaf 0x7ee492d) (.leaf 0x29234420e9a3a38e8a3a18dbe351cbd12a389dd249c85f))
      (.leaf 0x1fb74f0d383))) (.fork (.fork (.fork (.leaf 0x2254894a250893a24c) (.leaf 0x47e40b7))
      (.leaf 0x499cfc1)) (.fork (.fork (.leaf 0x11152f14b1b)
      (.leaf 0x3eb8d413498d223448d0b2c0ca9f2a60920)) (.leaf 0x8ed63a7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3e6cf99) (.leaf 0x7f04f8b391cbce2ec0b9f2e3cb0d2c0ca4a))
      (.leaf 0x13d53a14ddd)) (.fork (.fork (.leaf 0x4eec9db) (.leaf 0x4d0933837649df))
      (.leaf 0x25177f2dfa3))) (.fork (.fork (.fork (.leaf 0x1a43041c0c1) (.leaf
      (words [0xbc267892a249c920, 0xbd22f10b0229549, 0x954db934a4c612f5, 0x33a58e863a10e833,
      0xfce3f2cfc03ee8fa, 0xea67099aa3d68ef4, 0x99]))) (.leaf 0x1fbd44950df)) (.fork (.fork
      (.leaf 0x89d4ba1) (.leaf
      (words [0x3828d89a92194840, 0x8ba82e80a9a2920a, 0x184bba2ed0bb02ea, 0xc3518d4434e4d0b3,
      0xe8e3a2ce83393cdd, 0xc0faf3e94f8f3a60, 0x4364fc43ee8fb23e, 0xd24ed93a549010fc,
      0x1fca7ef9fb47ea93, 0x459fdc7f69fd27f4, 0x68e7e26c891a12e8, 0x921948a3d08f0a3a, 0xa4ae])))
      (.leaf 0x10d043190bc42c8b1d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ed4bb3)
      (.leaf 0x23a1)) (.fork (.leaf 0x3eecdbf) (.leaf 0x124c))) (.fork (.fork (.leaf 0xd432a7c9af)
      (.leaf 0x27ce3f14d323488d042a28a86)) (.leaf 0x29294fa53cd))) (.fork (.fork (.fork
      (.leaf 0x33140cd) (.leaf 0x2f50bb62c349a4)) (.leaf 0x23b13f14fa9)) (.fork (.fork
      (.leaf 0x737cb9f) (.leaf 0x13c7)) (.leaf 0x99f6667)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e8d3a1) (.leaf 0x7f00fcc3914e3334a4d242c0ca40)) (.leaf 0x8974e49)) (.fork (.fork
      (.leaf 0x99eca99) (.leaf 0x4430fca3f00fac3e14e332ea4b932cbcb0728d09da2678099023c07b))
      (.leaf 0x27bd8466105))) (.fork (.fork (.fork (.leaf 0x349c92d) (.leaf
      (words [0xd2bf4a9128e09c9, 0xcdc536f8bd12c74b, 0xe70f8a3a3ce83373, 0x44ebd39e43b90e43,
      0x3e74f753cc4f193c, 0x71fd67ef9fb87e69, 0x8f623d28eea3b47f, 0x2519]))) (.leaf 0x4f6d287))
      (.fork (.fork (.leaf 0x44acd2f)
      (.leaf 0x7e690d93ea0fa63e70e523940e3d38c8bb02e2cb072c0ca36269085e))
      (.leaf 0x49d126a4981256373c9d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2938a4c2928a48) (.leaf 0x3a18d322a28139)) (.fork (.leaf 0x267134e4d0f)
      (.leaf 0xdc3))) (.fork (.fork (.leaf 0x9f3c91f) (.leaf 0x3f3cd28)) (.leaf 0x22774f6d395)))
      (.fork (.fork (.fork (.leaf 0x99be66b) (.leaf 0x9efc13b)) (.leaf 0x1fad3ee4f8b)) (.fork
      (.fork (.leaf 0x13bb2f24b31) (.leaf 0x1fc07ee12563940d243428bd02c1c9de26a407b))
      (.leaf 0x9f4e52b)))) (.fork (.fork (.fork (.fork (.leaf 0x4465117) (.leaf 0xcc))
      (.leaf 0x1e7d3a34e29)) (.fork (.fork (.leaf 0x7ee4a3b)
      (.leaf 0xdda3720dc436fcb072bf09d4270c99f023c07b)) (.leaf 0x898e10f))) (.fork (.fork (.fork
      (.leaf 0x23ad0494107) (.leaf 0x4ed110836f8d242f44bbb245c07a)) (.leaf 0x23b944850f9)) (.fork
      (.fork (.leaf 0x9eecbc9) (.leaf 0x3e94e833184b072c0c9af)) (.leaf 0x23a089320f87e90d13)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3714dc3) (.leaf
      (words [0xaa2e4cb072a3891c, 0x4d0a341cbd12ef8b, 0x51cd3c34e0d32346, 0x83f0cfb23a40dbf3,
      0x26a899a1167ef9fb, 0xfa672945a3d68e72, 0xa4869159f5e7c89e]))) (.fork (.leaf 0x11433a64dc7)
      (.leaf 0x2528))) (.fork (.fork (.leaf 0x44049c7)
      (.leaf 0x4eacfcd3764dbf2eccb302c90b202c349cc245008e)) (.leaf 0x8915f9b))) (.fork (.fork
      (.fork (.leaf 0x1293053c087) (.leaf 0x9f5667c3a60e96351814d)) (.leaf 0xa484fcf)) (.fork
      (.fork (.leaf 0x7f6cb8b) (.leaf 0x448110237149c8)) (.leaf 0x4e5124043b0f98)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e587959e547949e50) (.leaf 0x6949a506939a4a)) (.leaf 0x99ece97))
      (.fork (.fork (.leaf 0xe372e2cb0d) (.leaf
      (words [0x22a28a40277407b, 0x4ba12e4cb262c1cb, 0x8f4dbe3488d042ea, 0x43f00fbb3ea4e963,
      0x39c8e5a2563f38fc, 0x23ba8ed23b08e9a]))) (.leaf 0x266f89ae24f))) (.fork (.fork (.fork
      (.leaf 0x128f) (.leaf 0x13964e30fa438d8e303764c612ea09dd)) (.leaf 0x23db4a5d24d)) (.fork
      (.fork (.leaf 0x78e4cd9) (.leaf 0xe833948e502efcb03267c13b))
      (.leaf 0xa4727c899d25203a2ca90))))))

/-- A part of `db6_6`. -/
def db6_6_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x269499f) (.leaf
      (words [0xd84e1123043700e9, 0x1a28635178058b14, 0xea9fa07891cd06df, 0xc7f49fc87ef9fb47,
      0x1fd]))) (.fork (.leaf 0x8f4cd47) (.leaf
      (words [0xa424a8920245890c, 0x8b072c0c9de26f09, 0x6fcd363428c5b2ef, 0x338ecdcf3730dc33,
      0x27be49f914])))) (.fork (.fork (.leaf 0x23d5) (.leaf 0x44d407d)) (.leaf 0x21094f0538f)))
      (.fork (.fork (.fork (.leaf 0x8ea63a5) (.leaf 0x63640b7)) (.leaf 0x6e04f8f)) (.fork (.fork
      (.leaf 0x126d2f24b29) (.leaf 0x23973428ba928f8a372100091)) (.leaf 0x29158f163bd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x42d50b3) (.leaf 0x21094ef93bc4ee938f)) (.leaf 0x1a3f391ce0f))
      (.fork (.fork (.leaf 0x64bca93)
      (.leaf 0x4e790f638c8dda3734dc636fcc5b2ea8b962e30b8a27449a9267c840)) (.leaf 0x27cb7f4dfb5)))
      (.fork (.fork (.fork (.leaf 0x1e5104740df) (.leaf 0x27c9)) (.leaf 0x225d44650f1)) (.fork
      (.fork (.leaf 0x8f5cba9) (.leaf 0x99b63a684621167ea93b649f927c43b0fba3448d112458913))
      (.leaf 0x3950e4a3900e363184864))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3424d05)
      (.leaf 0xa4ae921a454fcd351cd07)) (.fork (.leaf 0x10f7393cdc3) (.leaf 0xe8c))) (.fork (.fork
      (.leaf 0xfa929549c3) (.leaf 0x10e438e8bac2e58b922cd0a3e)) (.leaf 0x791dba1))) (.fork (.fork
      (.fork (.leaf 0x10cd037c07d) (.leaf 0x84ca1288478f8f)) (.leaf 0x3f04fb7)) (.fork (.fork
      (.leaf 0x1fa32edcb8b) (.leaf
      (words [0x3426a4920247c840, 0xcb922a3ca4c2920a, 0x8c4d4134bcd1c346, 0x43f04f8f393ce473,
      0xfdc7f213c04900fc, 0x72248846210083e1, 0x8f3e3c48eea3a68e, 0x2b9f5a7cb99be3d8, 0x29])))
      (.leaf 0x9f467c7)))) (.fork (.fork (.fork (.fork (.leaf 0x59c566f) (.leaf 0xfba3ee0fb6))
      (.leaf 0x23cf3a3ce55)) (.fork (.fork (.leaf 0x2e84b03) (.leaf 0x14fd)) (.leaf 0x8ed6267)))
      (.fork (.fork (.fork (.leaf 0x10eb) (.leaf 0x13da4a4d25c44c90fe3f28fb63a2ce8336f8d472c3490d))
      (.leaf 0x211d4a0d23b)) (.fork (.fork (.leaf 0x168334dcc97) (.leaf 0x99de277894d10f))
      (.leaf 0x844210683f20f238f4a40)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c74b1b) (.leaf 0x27d79f1a7c18f6e25a8418fc4351cd1e347092c24a8918)) (.fork
      (.leaf 0x291b34dcd23) (.leaf 0xa8b))) (.fork (.fork (.leaf 0xb9d292499f)
      (.leaf 0x1e5c6f01a603ee0e2a3898e16383cd253184bd52ef4927)) (.leaf 0x25234f7d3ad))) (.fork
      (.fork (.fork (.leaf 0xa48691f) (.leaf 0x1e3c6900bab)) (.leaf 0x845cf91)) (.fork (.fork
      (.leaf 0x6904bad) (.leaf 0x1fb43f10e32342cc602ea8b8f2e289a9267c07b)) (.leaf 0x949e523))))
      (.fork (.fork (.fork (.fork (.leaf 0x4995263)
      (.leaf 0x23b9443110243910da3720dc52c80a5829589bc26a099e)) (.leaf 0x1fdd3a6ce35)) (.fork
      (.fork (.leaf 0x22812a64a49) (.leaf 0xa48e7ba36f8d47)) (.leaf 0x84460f3))) (.fork (.fork
      (.fork (.leaf 0x53c13b) (.leaf 0x291e99a8fcd3a30e8436e4d2c2f489c326a099e24a090c))
      (.leaf 0x267744dd10f)) (.fork (.fork (.leaf 0xe8334ccc61)
      (.leaf 0x26778f3a3a689ea2528404d393444916)) (.leaf 0x23d289fa12a7f58d45))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x391ce45) (.leaf 0x292ba486915)) (.leaf 0x4d34dd9)) (.fork
      (.fork (.leaf 0x49549d1) (.leaf 0xe3636fcbb22c349af)) (.leaf 0x8ecdfb7))) (.fork (.fork
      (.fork (.leaf 0x151b04bc099) (.leaf 0x8938e332f48bc82ed0baa2e3cb02)) (.leaf 0x4f4d12b))
      (.fork (.fork (.leaf 0x845cb97) (.leaf 0x5f117a6)) (.leaf 0x4f4127c44a0d2c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x83ce0f1) (.leaf 0x8952252893a24c)) (.leaf 0x424cf3f)) (.fork (.fork
      (.leaf 0x10932d0cb1b) (.leaf 0x210e8408fc43f00e473494d182f18bc42ee8b9d2e5cb07292899e))
      (.leaf 0x8ea6397))) (.fork (.fork (.fork (.leaf 0x68ec8bb) (.leaf
      (words [0x202458912243c90c, 0x8b8c2bf4a8a26949, 0xeecbb52ec8bad2e7, 0x23444d08341cbd22,
      0xe4838f8e343714d3, 0xe4fa63e2ce993a0c, 0x4eb90d83f10fc33e, 0x27f41fca7eb1fa2,
      0xa3d88e7e2868a121, 0xa45a682945]))) (.leaf 0x29294a5d277)) (.fork (.fork (.leaf 0x7f5cd41)
      (.leaf
      (words [0xd424a89202458915, 0x8a9e2a70a4228e09, 0x4e4d1c3444bc42ef, 0x2373cdc336fcd413,
      0xfc03914e3d38d8e3, 0xd124441910443b0, 0x4e1d27e49f125845, 0xb87ed1fb27e693c0,
      0xe268893a12083d9f, 0xf3a3b48ec23a68e5, 0x9f5a7d49efa6808]))) (.leaf 0x4a4928849f8b26))))))

/-- A part of `db6_6`. -/
def db6_6_43 : Bank ℕ :=
  .fork db6_6_41 db6_6_42

/-- A part of `db6_6`. -/
def db6_6_44 : Bank ℕ :=
  .fork db6_6_40 db6_6_43

/-- A part of `db6_6`. -/
def db6_6_45 : Bank ℕ :=
  .fork db6_6_37 db6_6_44

/-- A part of `db6_6`. -/
def db6_6_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x1fda7f41fc63e1cb8a))
      (.fork (.leaf 0x8424d1d) (.leaf 0x18ed))) (.fork (.fork (.leaf 0x1bbf249c8c3) (.leaf
      (words [0xb52e78b96248090c, 0x8d3234b0d19341cb, 0xf21fc47ed1fa03e3, 0x78f1239c84c21167,
      0x7cd9f0651f94663c, 0x2]))) (.leaf 0x1e554ed5379))) (.fork (.fork (.fork (.leaf 0x844e10f)
      (.leaf 0x8f6a3d88f5a3d2)) (.leaf 0x43fcfb3)) (.fork (.fork (.leaf 0x10e72e5cb21)
      (.leaf 0x252c94a25268f6e3ba8ed239c8e58fc13ea4dbf351cc612a789bc)) (.leaf 0x25158f16397))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a14e83) (.leaf 0xa4ae9218ed0f8a3940e32316cba92c349c3))
      (.leaf 0x13a13944dd9)) (.fork (.fork (.leaf 0x138528e49df) (.leaf 0x38d8dbf2c34a55))
      (.leaf 0x8f6dfdf))) (.fork (.fork (.fork (.leaf 0x2dc0ad)
      (.leaf 0x7ef1fb83ee4fb03e2cdb93490d0e2ed0b8f2c1c912)) (.leaf 0x1f9b441d0d9)) (.fork (.fork
      (.leaf 0x224f2eecb9d) (.leaf 0x3944e3e29309a9)) (.leaf 0x11f847b91e447689d5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d70b5a2d60b56) (.leaf 0x126)) (.fork (.leaf 0x34dcd2d)
      (.leaf 0xd47))) (.fork (.fork (.leaf 0x276c9a9) (.leaf 0x9f3a7ba99c0fd036f892c24a0864))
      (.leaf 0x266d4f5d3b7))) (.fork (.fork (.fork (.leaf 0x273407d) (.leaf 0x1b8a6e00cc3))
      (.leaf 0x22653f34f9b)) (.fork (.fork (.leaf 0x69bcbd3) (.leaf 0x8e)) (.leaf 0x9f36671))))
      (.fork (.fork (.fork (.fork (.leaf 0x4a4d291) (.leaf 0x1271)) (.leaf 0x8424e3f)) (.fork
      (.fork (.leaf 0x8ed4a59) (.leaf 0x2c1c9a9211c099023c07b)) (.leaf 0x84160fb))) (.fork (.fork
      (.fork (.leaf 0x2424841) (.leaf
      (words [0xcc24a8920245414d, 0x8a912958a4227789, 0xf54bd22ec0b0d2a6, 0x536f8d323440d0b2,
      0xf9c3e48e983a3cdc, 0xd1fb84f68fcd3f10, 0xa47a7ca9f0267e8e]))) (.leaf 0x27cb44e5119)) (.fork
      (.fork (.leaf 0x3edcd0f) (.leaf 0x2257892a2487ee13c44e1cfae3e1cdbf2ea4b352c1cb032690920))
      (.leaf 0xd263470d123420c5b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27549d3)
      (.leaf 0xf363238b3a2248099)) (.fork (.leaf 0x251b34bcd0b) (.leaf 0xe832c0c847))) (.fork
      (.fork (.leaf 0x949490f) (.leaf 0x27c499c0e8f)) (.leaf 0x21314fa5391))) (.fork (.fork (.fork
      (.leaf 0x23d08f3a3cc8f2a3c8) (.leaf 0x7a1414d)) (.leaf 0x791cfaf)) (.fork (.fork
      (.leaf 0x13912e54b35) (.leaf 0xfae3e90dcf36fcd0b3184b8b2c1cb0326a49a4)) (.leaf 0x99ae513))))
      (.fork (.fork (.fork (.fork (.leaf 0x10f243c10ee43b10ea) (.leaf 0x8d3))
      (.leaf 0x1b8338ece13)) (.fork (.fork (.leaf 0x1a8b2a6ca0f)
      (.leaf 0x23ae8409266493522d3924e312f24ba82e74a34)) (.leaf 0x29277f6dfbd))) (.fork (.fork
      (.fork (.leaf 0x1fbb04bc0e9) (.leaf 0x79610d44330fb738a0dbe3350bbd2c0808e))
      (.leaf 0x239744150f9)) (.fork (.fork (.leaf 0x9494bb7) (.leaf 0xd462a7414d))
      (.leaf 0x4e9139a4e41386))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3474d1b)
      (.leaf 0xe9836e0d473168b0d)) (.fork (.leaf 0x4444dc7) (.leaf 0xd39))) (.fork (.fork
      (.leaf 0x42949cd) (.leaf 0xfa23770b342920a3e28dc840)) (.leaf 0x20fb794de2b))) (.fork (.fork
      (.fork (.leaf 0x111d04bc07d) (.leaf 0x3e18e322e28a36)) (.leaf 0x3f2cfc1)) (.fork (.fork
      (.leaf 0x1fad2ef4b8f) (.leaf 0x12664448921)) (.leaf 0xa49691b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a526941a4e6931a4a) (.leaf 0x12464911240)) (.leaf 0x944ce87)) (.fork (.fork
      (.leaf 0xd292f44b03) (.leaf 0x18d9)) (.leaf 0x251589b6245))) (.fork (.fork (.fork
      (.leaf 0x4474929) (.leaf 0x4460fc43730d1c2f24b262c909ca272091f)) (.leaf 0x22714a0d245))
      (.fork (.fork (.leaf 0x1a53341ccbb) (.leaf 0x3ea4e833948e502e28b03267c13b))
      (.leaf 0x2260895a24c8908e49))))))

/-- A part of `db6_6`. -/
def db6_6_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243890c2428908)
      (.leaf 0x99fa67499a8fb92ef0914)) (.fork (.leaf 0x8e74d09) (.leaf 0x3ebce8336fcbbf2c0c13b)))
      (.fork (.fork (.leaf 0x212b) (.leaf 0x1d1e6f28d2f3360c612bf49af)) (.leaf 0x1fdb4f9d383)))
      (.fork (.fork (.fork (.leaf 0x89a6265) (.leaf 0x4ea408f)) (.leaf 0x4e9cfad)) (.fork (.fork
      (.leaf 0x11212f54b21) (.leaf 0x22654e591213490b9f)) (.leaf 0x8ed63b1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ef0fba3ee0fb6) (.leaf 0x48b4e373770dda3720dc62e3cb0d28dc9d0217c087))
      (.leaf 0x548ce83)) (.fork (.fork (.leaf 0x13e72a7c9e1) (.leaf 0x14d04e4099023c07b))
      (.leaf 0x7ef5fa9))) (.fork (.fork (.fork (.leaf 0x1bad04740cd)
      (.leaf 0x3ea4e502958a52270c9a5)) (.leaf 0x20fb442d0e3)) (.fork (.fork (.leaf 0x23a52ef4ba9)
      (.leaf 0xe50342cc5a2c0c9a9)) (.leaf 0x79c1d1c6f21a74))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f44bcf) (.leaf 0xa49291aa4422683f30fcb34a4b9e2c1cb03)) (.fork (.leaf 0x426cdc3)
      (.leaf 0xf8b))) (.fork (.fork (.leaf 0x394ca57) (.leaf 0xe983a5885f)) (.leaf 0x6e05a31)))
      (.fork (.fork (.fork (.leaf 0x39040f5) (.leaf 0x1e647918e2b)) (.leaf 0x8f3cfa9)) (.fork
      (.fork (.leaf 0x791cbb1) (.leaf 0x3940d0b3184b8a2cd0b0728d89a9)) (.leaf 0xa48e7cf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x13c24f013be4ef13ba) (.leaf 0xa422900a3e)) (.leaf 0x8e74e53))
      (.fork (.fork (.leaf 0xa43ca87) (.leaf 0xbac2c1c9e0274c9bd267c099023c07b))
      (.leaf 0x29158476113))) (.fork (.fork (.fork (.leaf 0x2434865) (.leaf
      (words [0xa82e30afd2a449db, 0x4e8f3948e502ea8b, 0xe010e43e6cf8f3a5, 0x88f4239a4f4539e4,
      0x94663d]))) (.leaf 0x1fad499522f)) (.fork (.fork (.leaf 0x49fcd2f)
      (.leaf 0x7e68e833948e502c0c9c3267c13b)) (.leaf 0x4f193bc4ec93a837749da)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a1ca85) (.leaf 0x8f48fa7)) (.fork (.leaf 0x27bd34b4d19)
      (.leaf 0xe45))) (.fork (.fork (.leaf 0xa48c92b) (.leaf 0x29263a6cbd5))
      (.leaf 0x23b54f2d3a1))) (.fork (.fork (.fork (.leaf 0x9f0e7c1) (.leaf 0x138c4390f90))
      (.leaf 0x1fc13f34f8b)) (.fork (.fork (.leaf 0x4f44b2f) (.leaf 0x8ec511943e10f6))
      (.leaf 0xa48e529)))) (.fork (.fork (.fork (.fork (.leaf 0x450d13f) (.leaf 0x3edcbbf))
      (.leaf 0x7eace35)) (.fork (.fork (.leaf 0x83c4a3f)
      (.leaf 0x373cdc536e4d463510a9e27749a92100138)) (.leaf 0x8ea60f9))) (.fork (.fork (.fork
      (.leaf 0x25290534111) (.leaf 0x3ed8db934c8d242ee8b0326f0928244c865)) (.leaf 0x251944bd105))
      (.fork (.fork (.leaf 0xa48cbd5) (.leaf 0x3940c5a)) (.leaf 0x8ee22648441fbc348c928))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3834e0b) (.leaf 0x292ba4869153a6c929))
      (.leaf 0x123d38fcdd1)) (.fork (.fork (.leaf 0x447c9c7)
      (.leaf 0x1fa84360e5038c8dd9344cc5b2ee8ba82908912)) (.leaf 0x897dfb7))) (.fork (.fork (.fork
      (.leaf 0x139f041c08f) (.leaf 0x895cfc13420a3f26f4912)) (.leaf 0x4a1d133)) (.fork (.fork
      (.leaf 0x20f92ef4b93) (.leaf 0x4ee13b64ed13b2)) (.leaf 0x4ec925e4428fb63438913)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7eb5fa7) (.leaf 0x7911e427901e3c)) (.leaf 0x9f3ce95)) (.fork
      (.fork (.leaf 0x3a44b0d) (.leaf 0xfce3f10fc03ee8dbe2eb0b932e28b072c0807b))
      (.leaf 0x27bd89b6259))) (.fork (.fork (.fork (.leaf 0x4ec4913)
      (.leaf 0x4394e9a3a18e3336e4b8f)) (.leaf 0x49bd25d)) (.fork (.fork (.leaf 0x1e7734cccd5)
      (.leaf
      (words [0x9d2e54b072a1899e, 0xcd123420c5b2ee8b, 0xe68fcc3e94e8334b, 0x48959fdf7ee1fa27,
      0x66a94b2528949a3b, 0x9efa]))) (.leaf 0xa4927d099f25283a5ca98))))))

/-- A part of `db6_6`. -/
def db6_6_48 : Bank ℕ :=
  .fork db6_6_46 db6_6_47

/-- A part of `db6_6`. -/
def db6_6_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0x23d68f323c23e8cba8))
      (.fork (.leaf 0x8954d13) (.leaf
      (words [0xcf3470d12247c915, 0x10e23f10fba38ecd, 0xe3538649e125a446, 0x683d13b94ed93904,
      0x8ec6114844a0f])))) (.fork (.fork (.leaf 0x7e6c90f)
      (.leaf 0x3a68e8e3a28e8636e4b0c2c08a912a389e026f0840)) (.leaf 0x1fad4ee5383))) (.fork (.fork
      (.fork (.leaf 0x891e245) (.leaf 0x447407d)) (.leaf 0x4944fa9)) (.fork (.fork
      (.leaf 0x110d2ef4b1d) (.leaf 0xe3336fc9bc26a09a5)) (.leaf 0x252d8f6639f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3e2cf89) (.leaf 0x84020fe7f05faa7e80fa33e2ce4f36fca37))
      (.leaf 0x4f14ddd)) (.fork (.fork (.leaf 0x4e9c9dd)
      (.leaf 0x44a10a642690904220b0726a48470534139026408f)) (.leaf 0x25137f2df9f))) (.fork (.fork
      (.fork (.leaf 0x35c0c3) (.leaf 0x7ef9fb47ea9fa04e112304370f8b38ccb8f)) (.leaf 0x1fb9447d0db))
      (.fork (.fork (.leaf 0x89b4b9d) (.leaf 0x13bc4ec8ddc37689da)) (.leaf 0xe283878e143828b07)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb4bab) (.leaf 0x20fd)) (.fork
      (.leaf 0xfa3393cdb9) (.leaf 0x13d1))) (.fork (.fork (.leaf 0xd312a249af)
      (.leaf 0x290e9f3a7be4458fc53518d322a78a8e277899f04e008f)) (.leaf 0x292b4fad3c9))) (.fork
      (.fork (.fork (.leaf 0x2f0411d) (.leaf 0x898a10e3494926)) (.leaf 0x23a53ee4fa5)) (.fork
      (.fork (.leaf 0x7344b8f) (.leaf 0x1381)) (.leaf 0xa49e67f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e6d397) (.leaf 0x1253)) (.leaf 0x894ce49)) (.fork (.fork (.leaf 0x999ca8b)
      (.leaf 0x23b248f50e33e8ce5138ecd0f2c1c9e026f4099023c07b)) (.leaf 0x268184ce0ff))) (.fork
      (.fork (.fork (.leaf 0x342490f) (.leaf
      (words [0xcf3714bd12e28a91, 0xcf8a3a3ce8338dcd, 0xe693e74f753c94eb, 0x47f71fd67ef9fb87,
      0x25198eea3b]))) (.leaf 0x4ea5255)) (.fork (.fork (.leaf 0x445cd1b)
      (.leaf 0x23a483e110843e50d93924e372efcbad2e74a34)) (.leaf 0x4479114442910037249c6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2910a422900a3e)
      (.leaf 0xfc63478bca2488125)) (.fork (.leaf 0x266934b4d0f) (.leaf 0xdbf))) (.fork (.fork
      (.leaf 0x9f2491f) (.leaf 0x291ca468fd124a0926)) (.leaf 0x225d4f0539b))) (.fork (.fork (.fork
      (.leaf 0x94be52d) (.leaf 0x99d4145)) (.leaf 0x1fa13ec4f8b)) (.fork (.fork
      (.leaf 0x13b12ef4b35) (.leaf 0x4ed0fd03f38fba3498d08316cbb42c1c9cc27289bd))
      (.leaf 0x9f16523)))) (.fork (.fork (.fork (.fork (.leaf 0x111a44611164451112) (.leaf 0x1a2d))
      (.leaf 0x795ce2b)) (.fork (.fork (.leaf 0x7ecca37)
      (.leaf 0xdda3724dbf316cb072c0ca36274c9cd26a4099023c07b)) (.leaf 0x895e10b))) (.fork (.fork
      (.fork (.leaf 0x2283053c0ff) (.leaf 0x32e4c612bf49af)) (.leaf 0x23b5448d0f7)) (.fork (.fork
      (.leaf 0x99ecbbf) (.leaf 0xfa43940c5a2c1cb03)) (.leaf 0x8e8a24e83e9fa63444912))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x351cd43) (.leaf 0x3944e3e38d8e34)) (.fork
      (.leaf 0x11353a34dc5) (.leaf 0x2683))) (.fork (.fork (.leaf 0x10f929549c9)
      (.leaf 0x4ef910a44090fe3770dda3764dc62eccb302cb8b0d27709af24a008e)) (.leaf 0x8455fb9)))
      (.fork (.fork (.fork (.leaf 0x126b049c087) (.leaf 0xf8b391ce372e3cb342c34a37))
      (.leaf 0xa43cfd1)) (.fork (.fork (.leaf 0x1fbf2f4cb8f) (.leaf 0x2c70b1a))
      (.leaf 0x4e192324378f8a)))) (.fork (.fork (.fork (.fork (.leaf 0x1e3078b9e2c78a9e28)
      (.leaf 0x4fa93e84f993e4)) (.leaf 0x99c4e8d)) (.fork (.fork (.leaf 0x385cb0d)
      (.leaf 0xfd03f38fc43f00fbb3ec0e9638f4dbe343cbc82c98b072c08a8a290007b)) (.leaf 0x898e24d)))
      (.fork (.fork (.fork (.leaf 0x49dc92d) (.leaf
      (words [0x8c2bf49e02480915, 0x8bc92ef8baa2e70b, 0xa2cdd73464d12343, 0xa3ee4fb63e6cf913,
      0x39449f927c4978fb, 0xd13cc4f053ae4e59, 0x94923b089da1307e, 0x209f467be9eea680, 0x29])))
      (.leaf 0x23bd49e524d)) (.fork (.fork (.leaf 0x7374ccd)
      (.leaf 0xa47a3d08f2a27b897e24e893212283d4e8e34e4a92)) (.leaf 0xa4527c099b25183a0ca88))))))

/-- A part of `db6_6`. -/
def db6_6_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4927)
      (.leaf 0xa49291aa440fcd2f38926)) (.fork (.leaf 0x8f3cd3b) (.leaf
      (words [0x112f109202470915, 0xcd263490d1c3448d, 0xf00fba38ecdcf370, 0x444190e23f34fc43,
      0x3c04e41386496912, 0x9211483da0f47eb1, 0x23a789])))) (.fork (.fork (.leaf 0x8ed492b)
      (.leaf 0x9492522948251e)) (.leaf 0x21054ef538b))) (.fork (.fork (.fork (.leaf 0x8e963a3)
      (.leaf 0x5dec0af)) (.leaf 0x695cfb7)) (.fork (.fork (.leaf 0x12592edcb29)
      (.leaf 0x8ed23963eb8d263488b8a2c1c07b)) (.leaf 0x29138f063b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x109842590944249090) (.leaf 0x9f06116842512a44650e3)) (.leaf 0x387ce0b)) (.fork
      (.fork (.leaf 0x5f74a93) (.leaf 0x17ca59d8e9a35189a8211c139023c07b)) (.leaf 0x27c17f2dfb5)))
      (.fork (.fork (.fork (.leaf 0x1e2903d40df) (.leaf 0xd3d)) (.leaf 0x224f442d0ed)) (.fork
      (.fork (.leaf 0x23bb2f4cbad) (.leaf 0x36fcd0b2edcba92e28b072c0c9c326a099f))
      (.leaf 0xe503918e3c38c8c5b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3364cd5)
      (.leaf 0xa4ae921a454fcd351cb0c)) (.fork (.leaf 0x10e938f4dc9) (.leaf 0x267f))) (.fork (.fork
      (.leaf 0xf9929249bd) (.leaf
      (words [0x932e3cb0d2924916, 0xcdd936fcbce2ec0b, 0xf28fac3e8cf8b393, 0xe7e8d39e4e0110c3,
      0x84020f]))) (.leaf 0x6965a4b))) (.fork (.fork (.fork (.leaf 0x10a502dc07d)
      (.leaf 0x8eb23a23944a52)) (.leaf 0x949cfad)) (.fork (.fork (.leaf 0x1f9b2ec4b8b) (.leaf
      (words [0x1b2ee8a9228d0920, 0x1fcf3ee4e8d38c4d, 0xe9227689d2122848, 0x99a25228f3e3a68,
      0xa47a67c99e267]))) (.leaf 0x9f5e7c3)))) (.fork (.fork (.fork (.fork (.leaf 0x4fad3e5)
      (.leaf 0xe3e38f0e3a)) (.leaf 0x23c33a0ce51)) (.fork (.fork (.leaf 0x32e4b03) (.leaf 0x98))
      (.leaf 0x8ebe257))) (.fork (.fork (.fork (.leaf 0x43348dd) (.leaf 0xc612e2cb272c349d3))
      (.leaf 0x20ff498d23d)) (.fork (.fork (.leaf 0x4f6cd37)
      (.leaf 0x23bc8ee8fc136fcbbe2eb4b072c0c9a4)) (.leaf 0x844210683f20f238eca40)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c0cafd) (.leaf 0xf95)) (.fork
      (.leaf 0x291734ccd25) (.leaf 0xb06))) (.fork (.fork (.leaf 0xb8b28ec9a5)
      (.leaf 0x9f3a6713f2cfc43830dbe3494bd524b09282470915)) (.leaf 0x25134f4d3af))) (.fork (.fork
      (.fork (.leaf 0xa456913) (.leaf 0x38b0e0e36f8b07)) (.leaf 0x210f3f2cf8f)) (.fork (.fork
      (.leaf 0x68a4b8f) (.leaf 0xe50346cbc72e289c3247807b)) (.leaf 0x94be51b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4965255) (.leaf 0x8994fcc3490b9f)) (.leaf 0x1fd13a34e33)) (.fork
      (.fork (.leaf 0x898ca49) (.leaf 0xddd3518d403184a3627749d3270c138023c07b))
      (.leaf 0x83e60f3))) (.fork (.fork (.fork (.leaf 0x291b050c12f) (.leaf
      (words [0x4034c89c326a099f, 0x4e8a3a18e8036e4d, 0x9e93ba3f28fb63a6, 0x9f327ca9f127ba9,
      0xa48a7d]))) (.leaf 0x4495111)) (.fork (.fork (.leaf 0x3424c61) (.leaf
      (words [0xc424a89282480916, 0x4dc3346cd112f18b, 0xf00f8e3e28e3d376, 0x644110fc4378fc33,
      0x24a48d9143449110, 0xd13c04eb139a4e59, 0x8e9a255894a0f67e, 0x9efa3b0])))
      (.leaf 0x23c889d21207f30d3b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38f4e3b) (.leaf
      (words [0x22316cbbe2e80b0d, 0xcfc336fcd473490d, 0x449fbe7ee0fcc3f2, 0xaa4423ba8ed22668,
      0xa4ae91]))) (.leaf 0x12973a6cdcf)) (.fork (.fork (.leaf 0x123328ec9d3)
      (.leaf 0x3e94e363718dc436fcba02cd0a36)) (.leaf 0x8e7df9b))) (.fork (.fork (.fork
      (.leaf 0x2e409b) (.leaf 0x23ae8eb111c443110843f8fd03f28e5238ccd10316c915)) (.leaf 0x4ee5111))
      (.fork (.fork (.leaf 0x21132f54b97) (.leaf 0x59dc139)) (.leaf 0x4f192724478fca3488927))))
      (.fork (.fork (.fork (.fork (.leaf 0x7f55fcf) (.leaf 0x847a11c8462116)) (.leaf 0xa4ace99))
      (.fork (.fork (.leaf 0x3f44bd3) (.leaf 0xfb13e60e833944dbe2eb4b8c2c1cb02))
      (.leaf 0x292189f6265))) (.fork (.fork (.fork (.leaf 0x5a3489b)
      (.leaf 0x251a945a5128f1639f89b20f17f10d2f)) (.leaf 0x29234a4d273)) (.fork (.fork
      (.leaf 0x7efcd27) (.leaf
      (words [0x4c28e09d4247c865, 0x8b072c0ca9e2a70a, 0x4bcd1c3448bba2e2, 0x336fcd4134e4d323,
      0xf873918e3d38c8dc, 0x891063ed8fb23eb0, 0x49d914344a912444, 0xb87ea93b64e1d278,
      0xa24c8451fc67ef9f, 0xf123b08e9a268899, 0x49a0a66a8f3a3c68, 0xa47a7d])))
      (.leaf 0x3a68e903a18dbf2c30864))))))

/-- A part of `db6_6`. -/
def db6_6_51 : Bank ℕ :=
  .fork db6_6_49 db6_6_50

/-- A part of `db6_6`. -/
def db6_6_52 : Bank ℕ :=
  .fork db6_6_48 db6_6_51

/-- A part of `db6_6`. -/
def db6_6_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x213284a211e3e44b98))
      (.fork (.leaf 0x8484d37) (.leaf 0x9f5266f8e9a27b89a224a847611684121027ea8fc4391cd0f2f20bbf)))
      (.fork (.fork (.leaf 0x1e4b243c8dd)
      (.leaf 0xa45a7c19a0251a89da27489b2266893a24c8920fb93a0ce452ef8a8a2930916))
      (.leaf 0x1f9b4eb5383))) (.fork (.fork (.fork (.leaf 0x849e123) (.leaf 0x43dc07b))
      (.leaf 0x4474fcd)) (.fork (.fork (.leaf 0x11032eccb1d) (.leaf 0xd253470d12316c9ae))
      (.leaf 0x25238f3e39f)))) (.fork (.fork (.fork (.fork (.leaf 0x3a64e95)
      (.leaf 0xa4ae9218ed1fbd3ea4e50316cba92c349bd)) (.leaf 0x4ec4ddd)) (.fork (.fork
      (.leaf 0x139529249db) (.leaf 0xe8434ccb072a289bd26bc14d04e4099)) (.leaf 0x7ee5f9b))) (.fork
      (.fork (.fork (.leaf 0x18d903d40b7) (.leaf 0x23b3844a0fe38f4bc92ec8bb02e80b8c2bf49a5))
      (.leaf 0x1fb144550d9)) (.fork (.fork (.leaf 0x22572f14b9f) (.leaf
      (words [0x3b27749c7247c90c, 0x8bb42ec0ba02a48a, 0x73cd41343cc612ee, 0x3ebcf9b3a38dd73,
      0xd93f10fba3ec8fb, 0xe125a490114343f1, 0x7ea93e04f013b649, 0x5884b9fda7f49fd0,
      0x25228f663a68e7e2, 0x291e99e266f94a]))) (.leaf 0x191e5f296765488a89))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e5cb93) (.leaf 0x20ef)) (.fork (.leaf 0x389cdb9)
      (.leaf 0x2271))) (.fork (.fork (.leaf 0x28e49af) (.leaf 0x99c4e8e)) (.leaf 0x27cb4f853c1)))
      (.fork (.fork (.fork (.leaf 0x2a7c14f) (.leaf 0x23a889521007eb0d11)) (.leaf 0x23973ebcfa3))
      (.fork (.fork (.leaf 0x6e2cb9d) (.leaf 0x110d)) (.leaf 0xa456667)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e15383) (.leaf 0x4ec4916)) (.leaf 0x21213a2ce3d)) (.fork (.fork
      (.leaf 0x944ca87) (.leaf 0x2c08099023c07b)) (.leaf 0x266d847e0ff))) (.fork (.fork (.fork
      (.leaf 0x2ec4909) (.leaf
      (words [0x9e24a8916210007b, 0xcbd22ef8a8e270c9, 0x51cd4034e0d11341, 0x93a60e8c3768db93,
      0x67899da66a3f2cfb, 0xa47a7d69efa]))) (.leaf 0x292944f511d)) (.fork (.fork (.leaf 0x43fcd05)
      (.leaf
      (words [0xd424a89202458915, 0x8bc42ef8a4228e09, 0x4e4d363490d112f1, 0x538f4e31373cdc33,
      0xfc33f00fba3a2ce4, 0xd124441910443b0, 0x4e1d27e49f125845, 0x688481fb47ec93c0,
      0x23ce8ec23a68e5e2, 0xa4827be9a0]))) (.leaf 0x3f40fc63ef0fb236fc9c2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28c4a2b) (.leaf 0xf8a38d8b8e28e80e9)) (.fork
      (.leaf 0x2527350cd0b) (.leaf 0x2c1cb03))) (.fork (.fork (.leaf 0x99c4913)
      (.leaf 0x25269448fb1)) (.leaf 0x22534edd39b))) (.fork (.fork (.fork (.leaf 0x9466515)
      (.leaf 0x8f4c14f)) (.leaf 0x3e94f87)) (.fork (.fork (.leaf 0x13ab2eccb31)
      (.leaf 0x7e79f9a3f40fce3ee8e5138f8c5b2ed0b9d2c1ca3a26a099e)) (.leaf 0x99fe527)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43f50fb) (.leaf 0x1cf3)) (.leaf 0x1ce13914e1d)) (.fork (.fork
      (.leaf 0x292ca37) (.leaf 0xe5138f8a4c26a4099)) (.leaf 0x89160f1))) (.fork (.fork (.fork
      (.leaf 0x211704e40f5) (.leaf 0xd0a2ed890d)) (.leaf 0x23a7443d0fd)) (.fork (.fork
      (.leaf 0x99a4bbb) (.leaf 0x3e90e5036fcc5a2c1cb03)) (.leaf 0x8e6224483c1f9c341c908))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34bcd2d) (.leaf 0x2924a46a91084521123f2cf8e38e8929))
      (.fork (.leaf 0x4464dc9) (.leaf 0x13d2))) (.fork (.fork (.leaf 0x10e529049c9)
      (.leaf 0x83c938c44090fe3f34e3d2e48b2027309c9)) (.leaf 0x83ddf9b))) (.fork (.fork (.fork
      (.leaf 0x11e90294087) (.leaf 0x3ed8d0e2ee8912)) (.leaf 0x9f2cfc5)) (.fork (.fork
      (.leaf 0x1fbd2f44b8b) (.leaf 0xddc2cd09e0)) (.leaf 0x2cd0b2a2c80b02)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1ba66e91ba26e81b9e) (.leaf 0x4d7935c4d69358)) (.leaf 0x94b4e99)) (.fork
      (.fork (.leaf 0xdcd2c94b07) (.leaf 0x17b1)) (.leaf 0x252589ee249))) (.fork (.fork (.fork
      (.leaf 0x123f) (.leaf
      (words [0x3827349a92694920, 0x4ba12e48b212948a, 0x3790d83944d192f2, 0x249b524e43d90e44,
      0xe4273b9b9a69193a, 0xea3b28ec23a87ed1, 0x8f623ce8f123bc8e]))) (.leaf 0x239b495d24d)) (.fork
      (.fork (.leaf 0x1a8134e4cb7) (.leaf
      (words [0x4c28e0a3627249bd, 0xcd263490d112f10a, 0xe38f8a3e20e4538c, 0x63f34fc03edcfa23,
      0x2688972248844139, 0x8ea2]))) (.leaf 0x23b48eaa3a08e58e53))))))

/-- A part of `db6_6`. -/
def db6_6_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x245c915)
      (.leaf 0x9f427c69ef0fc32f1091c)) (.fork (.leaf 0x8ed4d23) (.leaf 0x3a0cdbf3168b03267c13b)))
      (.fork (.fork (.leaf 0x226f) (.leaf 0x27d09f3a66a99a0fb93a38db93490928))
      (.leaf 0x20f54e9d38b))) (.fork (.fork (.fork (.leaf 0x89f627b) (.leaf 0x5374099))
      (.leaf 0x4f14fd1)) (.fork (.fork (.leaf 0x12452e84b29) (.leaf
      (words [0x9f2c0ca3e26a007b, 0x4d12342cc5b2ec0b, 0xebce4538e8e33373, 0x844110fe4378fc43,
      0x38749e124048bd11, 0xa239e8e5a0f87ea9, 0x8e]))) (.leaf 0x27c78f2e3ad)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3f40fce3f30fca) (.leaf 0x27ce9ee8fc23f00d392f1091c))
      (.leaf 0x5e3ce45)) (.fork (.fork (.leaf 0x58b4a39)
      (.leaf 0x13d04a491283744dbe2c34a8a27509a9)) (.leaf 0x267f7f6dfa9))) (.fork (.fork (.fork
      (.leaf 0x1ce303fc0d7) (.leaf 0x291aa440fcd2a789c3267c926)) (.leaf 0x211144850e5)) (.fork
      (.fork (.leaf 0x23b32f1cbad) (.leaf 0x3ebcbb5)) (.leaf 0x2960a4e2910a3a26a4846))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3248c903238c8c)
      (.leaf 0x9f5e3d63f0cdbf34f0d323464bc92e80afd2488920)) (.fork (.leaf 0x10df38dcdc5)
      (.leaf 0x9ca))) (.fork (.fork (.leaf 0x271c9bd) (.leaf 0x8ed0e5038dce32316cb0d293085f))
      (.leaf 0x68e5a2f))) (.fork (.fork (.fork (.leaf 0x3f1c127) (.leaf 0x2114842a10083d8e3d))
      (.leaf 0x3f44fb3)) (.fork (.fork (.leaf 0x7994bd1) (.leaf 0xe503184b8a2cd4b0728d89a9))
      (.leaf 0x9f167bb)))) (.fork (.fork (.fork (.fork (.leaf 0x13d64f513d24f413ce)
      (.leaf 0xbc82f18bc4)) (.leaf 0x8ecce53)) (.fork (.fork (.leaf 0xc5b2c1cafd)
      (.leaf 0x3e28b07211c099023c07b)) (.leaf 0x292b84c6113))) (.fork (.fork (.fork
      (.leaf 0x3ec490f) (.leaf 0x127e3760dc436f8d472c349d0)) (.leaf 0x1fd54a3522f)) (.fork (.fork
      (.leaf 0x4ec4d11) (.leaf
      (words [0x1c2e80a842930920, 0x4f9b3a0ce4734bcd, 0x44910b4388fc43f0, 0x87ed9fb444b912a4,
      0x2528481fd27f41fc, 0xca3b08e5e2868972, 0xa4ae91ea4727d48e])))
      (.leaf 0x7ee9fb07e99f9c38c4a34)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a4ca91) (.leaf 0xf9f)) (.fork (.leaf 0x27cf351cd19) (.leaf 0xa9f))) (.fork (.fork
      (.leaf 0xb3127849a5) (.leaf 0x27ce9eea6703f2cfc43a38dbe2f5492c24a0915))
      (.leaf 0x23d74f9d3a1))) (.fork (.fork (.fork (.leaf 0x9f567d1) (.leaf 0x4ee12644440915))
      (.leaf 0x20f13eb4f8f)) (.fork (.fork (.leaf 0x54fcb3f) (.leaf 0xe503428b0726a407b))
      (.leaf 0x9486513)))) (.fork (.fork (.fork (.fork (.leaf 0x12464911242490123e)
      (.leaf 0x83e4bbf)) (.leaf 0x7efce35)) (.fork (.fork (.leaf 0x21232a3ca3f)
      (.leaf 0x3730b0727449a9211c099023c07b)) (.leaf 0x8ed6115))) (.fork (.fork (.fork
      (.leaf 0x27bb04e4127) (.leaf 0xdb9341ccb82f44bba2bf499e2470908)) (.leaf 0x252b450d107))
      (.fork (.fork (.leaf 0xe0b32ecc61) (.leaf 0x23b48ea23a28e58e5538fcdbf2ea4b072c0ca522690920))
      (.leaf 0x23c689ca11e7f28d2f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38d8e3438c8e30)
      (.leaf
      (words [0x942e3cb072a38912, 0x8d072f48bbb2e84b, 0xe38e903914d11342, 0x8895a1308458fb23,
      0x66f8e9a3a28e7225, 0xa4867c699de]))) (.leaf 0x4994dd1)) (.fork (.fork (.leaf 0x11392a449cd)
      (.leaf 0x3954e3636fcbb22c349af)) (.leaf 0x89f5fd5))) (.fork (.fork (.fork
      (.leaf 0x13c504bc091) (.leaf 0x10f638ccdda3740dc636fc07a)) (.leaf 0x4e850f9)) (.fork (.fork
      (.leaf 0x21032f14b95) (.leaf 0x4ef8fc2346891f)) (.leaf 0x4ec125c4420917)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7efdfbd) (.leaf 0x7f01fbe7ef1fb8)) (.leaf 0xa45ce85)) (.fork (.fork
      (.leaf 0x3ea4bab) (.leaf 0x36f8bac2e28b072c0807b)) (.leaf 0x27cb89d625f))) (.fork (.fork
      (.fork (.leaf 0x4f14929) (.leaf
      (words [0xb72c08a99249c13b, 0xd222f48bd12ef8b, 0xe20e9a3a18dbe350, 0xc44210ef3f10fa93,
      0x29239f4513]))) (.leaf 0x267d4a4d25d)) (.fork (.fork (.leaf 0x7e8cd09) (.leaf
      (words [0xa92930a38247c916, 0xcd1c3448d0f3418b, 0x914e33373cdc336f, 0x8449110643b0fb23,
      0x3b64ed13974e1d27, 0xa22667ef9faa7e79, 0x89]))) (.leaf 0x2a60a8e2a109c32678840))))))

/-- A part of `db6_6`. -/
def db6_6_55 : Bank ℕ :=
  .fork db6_6_53 db6_6_54

/-- A part of `db6_6`. -/
def db6_6_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9)
      (.leaf 0x94ba5249468fad2ed890e)) (.fork (.leaf 0x89acd2f) (.leaf 0x99a8e9b341cbbf2c0c9a4)))
      (.fork (.fork (.leaf 0x83cc90b) (.leaf 0x9eea67a99c26684ec125c4420e8d3a0cdbe3490bb024a0916))
      (.leaf 0x1fb94f2d383))) (.fork (.fork (.fork (.leaf 0x225e897225a8962256) (.leaf 0x4d6408f))
      (.leaf 0x1357)) (.fork (.fork (.leaf 0x111b2f1cb21) (.leaf 0xe333184b8a2c1c07b))
      (.leaf 0x26778f3e3a7)))) (.fork (.fork (.fork (.fork (.leaf 0x3ea4fa5)
      (.leaf 0x122e3e2ce50391ce3f38dcb962e3cb2a2c34a37)) (.leaf 0x13e53a54dd7)) (.fork (.fork
      (.leaf 0x4f149dd) (.leaf 0x26a414d04e4099023c07b)) (.leaf 0x25237f4dfa3))) (.fork (.fork
      (.fork (.leaf 0x1a6b04bc0c1) (.leaf 0x1f9e4e98fb93ec8e333438b8f2c08a55))
      (.leaf 0x1fd7450d0d9)) (.fork (.fork (.leaf 0x23972edcba9)
      (.leaf 0xe5036fcd0b3168b072c0c9a9)) (.leaf 0x1e327379b8a68d8ba1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ef4bbb) (.leaf 0x8ebcfc33940ba8)) (.fork (.leaf 0x3a3cdbf)
      (.leaf 0xddc))) (.fork (.fork (.leaf 0x376c9df) (.leaf 0x27ce9efa7ba3f14d2d))
      (.leaf 0x5f8d53b))) (.fork (.fork (.fork (.leaf 0x34cc13b) (.leaf 0x127849b92644968dcd))
      (.leaf 0x23b93f34fa5)) (.fork (.fork (.leaf 0x787cb8b) (.leaf 0xb1f)) (.leaf 0x99f6673))))
      (.fork (.fork (.fork (.fork (.leaf 0x4eb53a9) (.leaf 0x23b889921107ef0d283498928))
      (.leaf 0x226b3a0ce45)) (.fork (.fork (.leaf 0x9eeca85)
      (.leaf 0x4430fca3f00fac3e8ce5138f8b8b2cbcb0729489da2678099023c07b)) (.leaf 0x27c1847610b)))
      (.fork (.fork (.fork (.leaf 0x376c865) (.leaf
      (words [0xd2bf4a912958a38, 0x8d072f44bb72c74b, 0xa3ce833740dc536f, 0xc43b90e43e70f923,
      0x3af4e79380445910, 0x9d3dd4f313c64f11, 0x7f71fd67ef9fb84f, 0x198f623d28eea3b4, 0x25])))
      (.leaf 0x493522f)) (.fork (.fork (.leaf 0x450cd47) (.leaf 0x498d1104428fb63438913))
      (.leaf 0x4f193bc4ec93a8375c9da)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2960a562950a52) (.leaf 0x10cc42b8b1f)) (.fork (.leaf 0x267b351cd0f) (.leaf 0xa9d)))
      (.fork (.fork (.leaf 0xa43c92b) (.leaf
      (words [0x2724709152430847, 0x8bc52ee8b0227809, 0xa68e963768db9341, 0x445910843f8fc33,
      0x7ce7991a684ee912, 0xa48a]))) (.leaf 0x239d4eb53a3))) (.fork (.fork (.fork (.leaf 0x99e6677)
      (.leaf 0xa43c13b)) (.leaf 0x1fb73f0cf8b)) (.fork (.fork (.leaf 0x13bb2f1cb35)
      (.leaf 0x1fb87e79f9a3944e3b3438c5b2ed0b8b2c1c9a4)) (.leaf 0xa43e513)))) (.fork (.fork (.fork
      (.fork (.leaf 0x44ad129) (.leaf 0xe19)) (.leaf 0x3944e33)) (.fork (.fork
      (.leaf 0x1fcf2a3ca35) (.leaf 0x3768dc336fcb072bf09d4270c99f023c07b)) (.leaf 0x8a0612d)))
      (.fork (.fork (.fork (.leaf 0x46c111) (.leaf 0x1a684f2d35d34a4c612bf4847))
      (.leaf 0x23c344ad0f9)) (.fork (.fork (.leaf 0x9f5cbcb) (.leaf 0x3760dbf3168b0226a0138))
      (.leaf 0x8ec225c8421fb43464920))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3724dc7)
      (.leaf
      (words [0xad2e78b972c1c912, 0x4d0a341cbd22eecb, 0x91cd3c34e0d19344, 0xa7e99fa03ec8f983,
      0x1047f49fb67ed1fa, 0xaa26884c212e845a, 0x944a3b28a1a28489, 0xc89f1267799be516,
      0x27d79f327]))) (.fork (.leaf 0x47bcdcd) (.leaf 0xfcd))) (.fork (.fork (.leaf 0x44349c9)
      (.leaf 0x3f34e363768dbf2eccb0d27709af)) (.leaf 0x892dfa3))) (.fork (.fork (.fork
      (.leaf 0x134d02dc091) (.leaf 0x1f9a496d24d3418d04)) (.leaf 0xa4acfcf)) (.fork (.fork
      (.leaf 0x2e74b93) (.leaf 0x124a43d8fa2)) (.leaf 0x4e8124c43e0fa4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x79cde71) (.leaf 0x6e21b866e09b80)) (.leaf 0x9eece81)) (.fork (.fork
      (.leaf 0xe492e84b0d) (.leaf 0x3f34f9138f4d062f20bbe2c1ca40)) (.leaf 0x266d89c6255))) (.fork
      (.fork (.fork (.leaf 0x137f) (.leaf
      (words [0xa82c08a99249c14d, 0xbd22f44bbe2ed0b, 0xa68e863734dbe350, 0x349f91084394fc43,
      0x292]))) (.leaf 0x25194a0d259)) (.fork (.fork (.leaf 0x1e4f341ccd9)
      (.leaf 0x3a0ce523940b03267c13b)) (.leaf 0xa4727c899d25203a34a90))))))

/-- A part of `db6_6`. -/
def db6_6_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bd) (.leaf 0xb0c2c089a4)) (.fork
      (.leaf 0x343cd05) (.leaf 0x3e2c9bc26a09a5))) (.fork (.fork (.leaf 0x24b490f)
      (.leaf 0x5f640af)) (.leaf 0x210f4f1d38b))) (.fork (.fork (.fork (.leaf 0x8ece3ad)
      (.leaf 0x69d4139)) (.leaf 0x6f04fcd)) (.fork (.fork (.leaf 0x4a4cb27)
      (.leaf 0x3f44fcc349cb9f28f8a372100091)) (.leaf 0x29278f5e3b9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x436d0d9) (.leaf 0x1e5b)) (.leaf 0x696ce0f)) (.fork (.fork (.leaf 0x285ca0d)
      (.leaf 0x3944e32373cdbf2c9c9c3)) (.leaf 0x27d77f6dfb7))) (.fork (.fork (.fork
      (.leaf 0x1e7104e40df) (.leaf 0x1289)) (.leaf 0x227544d50ed)) (.fork (.fork (.leaf 0x2f1cbb3)
      (.leaf
      (words [0xa02e70a92247c865, 0x8d3234bcd1c3444b, 0x4b912a3f10fc13a3, 0x87f21faa4e5d3874,
      0x3a689da25c892610, 0x666f8f1a3c48ec2, 0x291e9f]))) (.leaf 0x43d90ec43890d8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x342cd09) (.leaf 0x3490d1a344cd06)) (.fork
      (.leaf 0x10fd3944dc9) (.leaf 0xe8b))) (.fork (.fork (.leaf 0x2a4c9c3)
      (.leaf 0x3ea4f8e38c4dbf2f1cb932e3cb0d28dc9bd)) (.leaf 0x20fb6ea5b81))) (.fork (.fork (.fork
      (.leaf 0x10f7041c07b) (.leaf 0x9f5a7cc9f08fc1)) (.leaf 0x99bcfbb)) (.fork (.fork
      (.leaf 0x1f9b2eccb8f) (.leaf 0x43d8e333768dd03718dbf)) (.leaf 0xa466913)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5f157c3) (.leaf 0x43790dc43690d8)) (.leaf 0x23d73a5ce51)) (.fork
      (.fork (.leaf 0xd0b2eccb03) (.leaf 0xb9)) (.leaf 0x8f46275))) (.fork (.fork (.fork
      (.leaf 0x43fc90f) (.leaf
      (words [0xb7276c91c210008f, 0x8d473438bd12f10b, 0xf10fb63a2ce8336f, 0x44ec125c43b90e43,
      0x291399a13c]))) (.leaf 0x21334a4d23d)) (.fork (.fork (.leaf 0x3354cb7)
      (.leaf 0x3a0ce502c0c9c3)) (.leaf 0x898a258893a2443914a48)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c9cb25) (.leaf 0xa4ae921a4567d79f1a7c18f6e3c48ecca8a246012f)) (.fork
      (.leaf 0x2923351cd25) (.leaf 0x266f))) (.fork (.fork (.leaf 0x2ec499f)
      (.leaf 0x9f3a7ba3f14d18)) (.leaf 0x4f0d3b1))) (.fork (.fork (.fork (.leaf 0xa4ae927)
      (.leaf 0x1d066ec8bc9)) (.leaf 0x22473ebcf9b)) (.fork (.fork (.leaf 0x692cbb7)
      (.leaf 0x3940c6126a407b)) (.leaf 0x9eee66f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x127849d927449c9270) (.leaf
      (words [0x3628d09a8267890a, 0x8bc82efca9e2900a, 0xe44e3d38ccd0f341, 0x48401fb47ea9fa03,
      0x9f3a3ba8ed225]))) (.leaf 0x83d4e3f)) (.fork (.fork (.leaf 0x8e5ca57) (.leaf
      (words [0x26248091c2458138, 0x8a4c28f89dd24a89, 0xe84b8f2c08a922a3, 0x53470d182ed0baa2,
      0xe4538f4e333714d2, 0x10fc03ed8fa93a0c, 0x4f0124044a90ed3f, 0x48845210483da0f0,
      0xa3ba8ec23a68e922, 0xf5268099c2666946, 0x29169]))) (.leaf 0x251f84860f5))) (.fork (.fork
      (.fork (.leaf 0x2754847) (.leaf
      (words [0x9929589d327309ca, 0x8d402f54b0d2bf4a, 0x390f923e2ce8f36f, 0x44f9138049f90ee4,
      0x29158f623b]))) (.leaf 0x27bb44ad115)) (.fork (.fork (.leaf 0xe8d34f4c61) (.leaf
      (words [0x4228e09bc267c13b, 0xca922a20a4c2920a, 0xea4b8f2cd4b072c0, 0x33764dbf34d8d0a2,
      0xe83394ce4538f4e3, 0xd27c48d91433a2c, 0x9f5268094a23db8f, 0x2928])))
      (.leaf 0x24b0922246090e2194846))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3944e4f)
      (.leaf 0x8ed1f9e3950e50316c864)) (.leaf 0x138338dcddd)) (.fork (.fork (.leaf 0x127d2a149d1)
      (.leaf 0xe3636fcb0d29509af)) (.leaf 0x8ee5fbd))) (.fork (.fork (.fork (.leaf 0x2e40a5)
      (.leaf 0x3ea4e332c08a55)) (.leaf 0x42a5095)) (.fork (.fork (.leaf 0x22452ec4b9d)
      (.leaf 0x4ee0fba2efcbba2780912)) (.leaf 0x4f7128844d0d38)))) (.fork (.fork (.fork (.fork
      (.leaf 0x83fe0fb) (.leaf 0x89f227a89da274)) (.leaf 0x10c3)) (.fork (.fork (.leaf 0x434cb21)
      (.leaf 0x8f4cf8e36f8b8a)) (.leaf 0x8ebe39b))) (.fork (.fork (.fork (.leaf 0x1a5924548bb)
      (.leaf
      (words [0xbe27809de2458912, 0xcfb9375cd2f3444b, 0xf293ae4eb13954e1, 0xa7e993e14f493cc4,
      0x24e83e9fc87eb1fa, 0x26808f1226c89aa]))) (.leaf 0x4de535b)) (.fork (.fork (.leaf 0x83d4d0b)
      (.leaf 0x3a0ce502c0c13b)) (.leaf 0x6a21a7e69d08b8))))))

/-- A part of `db6_6`. -/
def db6_6_58 : Bank ℕ :=
  .fork db6_6_56 db6_6_57

/-- A part of `db6_6`. -/
def db6_6_59 : Bank ℕ :=
  .fork db6_6_55 db6_6_58

/-- A part of `db6_6`. -/
def db6_6_60 : Bank ℕ :=
  .fork db6_6_52 db6_6_59

/-- A part of `db6_6`. -/
def db6_6_61 : Bank ℕ :=
  .fork db6_6_45 db6_6_60

/-- A part of `db6_6`. -/
def db6_6_62 : Bank ℕ :=
  .fork db6_6_30 db6_6_61

/-- A part of `db6_6`. -/
def db6_6_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x74c9d2874788ce)) (.fork
      (.leaf 0x83e4d11) (.leaf 0x3940b03))) (.fork (.fork (.leaf 0x69ec8bf)
      (.leaf 0x99fd1083f10fb93a2ce8336f8d472f48bd12eecbb52e2c9272458912243c90c))
      (.leaf 0x1a574ecd359))) (.fork (.fork (.fork (.leaf 0x210a84221068412102)
      (.leaf 0x8ea23a68e923a2)) (.leaf 0x438cf8f)) (.fork (.fork (.leaf 0x10dd2e3cb1f)
      (.leaf 0x36f8b07269407b)) (.leaf 0x8ef6397)))) (.fork (.fork (.fork (.fork (.leaf 0x394ce51)
      (.leaf 0xa4ae9218ed1fbd7ee0f8a3940e32316cba92c349c3)) (.leaf 0x138d38f4dd9)) (.fork (.fork
      (.leaf 0x128d2a4c9d5) (.leaf 0xe3638c8db83168b06)) (.leaf 0x8ef5fc1))) (.fork (.fork (.fork
      (.leaf 0x165d04740a5) (.leaf
      (words [0xd42a50a92295492c, 0x8e803954e3336e4b, 0xf2cfc53a58e863a0, 0xd8ea5fd47f49fa63,
      0x92a9f3a7c8948a3a, 0x2]))) (.leaf 0x1a8144d50b3)) (.fork (.fork (.leaf 0x22492ed4ba1)
      (.leaf 0x13c44e98dbf2c189c3)) (.leaf 0x4f9929244f8d42))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b31) (.leaf 0x1fbb)) (.fork (.leaf 0x29233504d29) (.leaf 0xdc7))) (.fork (.fork
      (.leaf 0x2a549a5) (.leaf 0x9f5e7ce9eea6703f40dbe24b0928)) (.leaf 0x4f1d3b1))) (.fork (.fork
      (.fork (.leaf 0x22ac0af) (.leaf 0x3950e36316c864)) (.leaf 0x224d3edcf9b)) (.fork (.fork
      (.leaf 0x694cbb5) (.leaf 0x394007b)) (.leaf 0x9f16671)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49dd275) (.leaf
      (words [0xc8247c9150534145, 0x4a5527589d427289, 0x470d122efcba92c8, 0xe43d8fc43714d403,
      0x38049f924248e111, 0xa625384260fb4f71, 0x27cb8e]))) (.leaf 0x83e4e3d)) (.fork (.fork
      (.leaf 0x8ea4a59) (.leaf
      (words [0x4829089ca249891c, 0xbad2e5cb072958a, 0x494d1b3460d0f2ed, 0x3944e4738ecdc53,
      0x10443f50e33f10fc, 0xf9fb07eb112a4489, 0x8962244848a0f47e, 0x27d48ea239c])))
      (.leaf 0x2525849e0f5))) (.fork (.fork (.fork (.leaf 0x22a4847)
      (.leaf 0xa455fbc7ee0f8a3a3ce37351cb8c)) (.leaf 0x27c144bd119)) (.fork (.fork
      (.leaf 0xe993514c61) (.leaf 0x3ebcfa93954e3d3428d08316cbb02ea4b072c0c865))
      (.leaf 0xbd22f20bbe2ed0b07)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x272c9c9)
      (.leaf 0x36f89c2)) (.fork (.leaf 0x34a4d0b)
      (.leaf 0x23b08eb93be43d8fc03764bc92eecb3029509d127289bd))) (.fork (.fork (.leaf 0x944c90d)
      (.leaf 0x13e04a31138)) (.leaf 0x21194f4538b))) (.fork (.fork (.fork
      (.leaf 0x23bc8eea3b88eda3b4) (.leaf 0x6f7c14f)) (.leaf 0x73f4fb7)) (.fork (.fork
      (.leaf 0x13832e2cb31) (.leaf 0x351cb072c08a9c26a007b)) (.leaf 0x29278f6e3bd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x437d0dd) (.leaf 0x1e29)) (.leaf 0x69bce0f)) (.fork (.fork
      (.leaf 0x6964a0f) (.leaf 0x83ea0f87ed1fb23924d263420c5b)) (.leaf 0x29157f25fc1))) (.fork
      (.fork (.fork (.leaf 0x3fc0eb) (.leaf 0x69a0fb736e4cd7)) (.leaf 0x2285450d0f1)) (.fork (.fork
      (.leaf 0x9454bb1) (.leaf 0x34bccd632ecc6126bc13b)) (.leaf 0x492924048d922c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x344cd0f)
      (.leaf 0x27d749f92664448d472f1cb0d27809de27309ca248414d)) (.fork (.leaf 0x43fcdc9)
      (.leaf 0x2121))) (.fork (.fork (.leaf 0x27749c9) (.leaf 0xe532950a52)) (.leaf 0x78edcdf)))
      (.fork (.fork (.fork (.leaf 0x1109047407b)
      (.leaf 0x8f623ce8f123ba8ec23a68e71e4273b9b9a69198f25e7964a53d93a249390fa)) (.leaf 0x99dcfbb))
      (.fork (.fork (.leaf 0x1fa12ed4b8f) (.leaf 0x44ac13b)) (.leaf 0xa49e913)))) (.fork (.fork
      (.fork (.fork (.leaf 0x193064b992c64a9928) (.leaf 0x43f10fa43e10f6)) (.leaf 0x23d93a6ce53))
      (.fork (.fork (.leaf 0xd192f14afd) (.leaf 0x1627)) (.leaf 0x895e245))) (.fork (.fork (.fork
      (.leaf 0x4424915) (.leaf 0x1f9a49b511e4360fca3f0cf8b36f8d223464bc92edcb272bf4927248008f))
      (.leaf 0x224b4965245)) (.fork (.fork (.leaf 0x68f4cbb)
      (.leaf 0x3e48e833948e5038ccbbe2e4cb8f2c0c9a4)) (.leaf 0x89a225e895224a3914a4e))))))

/-- A part of `db6_6`. -/
def db6_6_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x233c8cd)
      (.leaf 0x94ba5249468faf2ed890e)) (.fork (.leaf 0x89d4d39)
      (.leaf 0x3ebce8336fcd1c2efcb03269013b))) (.fork (.fork (.leaf 0x840c91d)
      (.leaf 0xe8e36e4d112eeca9f26a4915)) (.leaf 0x1fc74f4d383))) (.fork (.fork (.fork
      (.leaf 0x2268899a264898a260) (.leaf 0x4ddc08f)) (.leaf 0x4e1cf8b)) (.fork (.fork
      (.leaf 0x11212f44b1d) (.leaf 0x3184b8a2c1c07b)) (.leaf 0x267f8f5e3a5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ec4fad) (.leaf 0x138048e111c43f90e443690d83e10e3f38dcdda2e3cb0d28f885f))
      (.leaf 0x13e93a64ddb)) (.fork (.fork (.leaf 0x13dd2a449dd) (.leaf 0x38ccdbf2958a52270c9a5))
      (.leaf 0x25277f6dfa1))) (.fork (.fork (.fork (.leaf 0x1b7703a40cd)
      (.leaf 0x1f9e3eecf8b3a08e332e3cb02)) (.leaf 0x43b50e3)) (.fork (.fork (.leaf 0x239f2ed4bab)
      (.leaf 0x20f683d13aa4958fb23eb8f8f3418d042ec8b25)) (.leaf 0x7951d006eb1a583ee0bbb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4)
      (.leaf 0x27d79f2a7c08eb9fda3f0ce973a18e842f1014d)) (.fork (.leaf 0x3764dc5) (.leaf 0x13d5)))
      (.fork (.fork (.leaf 0x38d4a39) (.leaf 0x9f38fc534c8a9f2a60a8727809a9)) (.leaf 0x64dd68f)))
      (.fork (.fork (.fork (.leaf 0x372407d) (.leaf 0x12664970dd1)) (.leaf 0x23b53f34fa9)) (.fork
      (.fork (.leaf 0x78bcb97) (.leaf 0x4e5cb9f2e50b34)) (.leaf 0xa4467bd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4ed53b3) (.leaf 0x8c623108c2)) (.leaf 0x22753a2ce47)) (.fork (.fork
      (.leaf 0x9f14a8f) (.leaf 0x13c24ee0dcd2cc0b0727689bd2694099023c07b)) (.leaf 0x27cb84a6109)))
      (.fork (.fork (.fork (.leaf 0xe13230c85f)
      (.leaf 0x4e7938043b8f8e3e28f8838d8e3236e4b8c2bf49db)) (.leaf 0x1f9b496522f)) (.fork (.fork
      (.leaf 0x4974d0f) (.leaf 0xa45266f8ec639a8e5a253842e0f57f20e8334bca88))
      (.leaf 0x4f193bc4ec93a837649da)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2964a53) (.leaf 0x22748480d3b)) (.fork (.leaf 0x267b351cd11) (.leaf 0xe3f))) (.fork
      (.fork (.leaf 0xa464927) (.leaf 0x13dc44f0dbe351ccd82c68afd2a449c7217c847))
      (.leaf 0x23a94ee53a1))) (.fork (.fork (.fork (.leaf 0x9a0667f) (.leaf 0xa46c143))
      (.leaf 0x1fc13f44f87)) (.fork (.fork (.leaf 0x13c52f54b2f) (.leaf 0x3eb8b0726a407b))
      (.leaf 0xa46651f)))) (.fork (.fork (.fork (.fork (.leaf 0x44e5133) (.leaf 0x1b77))
      (.leaf 0x7e6ce33)) (.fork (.fork (.leaf 0x1fdb2a6ca37)
      (.leaf 0xe9b373cdc53518d443184a9a27749a9)) (.leaf 0x8e5e0f7))) (.fork (.fork (.fork
      (.leaf 0x251304ec111) (.leaf 0x9ee8dbe3490bbb24a0914)) (.leaf 0x23d7450d0fd)) (.fork (.fork
      (.leaf 0xa43cbd3) (.leaf 0x36fcc5a2c089a8)) (.leaf 0x8eba25a8419fb2346c91e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3744dcd)
      (.leaf 0x292ba4869157f7d3964e31288490923844f10d83a54dcf351cb0c)) (.leaf 0x122d38c4dcd))
      (.fork (.fork (.leaf 0x44449cd) (.leaf 0xfcc38d8dbf2eccb0d26bc864)) (.leaf 0x8935fad)))
      (.fork (.fork (.fork (.leaf 0x136b035c08f) (.leaf 0x891e0f13910e333724d072e3ca48))
      (.leaf 0x48dd0e3)) (.fork (.fork (.leaf 0x20f32eccb95) (.leaf 0x113844d9132))
      (.leaf 0x4eb12584410fb03420909)))) (.fork (.fork (.fork (.fork (.leaf 0x7e85f9f)
      (.leaf 0x6f11bc26f01bbe)) (.leaf 0x9f04e87)) (.fork (.fork (.leaf 0x2ed4b0d) (.leaf
      (words [0x8f2c1ca8a28f8926, 0xbbe2ed0ba12e4cb, 0xa0ce4538f4d252f2, 0x33ee8fb93e44e8b3,
      0x10483da0f03f10fc, 0x6a3ba89221308452, 0x9f526829a0252494, 0xa482916a44a90e])))
      (.leaf 0x267989ee253))) (.fork (.fork (.fork (.leaf 0x139d)
      (.leaf 0x23b07ed1fb27eb1faa3f0cf8638c8d192f24b8e2e28afd270c920)) (.leaf 0x25274a4d255))
      (.fork (.fork (.leaf 0x1e63346ccd9) (.leaf 0x3eb0e523940e332e4cb0729609a8267885e))
      (.leaf 0x29189f126709470e8f))))))

/-- A part of `db6_6`. -/
def db6_6_65 : Bank ℕ :=
  .fork db6_6_63 db6_6_64

/-- A part of `db6_6`. -/
def db6_6_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x228489ea2703e64ba0))
      (.fork (.leaf 0x8924d09) (.leaf 0x3a0cdbf3184bbf2c0c9a9267c13b))) (.fork (.fork
      (.leaf 0x1e5924548dd) (.leaf 0x27ba3a30dbe351cd242f48928)) (.leaf 0x1fa14ebd385))) (.fork
      (.fork (.fork (.leaf 0x213284c212e84b212a) (.leaf 0x442407b)) (.leaf 0x47f4f55)) (.fork
      (.fork (.leaf 0x11072ed4b1f) (.leaf 0xe33316cba92e4cb8f2c1c9a9267807b))
      (.leaf 0x252f8f6e39b)))) (.fork (.fork (.fork (.fork (.leaf 0x3a6ce99)
      (.leaf 0x23b5316cba92c349bd)) (.leaf 0x4f04ddb)) (.fork (.fork (.leaf 0x139f294c9db)
      (.leaf 0x5f997e45f7953b450d0a2428109a42310884218d412c6c0af)) (.leaf 0x7ef5f9f))) (.fork
      (.fork (.fork (.leaf 0x191704bc0b7) (.leaf
      (words [0xa02a28a882954916, 0xcf863a0cbbe2ea0b, 0x93211883d4fba3e8, 0x68f323b38a1224e8,
      0x680946a516944a3d, 0xa45a]))) (.leaf 0x1fb5446d0dd)) (.fork (.fork (.leaf 0x22632f3cb9d)
      (.leaf 0x2921a4725234f813c04ed8e8e375cd3627789dd)) (.leaf 0x23588cc23088b8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e7cb9d) (.leaf 0x11c)) (.fork (.leaf 0xf8b38ccdbf)
      (.leaf 0x10d9))) (.fork (.fork (.leaf 0x295c9af) (.leaf 0x111c4420fc53a34a8e27789a9))
      (.leaf 0x27d14f953bd))) (.fork (.fork (.fork (.leaf 0x2cd4091) (.leaf 0x23b2897a10a7ed8d19))
      (.leaf 0x23973eb4fa9)) (.fork (.fork (.leaf 0x6e94bb5) (.leaf 0x10af)) (.leaf 0xa486671))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e4538b) (.leaf 0x20fe2efcb97)) (.leaf 0x393ce45))
      (.fork (.fork (.leaf 0x947ca8f) (.leaf 0x3f04f8538ccd0e2ee8a34)) (.leaf 0x267984860fb)))
      (.fork (.fork (.fork (.leaf 0x2f3c927) (.leaf
      (words [0x9e24a0915210007b, 0x8a8a27749ca270c9, 0xf48bbe2ec0b022a3, 0x34e0d2c34a4d112,
      0xe983a30dda36e4d4, 0xc91123f00fb93ed8, 0x99a252494793bc44, 0xc29f027be99e2676,
      0x2922a47a7d69f4a7, 0x2926a49]))) (.leaf 0x44fd12b)) (.fork (.fork (.leaf 0x441cd0b)
      (.leaf 0x7e68fa93a0ce5338f4e323428c5b2ea4b03270c9a8267c13b))
      (.leaf 0x449111a4441106370c9cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e4a35) (.leaf 0xfa43940ba82950107)) (.fork (.leaf 0x252d3514d0b) (.leaf 0xafc)))
      (.fork (.fork (.leaf 0x99ec915) (.leaf 0x27d29ef8fc32f1891e)) (.leaf 0x22574ef5397))) (.fork
      (.fork (.fork (.leaf 0x2524948a520947a51c) (.leaf 0x9474145)) (.leaf 0x1f9f3ebcf87)) (.fork
      (.fork (.leaf 0x13a72eccb35) (.leaf 0xfae3418b07269407b)) (.leaf 0x9eee515)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4415103) (.leaf 0xc0)) (.leaf 0x1d333a5ce1f)) (.fork (.fork
      (.leaf 0x7e6ca37) (.leaf 0x1f9a437cfc438d4dc92e2c9cd26b892a248007b)) (.leaf 0x893e0fb)))
      (.fork (.fork (.fork (.leaf 0x224304440ff) (.leaf 0x9ee8fb736f8d242ef4928))
      (.leaf 0x23b3446d0f9)) (.fork (.fork (.leaf 0x99c4bbb) (.leaf 0x4f913d33a28a8a270c99f))
      (.leaf 0x8e6224483c1f9c342c908))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34f0d3a34e0d36) (.leaf 0x23a684020fe7ea8d11341cbbf2ec4b9e2458908)) (.fork
      (.leaf 0x4474dc9) (.leaf 0xe95))) (.fork (.fork (.leaf 0x10ed29249c7)
      (.leaf 0x13c84ef8dd92ef4bb32cc49dc)) (.leaf 0x83edfa7))) (.fork (.fork (.fork
      (.leaf 0x123903d4087) (.leaf 0x3f40d282f5092c)) (.leaf 0x9f5cfc5)) (.fork (.fork
      (.leaf 0x1fbf2f54b8d) (.leaf 0x27cb44c9119)) (.leaf 0x3758dcc3708db83168865)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6f3dbcb) (.leaf 0x4e4138e4e3138a)) (.leaf 0x999ce83)) (.fork (.fork
      (.leaf 0xddb2cccb0d) (.leaf
      (words [0x22a28a4028f89dd, 0x8ba12e4cb8f2c1cb, 0x8f4e3336f8d30348, 0x3ee8fa93a58e453,
      0x3a68e723963f10fc, 0x23db8eea3b48ec2]))) (.leaf 0x897624d))) (.fork (.fork (.fork
      (.leaf 0x4974915) (.leaf 0x225d49b5240)) (.leaf 0x23a5497524b)) (.fork (.fork
      (.leaf 0x6e1ccc3) (.leaf
      (words [0x3828d89bd267c85e, 0xa862930a4228f8a, 0xea4b9f2e50b1a2bf, 0x43470c5b2f24bbe2,
      0xe3d38e8e3334d8d2, 0x88f8e3e28f883938, 0x49f91434490fc03e, 0x18845a1107ed13a4,
      0x23a68e5e26884821, 0xf3a3b48eca3b08ea, 0x29209efa6808])))
      (.leaf 0xa4427bc99a25143a04a84))))))

/-- A part of `db6_6`. -/
def db6_6_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248491d)
      (.leaf 0x9f5a7cc9f08fc32f28922)) (.fork (.leaf 0x8eecd27) (.leaf 0xe8336fcc5a2c0c13b)))
      (.fork (.fork (.leaf 0x8e5c90b) (.leaf 0x27ba3f10dbe3490bd224a0920)) (.leaf 0x21014ee538d)))
      (.fork (.fork (.fork (.leaf 0x8a16283) (.leaf 0x546c099)) (.leaf 0x688cf8b)) (.fork (.fork
      (.leaf 0x124d2ea4b27) (.leaf 0x3eb8e34342cc5b2e7cb0729289a4)) (.leaf 0x27c58f363b3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f44fcb) (.leaf 0xe3638d0ddc36e0b8f2cd4b0d)) (.leaf 0x5f9ce9b))
      (.fork (.fork (.leaf 0x5a24a93) (.leaf 0x9a904e4099023c07b)) (.leaf 0x267f7f7dfad))) (.fork
      (.fork (.fork (.leaf 0x1d0104740d7) (.leaf 0x3edccd632e0c612ef4915)) (.leaf 0x212744dd0e9))
      (.fork (.fork (.leaf 0x23b52f54ba9)
      (.leaf 0x8f3a3cc8f0513c436cdbf2e28b1a2958a54274c9ca270c865)) (.leaf 0xba82e78b942e28afd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x32c0cae32b0caa) (.leaf 0x923)) (.fork
      (.leaf 0x10df38ccdc9) (.leaf 0xa9a))) (.fork (.fork (.leaf 0xf8528d49bd)
      (.leaf 0x1fa34e98fb03eb0f8b2ed0bb02e3cb35)) (.leaf 0x210f69a5a31))) (.fork (.fork (.fork
      (.leaf 0x1089026407b) (.leaf 0x2268897a2548928e45)) (.leaf 0x946cfb1)) (.fork (.fork
      (.leaf 0x79acbd5) (.leaf 0x3940c612e289a9)) (.leaf 0x9f167c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13e04f793dc4f693d8) (.leaf 0xd123440d0e)) (.leaf 0x8ed4e51)) (.fork (.fork
      (.leaf 0x2cbcafd) (.leaf 0x2cd0b07211c099023c07b)) (.leaf 0x8e5e247))) (.fork (.fork (.fork
      (.leaf 0x3f14921) (.leaf
      (words [0xd2a449db243008f, 0xcdbe351cd052edcb, 0x3b90e43e28e8b3a0, 0x389aa1164f4527e4,
      0x252]))) (.leaf 0x1fdf4a4d233)) (.fork (.fork (.leaf 0x4ef4d19) (.leaf 0x9f0626c89aa25d))
      (.leaf 0x7ee9fb07e99f9c38cca34)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca99) (.leaf 0xf3)) (.fork (.leaf 0x27cf3514d1b) (.leaf 0x23d3))) (.fork (.fork
      (.leaf 0x2d1c9a5) (.leaf 0x9f3a7ba99c0fd036f892c24a0915)) (.leaf 0x4efd3ab))) (.fork (.fork
      (.fork (.leaf 0x9f5e7d3) (.leaf 0x4f0926e446891f)) (.leaf 0x20f93ee4f8f)) (.fork (.fork
      (.leaf 0x5f54b4d) (.leaf 0xd0b2c1c07b)) (.leaf 0x94a6513)))) (.fork (.fork (.fork (.fork
      (.leaf 0x493d24b) (.leaf 0x83ed3bc4e9139e48e0fa238f4e333748dc82cd09e02768865))
      (.leaf 0x7efce37)) (.fork (.fork (.leaf 0x8914a49)
      (.leaf 0x13e444f0dcc36e4d462c1c9dd27409a92100138)) (.leaf 0x8f46121))) (.fork (.fork (.fork
      (.leaf 0x27cf0534127) (.leaf 0x9ee8dbe3490bd224a0914)) (.leaf 0x445510b)) (.fork (.fork
      (.leaf 0xe2d3354c61) (.leaf 0x22568931fb87e68fa93e48e523940e4e3920e343428ba92e4cb072c0c9a4))
      (.leaf 0x23ce89ea1267f48d37))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38dce31)
      (.leaf 0xa49291aa4422668990fcc3f2cfa93948e3436fcd24316cbbe2e80b8c2c34afd))
      (.leaf 0x127f3a0cdcf)) (.fork (.fork (.leaf 0x113f2a7c9cd) (.leaf 0x20f683c0faf2edcb97))
      (.leaf 0x8e5df9b))) (.fork (.fork (.fork (.leaf 0x13dd0514091) (.leaf 0x139f4e59382))
      (.leaf 0x4ead103)) (.fork (.fork (.leaf 0x210b2f24b97) (.leaf 0x18ce5348a39))
      (.leaf 0x4f0926e4468fc6347891d)))) (.fork (.fork (.fork (.fork (.leaf 0x7f1dfc5)
      (.leaf 0x7f79fdc7f69fd6)) (.leaf 0xa48ce95)) (.fork (.fork (.leaf 0x3eccbb5)
      (.leaf 0x9f3a5127f7dfb23ec4f8538dcd223330cc23184b8d2c1cafd)) (.leaf 0x27d78a0e25f))) (.fork
      (.fork (.fork (.leaf 0x13cf) (.leaf
      (words [0xb72e28b02249c915, 0xd222f48bd12eecb, 0xa2ce863938dbe350, 0x83e38f8b3e18e9a3,
      0xfc43ee8fb93ed8f9, 0xc90e843910da4360, 0x49f923644f111e43, 0x8084c1fdc7f59396,
      0x29239f467be9eea6]))) (.leaf 0x27c14a0526d)) (.fork (.fork (.leaf 0x7ed4d1d) (.leaf
      (words [0xd424a89282480916, 0xd112f18bc42ef89, 0x73cdc334d8d1c346, 0x33f00fba3914e3d3,
      0x124441910443b0fc, 0xc927e49f1258450d, 0x892a12083d9fb47e, 0xce8ec23a689a224e,
      0x27be9a023]))) (.leaf 0x3518d3c34c8b02))))))

/-- A part of `db6_6`. -/
def db6_6_68 : Bank ℕ :=
  .fork db6_6_66 db6_6_67

/-- A part of `db6_6`. -/
def db6_6_69 : Bank ℕ :=
  .fork db6_6_65 db6_6_68

/-- A part of `db6_6`. -/
def db6_6_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x212c848a1183e3cb92))
      (.fork (.leaf 0x844cd29) (.leaf 0x2397))) (.fork (.fork (.leaf 0x737c8cd) (.leaf 0x43d8f87))
      (.leaf 0x1e7d4f75379))) (.fork (.fork (.fork (.leaf 0x211e847211a8462116) (.leaf 0x431c07d))
      (.leaf 0x4424fbb)) (.fork (.fork (.leaf 0x10ef2e7cb1d)
      (.leaf 0x27be99a8fae3a0cd2f3488d063410c612c0ca86)) (.leaf 0x251b8f0e39f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a40e8e3a30e8a)
      (.leaf 0xa4ae3db8eedfdb4f313c44e913964e30ddc2cd0a59053408f)) (.leaf 0x13a53944ddd)) (.fork
      (.fork (.leaf 0x138328ec9e1) (.leaf 0x36f8cd632e0b352c349de26a4865)) (.leaf 0x7ec5f9b)))
      (.fork (.fork (.fork (.leaf 0x17b104740af)
      (.leaf 0xa4aa7ce9f14fcb3f08fc03a58db934a4c612f50b0224b091c)) (.leaf 0x1f9f440d0db)) (.fork
      (.fork (.leaf 0x22532efcba1) (.leaf 0x43d8a37274c9c3)) (.leaf 0x18d85e116305370a43)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e34b8b) (.leaf 0x225b)) (.fork (.leaf 0x3504d37)
      (.leaf 0x13a7))) (.fork (.fork (.leaf 0x32949af) (.leaf 0x44d50b442b8e8d38a8e0c36e4cbb))
      (.leaf 0x26774f7d3b9))) (.fork (.fork (.fork (.leaf 0x28740cd) (.leaf 0x89120f0341c908))
      (.leaf 0x89acf9b)) (.fork (.fork (.leaf 0x6df4b8f) (.leaf 0xdc9)) (.leaf 0x9f4667d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x135e4d7135a4d61356)
      (.leaf 0x9498fc436e4d2f3494d0b2efcb022a28145)) (.leaf 0x8454e3f)) (.fork (.fork
      (.leaf 0x23d12a44a59) (.leaf 0x26a4099023c07b)) (.leaf 0x84560f9))) (.fork (.fork (.fork
      (.leaf 0x2a54847) (.leaf
      (words [0x9126a099f24a0915, 0xd0b2f48bd02ef4a, 0x500d3834b0d1b344, 0x63f34e983a3cdbe3,
      0x2748481fb84f693c, 0x327ca9f127ba8ed2, 0xa47a91a9f]))) (.leaf 0x27d3450d11b)) (.fork (.fork
      (.leaf 0x42cccb7) (.leaf 0x23c07e6912a43b0fa93a0ce523940e4e38c8bb02c0ca84270c9a4))
      (.leaf 0x34a0d1e3450d0a31849ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x277c9dd) (.leaf 0xf5432b0b5822c00b7)) (.fork (.leaf 0x252534e4d0b)
      (.leaf 0x3a0cb03))) (.fork (.fork (.leaf 0x949c90f) (.leaf 0xe9a3a18db92c30864))
      (.leaf 0x22494ebd399))) (.fork (.fork (.fork (.leaf 0x8f3e3cd) (.leaf 0x845c139))
      (.leaf 0x7974fc1)) (.fork (.fork (.leaf 0x139b2e7cb35) (.leaf 0xfae3184b072c0c07b))
      (.leaf 0x99ce51f)))) (.fork (.fork (.fork (.fork (.leaf 0x43cd0ef) (.leaf 0xc3))
      (.leaf 0x6ea4e15)) (.fork (.fork (.leaf 0x797ca2d)
      (.leaf 0x3f10fba3940e323724c5b2cd4b1b2c0ca4c27449cd26a499f2480840023c07b))
      (.leaf 0x29277f7dfc1))) (.fork (.fork (.fork (.leaf 0x4240f5)
      (.leaf 0x9ee93a84e9911643f8fcd3edcdb9247c913)) (.leaf 0x239b441d0fd)) (.fork (.fork
      (.leaf 0x949cbb5) (.leaf 0x23db3f38fc43ee8fb03ea4e833770d4434b8c612c1cb0326f4138))
      (.leaf 0x1ce87379cd47328ccd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a4d23)
      (.leaf 0xa4ae921a45667f4e5938c4a4d24248e113c3ee4e95373cd473444b312c30914)) (.fork
      (.leaf 0x444cdc3) (.leaf 0xd42))) (.fork (.fork (.leaf 0x10db28dc9c9)
      (.leaf 0x13be4ed0dd92f54bd02eccb262c34b0327709cc24a007b)) (.leaf 0x23bd79a5e45))) (.fork
      (.fork (.fork (.leaf 0x1135051407d) (.leaf 0x3e60e442e70a48)) (.leaf 0x9f04fc5)) (.fork
      (.fork (.leaf 0x1fb52f24b8f) (.leaf 0x4e9890d)) (.leaf 0x8e021007a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a7069b9a6c69a9a68) (.leaf 0x49b926c49a1266)) (.leaf 0x948ce8f)) (.fork
      (.fork (.leaf 0x351cb03) (.leaf 0x1929)) (.leaf 0x251f89de245))) (.fork (.fork (.fork
      (.leaf 0x1127) (.leaf
      (words [0x8c2c84afd27449a5, 0x4bb72ec8bb02eb4b, 0xe60e4838f8e342f2, 0x9445d0ee4390fa43,
      0x1027ed9f9a498d25, 0x899a]))) (.leaf 0x227b4a2d247)) (.fork (.fork (.leaf 0x1a67346ccbb)
      (.leaf
      (words [0x112e28b03247c865, 0x4d3934c8d2f3470d, 0xee4f913e1cdbf350, 0x74e1d12e44a8fc13,
      0xfd27f19fad7ea939, 0x7e249842e10883fd, 0x8f123b08e9a27689, 0x1e9f526828f3a3c6, 0x29])))
      (.leaf 0x8ef23b28ea239e393ca58))))))

/-- A part of `db6_6`. -/
def db6_6_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c909) (.leaf 0x99ea6709998fbb))
      (.fork (.leaf 0x8e9cd13) (.leaf 0x1fc73a0cc6128d8139))) (.fork (.fork (.leaf 0x8934913)
      (.leaf 0xfb63a38e8a36e4d323490bbb2a64a9227809af267c9282454847)) (.leaf 0x1fdf4f9d387)))
      (.fork (.fork (.fork (.leaf 0x89ce26d) (.leaf 0x4ed4091)) (.leaf 0x4ebcfb3)) (.fork (.fork
      (.leaf 0x44e4b21) (.leaf 0xfae38ccd263488b8a2c1c07b)) (.leaf 0x27c38f1e3af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3eecfb9) (.leaf 0x842a10884020fe445910c38dcdc92e3cb212c34a37))
      (.leaf 0x58ece45)) (.fork (.fork (.leaf 0x53dca57) (.leaf 0x2c1cb0326a4847053c139023c07b))
      (.leaf 0x266f7f25fab))) (.fork (.fork (.fork (.leaf 0x1bd505140cd)
      (.leaf 0x2920a46a9183f38fca3ee8fb63eb0dbe3490928)) (.leaf 0x20ff443d0e9)) (.fork (.fork
      (.leaf 0x23a92ef4bad) (.leaf 0x1fbe7ee0fa43940d243444c612f40bb62e2cb07))
      (.leaf 0x79f1d286f51a80))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f4cbd1)
      (.leaf 0x292ba4869159f5e7cd8f5cfc3)) (.fork (.leaf 0x10b7383cdc5) (.leaf 0xa4d))) (.fork
      (.fork (.leaf 0x3a14a89) (.leaf 0x13b83ee8bbf2ee89e0244808f)) (.leaf 0x6e35a39))) (.fork
      (.fork (.fork (.leaf 0x3a44145) (.leaf 0x1fb87e68e35)) (.leaf 0x8f4cfa9)) (.fork (.fork
      (.leaf 0x7934bb5) (.leaf 0x23c38e6de4c7919e3c7479bca6941a4a6900d2f342cb03))
      (.leaf 0xa48e7d7)))) (.fork (.fork (.fork (.fork (.leaf 0x4f0d3bd) (.leaf 0xb8e2e30b8a))
      (.leaf 0x8e74e55)) (.fork (.fork (.leaf 0xa48ca9f) (.leaf
      (words [0x72c0ca34271807b, 0x4f8538ccdc92e4cb, 0xf00fba3ec0fac3ea, 0xc4430fce3f28fc43,
      0x3c24ee93904e2924, 0x1]))) (.leaf 0x2921849e113))) (.fork (.fork (.fork (.leaf 0x24ac865)
      (.leaf 0x27ba3a30e8a36f8d242f48928)) (.leaf 0x1fb149a522d)) (.fork (.fork (.leaf 0x4a5cd47)
      (.leaf
      (words [0xd024a89202458915, 0x8bc42958a4c27509, 0x490d1c3448d112f1, 0xb373cdc336fcd263,
      0xe23f00e4f391ce3, 0xc914344911064411, 0x4961254494124048, 0xb47ea93c04e9525a,
      0x225c892211483d9f, 0x9efa3b08e7]))) (.leaf 0x1a686979a546928e0d)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a24a87) (.leaf 0xfd)) (.fork (.leaf 0x27c334ccd1b)
      (.leaf 0xd472694865))) (.fork (.fork (.leaf 0xb1b271c99f) (.leaf 0xd433364cb83184a9b236014f))
      (.leaf 0x23bd4f2d3a3))) (.fork (.fork (.fork (.leaf 0x9f367c7) (.leaf 0x139a49190f2))
      (.leaf 0x7f5cf85)) (.fork (.fork (.leaf 0x4f9cb31) (.leaf 0x8eca3ac8408d1d))
      (.leaf 0xa496527)))) (.fork (.fork (.fork (.fork (.leaf 0x48c522d) (.leaf 0x83ecbbf2e5cb8b))
      (.leaf 0x7ed4e35)) (.fork (.fork (.leaf 0x840ca3f) (.leaf 0x4e8139e3ea4a5627449cd270c07b))
      (.leaf 0x8ec6103))) (.fork (.fork (.fork (.leaf 0x266b04ec11d)
      (.leaf 0x3ed8db93490bba2bf09c324a0914)) (.leaf 0x252544d50ff)) (.fork (.fork
      (.leaf 0x3724c61) (.leaf 0x3940e4e38c8dd92e28a542948a3e28e09a9))
      (.leaf 0x8ee22648441fbc3494928))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3860e163850e12) (.leaf 0x224a8918f983910bb22ec0ba1)) (.leaf 0x124d3944dcf)) (.fork
      (.fork (.leaf 0x11292a149c7) (.leaf 0x23b43940e4e36fcbb32ea0a54)) (.leaf 0x899dfb9))) (.fork
      (.fork (.fork (.leaf 0x13b1047408f) (.leaf 0x22574e313823f08f86393ce3337409dd))
      (.leaf 0x4d7d0b7)) (.fork (.fork (.leaf 0x20ff2efcb97) (.leaf 0x10f243c10ec))
      (.leaf 0x4ee12644440fbc3450913)))) (.fork (.fork (.fork (.fork (.leaf 0x7ecdfb1)
      (.leaf 0x7989e607979e5c)) (.leaf 0x9f54e9b)) (.fork (.fork (.leaf 0x3e24b8f)
      (.leaf 0x27ce9eea5128e723964e9524d3f14e3d36f8d223410a402194091)) (.leaf 0x27c389c625d)))
      (.fork (.fork (.fork (.leaf 0x4ee4917) (.leaf 0x43bcf87)) (.leaf 0x266d4a05263)) (.fork
      (.fork (.leaf 0x7e6cd05) (.leaf
      (words [0x1c316cbc42c0ca86, 0xce52391cd2f3498d, 0xe68fd03f00fa53a0, 0x68929fdf7f01fb87,
      0x9229efa66a8ec239, 0x2928a492]))) (.leaf 0x29229f3a67a9498e99))))))

/-- A part of `db6_6`. -/
def db6_6_72 : Bank ℕ :=
  .fork db6_6_70 db6_6_71

/-- A part of `db6_6`. -/
def db6_6_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x219085e) (.leaf 0x23d88f3a3c43e94baa))
      (.fork (.leaf 0x8974d1d) (.leaf 0xfaf3a0cdbf3470bbf2c0c9c3269013b))) (.fork (.fork
      (.leaf 0x7ee4929) (.leaf 0xa48e7bc99a252894511083ed8e8e3a28e8336f8d472f44bb0249c916))
      (.leaf 0x1fab4edd387))) (.fork (.fork (.fork (.leaf 0x8926247) (.leaf 0x47cc0af))
      (.leaf 0x4974fb7)) (.fork (.fork (.leaf 0x11112ef4b21) (.leaf 0x2e28b07269407b))
      (.leaf 0x8ee63a5)))) (.fork (.fork (.fork (.fork (.leaf 0x3e78f9c3e68f98)
      (.leaf 0x49092402e84b29)) (.leaf 0x13d33a0cdd9)) (.fork (.fork (.leaf 0x4ee49e1)
      (.leaf 0x1128429909a424108826a48470534139026408f)) (.leaf 0x25197f2dfa1))) (.fork (.fork
      (.fork (.leaf 0x1a3703fc0c1) (.leaf 0x99aa6689998e85)) (.leaf 0x1fbd44850db)) (.fork (.fork
      (.leaf 0x89d4b9d) (.leaf
      (words [0x3627749c726a4920, 0xbaa2e80a9f28e0a, 0x42cc612ee8bb42ec, 0xc373cd4134e4d2f3,
      0xfa53a60e8e3a0cdd, 0x10fba3ec8fb03ebc, 0x490114343f10d93f, 0xca7f11fb47ea93b6,
      0xa12e7f69fd27f41f, 0xf2a3a68e7e26c891, 0x8948a5148f423ce8, 0x99e252])))
      (.leaf 0x38b0e223860e0e36f8b0d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2edcbb1)
      (.leaf 0x23ab)) (.fork (.leaf 0x3ec4dbf) (.leaf 0xa84))) (.fork (.fork (.leaf 0xd412a649a9)
      (.leaf 0xfc53518d322a78a8e2a1c847)) (.leaf 0x29274fad3cd))) (.fork (.fork (.fork
      (.leaf 0x329c0af) (.leaf 0x2f50bb62c1c9a4)) (.leaf 0x23af3f0cfa5)) (.fork (.fork
      (.leaf 0x737cb9d) (.leaf 0x13b1)) (.leaf 0x99c666b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e9539f) (.leaf 0xd2834289ae)) (.leaf 0x895ce47)) (.fork (.fork (.leaf 0x99c4a8f)
      (.leaf 0x3f28fac3e14e33343cba92e4cb2f2c1ca3427709da2678099023c07b)) (.leaf 0x843e105)))
      (.fork (.fork (.fork (.leaf 0x3474921)
      (.leaf 0x8eea3b44f2d39e43b90e43ea4f9c38d8dbe2f44b1d2c34afd28e09c9)) (.leaf 0x4f4527d)) (.fork
      (.fork (.leaf 0x4494d29) (.leaf 0x7e81f9a3ec0fae3e2cd0a3420bb72e2cb03))
      (.leaf 0x49c92684979254373c9d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x290ca41) (.leaf 0xfd034a0bd424b012f)) (.fork (.leaf 0x266f34ccd11) (.leaf 0xc5b)))
      (.fork (.fork (.leaf 0x9f4491d) (.leaf 0x9ee8dbe3490928)) (.leaf 0x22734f5d397))) (.fork
      (.fork (.fork (.leaf 0x99be669) (.leaf 0x9eec139)) (.leaf 0x1fa93ee4f87)) (.fork (.fork
      (.leaf 0x13bd2f14b2f) (.leaf 0x3eb8d083414b07295407b)) (.leaf 0x9f46527)))) (.fork (.fork
      (.fork (.fork (.leaf 0x446d115) (.leaf 0x1a6b)) (.leaf 0x79b4e2b)) (.fork (.fork
      (.leaf 0x7ee4a39) (.leaf 0x13804360e51373cdbf)) (.leaf 0x897e103))) (.fork (.fork (.fork
      (.leaf 0x23ab049c107) (.leaf 0x4de935c43190bc38a8e0c3744db93490bd12c74b03))
      (.leaf 0x23b544950f9)) (.fork (.fork (.leaf 0x9eecbc7) (.leaf 0xfa53a0cdbf3184b072c0c9af))
      (.leaf 0x8ea22548401fac3444918))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3720dc63710dc2) (.leaf 0x9466118845a0f5)) (.fork (.leaf 0x11433a6cdc5)
      (.leaf 0x252b))) (.fork (.fork (.leaf 0x10fd29549cd)
      (.leaf 0x3f34dda3764dbf2eccb2e2c349dc26bc914)) (.leaf 0x848dfcf))) (.fork (.fork (.fork
      (.leaf 0x12890514087) (.leaf 0xe372e3cb8a2c089a5)) (.leaf 0xa47cfcf)) (.fork (.fork
      (.leaf 0x7f54b8f) (.leaf 0x9ca27209c6)) (.leaf 0x4e4123c43a0f94)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1e4e7931e4a7921e46) (.leaf 0x6921a466911a40)) (.leaf 0x99ece95)) (.fork
      (.fork (.leaf 0xe332e3cb0d) (.leaf
      (words [0x72c08a8a290007b, 0xcbc82e84b932c98b, 0xa58e3d36f8d22343, 0x3f38fc43f00fbb3,
      0x8958fd]))) (.leaf 0x266f89c624d))) (.fork (.fork (.fork (.leaf 0x1285)
      (.leaf 0x29139ee90ee4390fb93ed8e8b3a0cdbe351cd242f48bd12eecbb7249c915))
      (.leaf 0x23d74a4d24d)) (.fork (.fork (.leaf 0x78bccd9)
      (.leaf 0x23bc4f313c44e94fcc2f54bad2cd4b03)) (.leaf 0xa46a7c699ca51e3a2ca8e))))))

/-- A part of `db6_6`. -/
def db6_6_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x269099e) (.leaf 0xa48a918a438fcf))
      (.fork (.leaf 0x8f4cd43) (.leaf 0xfb03eb8f8b38ecd1d3428c5b2ef8bad2c1cb03269090c))) (.fork
      (.fork (.leaf 0x23c9) (.leaf 0xa48291ea47291a)) (.leaf 0x210b4f0d38d))) (.fork (.fork (.fork
      (.leaf 0x8e9e3a5) (.leaf 0x5eec0af)) (.leaf 0x69a4fd1)) (.fork (.fork (.leaf 0x12672f14b27)
      (.leaf 0x8e58fae3498b8a2c1c07b)) (.leaf 0x29138f0e3b9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10b642d10b242c10ae) (.leaf 0x7ea9fa63e18e322efcb8d)) (.leaf 0x1a3538f4e0f)) (.fork
      (.fork (.leaf 0x63cca57) (.leaf 0x4e4099023c07b)) (.leaf 0x27c77f3dfb1))) (.fork (.fork
      (.fork (.leaf 0x1e4904440df) (.leaf 0x2675)) (.leaf 0x225944550ed)) (.fork (.fork
      (.leaf 0x8f44bad) (.leaf 0x89922463920a4a)) (.leaf 0x3938e4438e8e30318485e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x341cd05)
      (.leaf 0x292ba45666f8f5e3ba8ed21127f71fd67ef9fb83f34d2f344cb0d2bf4a42)) (.fork
      (.leaf 0x10f3391cdc9) (.leaf 0xa36))) (.fork (.fork (.leaf 0xfa529649c3)
      (.leaf 0xfa33e2ce513914e3136fcbc52e4cb8f2c34a37)) (.leaf 0x78adb81))) (.fork (.fork (.fork
      (.leaf 0x10c7035c07d) (.leaf 0x12964a31282)) (.leaf 0x94b4fb3)) (.fork (.fork
      (.leaf 0x1f9f2eccb8b) (.leaf
      (words [0x612ef0bba2a4891f, 0xfba3ee4e8d373cc, 0x9e125a450d1323f1, 0xa99a25224f013b64,
      0xa47a68199f266]))) (.leaf 0x9f5e7c5)))) (.fork (.fork (.fork (.fork (.leaf 0x594d651)
      (.leaf 0xf9c3e68f98)) (.leaf 0x23cd3a34e51)) (.fork (.fork (.leaf 0x2e5cb03) (.leaf 0x14dd))
      (.leaf 0x8ed6265))) (.fork (.fork (.fork (.leaf 0x10e1)
      (.leaf 0x23d88f4a1207f71fd64a4cfa93a2ce833938dcd36f8b0d)) (.leaf 0x210949b523d)) (.fork
      (.fork (.leaf 0x32b4c99) (.leaf 0x9a0228689c62533ee8f9b2ef8916))
      (.leaf 0x843a10483ea0f038f4a3e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c80b1e2c70b1a) (.leaf 0xa4ae921a4567d79f367c18f6e3ad)) (.fork (.leaf 0x291734bcd29)
      (.leaf 0x864))) (.fork (.fork (.leaf 0xb97290c9a5) (.leaf
      (words [0x224b0928245490c, 0xd062f54bba2c34b, 0xf10fc03768dbe346, 0x4448111c44210fe3,
      0x27ce4f1127]))) (.leaf 0x25234f6d3a7))) (.fork (.fork (.fork (.leaf 0xa48691d)
      (.leaf 0x1cde6e28ba1)) (.leaf 0x845cf8f)) (.fork (.fork (.leaf 0x6904ba9)
      (.leaf 0x3940d0b316807b)) (.leaf 0x949e521)))) (.fork (.fork (.fork (.fork (.leaf 0x498d25f)
      (.leaf 0x23ba8ed2254843a0f038f4e333438d062f20bbf2eb0b972900a34)) (.leaf 0x1fdb3a5ce33))
      (.fork (.fork (.leaf 0x226b2a14a4d) (.leaf 0x26668ec13c048d8fc43a6cdb9351cba12e3cb212480138))
      (.leaf 0x842e0f7))) (.fork (.fork (.fork (.leaf 0x50c139)
      (.leaf 0xa47a66a9458fcd3a30db93518bd22a78a8624a8138)) (.leaf 0x267144cd10d)) (.fork (.fork
      (.leaf 0x349cc61) (.leaf
      (words [0x3824a89202458915, 0x8bc42ef8a4c2908a, 0x4bcd243444bd22f1, 0x33764dc336fcd363,
      0xfc03e44e4538f4e3, 0x1910443f10de3f34, 0x4929236450d12444, 0xc04e6939649f927c,
      0xa26884ca1207ed13, 0xa023b08e9a39789d, 0x29289f5a7be9]))) (.leaf 0x23d68a0a12e7f68d43)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3928e483918e44) (.leaf 0xe5136fcb0d2bf49c3))
      (.leaf 0x4d0cdd7)) (.fork (.fork (.leaf 0x124d29549d3) (.leaf 0xfa538d8dc63710dbf2cd0a36))
      (.leaf 0x8ebdfb3))) (.fork (.fork (.fork (.leaf 0x14fd0444099) (.leaf 0x2efcb97))
      (.leaf 0x4f25121)) (.fork (.fork (.leaf 0x845cb95) (.leaf 0x12544400fac341090b))
      (.leaf 0x4f11270447092b)))) (.fork (.fork (.fork (.fork (.leaf 0x20f683d20f283c20ee)
      (.leaf 0x892a248891a244)) (.leaf 0x3a54e8b)) (.fork (.fork (.leaf 0x2cd4b21)
      (.leaf 0x27d53a58e94)) (.leaf 0x8a1e273))) (.fork (.fork (.fork (.leaf 0x68c48bb) (.leaf
      (words [0x202458912243c90c, 0x8b8c2bf4a8a26949, 0xeecbb52ec8bad2e7, 0x23444d08341cbd22,
      0xe4838f8e343714d3, 0xa0fa63e10e993a0c, 0x4e590d83f10fb93e, 0xca7f21fb67eb1fa2,
      0xa2848409fd27f41f, 0xa0a5168f6239f8a1, 0x29169]))) (.leaf 0x29294a55277)) (.fork (.fork
      (.leaf 0x7f24d33) (.leaf 0x89a4bd22f40b9f24a8928)) (.leaf 0x450913844b8b20))))))

/-- A part of `db6_6`. -/
def db6_6_75 : Bank ℕ :=
  .fork db6_6_73 db6_6_74

/-- A part of `db6_6`. -/
def db6_6_76 : Bank ℕ :=
  .fork db6_6_72 db6_6_75

/-- A part of `db6_6`. -/
def db6_6_77 : Bank ℕ :=
  .fork db6_6_69 db6_6_76

/-- A part of `db6_6`. -/
def db6_6_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x1fdc7f49fc83e14b8c))
      (.fork (.leaf 0x840cd1b) (.leaf 0x14f1))) (.fork (.fork (.leaf 0x6e2c8c3)
      (.leaf 0x94663c08e721188459fc47e80d2f341cbb52e7890c)) (.leaf 0x1a814f7535b))) (.fork (.fork
      (.fork (.leaf 0x844610f) (.leaf 0x8f423ce8f323ca)) (.leaf 0x43fcfb1)) (.fork (.fork
      (.leaf 0x10e32e4cb1b) (.leaf
      (words [0x8a2900a3e26f09a5, 0x4ba12e3cb072bf4a, 0x8ccdb8351cd22318, 0x3ea4f853a60e833,
      0x1163f10fc03ee8fb, 0xa2526944a3db89da, 0xa48a7d49a0252c94, 0xa4a2924])))
      (.leaf 0x8ef639f)))) (.fork (.fork (.fork (.fork (.leaf 0x3a0ce81) (.leaf 0x7ee4bd42f48b8f))
      (.leaf 0x139b391cddd)) (.fork (.fork (.leaf 0x138328dc9dd)
      (.leaf 0xe3d373cd083410bb32e54b0d2c0ca4027489a4)) (.leaf 0x8f6dfd7))) (.fork (.fork (.fork
      (.leaf 0x168b05340a5) (.leaf 0x1fbc7ee0f8b3490d0a3184b8f26f099e2458909))
      (.leaf 0x1f9b44150d9)) (.fork (.fork (.leaf 0x224d2efcb9d) (.leaf 0x10d83940ba8274c9c3))
      (.leaf 0x47f11f247a11de37389d1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d48b502d38b4c) (.leaf 0x125)) (.fork (.leaf 0x292b350cd29) (.leaf 0x917))) (.fork
      (.fork (.leaf 0x275c9af) (.leaf 0x27ca3f10e9436f8d32343cb0d2c08a8a27789ca2480914))
      (.leaf 0x266d4f553b7))) (.fork (.fork (.fork (.leaf 0x248c127) (.leaf 0x1a406888cb9))
      (.leaf 0x22633f2cf99)) (.fork (.fork (.leaf 0x69a4bd5) (.leaf 0x7c)) (.leaf 0x9f2e671))))
      (.fork (.fork (.fork (.fork (.leaf 0x12964a512924a4128e) (.leaf 0x1243)) (.leaf 0x840ce3d))
      (.fork (.fork (.leaf 0x8ed4a57) (.leaf
      (words [0xca26a484004e008f, 0x8a4a2920a4227749, 0xe5cb212c1cb02295, 0x43944dbe2ea0b9d2,
      0xfd438cfc43e2ce9, 0x13b64e8539544fd, 0x1fdf4fad3ca4f]))) (.leaf 0x842e0f9))) (.fork (.fork
      (.fork (.leaf 0x294c841) (.leaf 0xa455fb84e7938043b8f9c3e28e8f36f8d472f54b0d2bf49db))
      (.leaf 0x27cb44dd119)) (.fork (.fork (.leaf 0x3eb4d05)
      (.leaf 0x83e1f9a44a90ec3ea4e833948e503938e4538f8e322ec0b032a109c3))
      (.leaf 0xd243468d103418c5b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27549d1)
      (.leaf 0x3770b34278008f)) (.fork (.leaf 0x251734ccd0b) (.leaf 0xe8336fcb03))) (.fork (.fork
      (.leaf 0x947490f) (.leaf 0xa4725203a34a90)) (.leaf 0x21274f8538f))) (.fork (.fork (.fork
      (.leaf 0x8f1e3c5) (.leaf 0x79c4139)) (.leaf 0x78f4fa9)) (.fork (.fork (.leaf 0x138d2e54b31)
      (.leaf 0x21163eb8fa43a18e8338c8dcf36fcc612eb4b0326b89a5)) (.leaf 0x8f6e3c7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43a50e5) (.leaf 0xd6)) (.leaf 0x38a4e15)) (.fork (.fork
      (.leaf 0x1a812a44a0f) (.leaf
      (words [0x8b2cd4a342734920, 0x8d08316cbc82ef8b, 0xee8e4938c4dc9349, 0x4840a0f84e94fc43,
      0x8eba3a]))) (.leaf 0x29277f7dfb9))) (.fork (.fork (.fork (.leaf 0x1faf049c0e9)
      (.leaf 0x1a683edcdbe32ecbbd2c08928)) (.leaf 0x239744050f9)) (.fork (.fork (.leaf 0x9484bb3)
      (.leaf 0x3a18d3234bcc612c0c9af)) (.leaf 0x4e813964e31382))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3474d19) (.leaf 0xa4ae921a4567d7351cc5b)) (.fork (.leaf 0x443cdc7)
      (.leaf 0x226d))) (.fork (.fork (.leaf 0x42849cd) (.leaf 0x3e38e3a3180b942e48a4a))
      (.leaf 0x7905e2d))) (.fork (.fork (.fork (.leaf 0x111f04bc07b) (.leaf 0x38b0cd828c08dc))
      (.leaf 0x9a0cfbb)) (.fork (.fork (.leaf 0x1fab2efcb8f) (.leaf 0x4420fb62ee8917))
      (.leaf 0xa49e919)))) (.fork (.fork (.fork (.fork (.leaf 0x1a486919a446909a40)
      (.leaf 0x123c48e9236)) (.leaf 0x944ce83)) (.fork (.fork (.leaf 0xd272f4cb03) (.leaf 0x18e3))
      (.leaf 0x8996247))) (.fork (.fork (.fork (.leaf 0x4474927)
      (.leaf 0x4420e9a3a18dbe3428bd12c9cb02249c08e)) (.leaf 0x225d49b5247)) (.fork (.fork
      (.leaf 0x1a4f342ccbb) (.leaf
      (words [0xc42ef8b962920865, 0xd0e3428d06316cb, 0x954e5238f4d24347, 0x47e693c04e5cfc03,
      0x132846211683d9fb, 0x252f8eca268893a, 0x9a]))) (.leaf 0x89a225e895224a391ca4e))))))

/-- A part of `db6_6`. -/
def db6_6_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23748d9)
      (.leaf 0x99f267299a0fb92ee8912)) (.fork (.leaf 0x8e5cd0b)
      (.leaf 0xfaf3a0cdbf3470bbf2c0c13b))) (.fork (.fork (.leaf 0x2125) (.leaf 0x335cc612bf49af))
      (.leaf 0x1fd54f75387))) (.fork (.fork (.fork (.leaf 0x899e265) (.leaf 0x4e7c08f))
      (.leaf 0x4e94fa9)) (.fork (.fork (.leaf 0x111d2f44b21)
      (.leaf 0x224c7e693a1448911c44110fe3ec0fae3ea4e503938d25342807b)) (.leaf 0x8ed63af)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3eccfb1) (.leaf 0x1faa7ea125f48b4bbe2e3cb25))
      (.leaf 0x53c4e51)) (.fork (.fork (.leaf 0x13e92a749df) (.leaf 0x3a18d4726bc139))
      (.leaf 0x7ee5fa7))) (.fork (.fork (.fork (.leaf 0x1b9f04440cd) (.leaf
      (words [0x8e28d09282454145, 0x8d24348cbba2a6ca, 0xe2ce8238ccdbe34b, 0x88e8cfce3ee8fac3,
      0xa48291]))) (.leaf 0x20f544150e9)) (.fork (.fork (.leaf 0x239f2eccbad)
      (.leaf 0x2e2ca5827709a9)) (.leaf 0x1e647441bbc69a0bd3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f50bd22f40bce) (.leaf 0x292ba4869159f5e3d78eb8fae3940bc92c3090a)) (.fork
      (.leaf 0x4264dc9) (.leaf 0x9ae))) (.fork (.fork (.leaf 0x3924a4d)
      (.leaf 0xa4927d099da66c99a65283a5cdbe34d8d322ee8a98)) (.leaf 0x22655f0d78f))) (.fork (.fork
      (.fork (.leaf 0x388c0d7) (.leaf 0x7971e5238a4a2a)) (.leaf 0x8f14fa9)) (.fork (.fork
      (.leaf 0x790cbad) (.leaf 0x3948e503768b8a2cd4a5828d89a92694865)) (.leaf 0xa4867c5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4ee53b7) (.leaf 0xa1a2860a16)) (.leaf 0x8e5ce51)) (.fork (.fork
      (.leaf 0x9f5ca9f) (.leaf 0x10e43e28bce2ea4b8f2c1ca5427809d326f4099023c07b))
      (.leaf 0x27d784be10b))) (.fork (.fork (.fork (.leaf 0x393c85f)
      (.leaf 0x13e444d112a3a54d402c80b1e2c709d0)) (.leaf 0x1fad497522d)) (.fork (.fork
      (.leaf 0x49e4d29) (.leaf
      (words [0x352c1cb03269085e, 0x8d2f2ef8bb02e2cb, 0x940e4f391ce3438c, 0xe44a90d93e2ce523,
      0x5267f7df9a490112, 0x252c94a2]))) (.leaf 0x13c44ee93b04e98ddb)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a28a882a18a84) (.leaf 0x227489a8f9d)) (.fork (.leaf 0x348cd19)
      (.leaf 0xa39))) (.fork (.fork (.leaf 0xa48c929)
      (.leaf 0x27ce9ee8fc33f00e8e36f8d322f5492c24a0915)) (.leaf 0x23b54f1d3a1))) (.fork (.fork
      (.fork (.leaf 0x9f067bf) (.leaf 0xb342c80b02)) (.leaf 0x1fbf3f3cf8b)) (.fork (.fork
      (.leaf 0x13cd2f44b35) (.leaf 0x3940ba827749d3270c07b)) (.leaf 0xa48e527)))) (.fork (.fork
      (.fork (.fork (.leaf 0x450d13d) (.leaf 0x1bbd)) (.leaf 0x7e84e37)) (.fork (.fork
      (.leaf 0x2954a41) (.leaf 0xb8b2c1ca3627449a9211c099023c07b)) (.leaf 0x8e9e0f9))) (.fork
      (.fork (.fork (.leaf 0x2527053c111) (.leaf 0x9282470846)) (.leaf 0x4495107)) (.fork (.fork
      (.leaf 0xa49cbd1) (.leaf 0x26829a0267e99ba66c4f74fba2780916))
      (.leaf 0x8eda2628439fba348c926))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3838e0c3828e08)
      (.leaf 0xa4ae91aa44a9109efa66a3f30fcb3f00fae3a18e843770dd23518d3834a414d))
      (.leaf 0x123b38fcdd1)) (.fork (.fork (.leaf 0x446c9cd)
      (.leaf 0x3f30dc63710dbf316cbb32c34a362458914243090a)) (.leaf 0x895dfb7))) (.fork (.fork
      (.fork (.leaf 0x139703fc091) (.leaf 0x225738ccd07)) (.leaf 0x497d10b)) (.fork (.fork
      (.leaf 0x20f72ed4b97) (.leaf 0x4f093c04ef93bc)) (.leaf 0x4e9925243f890d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7eadfa7) (.leaf 0x78e9e3878d9e34)) (.leaf 0x9f34e8f)) (.fork (.fork
      (.leaf 0x3a04b07) (.leaf
      (words [0xab2c1cb0227489bc, 0x4d253330cc22ed0b, 0xf38fc03eb0dcf36e, 0x68e9239c8e5924d3,
      0x7ce9eea3b08eba3a, 0x2]))) (.leaf 0x898e259))) (.fork (.fork (.fork (.leaf 0x4eb490f) (.leaf
      (words [0xb72ea0a99249c915, 0x8d472f48bd12ef8b, 0xee8fb93a68e8636f, 0xf94ad0ee4394fc43,
      0xa48e7d19a0267]))) (.leaf 0x49b525d)) (.fork (.fork (.leaf 0x1e7334bccd5)
      (.leaf 0x3a0ce523940b8a2c0c13b)) (.leaf 0xa4aa7d69a0a52e3a54a9e))))))

/-- A part of `db6_6`. -/
def db6_6_80 : Bank ℕ :=
  .fork db6_6_78 db6_6_79

/-- A part of `db6_6`. -/
def db6_6_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x89fa27489a8f9d)) (.fork
      (.leaf 0x8934d11) (.leaf
      (words [0x1c3420bbf275090a, 0xfac38ecdcf370cd, 0x4891063f38fc13ec, 0x449d9240450d1244,
      0x3a68e9211483d9fb, 0x99aa3ba8ec2])))) (.fork (.fork (.leaf 0x7e6c90b)
      (.leaf 0x99ea6683a64e8334c814c)) (.leaf 0x1fad4ec5383))) (.fork (.fork (.fork
      (.leaf 0x224a89222468912242) (.leaf 0x447c07b)) (.leaf 0x4934fa5)) (.fork (.fork
      (.leaf 0x110b2eecb1b) (.leaf 0x8eea3b48e723963f38fba3eccfa938fcb932c1ca5826a099e))
      (.leaf 0x252b8f6e39f)))) (.fork (.fork (.fork (.fork (.leaf 0x3e2cf87)
      (.leaf 0xfa8391ce372f38ba92e3cb0d2c0ca37)) (.leaf 0x4f34ddb)) (.fork (.fork (.leaf 0x4ea49db)
      (.leaf 0xe852a1c139)) (.leaf 0x25197f15f9b))) (.fork (.fork (.fork (.leaf 0x32c0c1) (.leaf
      (words [0x2295491f243c840, 0x8bb22ec0b942e3cb, 0x75cdcf3444d072ef, 0xa3eb4fa63a0ce333,
      0xf27eb13ca4e30fb, 0x4a3cc8a1227684c2, 0x9a0266894a251694, 0x14a4427d19f1a7c4, 0xa45a9])))
      (.leaf 0x1fb944950d9)) (.fork (.fork (.leaf 0x22672f54ba1) (.leaf 0xa47a7ca99da5223a38a92))
      (.leaf 0xcd83338cc432e8b03))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb4ba9)
      (.leaf 0x1fa5)) (.fork (.leaf 0xf9d3924dbf) (.leaf 0x27bb))) (.fork (.fork
      (.leaf 0xd2f2a2c9af)
      (.leaf 0xa43a7ce9ef93e449f91163f14e9b3a0cdda3740dc63518d322cc8a8e277899f))
      (.leaf 0x29234f9d3c7))) (.fork (.fork (.fork (.leaf 0x2e8c0ff) (.leaf 0x898a10e348c926))
      (.leaf 0x23a33edcfa3)) (.fork (.fork (.leaf 0x6f0cbd5) (.leaf 0x139f)) (.leaf 0xa48e683))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e6d395) (.leaf 0x1239)) (.leaf 0x8934e47)) (.fork
      (.fork (.leaf 0x999ca85) (.leaf 0xbac2c1c9e0274c9bd2694099023c07b)) (.leaf 0x2677849e101)))
      (.fork (.fork (.fork (.leaf 0x33648db) (.leaf 0x252c948a5183ec8fb02ed090c))
      (.leaf 0x4e55241)) (.fork (.fork (.leaf 0x444cd19) (.leaf 0x3ebcf9b3924dbf2e74b07))
      (.leaf 0x111c444910843f8dc7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca39)
      (.leaf 0xfb63438bba244811d)) (.fork (.leaf 0x266734ccd0f) (.leaf 0x36fc85e))) (.fork (.fork
      (.leaf 0x9f1491d) (.leaf 0x26673a58dc536f8c612a7899e)) (.leaf 0x225f4f05399))) (.fork (.fork
      (.fork (.leaf 0x94b652b) (.leaf 0x99ac13b)) (.leaf 0x1f9f3eccf8b)) (.fork (.fork
      (.leaf 0x13b92efcb33) (.leaf 0x3eb8d0b316cbad2e74b0729549a4)) (.leaf 0x9f1651f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x444510f) (.leaf 0x1a37)) (.leaf 0x7934e2d)) (.fork (.fork
      (.leaf 0x7eb4a3b) (.leaf 0xe5038e8dda36fcc5b2908a36274c9a92178099023c07b))
      (.leaf 0x895e109))) (.fork (.fork (.fork (.leaf 0x226b04e40ff) (.leaf 0x27ba3edcdbe3490928))
      (.leaf 0x23b144650fd)) (.fork (.fork (.leaf 0x99fcbbd)
      (.leaf 0xe853a08db934b8c612c0c9c32194138)) (.leaf 0x8ea22548401fac343c918))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x351cd41) (.leaf 0xa4ae921a4567d77ea0e9b38dcd47)) (.fork
      (.leaf 0x11333a2cdc3) (.leaf 0x2681))) (.fork (.fork (.leaf 0x10f7294c9c7)
      (.leaf 0x4ef93b44428dd92eccb2e2c34b0327709af24a007b)) (.leaf 0x844dfb9))) (.fork (.fork
      (.fork (.leaf 0x12610474087) (.leaf 0x48b8f8b391ce37316cb8f2c34a37)) (.leaf 0xa45cfcf))
      (.fork (.fork (.leaf 0x1fbd2f54b8f) (.leaf 0x113e44a8b1c)) (.leaf 0x4e0922e4368f86)))) (.fork
      (.fork (.fork (.fork (.leaf 0x748dd1d) (.leaf 0x4f813de4f713da)) (.leaf 0x99c4e8b)) (.fork
      (.fork (.leaf 0x3834b0d)
      (.leaf 0x9eea666949a5123f40fce3f2cfc43eece9636e4d0f2f20b262c1cb022a2807b))
      (.leaf 0x895e255))) (.fork (.fork (.fork (.leaf 0x49dc92b) (.leaf 0x89753c14e59394))
      (.leaf 0x23b549dd24d)) (.fork (.fork (.leaf 0x736cccd) (.leaf
      (words [0x562480916243090a, 0x8d083418bba2c1ca, 0x91ce3c370cdbf344, 0x23f04fb63eb0e4f3,
      0x143449112244190e, 0x520f883d9fb47ea9, 0x8e9a3a489a225c84, 0x266a8eea3b0])))
      (.leaf 0xa44a7be99aa5163a0ca86))))))

/-- A part of `db6_6`. -/
def db6_6_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24ac927)
      (.leaf 0xa4aa920a458fcb2f5092c)) (.fork (.leaf 0x8f1cd31)
      (.leaf 0x8ea22668992114844a10083d9fac4f0cfcd38ecd11))) (.fork (.fork (.leaf 0x8ed4929)
      (.leaf 0x128c4a29286)) (.leaf 0x20ff4edd391))) (.fork (.fork (.fork
      (.leaf 0x23a88e9a3a48e8a3a0) (.leaf 0x599c0a5)) (.leaf 0x692cfb1)) (.fork (.fork
      (.leaf 0x12572eccb27) (.leaf 0x23b48e58fae3ea4d263488b8a2c1c07b)) (.leaf 0x29118f163b5))))
      (.fork (.fork (.fork (.fork (.leaf 0x108e423108a4221086) (.leaf 0x9f2d13444c9119))
      (.leaf 0x64ace8b)) (.fork (.fork (.leaf 0x5f6ca93)
      (.leaf 0x17ca59d8e9a36fc9a8211c139023c07b)) (.leaf 0x27c17f25fb5))) (.fork (.fork (.fork
      (.leaf 0x1d33053c0d7) (.leaf 0xa95)) (.leaf 0x2247441d0f3)) (.fork (.fork
      (.leaf 0x23b92f54bad) (.leaf 0xfa939409c326a099e)) (.leaf 0x3938e4438e8e30316c85e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3360cd63350cd2) (.leaf 0x292ba4869158f5cfcd351cb0c))
      (.fork (.leaf 0x10e738fcdc9) (.leaf 0x2527))) (.fork (.fork (.leaf 0xf93290c9c3)
      (.leaf 0x1f9f3e8cf8b393ce4738c4dbf2e4cb8f2c34a37)) (.leaf 0x23c369dda45))) (.fork (.fork
      (.fork (.leaf 0x10a702dc07b) (.leaf 0x8eb23a2393ca52)) (.leaf 0x948cfb3)) (.fork (.fork
      (.leaf 0x2eb4b8f) (.leaf 0x291e99ce5228f3e27689d21228481fcf3a34e31346ca9228d0920))
      (.leaf 0x9f3e7c3)))) (.fork (.fork (.fork (.fork (.leaf 0x4f9d3e5) (.leaf 0xe203878e1c))
      (.leaf 0x8eece55)) (.fork (.fork (.leaf 0xcb12d64b03) (.leaf 0x9b)) (.leaf 0x8eb6259)))
      (.fork (.fork (.fork (.leaf 0x42d48bf) (.leaf 0x127e36f8d472c84b0d274008f))
      (.leaf 0x20ff498d23b)) (.fork (.fork (.leaf 0x4f44d2d) (.leaf 0xe833940bbf2c0c9c3267c13b))
      (.leaf 0x7ee9fb07e99f9c38dca34)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c08afc) (.leaf 0xe41)) (.fork (.leaf 0x291334bcd25) (.leaf 0xa55))) (.fork (.fork
      (.leaf 0x286c9a5) (.leaf 0x34cc9c326a0847)) (.leaf 0x25194f5d3ad))) (.fork (.fork (.fork
      (.leaf 0xa456911) (.leaf 0xcd832e8b03)) (.leaf 0x21033f04f91)) (.fork (.fork
      (.leaf 0x688cb8f) (.leaf 0x10fe3940c5a2c0807b)) (.leaf 0x949e51b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x495d255) (.leaf 0x225383ece5038f4e333438bbf2e5ca3f28e89a9))
      (.leaf 0x1fcf3a2ce31)) (.fork (.fork (.leaf 0x895ca4d)
      (.leaf 0x4f9138049f8e503774d463500c6128d89dd274c9c3053407b)) (.leaf 0x83ee0f1))) (.fork
      (.fork (.fork (.leaf 0x2919051412f) (.leaf 0x27ba36f8d242f48bd12ee8928)) (.leaf 0x448510d))
      (.fork (.fork (.leaf 0x394cc61) (.leaf 0x23967e68fb03eb8fa9394cd0a2ea4b072c0c9a4))
      (.leaf 0x23d089f21287f50d39))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3900e3e38f0e3a)
      (.leaf
      (words [0xd2bf4a5529089a8, 0xbbe2eb4b9d2e5cb, 0x8f4e343488c5b2f5, 0x4844a1107ed8fae3,
      0x23b]))) (.leaf 0x12933a5cdcf)) (.fork (.fork (.leaf 0x122f28dc9d3)
      (.leaf 0xe543940ddc3718dc4316cbb72ea4b342c34a36)) (.leaf 0x8e75f9b))) (.fork (.fork (.fork
      (.leaf 0x2bc09b) (.leaf 0x895ce33)) (.leaf 0x4ecd109)) (.fork (.fork (.leaf 0x21132f4cb97)
      (.leaf 0x5f2c139)) (.leaf 0x4ee92664448921)))) (.fork (.fork (.fork (.fork (.leaf 0x7f4dfcf)
      (.leaf 0x8452112844210e)) (.leaf 0xa4a4e9b)) (.fork (.fork (.leaf 0x3f3cbd5)
      (.leaf 0x23b88ed21027ef8d252f18bba2ed0bb02eb4b9d2e5cb072678926)) (.leaf 0x291589c6269)))
      (.fork (.fork (.fork (.leaf 0x22c489d) (.leaf 0x9f2e7c38f623b13e8cbaa))
      (.leaf 0x29154a05277)) (.fork (.fork (.leaf 0x7ee4d29) (.leaf
      (words [0xa92930a38247c916, 0xcd1c3448d0f3418b, 0x8d8e32373cdc336f, 0x643b10db3ec8e453,
      0x2784935124448910, 0x793b64ed13974e1d, 0x8999fbe7ee1faa7e, 0x2268])))
      (.leaf 0x3a68e903a18db92c30864))))))

/-- A part of `db6_6`. -/
def db6_6_83 : Bank ℕ :=
  .fork db6_6_81 db6_6_82

/-- A part of `db6_6`. -/
def db6_6_84 : Bank ℕ :=
  .fork db6_6_80 db6_6_83

/-- A part of `db6_6`. -/
def db6_6_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x2130849a11c3e44b96))
      (.fork (.leaf 0x8474d33) (.leaf 0x2265892ca4d))) (.fork (.fork (.leaf 0x78f48d9)
      (.leaf 0x292349f911e4360f843488ba9249c08f)) (.leaf 0x1f9b4ea5383))) (.fork (.fork (.fork
      (.leaf 0x2128849a124848a120) (.leaf 0x43bc07d)) (.leaf 0x4454fc1)) (.fork (.fork
      (.leaf 0x10f92eb4b21) (.leaf 0xe523940e4e3920e34316ca4c28e09a9)) (.leaf 0x25258f3e39d))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94)
      (.leaf 0x8991fb87ed8fd13948e44316cbbb2e50b0d28dc9bd)) (.leaf 0x4ec4dd9)) (.fork (.fork
      (.leaf 0x139129049e1) (.leaf 0x193064b96885a18caa2d64b462c0ca8e26bc0a5)) (.leaf 0x7eddfa3)))
      (.fork (.fork (.fork (.leaf 0x17df05340af) (.leaf
      (words [0xb02e3cb022954840, 0xcd192f48bbe2ec8b, 0xeb1fa13eb4e8338c, 0x844a10e8405fc07,
      0x7c499a23b389da13, 0x529109f467c89f1a, 0xa4]))) (.leaf 0x1fa944450df)) (.fork (.fork
      (.leaf 0x22592f14b9d) (.leaf
      (words [0xa02a48a8f271c91f, 0xcd0f3184bba2ec0b, 0xee8faf3e6ce8e373, 0x8496924043a4fc43,
      0x2587ea93c04ed927, 0xa252294523a68a12, 0x291e99f266f94]))) (.leaf 0x64597c259b951a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e54b93) (.leaf 0x1f9d)) (.fork (.leaf 0x3824db9)
      (.leaf 0x13b))) (.fork (.fork (.leaf 0xcd928b49af) (.leaf 0x2c349c326a099e))
      (.leaf 0x27cb4f7d3c1))) (.fork (.fork (.fork (.leaf 0x2a54145) (.leaf 0x8e91fa83444914))
      (.leaf 0x89d4f9b)) (.fork (.fork (.leaf 0x6e24b97) (.leaf 0x10e5)) (.leaf 0xa446667))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e1d381) (.leaf 0x894d3b74e58e453768dd8))
      (.leaf 0x21233a2ce3b)) (.fork (.fork (.leaf 0x23db2a6ca59) (.leaf 0xb072c08099023c07b))
      (.leaf 0x266d84760ff))) (.fork (.fork (.fork (.leaf 0xba7) (.leaf 0x4a4527e3a54a99))
      (.leaf 0x292544fd11d)) (.fork (.fork (.leaf 0x4354cd9) (.leaf
      (words [0x3824a89282480916, 0xd112f18bc42908a, 0x8c4dc334e4d36349, 0x33f00e8b3914e3d3,
      0x124441910443b0fc, 0xa21207ed1fb2450d, 0x8f3a3b08e9a39789, 0x29209efa677])))
      (.leaf 0x3f28fc03ed8fac36fc9bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2870a1a2860a16) (.leaf 0xf8638c8b8a28d80e9)) (.fork (.leaf 0x25273504d0b)
      (.leaf 0x2c0c13b))) (.fork (.fork (.leaf 0x99ac915) (.leaf 0x1d3274788ce))
      (.leaf 0x22554edd399))) (.fork (.fork (.fork (.leaf 0x251a94625169452512) (.leaf 0x8f04139))
      (.leaf 0x3e6cf87)) (.fork (.fork (.leaf 0x13a52ea4b35)
      (.leaf 0x1f9e7e68fd03f38fba3944e3e38d0c5b2ed0b9d2c1ca3a26a099e)) (.leaf 0x99ee52f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43f50f9) (.leaf 0x1cd9)) (.leaf 0x1cd538ece1f)) (.fork (.fork
      (.leaf 0x28fca35) (.leaf 0x4e010d83940ba8274c9c3)) (.leaf 0x7f7dfcb))) (.fork (.fork (.fork
      (.leaf 0x210d04bc0f5) (.leaf 0x3edcdbe3518bbd2bf0917)) (.leaf 0x23a544450fd)) (.fork (.fork
      (.leaf 0x2f44bbd) (.leaf 0x36fcd2e3184b8a2c1cb0326f4138)) (.leaf 0x8e7224883d1fa0341490c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x34c8d3034b8d2c) (.leaf 0xddc3768dcd3720dc6))
      (.fork (.leaf 0x444cdc9) (.leaf 0x13d7))) (.fork (.fork (.leaf 0x10e328fc9c7)
      (.leaf 0x83c8fcd3e44e3d38e8b92)) (.leaf 0x83d5f9b))) (.fork (.fork (.fork
      (.leaf 0x11db0264087) (.leaf 0x3ec8d0a2ed890e)) (.leaf 0x9f14fc3)) (.fork (.fork
      (.leaf 0x1fb92f54b8b) (.leaf 0x4ef13b237649da)) (.leaf 0xb302c98b1c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1b926e41b8e6e31b8a) (.leaf 0x4a592944a49290)) (.leaf 0x949ce9b)) (.fork
      (.fork (.leaf 0xdc92c74b0d) (.leaf 0x177b)) (.leaf 0x252389f6249))) (.fork (.fork (.fork
      (.leaf 0x1235) (.leaf 0x8eca3b07ed9fb47ec9fac7ea8f8638c8d192f24baa2bf4920))
      (.leaf 0x2397496d24d)) (.fork (.fork (.leaf 0x1a7734bccb7)
      (.leaf 0x3a0ce53316cbbf2e28b0326f49a8267c13b)) (.leaf 0x8ef23b28ea239e3944a58))))))

/-- A part of `db6_6`. -/
def db6_6_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x245c913)
      (.leaf 0x9f5a7cc9f08fc12f28922)) (.fork (.leaf 0x8eccd1d)
      (.leaf 0xe8336fcc5a2c0ca8a2a109a9))) (.fork (.fork (.leaf 0x89a492d)
      (.leaf 0x9f427c49ee8fb83ed8e8e36e4bbb2bf4a9c2a209e024a0915)) (.leaf 0x20f14ea538b))) (.fork
      (.fork (.fork (.leaf 0x89f6277) (.leaf 0x4f14091)) (.leaf 0x4efcfc3)) (.fork (.fork
      (.leaf 0x12412e74b25) (.leaf 0xfae38ccb8a2c1c07b)) (.leaf 0x27c38f0e3b3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3f14fc3) (.leaf 0x8415fb47ec8bc82e4cb8f)) (.leaf 0x5e14e3b)) (.fork
      (.fork (.leaf 0x54f4a9f) (.leaf 0x37449d1)) (.leaf 0x26797f45fad))) (.fork (.fork (.fork
      (.leaf 0x1cd903d40d7) (.leaf 0x3ea4b0d2958a52270c9a5)) (.leaf 0x210944650e9)) (.fork (.fork
      (.leaf 0x23b12f24bad) (.leaf 0xe5031689a9)) (.leaf 0xa562930a4228e09a9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3184c5b) (.leaf 0x21027ed9fb43f0cf872f24ba02e30afd)) (.fork
      (.leaf 0x10db38ccdc5) (.leaf 0xa99))) (.fork (.fork (.leaf 0x3a6ca9d)
      (.leaf 0x9f4267c2a7ca98)) (.leaf 0x79a5a6d))) (.fork (.fork (.fork (.leaf 0x3ef411d)
      (.leaf 0x84420f238f4a40)) (.leaf 0x3f34faf)) (.fork (.fork (.leaf 0x7964bbf)
      (.leaf 0xe50342cc612e289a9)) (.leaf 0xa4ae7cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f353cb) (.leaf 0xbbe2ef0bba)) (.leaf 0x8ec4e53)) (.fork (.fork (.leaf 0x2a64a8f)
      (.leaf 0x2eb0b07211c099023c07b)) (.leaf 0x292384ce111))) (.fork (.fork (.fork
      (.leaf 0x3ec490d) (.leaf 0x252c948a5153f28fb636e4d223438bb72ec89bc26a090c))
      (.leaf 0x1fcf4a1d22d)) (.fork (.fork (.leaf 0x4ea4d05)
      (.leaf 0x27d48a1a271897e1208425fd27f40fc13e6c920)) (.leaf 0x1e647969e507918e2b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a4ca8f) (.leaf 0xe4b)) (.fork
      (.leaf 0x27c534dcd1b) (.leaf 0x99f))) (.fork (.fork (.leaf 0xb2f276c99f) (.leaf
      (words [0x912a189c3269490b, 0x4d0b32ecbce2c08a, 0xa68e8638a8e0c36e, 0x69291124420fcb3,
      0xa49291]))) (.leaf 0x23cf4f7d3a5))) (.fork (.fork (.fork (.leaf 0x9f5e7cf)
      (.leaf 0x13b44430fb83440915)) (.leaf 0x3e94f91)) (.fork (.fork (.leaf 0x54c4b3b)
      (.leaf 0xe50342cd082c1c07b)) (.leaf 0xa4ae52f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48f5237) (.leaf 0x83f8e372efcb97)) (.leaf 0x7ee4e33)) (.fork (.fork
      (.leaf 0x21172a1ca43) (.leaf 0xdcf36e4d442c1c9dd26a49a42100138)) (.leaf 0x8ed6113))) (.fork
      (.fork (.fork (.leaf 0x4bc125) (.leaf 0x6928e2a3830db9341ccbb243c865)) (.leaf 0x252744fd105))
      (.fork (.fork (.leaf 0x32acc5b) (.leaf 0x3940b0326a485e)) (.leaf 0x23c489c211c7f20d2f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x38b4e2b) (.leaf 0x89622562f24ba1))
      (.leaf 0x498cdd1)) (.fork (.fork (.leaf 0x11352a449c9)
      (.leaf 0x8eea3b48ec23ae8e72396897a25c3e90e5036fcbb22eb4b0d)) (.leaf 0x89d5fd5))) (.fork
      (.fork (.fork (.leaf 0x13c704bc08f) (.leaf 0x43dce4f3718dc4)) (.leaf 0x4e5d0ef)) (.fork
      (.fork (.leaf 0x21052f14b93) (.leaf 0x4481102370c9c8)) (.leaf 0x4ee12644440fbc3450915))))
      (.fork (.fork (.fork (.fork (.leaf 0x1fc07ef9fbc7ee9fb8) (.leaf 0x7ed9fb47ec9fb0))
      (.leaf 0xa454e87)) (.fork (.fork (.leaf 0x3e9cbad) (.leaf 0xfc036f8bac2e28b072c0807b))
      (.leaf 0x27cd89ee25d))) (.fork (.fork (.fork (.leaf 0x4f14927)
      (.leaf 0x2923492d0ef3ea4e9a3a18e3036f8d222c08a91249c13b)) (.leaf 0x26774a35263)) (.fork
      (.fork (.leaf 0x7e84d0b) (.leaf
      (words [0xba2ea4b0327249bd, 0xe3334d8d2f3418b, 0xebcfa23e38f8a3e2, 0xe6f293963f04fb23,
      0x52e8f0e39b8481d1, 0x2]))) (.leaf 0x2a70a922a209bd))))))

/-- A part of `db6_6`. -/
def db6_6_87 : Bank ℕ :=
  .fork db6_6_85 db6_6_86

/-- A part of `db6_6`. -/
def db6_6_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9)
      (.leaf 0x94b25229460fad2ed090c)) (.fork (.leaf 0x89a4d27) (.leaf 0x1f9b3428d08))) (.fork
      (.fork (.leaf 0x1fd9) (.leaf 0x9f053c04a0d12a44a0fc4347091f)) (.leaf 0x1fb94f1d383))) (.fork
      (.fork (.fork (.leaf 0x8956253) (.leaf 0x4a4c14f)) (.leaf 0x49e4fd1)) (.fork (.fork
      (.leaf 0x11192f24b21) (.leaf 0x7ed511943690d8)) (.leaf 0x26738f2e3a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ea4fa3) (.leaf 0x493522d3ea0e473718b342ca8b0d28dc9de27449c9))
      (.leaf 0x13dd3a34dd9)) (.fork (.fork (.leaf 0x4f1c9db) (.leaf 0xdcd2754099))
      (.leaf 0x25257f4dfa1))) (.fork (.fork (.fork (.leaf 0x1a5f049c0c1) (.leaf
      (words [0xbc267892a24a0920, 0x8bb52e3cb0229549, 0x490d043184bc42ed, 0x63a10e833954db93,
      0xfba3ec8fa83a58e8, 0xf90fc4368fce3f30, 0x8ef5fb848b911c43, 0x267a99c266a])))
      (.leaf 0x1fcf44cd0d9)) (.fork (.fork (.leaf 0x23972ed4ba9)
      (.leaf 0x3940dbf342cc5a2c1cb0326a49a4)) (.leaf 0x1e287351b8068b0b97))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f00bbe2ef0bba) (.leaf 0x292ba4869159f5e7cd9f0491c)) (.fork
      (.leaf 0x3a14dbf) (.leaf 0x9d5))) (.fork (.fork (.leaf 0x37249cb)
      (.leaf 0x9f3a7be3f14e8126a499f)) (.leaf 0x4f953db))) (.fork (.fork (.fork (.leaf 0x347c127)
      (.leaf 0x49d125637349d2)) (.leaf 0x23b53f44fa5)) (.fork (.fork (.leaf 0x741cbc5)
      (.leaf 0x1343)) (.leaf 0x99ee669)))) (.fork (.fork (.fork (.fork (.leaf 0x4ead3a9)
      (.leaf 0x894d10f43b90ec)) (.leaf 0x89a4e49)) (.fork (.fork (.leaf 0x9a0ca9f)
      (.leaf 0x4f093b82eb0b302c90b0727689bd2694099023c07b)) (.leaf 0x27c38476109))) (.fork (.fork
      (.fork (.leaf 0x3744865) (.leaf
      (words [0xd2bf4a9128e09c9, 0x4dbe2f44bb72c74b, 0xe28e8f3a0cdd0371, 0xe4e010ee4390f9c3,
      0x3cc4f193c44ebd39, 0xf9fb87e693e74f75, 0x8eea3b47f71fd67e, 0x25198f623d2])))
      (.leaf 0x48dd22d)) (.fork (.fork (.leaf 0x44fcd43) (.leaf
      (words [0x12342cc5b26a091f, 0xdcf370cd223460d, 0x4190e2393ce4738f, 0x54e3527849011244,
      0xfac7e993b64ed13a, 0x9a114844a0f883d9, 0x8eea3a689]))) (.leaf 0x1270499925c4948dd1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2934a4b) (.leaf 0x3a68d462a7814d)) (.fork
      (.leaf 0x267b350cd0f) (.leaf 0xa89))) (.fork (.fork (.leaf 0xa44c929)
      (.leaf 0xe2a3830db93364cb82194847)) (.leaf 0x23974ebd3a1))) (.fork (.fork (.fork
      (.leaf 0x99de673) (.leaf 0x9f4c14f)) (.leaf 0x1fb53f14f8b)) (.fork (.fork
      (.leaf 0x13c32f24b33) (.leaf 0x3eb8e502c1c07b)) (.leaf 0x9f5e52f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x112e44b112a44a1126) (.leaf 0xcc5)) (.leaf 0x391ce33)) (.fork (.fork
      (.leaf 0x1fcb2a1ca3b) (.leaf 0x3a6cdc236fc9a9211c099023c07b)) (.leaf 0x89d6129))) (.fork
      (.fork (.fork (.leaf 0x23d3053c107) (.leaf 0x32e4c612bf4847)) (.leaf 0x23c144a50f7)) (.fork
      (.fork (.leaf 0x9f4cbc7) (.leaf 0x34bcc612bf49af)) (.leaf 0x8eba25a8419fb2346491e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3724dc5) (.leaf
      (words [0xaa3e6cd112e80916, 0x613084ba11683c5f, 0xe9a2868a1225f892, 0xb99be51a945a5128,
      0x9f5e7c]))) (.fork (.leaf 0x4794dcd) (.leaf 0xfcb))) (.fork (.fork (.leaf 0x44249c7)
      (.leaf 0xfcd3768dd936fcbb32c34a3627709af)) (.leaf 0x892df9b))) (.fork (.fork (.fork
      (.leaf 0x134302bc08f) (.leaf 0x9f527ca9f00fc42f20920)) (.leaf 0xa48cfcd)) (.fork (.fork
      (.leaf 0x7f7cb8f) (.leaf 0x4e58f9a)) (.leaf 0x4e7924a43d8fa2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e6c79a9e687999e64) (.leaf 0x69c1a6e69b1a68)) (.leaf 0x9a0ce99)) (.fork (.fork
      (.leaf 0xe452e74b07) (.leaf 0x13b44430fb83440916)) (.leaf 0x266f89c6253))) (.fork (.fork
      (.fork (.leaf 0x4dec8dd) (.leaf 0x13e54e30e9a3a18dcd36f8ba82c08a99277814d))
      (.leaf 0x25194a05259)) (.fork (.fork (.leaf 0x1e4b342ccd9) (.leaf
      (words [0x8b2cd4b03269085e, 0xce4734bcbbe2ec0b, 0x364f8b3948e50393, 0x87e6924044b912a4,
      0x94b25289499fb]))) (.leaf 0xa46a7c699ca51e3a34a8e))))))

/-- A part of `db6_6`. -/
def db6_6_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089bc) (.leaf 0x26f09a82678840))
      (.fork (.leaf 0x8f6cd45) (.leaf 0x1fd63a54d463508c5b))) (.fork (.fork (.leaf 0x24a490b)
      (.leaf 0x5a140a5)) (.leaf 0x21094f05391))) (.fork (.fork (.fork (.leaf 0x8ec63ad)
      (.leaf 0x645c0b7)) (.leaf 0x6eccfc1)) (.fork (.fork (.leaf 0x49f4b25) (.leaf 0x1fb27ec0d1d))
      (.leaf 0x29278f6e3b5)))) (.fork (.fork (.fork (.fork (.leaf 0x10de43710da43610d6)
      (.leaf 0xd5)) (.leaf 0x6944e0f)) (.fork (.fork (.leaf 0x64e4a9f)
      (.leaf 0x139e43d8e333768dbf316cb962c1c9d126a4099)) (.leaf 0x27d37f7dfb7))) (.fork (.fork
      (.fork (.leaf 0x1e6704bc0df) (.leaf 0x1bd5)) (.leaf 0x226d44a50ed)) (.fork (.fork
      (.leaf 0x2eecbb1) (.leaf
      (words [0xa02e70a92247c916, 0x8d3234bcd1c3444b, 0xe5d12e44a8fc43a3, 0x97f29fc87ea93c04,
      0x3c48e9a27689c224, 0x291e9f0666f8f1a]))) (.leaf 0x3ea0f9e3e50f8a))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x342cd07) (.leaf 0xa4ae921a454fcd)) (.fork (.leaf 0x10fb394cdc9)
      (.leaf 0x1fa9))) (.fork (.fork (.leaf 0x2a249c3) (.leaf 0x13a43e1cddc2cd0a37))
      (.leaf 0x20f16e8db81))) (.fork (.fork (.fork (.leaf 0x10ef03fc07d) (.leaf 0x9a0a67899b8fb9))
      (.leaf 0x99b4fbb)) (.fork (.fork (.leaf 0x1f9b2ec4b8f) (.leaf 0x4f70d38))
      (.leaf 0xa46e911)))) (.fork (.fork (.fork (.fork (.leaf 0x5e9d7a5) (.leaf 0x43510d243410cc))
      (.leaf 0x23d33a6ce51)) (.fork (.fork (.leaf 0xd092ed4b03) (.leaf 0xa4)) (.leaf 0x8f2e277)))
      (.fork (.fork (.fork (.leaf 0x43fc90b) (.leaf
      (words [0xdb272490c242808f, 0x8d472edcb1d2c349, 0x390fb03a2ce8336f, 0x4a4d27e44a90ee4,
      0x9134f413cc4f113b, 0x2]))) (.leaf 0x21274a2d23d)) (.fork (.fork (.leaf 0x17e13504ca1)
      (.leaf 0x39409c326a099e)) (.leaf 0x210c840a0f883b8e3f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ca8b282c98b24) (.leaf 0xa4ae921a4567d79f367c18f6e3b1)) (.fork
      (.leaf 0x29233504d25) (.leaf 0x266d))) (.fork (.fork (.leaf 0xbad29549a5)
      (.leaf 0x290e9f3a7ba3f40fce36e4d0f2c1cb02245090c)) (.leaf 0x4f053b1))) (.fork (.fork (.fork
      (.leaf 0xa4a6927) (.leaf 0x7951a583ee0bbd)) (.leaf 0x3e8cf99)) (.fork (.fork
      (.leaf 0x692cbb3) (.leaf 0xe503184b8a26a407b)) (.leaf 0x9eee66d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x49bd26d) (.leaf 0x3920e3b38d8e34)) (.leaf 0x3944e3d)) (.fork (.fork
      (.leaf 0x8e5ca55) (.leaf 0x22563494bc62f10bba2ec0ba12e4cb072678926)) (.leaf 0x2519847e0f5)))
      (.fork (.fork (.fork (.leaf 0x272c847)
      (.leaf 0xa4563d88ee23b43e48e8f3940dbe2ea8ba82e30afd2958a54)) (.leaf 0x267f450d111)) (.fork
      (.fork (.leaf 0xe8b34dcc5b)
      (.leaf 0x9ef9262496114344911064410fc33f00dcf370cd182f18bc4275092a24a0920))
      (.leaf 0x92a2480916243085f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3950e523940e4e)
      (.leaf 0xa4ae3b47ee0f8a3940e4838c8c5b2ea4b8f2c34afd2a289c324b0091)) (.leaf 0x138538dcddb))
      (.fork (.fork (.leaf 0x49cc9d1) (.leaf 0x38d8dbf2eccb0d2950864)) (.leaf 0x8ed5fc1))) (.fork
      (.fork (.fork (.leaf 0x15390534099) (.leaf
      (words [0x229549cc271890a, 0xd243168bbe2eb4b, 0xeb8fa43e88e5036e, 0x6497111c44490fe3,
      0x8ea639f4ec13a]))) (.leaf 0x153b450d08f)) (.fork (.fork (.leaf 0x84bcb95) (.leaf 0x59c1652))
      (.leaf 0x4f6928644c8d36)))) (.fork (.fork (.fork (.fork (.leaf 0x210083fa0fc83ea0f8)
      (.leaf 0x89ca27089b226a)) (.leaf 0x10b9)) (.fork (.fork (.leaf 0x42d4b21)
      (.leaf 0x9f10dbe2e28b07269407b)) (.leaf 0x8ece397))) (.fork (.fork (.fork
      (.leaf 0x1a53242c8bf) (.leaf 0x292349f911e43d8fa23488b8b249c08f)) (.leaf 0x4a5d283)) (.fork
      (.fork (.leaf 0x83d4d09) (.leaf
      (words [0x352c0ca862a10a4c, 0x4d2f3470d122efcb, 0x91ce32370cdbf34e, 0xa3eb0fa53a0ce533,
      0x29344b912a43e4fc, 0xd226c7f41fc74e95, 0x9efa66a8f5e28689, 0xa4a2924a48a7d4])))
      (.leaf 0x4f993dc4f48b30))))))

/-- A part of `db6_6`. -/
def db6_6_90 : Bank ℕ :=
  .fork db6_6_88 db6_6_89

/-- A part of `db6_6`. -/
def db6_6_91 : Bank ℕ :=
  .fork db6_6_87 db6_6_90

/-- A part of `db6_6`. -/
def db6_6_92 : Bank ℕ :=
  .fork db6_6_84 db6_6_91

/-- A part of `db6_6`. -/
def db6_6_93 : Bank ℕ :=
  .fork db6_6_77 db6_6_92

/-- A part of `db6_6`. -/
def db6_6_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x7a19e7c79c88d8)) (.fork
      (.leaf 0x8404d13) (.leaf 0xe4f))) (.fork (.fork (.leaf 0x23648c5)
      (.leaf 0x7f250f63950d473184b8a2a449a5)) (.leaf 0x1a6f4f2d35d))) (.fork (.fork (.fork
      (.leaf 0x842e109) (.leaf 0x8ef23ba8ee23b4)) (.leaf 0x43dcfa3)) (.fork (.fork
      (.leaf 0x10dd2e34b21) (.leaf
      (words [0x8a2900a3e26f09a5, 0x4b932e3cb072bf4a, 0x4bcd22343cc612e8, 0x83a0ce3d36e0d473,
      0xfc43f00fba3ea4e9, 0x7239689da2568930, 0x8eea3b48ec23a68e, 0xd494b2528949a3db,
      0xa4a2924a48a7]))) (.leaf 0x8ed639d)))) (.fork (.fork (.fork (.fork (.leaf 0x3954e53)
      (.leaf 0x292b8ed1fbf7ee0f8a3940e32316cba92c34a8a270c92c)) (.leaf 0x13953914dd7)) (.fork
      (.fork (.leaf 0x12932a6c9d3) (.leaf 0xe5038d8e32316cb0d290885f)) (.leaf 0x8f1dfcb))) (.fork
      (.fork (.fork (.leaf 0x167704e40a5) (.leaf 0x1fc13e2cd242e3c928)) (.leaf 0x43bd0db)) (.fork
      (.fork (.leaf 0x224b2ed4ba1) (.leaf 0x37349d5)) (.leaf 0x2d70b522d20b3e2c3099f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cfcb3b) (.leaf 0x2261)) (.fork (.leaf 0x29233514d29)
      (.leaf 0xddb))) (.fork (.fork (.leaf 0x26f49a9)
      (.leaf 0xa48a7ce99c13c43f40fce3f10dbe34ccd0f342cbce2c34b0224b0928242c864))
      (.leaf 0x4f353b1))) (.fork (.fork (.fork (.leaf 0x234c0d7) (.leaf 0x3ea0f8a))
      (.leaf 0x22593f04f99)) (.fork (.fork (.leaf 0x6974bbf) (.leaf 0x316807b))
      (.leaf 0x9f16679)))) (.fork (.fork (.fork (.fork (.leaf 0x49fd27d) (.leaf 0x86))
      (.leaf 0x8404e3f)) (.fork (.fork (.leaf 0x8ecca59) (.leaf
      (words [0x4227749ca249891c, 0xca922a38a562920a, 0x43cbb42eb4b972c1, 0xb3714d25346cd183,
      0xfc03e2ce51391ce3, 0x8910443f50e33f10, 0x7ef9faa7ea112a44, 0xa88e7225889120f4,
      0x27d499ea670999a3]))) (.leaf 0x840e0f9))) (.fork (.fork (.fork (.leaf 0xa2d2374847) (.leaf
      (words [0xcc267c915219414d, 0x4bd22a78a9a29589, 0x4c8d1b3440d0b2f5, 0x83a3cdbe3500d383,
      0xfb849f8fcd3f10e9, 0x2a67e8ed22748481, 0x291ea46a7cc9f]))) (.leaf 0x27c144b511b)) (.fork
      (.fork (.leaf 0xcb5) (.leaf
      (words [0xa3420bbe2e58865, 0x8f913954e453444d, 0x4621167ea9fa03ee, 0xf89a225e89161328,
      0x9a0252]))) (.leaf 0x2f50bca2f00bb62c349a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27589d427489d0) (.leaf 0x3748b2a2758085)) (.fork (.leaf 0x251b34ccd07)
      (.leaf 0x4f4927e3a18dcc2a209ca267c139))) (.fork (.fork (.leaf 0x946c90f)
      (.leaf 0xa4725203a2ca90)) (.leaf 0x21174f4d391))) (.fork (.fork (.fork (.leaf 0x8f163c1)
      (.leaf 0x74a4145)) (.leaf 0x787cf8b)) (.fork (.fork (.leaf 0x13832e3cb35)
      (.leaf 0x8e7e0f16928bb52eb4b97)) (.leaf 0x8f2e3c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43950e3) (.leaf 0x1e51)) (.leaf 0x1a813a34e0b)) (.fork (.fork (.leaf 0x69a4a0f)
      (.leaf 0x8e92254894a0f87ecd3a5444110e3ee8e312f20bbe2e2cb3528d0915)) (.leaf 0x29217f4dfbf)))
      (.fork (.fork (.fork (.leaf 0x1f9d04440e9)
      (.leaf 0x693d3ba4ec135a4d60dd03720d0a2c80b02217c07b)) (.leaf 0x239744150f7)) (.fork (.fork
      (.leaf 0x944cbb5) (.leaf 0x127e3940dbf34c8c5a2e28b03270c865)) (.leaf 0x494124648f1232)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3478d1c3468d18) (.leaf 0x9a0267699b0fba2ef8916))
      (.fork (.leaf 0x4424dc3) (.leaf 0xd36))) (.fork (.fork (.leaf 0x42349cd) (.leaf
      (words [0x8728dc9e02778920, 0xcb8c2c34a922a28a, 0xf44bb72ec8ba92e4, 0x3718dbf3510c5b2,
      0xe8638e8e323768dd, 0x10f64360f8e3e28, 0x840a0f97ed939644]))) (.leaf 0x20fb73f5cd5))) (.fork
      (.fork (.fork (.leaf 0x1113049c07b) (.leaf 0x3828cb628388ba)) (.leaf 0x99ecfb9)) (.fork
      (.fork (.leaf 0x1fa92ef4b8b) (.leaf 0x4f44139)) (.leaf 0xa48e917)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a3468c9a3068b9a2c) (.leaf 0x44e113644d1132)) (.leaf 0x23db3a5ce55)) (.fork
      (.fork (.leaf 0xd232f3cafd) (.leaf 0xb6)) (.leaf 0x895e24b))) (.fork (.fork (.fork
      (.leaf 0x4444917) (.leaf 0x49d0e9a3a18ddc3768dd036f8d0a2c90b0c2c08840))
      (.leaf 0x2253498d247)) (.fork (.fork (.leaf 0x1a4b342ccb7)
      (.leaf 0x23b089720f67ed0fc038f4d24344cd062f10865)) (.leaf 0x899225a8942246391ca4a))))))

/-- A part of `db6_6`. -/
def db6_6_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23648d7)
      (.leaf 0x9a0267699b0fb72ef8916)) (.fork (.leaf 0x8e5cd05) (.leaf 0x3a0cdbf2efcb03269013b)))
      (.fork (.fork (.leaf 0x845492d) (.leaf 0xa43a67a99c0fc43ec0db92a78a982a389c32678840))
      (.leaf 0x1fc94f55387))) (.fork (.fork (.fork (.leaf 0x899e263) (.leaf 0x4e34091))
      (.leaf 0x4e5cf9b)) (.fork (.fork (.leaf 0x111d2f54b1f) (.leaf 0xe332e28b0726a407b))
      (.leaf 0x26818f6e3a7)))) (.fork (.fork (.fork (.fork (.leaf 0x3ec4faf)
      (.leaf 0xfa8391ce372e3cb0d2c0ca37)) (.leaf 0x13e93a64ddd)) (.fork (.fork
      (.leaf 0x13e72a6c9dd) (.leaf 0x13424ce11283770dda2c0ca8827309bd210414d026407b))
      (.leaf 0x252b7f7dfa3))) (.fork (.fork (.fork (.leaf 0x1b8f03fc0cd) (.leaf 0xa43c928))
      (.leaf 0x20f3440d0e5)) (.fork (.fork (.leaf 0x239b2edcbad) (.leaf 0x3940d0b3168b072c0c9a9))
      (.leaf 0x1e5073f1ba86950bbf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f24bc5)
      (.leaf 0xa49291aa4422688998fcb3910929)) (.fork (.leaf 0x421cdc5) (.leaf 0x9a9))) (.fork
      (.fork (.leaf 0x38dca39) (.leaf 0x99ba66c99aa6663f14e8234c8bba2a7ca982a48a8e26bc138))
      (.leaf 0x226559bd63b))) (.fork (.fork (.fork (.leaf 0x3774091) (.leaf 0x1bb26ea0e17))
      (.leaf 0x23bb3f3cfa9)) (.fork (.fork (.leaf 0x78f4ba9)
      (.leaf 0x3768dc52e3cb8a2cd4a5828d89a92694865)) (.leaf 0xa46e7c7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4ee53b3) (.leaf 0x920247891c)) (.leaf 0x22833a5ce47)) (.fork (.fork
      (.leaf 0x9f3ca9f) (.leaf 0x139e44a8dc936fcd422e3cb2e2c1cb0328d807b)) (.leaf 0x27cb849e10b)))
      (.fork (.fork (.fork (.leaf 0xe2d2364865)
      (.leaf 0x25198f623d27f713e94e7938043b90e43e28f883a3cdbe2edcb0d2bf49db))
      (.leaf 0x1f9f495d22f)) (.fork (.fork (.leaf 0x499cd19)
      (.leaf 0x1f9a3a0ce523940bbf2c0c9c3267c13b)) (.leaf 0x4f293c04ed93ac37649de)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a55) (.leaf 0x7f58f89)) (.fork
      (.leaf 0x2683351cd11) (.leaf 0xe36))) (.fork (.fork (.leaf 0xa48492d) (.leaf
      (words [0x2c24a091c245490c, 0xd062f54bba2c089, 0xa68dda36f8d32346, 0x44210fe3f0cfc03,
      0x9f393c449d112]))) (.leaf 0x23b34f0d3a1))) (.fork (.fork (.fork (.leaf 0x9f067bd)
      (.leaf 0xa49414d)) (.leaf 0x1fb93f34f8b)) (.fork (.fork (.leaf 0x13c92f44b31)
      (.leaf 0xfae2c1c07b)) (.leaf 0xa48651d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1142450113e44f113a) (.leaf 0x1b9f)) (.leaf 0x7e8ce35)) (.fork (.fork
      (.leaf 0x1fdf2a6ca3b) (.leaf 0x13804360e5036e4b8b2c1c9d126a4840)) (.leaf 0x8e7e0f7))) (.fork
      (.fork (.fork (.leaf 0x251d0514111) (.leaf 0x3ee4fb636e4d283490d062ee8bb226f0928244c90c))
      (.leaf 0x446d107)) (.fork (.fork (.leaf 0xa474bd1) (.leaf 0x27ba4f4d3ac3ec4dbe2720846))
      (.leaf 0x8eca25e8429fb6346c922))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x376cdd9)
      (.leaf 0xa4ae921a4567d7)) (.leaf 0x123338dcdcf)) (.fork (.fork (.leaf 0x445c9c9)
      (.leaf 0x8e963963f30dbf3448d08316cbb32c34a36)) (.leaf 0x895dfb1))) (.fork (.fork (.fork
      (.leaf 0x138103a408f) (.leaf 0x895ce33341cb8f)) (.leaf 0x492d0f7)) (.fork (.fork
      (.leaf 0x20f52ed4b97) (.leaf 0x4e5138a)) (.leaf 0x4ea12544400fac341090b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1fac7ea9fa87e99fa4) (.leaf 0x7399ce47381cde)) (.leaf 0x9f14e8b))
      (.fork (.fork (.leaf 0x2f24b0d) (.leaf
      (words [0x22958a3826a407b, 0x8ba92e4cb8f2c1cb, 0xe2ce963914e3d36f, 0xd3f38fc43f00fba3,
      0x3968959f9a4e2d24, 0xea3b48ec23a68e72, 0x8e]))) (.leaf 0x267789ee255))) (.fork (.fork (.fork
      (.leaf 0x4e9c90b) (.leaf
      (words [0xfd2694920247c915, 0x4bbe2edcbaa2e30a, 0x714d1c3464d122f2, 0x93e18e473910e323,
      0xe54378fc43ee8fb, 0x7938a48f12324461, 0x4f013be4ef13a14e, 0xac7ea93dc4f693d2,
      0x226a8999fb47ec9f, 0x26808ec]))) (.leaf 0x252d4a5525b)) (.fork (.fork (.leaf 0x1e6934a4cd9)
      (.leaf
      (words [0x9c2a18a84292099e, 0xcb932e3cb072c0ca, 0x8f8d3634bcc5b2ef, 0xa3eb0f873a0ce523,
      0x39c8e5a10244f0fc, 0x9a3db8ed23b08e9a, 0x9efa66a94b252894])))
      (.leaf 0xa49a7d299fa52a3a54a9a))))))

/-- A part of `db6_6`. -/
def db6_6_96 : Bank ℕ :=
  .fork db6_6_94 db6_6_95

/-- A part of `db6_6`. -/
def db6_6_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0x228489ea2703e6cba0))
      (.fork (.leaf 0x892cd09) (.leaf 0x3a0cdbf3184bbf2c0c13b))) (.fork (.fork (.leaf 0x79cc8d9)
      (.leaf 0x27c49ee8e973a38db93518bbb2c0c9e024a0915)) (.leaf 0x1f9f4ebd387))) (.fork (.fork
      (.fork (.leaf 0x84c612f) (.leaf 0x444c07b)) (.leaf 0x48ccf8b)) (.fork (.fork
      (.leaf 0x11072eccb21) (.leaf 0x23b48e5a24c7e68fb03eb8fa93940e4e3494d0a))
      (.leaf 0x252d8f6e39d)))) (.fork (.fork (.fork (.fork (.leaf 0x3e1cf85)
      (.leaf 0x3ea4e523938dbf2c34a54)) (.leaf 0x4f14dd9)) (.fork (.fork (.leaf 0x13a129649e1)
      (.leaf 0x64e19325f997e454f15364a5cdce2cfcb0327448a80534099)) (.leaf 0x7f05fa3))) (.fork
      (.fork (.fork (.leaf 0x1933053c0b7) (.leaf 0x4e590d83e94f84)) (.leaf 0x1fb544650df)) (.fork
      (.fork (.leaf 0x22692f54b9f) (.leaf
      (words [0x3426a4920247c840, 0x4d1c346ca8f2920a, 0xf04f8f393cd41349, 0xe7ed13c04900fc43,
      0x3a68e721167f71fb, 0x867d49f2e3d88f3e, 0x292ba4]))) (.leaf 0xcd63330cc232e0afd))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2eb0baa2ea0ba6) (.leaf 0xbc1)) (.fork
      (.leaf 0xf9338fcdbf) (.leaf 0x2515))) (.fork (.fork (.leaf 0x348c9a9)
      (.leaf 0x266a3f14d322a7ca8e26bc99f2194847)) (.leaf 0x29134f4d3c9))) (.fork (.fork (.fork
      (.leaf 0x2d4c0af) (.leaf 0x23b2897a10a7ed8d1b)) (.leaf 0x239b3eccfa9)) (.fork (.fork
      (.leaf 0x6ea4bbd) (.leaf 0x1087)) (.leaf 0xa48e67d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x139a4e613964e51392) (.leaf 0xdd3)) (.leaf 0x892ce49)) (.fork (.fork
      (.leaf 0x949ca9f) (.leaf
      (words [0x728e09bd267807b, 0x4b932e3cb352c6cb, 0x8ccdcd3724d0e2ea, 0x3ea4f853920e3e3,
      0xf83f38fc43ee8fb, 0x224c7ed93874431]))) (.leaf 0x267784a60ff))) (.fork (.fork (.fork
      (.leaf 0x330c8c7) (.leaf 0x99e26763ee4e992ef8916)) (.leaf 0x44f5133)) (.fork (.fork
      (.leaf 0x4424d13) (.leaf 0x10fc3ea0e553764dcf)) (.leaf 0x4481116443110237149c8)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e4a37) (.leaf 0xfae3418bb22428111)) (.fork
      (.leaf 0x3494d11) (.leaf 0xd2d))) (.fork (.fork (.leaf 0x9eec91d) (.leaf 0xe8a34d8a8e))
      (.leaf 0x225f4f0d397))) (.fork (.fork (.fork (.leaf 0x948e521) (.leaf 0x94a414d))
      (.leaf 0x1f9b3eb4f8b)) (.fork (.fork (.leaf 0x13b32eecb2f)
      (.leaf 0x1f9a3f38fba3eccf8b3944e3e316cb9d2c1ca3a26a099e)) (.leaf 0x9eee51b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x443d10b) (.leaf 0x1a5f)) (.leaf 0x1e3b391ce2d)) (.fork (.fork
      (.leaf 0x7e6ca3b) (.leaf 0x239643f4fc4394cdc92ea49cd26b892a248007b)) (.leaf 0x89560f9)))
      (.fork (.fork (.fork (.leaf 0x225b049c0ff) (.leaf 0x3edcdb9335cafd)) (.leaf 0x23b1446d0fb))
      (.fork (.fork (.leaf 0x99c4bbf) (.leaf 0x3e90e863a0ce503714dbe3168b03))
      (.leaf 0x8e9225083f1fa8343c914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3518d443508d40) (.leaf 0x292ba48691599fdfa938f8d472c30929)) (.fork
      (.leaf 0x112b3a0cdc5) (.leaf 0x252d))) (.fork (.fork (.leaf 0x10f129349cd)
      (.leaf 0x4ef90fe3f34fb73770dd92eccb2f2c34a3627709cc245408f)) (.leaf 0x840dfb7))) (.fork
      (.fork (.fork (.leaf 0x12550444085) (.leaf 0x13964e310d83e94f84)) (.leaf 0xa43cfcd)) (.fork
      (.fork (.leaf 0x1fb92f44b8f) (.leaf 0x4491122448111e)) (.leaf 0x137a48990d233588d9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ce67391ce27381cde) (.leaf 0x4e913a24e8139e))
      (.leaf 0x99b4e87)) (.fork (.fork (.leaf 0x2ce4b07)
      (.leaf 0x22563f40fce3f10fc03eecfb13a58dbe3488ba12e4cb072c08a8a)) (.leaf 0x896624f))) (.fork
      (.fork (.fork (.leaf 0x4994917) (.leaf 0x21094f053be4ef13ba4e3138a)) (.leaf 0x23b349bd24d))
      (.fork (.fork (.leaf 0x6e44cc3) (.leaf 0x3a0ce502e28b03267c13b))
      (.leaf 0xa45a7c299ba51a3a04a8a))))))

/-- A part of `db6_6`. -/
def db6_6_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926)
      (.leaf 0xa49291aa440fcb2f38926)) (.fork (.leaf 0x8ef4d27)
      (.leaf 0x3ec0fae3e2ce3b3470d0a3420c5b2e2cb072c0c9a4))) (.fork (.fork (.leaf 0x8e8c913)
      (.leaf 0xd3a34e0d36)) (.leaf 0x20ff4ee538f))) (.fork (.fork (.fork (.leaf 0x8e7639b)
      (.leaf 0x59140a5)) (.leaf 0x6904fa9)) (.fork (.fork (.leaf 0x12512ea4b2b)
      (.leaf 0x3e88e4f3428d082e28b0726a407b)) (.leaf 0x27d38f6e3b3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f44fcd) (.leaf 0x893a24c2efcba1)) (.leaf 0x63b4e51)) (.fork (.fork
      (.leaf 0x5e04a39) (.leaf 0x5f2967649f4e9a3a18dc636fcd332c1ca8a2a1808f)) (.leaf 0x7ee5fb5)))
      (.fork (.fork (.fork (.leaf 0x1d1f04ec0d7) (.leaf 0x143)) (.leaf 0x2247440d0ef)) (.fork
      (.fork (.leaf 0x23bd2f54ba9) (.leaf 0x3e2cdbf2e289c3)) (.leaf 0xbac2e88b982e38afd))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x32eccb7) (.leaf
      (words [0x323464bd12f24afd, 0xfc336fcd4734f0d, 0xf5a26a8999fbe7ee, 0x59f5e7c89efa7bd8,
      0x291]))) (.fork (.leaf 0x10e738fcdc7) (.leaf 0x23d6))) (.fork (.fork (.leaf 0xf8b28dc9c3)
      (.leaf 0xe3636fcb352c34a37)) (.leaf 0x239f693da49))) (.fork (.fork (.fork
      (.leaf 0x1091029407b) (.leaf 0x2268897a2548928e47)) (.leaf 0x9464fb3)) (.fork (.fork
      (.leaf 0x2e7cb8b) (.leaf 0x84420f238f8a40)) (.leaf 0x9f467bb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f853dd) (.leaf 0xdd03738dcc)) (.leaf 0x8ef4e53)) (.fork (.fork (.leaf 0xc932cecb03)
      (.leaf 0x2c1c099023c07b)) (.leaf 0x8e5e24b))) (.fork (.fork (.fork (.leaf 0x3f3c92d)
      (.leaf 0x948e26a84593d149f90ee4390e8b3a0cdbe351cd052edcb0d2a449db243008f))
      (.leaf 0x20f14955237)) (.fork (.fork (.leaf 0x4f14d29)
      (.leaf 0x1f9a3a0ce502f50bbf2c0c9c3267c13b)) (.leaf 0x7f01fb67eb1fa238cca3a)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b) (.leaf 0xa45)) (.fork
      (.leaf 0x27d7351cd1b) (.leaf 0xb0d))) (.fork (.fork (.leaf 0x2d6c9a5) (.leaf
      (words [0xde24b0928245490c, 0x8cb82f54bba2c089, 0x6f8d383460d0632e, 0xc3880e163830dda3,
      0x10843f8fcb3f10e8, 0x3a7cc4f112744481, 0x291a9f]))) (.leaf 0x25174f4d3ab))) (.fork (.fork
      (.fork (.leaf 0x2916a452912a44290e) (.leaf 0x23708be)) (.leaf 0x20f93edcf91)) (.fork (.fork
      (.leaf 0x64ecb5d) (.leaf 0xe50269407b)) (.leaf 0x94ae517)))) (.fork (.fork (.fork (.fork
      (.leaf 0x494524d) (.leaf 0x894e10083ed38c48e0fa93e20f863940e3d38ccd0e2efcb0228fca3a28d89a9))
      (.leaf 0x1fc93a14e37)) (.fork (.fork (.leaf 0x8934a4d)
      (.leaf 0x4f913a04e0127e44f10d83518d403184ba9277414d)) (.leaf 0x8f5e12f))) (.fork (.fork
      (.fork (.leaf 0x290f04ec12f) (.leaf 0x2926a4727ba99c26663f30dbe3490d232f4899e24a8928))
      (.leaf 0x444d111)) (.fork (.fork (.leaf 0x38fcc61) (.leaf
      (words [0x1b2ec0a882480908, 0x8f913a0cd3634bcd, 0xe79f9a3f04faf3e6, 0x2848211883d9fb57,
      0x3b089da24a892613, 0xa25198f3a3c68f12, 0x29149f5266c94]))) (.leaf 0x23ca89da1227f38d39)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x38dce33) (.leaf
      (words [0x5b2ef8ba02e3cb0d, 0xcfae36fcd473490c, 0x999fbe7ee0fcc3f2, 0xba46a9108eea3b48,
      0x292]))) (.leaf 0x12893a34dcf)) (.fork (.fork (.leaf 0x276c9d1)
      (.leaf 0x38d8dbf2ec8b0d29549af)) (.leaf 0x8e5dfa3))) (.fork (.fork (.fork
      (.leaf 0x13e7053c091) (.leaf 0x3764c5b2c80b02)) (.leaf 0x4ebd0ff)) (.fork (.fork
      (.leaf 0x21112f44b95) (.leaf 0x178e58e8a4d)) (.leaf 0x4f0126c4460fc4347091f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7f25fc7) (.leaf 0x84020fe83ea0f8)) (.leaf 0xa48ce9b)) (.fork (.fork
      (.leaf 0x3f14bc9) (.leaf 0xdbe2e28b072c0807b)) (.leaf 0x291589c6267))) (.fork (.fork (.fork
      (.leaf 0x13e3) (.leaf 0x29139ee8fb93ed8e8b3a0cdbe351cd242f48bd12eecbb7249c915))
      (.leaf 0x27d14a4d267)) (.fork (.fork (.leaf 0x7ee4d23)
      (.leaf 0xe83394ce33316cb8a2c0ca9e28d89bd26a013b)) (.leaf 0x3a58e8c3a08db9))))))

/-- A part of `db6_6`. -/
def db6_6_99 : Bank ℕ :=
  .fork db6_6_97 db6_6_98

/-- A part of `db6_6`. -/
def db6_6_100 : Bank ℕ :=
  .fork db6_6_96 db6_6_99

/-- A part of `db6_6`. -/
def db6_6_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0x213284a211e3e3cb98))
      (.fork (.leaf 0x845cd2f) (.leaf 0xa57))) (.fork (.fork (.leaf 0x78b48d9)
      (.leaf 0x3940b8e2e289c3)) (.leaf 0x4e5d383))) (.fork (.fork (.fork (.leaf 0x847e119)
      (.leaf 0x436407b)) (.leaf 0x444cfc3)) (.fork (.fork (.leaf 0x10f92ea4b1d)
      (.leaf 0x3184bac2e28b07269407b)) (.leaf 0x25238f3e39d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a3ce8b) (.leaf 0x1fbf3f04fa93924e323764dbf2f1cbbb2edcb8a2cd09de27249bd))
      (.leaf 0x4eb4ddd)) (.fork (.fork (.leaf 0x138b28fc9db) (.leaf 0x4e2cb942cd0b322cc0b20))
      (.leaf 0x7eddf9b))) (.fork (.fork (.fork (.leaf 0x17cb04e40af)
      (.leaf 0x20f37e793a63ee4e333438b8f2c08a55)) (.leaf 0x1fa7442d0d9)) (.fork (.fork
      (.leaf 0x22572f1cb9d) (.leaf 0x292ba4863d88eea1288465fdc7ef8f8f3504d25))
      (.leaf 0x18ec5e6164453c0a57))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e3cb8d)
      (.leaf 0x110)) (.fork (.leaf 0x374cdbf) (.leaf 0x10f9))) (.fork (.fork (.leaf 0xcbb283c9af)
      (.leaf 0x111c44210fe3720dc22c84b0d)) (.leaf 0x4f1d3bd))) (.fork (.fork (.fork
      (.leaf 0x293c0ff) (.leaf 0x8e91fa8343c914)) (.leaf 0x89ccf9d)) (.fork (.fork
      (.leaf 0x6e04b95) (.leaf 0x10ff)) (.leaf 0x9f5667b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13864e113824e0137e) (.leaf 0x25267f51fd27ec4e3336e4d2f3494d18342cbbf2c08a8a))
      (.leaf 0x21173a14e3b)) (.fork (.fork (.leaf 0x23d92a7ca57) (.leaf 0xb072c089a8211c07b))
      (.leaf 0x266f84760f9))) (.fork (.fork (.fork (.leaf 0x2c1c85f)
      (.leaf 0xfb83ed8e8c36e4d112eec915)) (.leaf 0x291544bd123)) (.fork (.fork (.leaf 0x4334cd9)
      (.leaf 0x23c044a90ec3ea4e833948e503938e322f38bb02c0ca84270c9a4))
      (.leaf 0xfcc3f08fb83eb8db9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27849df)
      (.leaf 0xe283350a2c23600df)) (.fork (.leaf 0x252b350cd07) (.leaf 0xb072c0c13b))) (.fork
      (.fork (.leaf 0x24a4915) (.leaf 0x129249f8b26)) (.leaf 0x22554ee5397))) (.fork (.fork (.fork
      (.leaf 0x8f663d7) (.leaf 0x89ac139)) (.leaf 0x7994fd1)) (.fork (.fork (.leaf 0x13a52eb4b31)
      (.leaf 0x210283e0fae3944e3e342cc5b2c0c865)) (.leaf 0x99ee52b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43e50f7) (.leaf 0x1ce3)) (.leaf 0x1bdf3a5ce15)) (.fork (.fork (.leaf 0x1e7d2a44a2d)
      (.leaf 0x3724dbf316c9d127349a9211c099023c07b)) (.leaf 0x7f3dfc5))) (.fork (.fork (.fork
      (.leaf 0x20fd04740f5) (.leaf 0x9ee8fb736f8d242ef4b0224a0913)) (.leaf 0x23a944450f9)) (.fork
      (.fork (.leaf 0x94bcbb7) (.leaf 0x191e5488e983a58e8634c89bd26bc139))
      (.leaf 0x8e6224483c1f9c3414908))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a4d25)
      (.leaf 0xa4ae67f8f6dfdc7f5927549092383ee4e9b34a4d112c9c914)) (.fork (.leaf 0x4464dc7)
      (.leaf 0xe9b))) (.fork (.fork (.leaf 0x10db28ec9cd) (.leaf 0x38d8dbf2c34a37))
      (.leaf 0x79a5e55))) (.fork (.fork (.fork (.leaf 0x113f053c07d) (.leaf 0x3ea0e542eb0a58))
      (.leaf 0x9f04fc7)) (.fork (.fork (.leaf 0x1fb92f3cb8b) (.leaf 0x4f1092b))
      (.leaf 0x27789d42728841)))) (.fork (.fork (.fork (.fork (.leaf 0x6a2da89)
      (.leaf 0x4a0928049f927c)) (.leaf 0x949ce95)) (.fork (.fork (.leaf 0xdc52c84b0d)
      (.leaf 0x17bb)) (.leaf 0x251f89d6249))) (.fork (.fork (.fork (.leaf 0x113b) (.leaf
      (words [0xd127349a92694920, 0xb8f2c84afd29589, 0x8ccd192f24baa2e7, 0x643b90d83ee4f8b3,
      0x3844e0126d43f10f, 0x23b07f01fbe7ed9]))) (.leaf 0x2397496d24b)) (.fork (.fork
      (.leaf 0x1a6d34a4cbb) (.leaf
      (words [0x3293099f247c13b, 0x8d06316cbba2e28b, 0x94ce3d34e4d12342, 0xc3e44f873a2ce833,
      0x1224418fb63ec8fa, 0xa1f9a4e5d2764491, 0x89621147f19faa7e, 0x169a0a3ae899a25c, 0xa47a9])))
      (.leaf 0x8ee23ae8e9239a3944a54))))))

/-- A part of `db6_6`. -/
def db6_6_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912)
      (.leaf 0x9f4a7c89ef8fc12f1891e)) (.fork (.leaf 0x8ec4d1d) (.leaf 0xe832efcb03))) (.fork
      (.fork (.leaf 0x895c921) (.leaf 0x9f3a7c09ee8fc436f8d242f48928248091c)) (.leaf 0x4e8538d)))
      (.fork (.fork (.fork (.leaf 0x227c89ea27889da274) (.leaf 0x4efc091)) (.leaf 0x4ed4fb9))
      (.fork (.fork (.leaf 0x122f2e2cb27)
      (.leaf 0x23967e68fae3ea4f8e3940e4e3920e3436fcd233428c5b2ea4b932c1c9a4))
      (.leaf 0x27c18f1e3b1)))) (.fork (.fork (.fork (.fork (.leaf 0x3f0cfc1)
      (.leaf 0x48d922e3e10e4538dcc5b2e3cb0d28dc087)) (.leaf 0x5a2ce95)) (.fork (.fork
      (.leaf 0x54d4a93) (.leaf 0xb0726a4847053c139023c07b)) (.leaf 0x26797f55fa9))) (.fork (.fork
      (.fork (.leaf 0x37c0d5) (.leaf 0x9eea6663a14dbe3490bd22a78928)) (.leaf 0x210b446d0e5)) (.fork
      (.fork (.leaf 0x23b12f24bab) (.leaf 0x7ef9fb83e90e5036f8bb62e2cb0d26a492a248090c))
      (.leaf 0x2948a4828f8a3426a4840))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f54bd3)
      (.leaf 0xa4ae9159f5e7ca9f227c09efa3d689aa2667ef9fb83f0cdbf34f0d322e84922)) (.fork
      (.leaf 0x10d138a4dc5) (.leaf 0xa35))) (.fork (.fork (.leaf 0x3a1ca89)
      (.leaf 0x27ce3f14a982a1c9c3)) (.leaf 0x7915a49))) (.fork (.fork (.fork (.leaf 0x3e540f5)
      (.leaf 0x84420f238eca40)) (.leaf 0x3edcfad)) (.fork (.fork (.leaf 0x793cbb5)
      (.leaf 0xe50342cc612e28b0728d89a9)) (.leaf 0xa49e7cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13cc4f293c84f193c4) (.leaf 0xba02e78b9c)) (.leaf 0x8ea4e53)) (.fork (.fork
      (.leaf 0x2a3ca85) (.leaf 0x23db4f913a44e7924c44b8fa43a60e963a38dd93724ba92cc4b20))
      (.leaf 0x292384b6111))) (.fork (.fork (.fork (.leaf 0x3a44865)
      (.leaf 0x129338d0e30373cd472e2cb0d)) (.leaf 0x1fb949dd22f)) (.fork (.fork (.leaf 0x4e9cd07)
      (.leaf
      (words [0xd024a89202458915, 0x8a562930a4227509, 0x470d0e2f18bc42ef, 0x336fcd393498d243,
      0xe4f391ce3b373cdc, 0x9110644110e23f00, 0x494124048c914344, 0x7e49f125a4961254,
      0x1faa4f013a54e352, 0x3d1fd27ed9fb47ec, 0xc892a24884520f68, 0x6808ec23ae8e7224, 0x9efa])))
      (.leaf 0x1d107419cfc73c8e21)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a50a922a40a8e) (.leaf 0xa4f)) (.fork (.leaf 0x27c534f4d19) (.leaf 0xe83))) (.fork
      (.fork (.leaf 0xb2127249a5) (.leaf 0x1b8c68f1a3a68c9a3038f8e13383ccc3))
      (.leaf 0x23c34f4d3a1))) (.fork (.fork (.fork (.leaf 0x9f367cb) (.leaf 0x13b44430fb83440913))
      (.leaf 0x7f74f8b)) (.fork (.fork (.leaf 0x2d3cb3b) (.leaf 0x23ac8408d1d))
      (.leaf 0xa4a6527)))) (.fork (.fork (.fork (.fork (.leaf 0x48cd22f) (.leaf 0x7e98e372efcb8d))
      (.leaf 0x7ed4e37)) (.fork (.fork (.leaf 0x843ca3f) (.leaf 0x2c1ca3627449a9211c099023c07b))
      (.leaf 0x8ece10b))) (.fork (.fork (.fork (.leaf 0x267b053411d) (.leaf 0x99b527e49f1263))
      (.leaf 0x252344dd105)) (.fork (.fork (.leaf 0x375cc5b)
      (.leaf 0xe4838d0c5b2950a522920a3426a4840)) (.leaf 0x23b4898210c7ee0d27))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x38b0e2a38a0e26) (.leaf
      (words [0x8c2c1cafd244890f, 0x8bbb2ec8bad2e78b, 0xe60e443444d072f4, 0x27f41faa7e99fa03,
      0x28489aa2468411fd, 0x99de66f8a1a]))) (.leaf 0x4974dcd)) (.fork (.fork (.leaf 0x112f2a1c9cd)
      (.leaf 0x38d8dbf2eccb0d27709af)) (.leaf 0x89a5fc1))) (.fork (.fork (.fork
      (.leaf 0x13bb049c08f) (.leaf 0x895dfa73f04e33)) (.leaf 0x4e0d0db)) (.fork (.fork
      (.leaf 0x21032f1cb93) (.leaf 0x13a44e893a0)) (.leaf 0x4ed12604430fb83440915)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7eddfb1) (.leaf 0x7e89fa07e79f9a)) (.leaf 0xa43ce83)) (.fork (.fork
      (.leaf 0x3e4cb97) (.leaf 0x27be8f6e3b08e72396895a0f43f0cfc03494d182f24bba2e84b932c1c99e))
      (.leaf 0x27cb89ee25d))) (.fork (.fork (.fork (.leaf 0x4f04921)
      (.leaf 0x13a4492d0ec3e90e9a3a18e3336e4a54)) (.leaf 0x266d4a05265)) (.fork (.fork
      (.leaf 0x7e6cd0b) (.leaf
      (words [0xd424a89202458915, 0x8a542930a4227789, 0x438bc62f10bbe295, 0x336fcd393498d113,
      0xe4f391ce3c373cdc, 0x9110644110e23f00, 0x495124b48c914344, 0x8d49f927c4969258,
      0x93c84f113c04e953, 0xf49fb67ed1fb07ea, 0xa892210283da0f47, 0x3b88ec23ae8e7224,
      0x27be9a02]))) (.leaf 0x14c0508138))))))

/-- A part of `db6_6`. -/
def db6_6_103 : Bank ℕ :=
  .fork db6_6_101 db6_6_102

/-- A part of `db6_6`. -/
def db6_6_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228089e227089a)
      (.leaf 0x94a251e9450fad2ec0908)) (.fork (.leaf 0x899cd27) (.leaf 0x3eb8d092efcb8b2c0c9a4)))
      (.fork (.fork (.leaf 0x1fc3)
      (.leaf 0xa4527d49f02518847e11283d13c048d91393f10e8338ecdbe2f20a42248091f))
      (.leaf 0x1fb34f0d387))) (.fork (.fork (.fork (.leaf 0x894e24f) (.leaf 0x49fc13b))
      (.leaf 0x49acfc3)) (.fork (.fork (.leaf 0x11172f1cb1d)
      (.leaf 0x224c7e68fba3ec0fae3ea4e503938d413184b032a7c9ae2480916)) (.leaf 0x8ef63a9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ea0fa63e90fa2) (.leaf 0x7f00e3f38c4bb32e4cb8f2c34a3a))
      (.leaf 0x13d73a0cddd)) (.fork (.fork (.leaf 0x4efc9dd)
      (.leaf 0x3770dda27809da21040a5023c07b)) (.leaf 0x25197f25fa3))) (.fork (.fork (.fork
      (.leaf 0x1a4d04440c1) (.leaf 0xfce3ee8db92f48bbe2edcb07)) (.leaf 0x1fc544a50d9)) (.fork
      (.fork (.leaf 0x8a0cb9f) (.leaf
      (words [0x922a3c9c7247c90c, 0x4bba2ed0bb02e80a, 0xa38dcf3504d0f318, 0xa3ec8fb03ebcf9b3,
      0x14343f10de3f10fb, 0x13b649e125a4901, 0x896212e7f69faa4f, 0x28948a3d98e9a39f,
      0x291e99be5]))) (.leaf 0x10cc43090b842b8b1f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2edcbb3) (.leaf 0x292ba4869159f5e7cd9f063db)) (.fork (.leaf 0x3f14dbf)
      (.leaf 0xdcf))) (.fork (.fork (.leaf 0xd472a6c9af) (.leaf 0x3f14d322a18847))
      (.leaf 0x4f6d3d1))) (.fork (.fork (.fork (.leaf 0x333c0d7) (.leaf 0x34a0d0a31849ae))
      (.leaf 0x23b33f0cfa9)) (.fork (.fork (.leaf 0x73bcbad) (.leaf 0xb33)) (.leaf 0x9a06667))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e953a1) (.leaf 0x10f843910de43690d82e7cb8f2c80b1a))
      (.leaf 0x897ce49)) (.fork (.fork (.leaf 0x99eca9f)
      (.leaf 0x4430fca3eb0f8538ccba92e4cb2f2c1ca3427709da2678099023c07b)) (.leaf 0x27c18476109)))
      (.fork (.fork (.fork (.leaf 0x34a492b) (.leaf 0x9465fdc7f49fa07e68f8a3e20bb72e30b8a))
      (.leaf 0x153f4a5d1df)) (.fork (.fork (.leaf 0x44bcd33) (.leaf
      (words [0xb42ea8a882958a4c, 0xcd06316cbc42ee8b, 0x91cd4134e4d2f342, 0x63e94f8b3a0ce4f3,
      0x1034f013b64e94fb, 0x7268294b23a684c2, 0x292ba4]))) (.leaf 0x49d926c4989258373c9d4))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x292ca49) (.leaf 0x3a40d3c2a50143)) (.fork
      (.leaf 0x267334dcd0f) (.leaf 0x9bd))) (.fork (.fork (.leaf 0x9f3c921) (.leaf
      (words [0x227809de2484915, 0x8db93418bc52ee8b, 0xf0ce9a3a58dda371, 0x29f393ba44811163,
      0x292]))) (.leaf 0x23974ea53a1))) (.fork (.fork (.fork (.leaf 0x99be66d) (.leaf 0x9f24145))
      (.leaf 0x1fb13f04f85)) (.fork (.fork (.leaf 0x13bf2f1cb31)
      (.leaf 0x8952252840a0f04ed110c3498d243448d0a3420c5b2f40bb62e74b07)) (.leaf 0x9f56527))))
      (.fork (.fork (.fork (.fork (.leaf 0x446d119) (.leaf 0x8c9)) (.leaf 0x1e873a5ce29)) (.fork
      (.fork (.leaf 0x1fc72a1ca37) (.leaf 0x36fcb072bf09de27509cc27289c8270c99f023c07b))
      (.leaf 0x89b6119))) (.fork (.fork (.fork (.leaf 0x23b704bc107)
      (.leaf 0x13b34d710b442b8e0c3764dd136e4d1132eccb8)) (.leaf 0x23bd448d0fb)) (.fork (.fork
      (.leaf 0x9f14bc5) (.leaf 0x3940c5a2c1cb03)) (.leaf 0x8e9225083f1fa8344c914))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3724dc3) (.leaf 0x83ca0f02ed4b97)) (.fork (.leaf 0x113f3a6cdc9)
      (.leaf 0x2513))) (.fork (.fork (.leaf 0x43fc9c9) (.leaf 0x129244f8a9f27849af))
      (.leaf 0x891df9f))) (.fork (.fork (.fork (.leaf 0x132f0264091) (.leaf 0x27d49f2a7c03f04920))
      (.leaf 0xa47cfd1)) (.fork (.fork (.leaf 0x7f5cb8d) (.leaf 0x43e10da))
      (.leaf 0x4e5924243b8f9a)))) (.fork (.fork (.fork (.fork (.leaf 0x7955e53)
      (.leaf 0x6971a5a6961a56)) (.leaf 0x9a04e99)) (.fork (.fork (.leaf 0xe3b2e4cb07)
      (.leaf 0x99ba66c999911c4420fc53a58db92a389de26a4847)) (.leaf 0x266d89c6253))) (.fork (.fork
      (.fork (.leaf 0x4d748bf) (.leaf 0x13964e30f863948e4e38dcdd92c349dd)) (.leaf 0x49bd25b))
      (.fork (.fork (.leaf 0x790ccd9) (.leaf 0xe333768dd03718dc336fcb8b))
      (.leaf 0xa47a7ca99da5223a2ca92))))))

/-- A part of `db6_6`. -/
def db6_6_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89a8) (.leaf
      (words [0xf64e8924e43e8107, 0x9a4663c979e59294, 0xe9a39c7909cee6e6, 0x88f3a3c48eea3b08,
      0x23d]))) (.fork (.leaf 0x8f64d45) (.leaf
      (words [0xbd24a89202458915, 0x8b952cc09d427409, 0x470d122f24bc62ef, 0x336fcd363498d243,
      0xe4738ecdcf3730dc, 0x10fcd3f00fa63e60, 0x4951143449110644, 0xac7ea927e4969258,
      0xa11483da0f47ed1f, 0xeba39c89d2264892, 0x27be9a023b08])))) (.fork (.fork (.leaf 0x244c909)
      (.leaf 0x4f74091)) (.leaf 0x21094f0d38f))) (.fork (.fork (.fork (.leaf 0x8ea63a7)
      (.leaf 0x638c0b7)) (.leaf 0x6e2cf99)) (.fork (.fork (.leaf 0x126f2f24b29)
      (.leaf 0x3eb8b8a2c1c07b)) (.leaf 0x29218f3e3bb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10d443490d043390cc) (.leaf 0xe1)) (.leaf 0x1a453944e0b)) (.fork (.fork
      (.leaf 0x64c4a93) (.leaf 0xe513910e3438c0c5b28e09a92178099)) (.leaf 0x27cb7f4dfb7))) (.fork
      (.fork (.fork (.leaf 0x1e5504740e1) (.leaf 0x2919)) (.leaf 0x225d44650f3)) (.fork (.fork
      (.leaf 0x8f4cbad) (.leaf
      (words [0x1b2ec0a882480908, 0x8f913a0cd3634bcd, 0x481fc83f04faf3e6, 0x89da26a89261328,
      0x66c94a23ce8f123b, 0xa4527d49f02]))) (.leaf 0x3e88f983e38f84))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x342cd05) (.leaf 0x292ba4869153f3490a)) (.fork (.leaf 0x10f93944dc5)
      (.leaf 0x13dc))) (.fork (.fork (.leaf 0x3eb49bd) (.leaf 0x3e2ce3136fcbc52e4cb342c34a37))
      (.leaf 0x79b5bc5))) (.fork (.fork (.fork (.leaf 0x10d903a407b) (.leaf 0x84ca1288478f91))
      (.leaf 0x3f34fb9)) (.fork (.fork (.leaf 0x1fa12ed4b8d) (.leaf
      (words [0x4c29209a92480840, 0x8ba82e80b922a68a, 0x42cc612ef0bba2ea, 0x636fcd463510d2f3,
      0xe4f391ce36373cdc, 0x64fc13e94f8f3a0c, 0x7f213bd4ed924043, 0x6c8919fdf7f71fd2,
      0x266a8e9a39f89d22, 0xa4ae91c9f5]))) (.leaf 0x9f3e7cd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16885a196845a09680) (.leaf 0xfc43f08fc0)) (.leaf 0x23d13a34e55)) (.fork (.fork
      (.leaf 0x2eacb03) (.leaf 0x151b)) (.leaf 0x8ed6269))) (.fork (.fork (.fork (.leaf 0x10f5)
      (.leaf
      (words [0x992a109db04ec08f, 0x8bc72edcbb22c34a, 0x6f8d473488d0e342, 0xa3f10fb63a2ce833,
      0x29349710ee4390fc, 0x426684f453c44ec1, 0xa4]))) (.leaf 0x21234a1d237)) (.fork (.fork
      (.leaf 0x168d3504c97) (.leaf
      (words [0xbe2e80a84293091f, 0xcd2f3470d113428b, 0x91ce3238c0dc336f, 0xa44290e23e6ce833,
      0x22f44b912a448911, 0x693c04e412784969, 0x8481fd27f41fc87e, 0x968a1a27489b225c,
      0x63b08ea23a68e723, 0xa0252f948a5208ed, 0x9]))) (.leaf 0x844a10883fa0f438f4a42)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1b) (.leaf 0xe863518d322a78864)) (.fork
      (.leaf 0x292134e4d29) (.leaf 0x2519))) (.fork (.fork (.leaf 0xba129349a5)
      (.leaf 0x27ce6f0111c3f10fb836f8d252f54bbd2c3492c24a0915)) (.leaf 0x252f4fad3ab))) (.fork
      (.fork (.fork (.leaf 0x292aa4a2926a492922) (.leaf 0x1e466928bb5)) (.leaf 0x8484f8f)) (.fork
      (.fork (.leaf 0x691cbad) (.leaf 0xe50342c07b)) (.leaf 0x949e525)))) (.fork (.fork (.fork
      (.fork (.leaf 0x126e49b126a49a1266) (.leaf 0x894e0fb3940e3d38ccd0e2efcb9728fc9a9))
      (.leaf 0x1fdb3a6ce37)) (.fork (.fork (.leaf 0x22832a6ca4b) (.leaf 0x4f0926e4468920))
      (.leaf 0x251584660f1))) (.fork (.fork (.fork (.leaf 0x534143)
      (.leaf 0x291ea468fcd3518d32342cd062f48a9e270c99f219414d)) (.leaf 0x267744e510f)) (.fork
      (.fork (.leaf 0xe8534c4c61) (.leaf
      (words [0xc424a89282480916, 0xcd36346cd112f18b, 0xf0cfc03914e3d370, 0x3449110644110ec3,
      0x12083d9fb47ec914, 0xc23a689ea268892a, 0x27be99de3ce8e])))
      (.leaf 0x249891c2448908217c840))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3924e45)
      (.leaf 0xd15)) (.leaf 0x135f383cdd9)) (.fork (.fork (.leaf 0x49749d1)
      (.leaf 0xdc63710dbf2f54ba92c34a562950a4c28d89dd)) (.leaf 0x8ed5fb9))) (.fork (.fork (.fork
      (.leaf 0x152d0514099) (.leaf 0xfd13ea4e332c08a55)) (.leaf 0x4f9d13f)) (.fork (.fork
      (.leaf 0x8484b93) (.leaf 0x5f0966e)) (.leaf 0x4f4927e44a8d2e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x83d60f1) (.leaf 0x897a25c8962256)) (.leaf 0x4274f49)) (.fork (.fork
      (.leaf 0x109d2d34b1b) (.leaf 0x36f8b072c0807b)) (.leaf 0x8eb6397))) (.fork (.fork (.fork
      (.leaf 0x1a4f242c8bb) (.leaf 0x1fd27f20f8a351cb8c)) (.leaf 0x292b4a4d279)) (.fork (.fork
      (.leaf 0x7f5cd47) (.leaf
      (words [0xd424a89202458915, 0x8a9c2930a4228e09, 0x4e4d112f10bbe2a7, 0x2373cdc336fcd413,
      0xfc03918e3d38d8e3, 0x9110644110ec436c, 0x49f927c496114344, 0xb27e693c04e5d387,
      0xa24e84820f67ed1f, 0xec23a68e5e268895, 0x49efa6808f3a3b48, 0x9f5a7d])))
      (.leaf 0x4a5928c4a08b2a))))))

/-- A part of `db6_6`. -/
def db6_6_106 : Bank ℕ :=
  .fork db6_6_104 db6_6_105

/-- A part of `db6_6`. -/
def db6_6_107 : Bank ℕ :=
  .fork db6_6_103 db6_6_106

/-- A part of `db6_6`. -/
def db6_6_108 : Bank ℕ :=
  .fork db6_6_100 db6_6_107

/-- A part of `db6_6`. -/
def db6_6_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x1fdc7f49fc83e1cb8c))
      (.fork (.leaf 0x842cd1d) (.leaf 0xe33))) (.fork (.fork (.leaf 0x6f2c8c5)
      (.leaf 0x94663c68f1239c89b21167f29fc87e80d2f341c90c)) (.leaf 0x1e6b4f2d37b))) (.fork (.fork
      (.fork (.leaf 0x844e111) (.leaf 0x42bc07d)) (.leaf 0x4404fad)) (.fork (.fork
      (.leaf 0x10e92e54b21) (.leaf 0x8f3a3cc89dce8e3954e45)) (.leaf 0x25198f1639d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a1ce83) (.leaf 0xa4ae9212f3c92a)) (.leaf 0x13a53954dd9)) (.fork
      (.fork (.leaf 0x138528ec9df) (.leaf 0x38d8dbf2eb4b0d)) (.leaf 0x7eadf9b))) (.fork (.fork
      (.fork (.leaf 0x177b03a40af) (.leaf 0x23b98ea4bd12ee8bac)) (.leaf 0x1f9b44150db)) (.fork
      (.fork (.leaf 0x224d2eecb9f) (.leaf 0x43d8e33373cdbf)) (.leaf 0x134c4d093384cb89df)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d74b59) (.leaf 0xd1f)) (.fork (.leaf 0x350cd2f)
      (.leaf 0xa8f))) (.fork (.fork (.leaf 0x32449af) (.leaf 0x27ce9eea6703f40dbe24b0928))
      (.leaf 0x26774f7d3b7))) (.fork (.fork (.fork (.leaf 0x275c087) (.leaf 0x1cde7350ccd))
      (.leaf 0x22693f44f9b)) (.fork (.fork (.leaf 0x69bcbd5) (.leaf 0x9cd)) (.leaf 0x9f3e67b))))
      (.fork (.fork (.fork (.fork (.leaf 0x4a5d291) (.leaf
      (words [0xca26a491f245414d, 0x8a4028d89dd27509, 0xefcbac2c84a56290, 0x3494d1c3448d0f2,
      0xf983a0ce333714d4, 0x3127e48e0fc43f0c, 0x7f49fb67e893dc4e, 0x20844a10984020fb,
      0x227689aa25f894e1, 0xf2e67294623ba8a1, 0x27d69]))) (.leaf 0x842ce3f)) (.fork (.fork
      (.leaf 0x23c32a1ca55) (.leaf 0xb0d2bf49de26a408f)) (.leaf 0x843e0f9))) (.fork (.fork (.fork
      (.leaf 0x249c841) (.leaf
      (words [0x9f24a0915219414d, 0x8bbd2a68a9126bc9, 0x46cd10342cbd52f4, 0xf36f8d4034e0d323,
      0x27e3f34fc43a60e8, 0xd21207ee13da4f19, 0xa46a7cc9f2a3b489, 0x291e]))) (.leaf 0x27d1450d113))
      (.fork (.fork (.leaf 0x3f04d19) (.leaf 0x23b0897210083d9fb43f00e3d346cbc424a0865))
      (.leaf 0x34a0d1e3450d0a316c9ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27809de27709da) (.leaf 0xf3e3258b4222680a5)) (.fork (.leaf 0x251f34dcd05)
      (.leaf 0xe832c0c13b))) (.fork (.fork (.leaf 0x949c90b) (.leaf 0x530138)) (.leaf 0x4e7d395)))
      (.fork (.fork (.fork (.leaf 0x8f363cb) (.leaf 0x7f14139)) (.leaf 0x791cfb1)) (.fork (.fork
      (.leaf 0x13952e74b2f) (.leaf 0x3ea4dbf2ea09c3)) (.leaf 0x99c6523)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43bd0ed) (.leaf 0xccf)) (.leaf 0x1b8138ece15)) (.fork (.fork
      (.leaf 0x28b4a19) (.leaf
      (words [0xa9267c920210007b, 0x4b1b29309d127349, 0x8c8dc9316cba02cd, 0x3f10fba3e2ce503,
      0x138]))) (.leaf 0x292b7f7dfbd))) (.fork (.fork (.fork (.leaf 0x1fc504e40e9)
      (.leaf 0x796110843510cc3edce2836f8cd42ef4b2e2c8408f)) (.leaf 0x2397441d0f9)) (.fork (.fork
      (.leaf 0x949cbb1) (.leaf 0x267e99a8fce3f04fba3ec0fac3438b07))
      (.leaf 0x1a4068d9a2c6888cb9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a0d263490d22)
      (.leaf 0x29219f1a68099b252a9458fcc3ee8fad3a34d242ef8bbc2a3892a2480916)) (.fork
      (.leaf 0x4424dc9) (.leaf 0xf90))) (.fork (.fork (.leaf 0x42ac9cd)
      (.leaf 0x139643d8fa2393cddc3768dd03718c602f54bd02ecca4c2908a3726b8928))
      (.leaf 0x210f7995e2d))) (.fork (.fork (.fork (.leaf 0x112904e407b) (.leaf 0x3e28e362e38a3a))
      (.leaf 0x9eecfc1)) (.fork (.fork (.leaf 0x1fb32f1cb8b) (.leaf 0x44691184451112))
      (.leaf 0xa48e91f)))) (.fork (.fork (.fork (.fork (.leaf 0x1a5c6969a586959a54)
      (.leaf 0x49692584959254)) (.leaf 0x9464e85)) (.fork (.fork (.leaf 0x34b4afd) (.leaf 0x18f9))
      (.leaf 0x251989c6249))) (.fork (.fork (.fork (.leaf 0x447492d)
      (.leaf 0x27cd9f063b2445d0ee4390f9b3e18d473464c612f24baa2e3cb212694920))
      (.leaf 0x22774a1d241)) (.fork (.fork (.leaf 0x1a593444cb7)
      (.leaf 0xe833948e502e28b03267c13b)) (.leaf 0x8eda3ac8e8a398393ca52))))))

/-- A part of `db6_6`. -/
def db6_6_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x242c909)
      (.leaf 0x9a0267699b0fb92ef8916)) (.fork (.leaf 0x8e74d0b) (.leaf 0xdbf3424bbf26a099e)))
      (.fork (.fork (.leaf 0x891c90b) (.leaf 0x34dcd323184afd26bc847)) (.leaf 0x1fdf4fa5385)))
      (.fork (.fork (.fork (.leaf 0x227289c226e89b226a) (.leaf 0x4e9c091)) (.leaf 0x4e9cfb3))
      (.fork (.fork (.leaf 0x11252f44b21) (.leaf 0x23ba8ed239f899a26484521122ea4b9f2c1c9a4))
      (.leaf 0x8ed63b3)))) (.fork (.fork (.fork (.fork (.leaf 0x3ee4fb7)
      (.leaf 0x3e2ce4738dcb8f2cd0b2a2c34a37)) (.leaf 0x54bce8b)) (.fork (.fork
      (.leaf 0x13e92a749e1) (.leaf 0x4f40e9a36fca8e2a289dd270c08f)) (.leaf 0x7ee5fab))) (.fork
      (.fork (.fork (.leaf 0x1bbd04bc0cd) (.leaf
      (words [0x3426949282454145, 0xcbba2a6ca8e2948a, 0x8ccdbe34b8d24348, 0x68eb0fce3eb0e823,
      0xa48291899ea66]))) (.leaf 0x20f9442d0e5)) (.fork (.fork (.leaf 0x23a92efcbab)
      (.leaf 0x7ef9fb83ee8fa43940d243444c612f40bb62e2cb07)) (.leaf 0x79c9d1e6f29a76))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f4cbcf) (.leaf 0x84121022f24b97)) (.fork
      (.leaf 0x428cdc9) (.leaf 0x847))) (.fork (.fork (.leaf 0x394ca59)
      (.leaf 0x27d099da66c99a4fba36f8d3634c8bba2a7ca98)) (.leaf 0x6e0da2f))) (.fork (.fork (.fork
      (.leaf 0x392c0ff) (.leaf 0x7ec1fa638c4a34)) (.leaf 0x8f4cfa3)) (.fork (.fork
      (.leaf 0x791cbb3) (.leaf 0x3948e503768ba92e28b3528d89a92694865)) (.leaf 0xa48e7d3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4efd3bd) (.leaf 0xa4c2928a48)) (.leaf 0x8e7ce53)) (.fork (.fork
      (.leaf 0xa46ca8f) (.leaf 0x13a04e78fa936fcba8272407b)) (.leaf 0x2915847e113))) (.fork (.fork
      (.fork (.leaf 0x245c865) (.leaf
      (words [0xb72c34afd2a449db, 0x4e8f36f8bd12f1cb, 0xe010ee4390f923a5, 0xc7f593e94f4539e4,
      0x94663d88f49fd]))) (.leaf 0x1fab498d231)) (.fork (.fork (.leaf 0x4a0cd33) (.leaf
      (words [0xd424a89282480916, 0xd112f18bc429589, 0x73cdc33498d24347, 0x64410fc43f00e4f3,
      0x232450d124446110, 0xf9faa4f012584941, 0x8ec23a68e7210983, 0x27be])))
      (.leaf 0x59c16665971652)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a24a85)
      (.leaf 0x109)) (.fork (.leaf 0x27bb34ccd1b) (.leaf 0xf8f))) (.fork (.fork (.leaf 0xa48c92d)
      (.leaf 0x78e1e367384e4838b4e1d)) (.leaf 0x23b54f353a1))) (.fork (.fork (.fork
      (.leaf 0x27cc9f2a7c89f1a7c4) (.leaf 0x139048f10e8)) (.leaf 0x7f24f8b)) (.fork (.fork
      (.leaf 0x4f74b31) (.leaf 0xc612c1c07b)) (.leaf 0xa48e52d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x123248c122e48b122a) (.leaf 0x3e3cb97)) (.leaf 0x7eb4e35)) (.fork (.fork
      (.leaf 0x83e4a3f) (.leaf 0xdcf36e4b8a2c1ca4328e0a3627449a9211c138023c07b))
      (.leaf 0x8ea6101))) (.fork (.fork (.fork (.leaf 0x4c411d)
      (.leaf 0xfb636e4d242ee8b03270c9a824a0913)) (.leaf 0x251744bd107)) (.fork (.fork
      (.leaf 0xa4acbd5) (.leaf 0xe523940e4e38e8e3326a485e)) (.leaf 0x8eea2668449fbe348c92a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x383ce0b) (.leaf
      (words [0xc92ec4afd2694914, 0x8e9b36fcd11341cb, 0x3d9fdc7f58fb93e1, 0xb99fe3db8eea3b48,
      0x292]))) (.leaf 0x12413914dcd)) (.fork (.fork (.leaf 0x44749c9) (.leaf 0x4360fa5))
      (.leaf 0x898dfb9))) (.fork (.fork (.fork (.leaf 0x13a9044408f) (.leaf 0x22577e9cfc138cc9bd))
      (.leaf 0x4a4513d)) (.fork (.fork (.leaf 0x20fb2eecb93) (.leaf 0x4f313ca4f213c4))
      (.leaf 0x4ed12604430fb83440913)))) (.fork (.fork (.fork (.fork (.leaf 0x7eadfa9)
      (.leaf 0x7939e4c7929e46)) (.leaf 0x9f3ce97)) (.fork (.fork (.leaf 0x3a6cb0d)
      (.leaf 0x4f70e963a08dbe2c1ca9e)) (.leaf 0x27c189c625d))) (.fork (.fork (.fork
      (.leaf 0x4ec4915) (.leaf 0x8f3a3c68f10e8b3a0ce522ea4b022a44a37)) (.leaf 0x499d265)) (.fork
      (.fork (.leaf 0x1e7d34e4cd5) (.leaf
      (words [0x8627509a8247c13b, 0x8bb72e2cb032a78a, 0x91cd223448c5b2ee, 0x63eb0e833948e4f3,
      0x12244190d93f04fb, 0x3527849d92404491, 0x7e99f9a4ed93a54e, 0x14844a0f87f49fac,
      0xa3a489a226684821, 0xa47a3ba8e9]))) (.leaf 0xa49a7d299fa52a3a5ca9a))))))

/-- A part of `db6_6`. -/
def db6_6_111 : Bank ℕ :=
  .fork db6_6_109 db6_6_110

/-- A part of `db6_6`. -/
def db6_6_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2118840) (.leaf 0x23d88f3a3c43e8cbaa))
      (.fork (.leaf 0x895cd19) (.leaf
      (words [0xcf3470d12247c915, 0x8fc43ee8faf38ecd, 0xe192784969118438, 0x47ed93b94ed93904,
      0x246845211283da0f, 0x23b18922])))) (.fork (.fork (.leaf 0x7e9c913)
      (.leaf 0xa48d1083a68e8e3a28e8636f8d472f44a8e2774927248485f)) (.leaf 0x1fab4edd385))) (.fork
      (.fork (.fork (.leaf 0x8926245) (.leaf 0x476c099)) (.leaf 0x495cfaf)) (.fork (.fork
      (.leaf 0x11092eecb21) (.leaf 0xfca3f00fac38ccc5b2ea4b932e3cb0728d09c9267807b))
      (.leaf 0x8eb63a3)))) (.fork (.fork (.fork (.fork (.leaf 0x3e50f923e40f8e) (.leaf
      (words [0x8f2cd0b2a2c34a37, 0xce3736fcbce2e58b, 0x3f0fa83940e4f391, 0xa842210083f924d4,
      0x210]))) (.leaf 0x4f2cddd)) (.fork (.fork (.leaf 0x4ec49db) (.leaf 0x4f113a636fcb06270c08f))
      (.leaf 0x25177f1df9f))) (.fork (.fork (.fork (.leaf 0x3840c3) (.leaf
      (words [0x5528d091f2100145, 0xb942e3cb022a38a, 0x444d0a2ef8bb22ec, 0x63a0ce33375cdcf3,
      0xfc43ee8fb23eb4fa, 0x2938c4e1123648c0, 0x84b20f27ef9fac4f, 0x16944a28484ca130,
      0x267099a252894725, 0x4529109f467c69a0, 0xa462916a]))) (.leaf 0x1fb9448d0db)) (.fork (.fork
      (.leaf 0x89acb9f) (.leaf 0x9488fa43940dbf342cc612c1cb0326a49a4))
      (.leaf 0xe2a3880e163830b07))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ed8bb42ec8bb0)
      (.leaf 0x2251)) (.fork (.leaf 0xfa53954dbf) (.leaf 0xa87))) (.fork (.fork
      (.leaf 0xd332a1c9af) (.leaf 0xfc53518d322a78a8e26bc847)) (.leaf 0x29234f953cb))) (.fork
      (.fork (.fork (.leaf 0x2f2c127) (.leaf 0x23b47ee0d27)) (.leaf 0x23a93ee4fa9)) (.fork (.fork
      (.leaf 0x7354b93) (.leaf 0x13bb)) (.leaf 0xa4ae67b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13a44e893a04e7939c) (.leaf 0x292699e8d463510d0f3184a9e26a414d)) (.leaf 0x8954e49))
      (.fork (.fork (.leaf 0x99aca87) (.leaf
      (words [0x32948a42271807b, 0x4d0e2cd4b1b2c1cb, 0xe8cf8b3944e3b372, 0x43f00fba3ec0fac3,
      0x10c438cfce3f28fc, 0x8ea13ba48d9]))) (.leaf 0x8446103))) (.fork (.fork (.fork
      (.leaf 0x342c90d) (.leaf
      (words [0xd2bf4a9128e09c9, 0xcdc536f8bd12c74b, 0xe70f8a3a3ce83373, 0xd4f253af43b90e43,
      0xfbe7ee1f9a4f9d3d, 0x663ba8ed1fdc7f59, 0x94]))) (.leaf 0x4efd267)) (.fork (.fork
      (.leaf 0x4474d29) (.leaf 0x1fbe7ee0fc13e2cdbf2ef8b8b2c1c9a4))
      (.leaf 0x49d126a498125637349d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2904a3f) (.leaf 0xfc03460bc42470127)) (.fork (.leaf 0x266734ccd11) (.leaf 0xdb8)))
      (.fork (.fork (.leaf 0x9f14921) (.leaf 0x27cf99ea66a3ed8e8236f8d242eec928))
      (.leaf 0x22634f1d395))) (.fork (.fork (.fork (.leaf 0x266e99b266a99a2666) (.leaf 0x99ec14d))
      (.leaf 0x1fa33ebcf8b)) (.fork (.fork (.leaf 0x13b72efcb35)
      (.leaf 0x8952252840a0f03498d123438d08316cbb42e74b07)) (.leaf 0x9f16525)))) (.fork (.fork
      (.fork (.fork (.leaf 0x445d115) (.leaf 0x1a4d)) (.leaf 0x795ce2d)) (.fork (.fork
      (.leaf 0x7edca3b) (.leaf 0xdc936fcc5b27349a9211c099023c07b)) (.leaf 0x8966105))) (.fork
      (.fork (.fork (.leaf 0x23990444107) (.leaf 0x4de90c642f0e2a3744db93364cb82c749af))
      (.leaf 0x23b544950f7)) (.fork (.fork (.leaf 0x2f3cbc5) (.leaf 0x4f913d33a28a8f2a289c3))
      (.leaf 0x8e9225083f1fa83444914))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36f8db8)
      (.leaf 0x3e1c091)) (.fork (.leaf 0x11393a34dc9) (.leaf 0xfba))) (.fork (.fork
      (.leaf 0x10fd29649c9) (.leaf 0x13be44490fe3f34fb73a10ddc3768dd92eccb0d28d89dc26bc915))
      (.leaf 0x845dfc7))) (.fork (.fork (.fork (.leaf 0x127104bc087)
      (.leaf 0x48d922e3e10e4538dcb8f2c34a37)) (.leaf 0xa454fd1)) (.fork (.fork
      (.leaf 0x1fc12f44b8f) (.leaf 0x4eb93ac4ea93a6)) (.leaf 0x4e292364388f8e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e3a78e1e3678d1e32) (.leaf 0x68d1a3268c1a2e)) (.leaf 0x99dce8f))
      (.fork (.fork (.leaf 0x3884b0d) (.leaf 0x9f127ba9998fbb3a58dc536f8d112c08a8e2774916))
      (.leaf 0x89a624d))) (.fork (.fork (.fork (.leaf 0x49e492b) (.leaf 0x210949b4bc92e50b25))
      (.leaf 0x23c349fd24d)) (.fork (.fork (.leaf 0x7394ccd)
      (.leaf 0x291e849e10b83d5132443d0e93a2ca92)) (.leaf 0xa45a7c299ba51a3a0ca8a))))))

/-- A part of `db6_6`. -/
def db6_6_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4929)
      (.leaf 0xa49a91ca448fcd2f40928)) (.fork (.leaf 0x8f44d3b) (.leaf
      (words [0xa424a8920245890c, 0x8b072c0c9d026f09, 0x4d8d1c3428c5b2ef, 0x338ecdcf370cdbf3,
      0x7be49f927c490114, 0x2])))) (.fork (.fork (.leaf 0x8ed492d) (.leaf 0x99e267699ca670))
      (.leaf 0x21034ef538d))) (.fork (.fork (.fork (.leaf 0x8e9e3a3) (.leaf 0x5e640af))
      (.leaf 0x6984fc1)) (.fork (.fork (.leaf 0x125d2ef4b25) (.leaf 0x23963eb8d263488b8a2c1c07b))
      (.leaf 0x29158f0e3b5)))) (.fork (.fork (.fork (.fork (.leaf 0x10a2428109e427109a)
      (.leaf 0x1e553444cd63184915)) (.leaf 0x38a4e0b)) (.fork (.fork (.leaf 0x5f94a9f)
      (.leaf 0x193254d93d04d093383a68e863768dbf2c1c9af2104139026407b)) (.leaf 0x27c37f25fb5)))
      (.fork (.fork (.fork (.leaf 0x1e3303fc0df) (.leaf 0xe91)) (.leaf 0x2253443d0f1)) (.fork
      (.fork (.leaf 0x23bd2f44bad) (.leaf 0x3940dbf342cb8a2c1cb03270c9a8))
      (.leaf 0xe523920e3e38d0c5b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3364cd7)
      (.leaf 0x3a68e9836e0d473168b06)) (.fork (.leaf 0x10ef391cdc5) (.leaf 0x2923))) (.fork (.fork
      (.leaf 0xf9d29349c3) (.leaf 0x210083f9fa238c4bd12e4cb8f2c34a3a)) (.leaf 0x69c5a53))) (.fork
      (.fork (.fork (.leaf 0x10af030407d) (.leaf 0x23b48e58e53)) (.leaf 0x949cfaf)) (.fork (.fork
      (.leaf 0x1f9b2ed4b8b) (.leaf
      (words [0xaa2a70a9228d0920, 0x4d2f346cd0f2ee8b, 0xe3ce9538c4dbf34e, 0x97f7dfd27f20fa53,
      0x3c48e9a39f89d211, 0xf267899be5228f2a, 0x2928a47a7d499]))) (.leaf 0x9f3e7c5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x153454c953054b952c) (.leaf 0xe483918e44))
      (.leaf 0x23c73a0ce55)) (.fork (.fork (.leaf 0x335cb03) (.leaf 0xa3)) (.leaf 0x8ec6257)))
      (.fork (.fork (.fork (.leaf 0x434c8dd) (.leaf 0x36f8b272c349d3)) (.leaf 0x210549a5237))
      (.fork (.fork (.leaf 0x4f94d41) (.leaf 0x9a0228689c625584820ff7f49fd03ee8f9b2ef8916))
      (.leaf 0x844a10883fa0f438eca42)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c30b06) (.leaf 0x292ba4869159f427c69f063ad3e2cb8a)) (.fork (.leaf 0x290f34bcd29)
      (.leaf 0x85f))) (.fork (.fork (.leaf 0xb8f28dc9a5) (.leaf 0x69a0fb83834dbe342cbbd))
      (.leaf 0x25194f553af))) (.fork (.fork (.fork (.leaf 0x2920a47a91ca46a918)
      (.leaf 0x38b0e0e36f8b0d)) (.leaf 0x21113f34f91)) (.fork (.fork (.leaf 0x68ccb97)
      (.leaf 0x3940d1b2f1c9c3247807b)) (.leaf 0x949e51d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x496d255) (.leaf 0x89120f03420908)) (.leaf 0x1fd33a3ce37)) (.fork (.fork
      (.leaf 0x226b2a1ca49) (.leaf 0x139e43d8a37274c9c3)) (.leaf 0x840e0f1))) (.fork (.fork (.fork
      (.leaf 0x2923053c12f)
      (.leaf 0xa48a7d09f327ca9f127ba99e93ba3f28fb63a64e8c3a28db93500d2c270c9a8))
      (.leaf 0x266944a510b)) (.fork (.fork (.leaf 0x344cc61) (.leaf
      (words [0x3824a89282480916, 0x8bc62f10a4c2908a, 0x4bcd263490d112f4, 0xd38ccdd9370cd393,
      0xfc03e44f8a3914e3, 0x110fc4378fcd3f10, 0x48d9143449110644, 0xc04eb139a4e5924a,
      0xa0f47ef1fb47e813, 0x93a24884ca11083d, 0x78ec23a689da2688, 0xa4a27d69efa67])))
      (.leaf 0x23d68a0a12e7f68d41))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38fce3b)
      (.leaf 0x13964e3124248e10d83e94f84)) (.leaf 0x4cbcdd9)) (.fork (.fork (.leaf 0x124129249d1)
      (.leaf 0x3e90e543940ddc3718dc4316cbb72cd0b0d2950a36)) (.leaf 0x8e7dfa3))) (.fork (.fork
      (.fork (.leaf 0x14dd03d4099) (.leaf 0xe33316cb02)) (.leaf 0x4ef5113)) (.fork (.fork
      (.leaf 0x21152f4cb97) (.leaf 0x12544400fac3410909)) (.leaf 0x4f292764488fce3498927)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1fde7f71fda7f61fd6) (.leaf 0x84a2126848a120))
      (.leaf 0x3a2ce81)) (.fork (.fork (.leaf 0x2c94b1b) (.leaf 0x7f693e63a5ce51373cdc53184a9e))
      (.leaf 0x292189ee267))) (.fork (.fork (.fork (.leaf 0x5f848a5)
      (.leaf 0x8f1a3c48465fca7f20d2f)) (.leaf 0x29234a45275)) (.fork (.fork (.leaf 0x7efcd29)
      (.leaf
      (words [0x9c2a18a4c28e099e, 0xcbbf2e28b072c0ca, 0x8f4e323504d32316, 0xa3eb0fa93a0ce4e3,
      0x39e8e7114344a8fc, 0xf23ba8ec23a88e9a, 0x94b2528949a3db8e, 0x27d49efa66a])))
      (.leaf 0x44f113244a0b1a))))))

/-- A part of `db6_6`. -/
def db6_6_114 : Bank ℕ :=
  .fork db6_6_112 db6_6_113

/-- A part of `db6_6`. -/
def db6_6_115 : Bank ℕ :=
  .fork db6_6_111 db6_6_114

/-- A part of `db6_6`. -/
def db6_6_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0x84aa1208458f93)) (.fork
      (.leaf 0x8484d39) (.leaf
      (words [0xbf2c0ca8829349da, 0xcd223410c612f38b, 0xebcf9b3a0cdbf34b, 0x28a11fc77ed927c3,
      0x268])))) (.fork (.fork (.leaf 0x1e4f242c8dd) (.leaf 0x9f2e27689d225d))
      (.leaf 0x1f9b4ebd383))) (.fork (.fork (.fork (.leaf 0x84a6123) (.leaf 0x440407b))
      (.leaf 0x4474fd1)) (.fork (.fork (.leaf 0x11072edcb1d)
      (.leaf 0x3eb8e533470d12342cc5b2c0c865)) (.leaf 0x25278f6e39b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a64e97) (.leaf 0xa4ae9218ed0f8a3940c5b2ea4b0d)) (.leaf 0x4edcddd)) (.fork (.fork
      (.leaf 0x1397292c9dd) (.leaf 0x2c1c9a8211c14d04e4099)) (.leaf 0x7efdf9b))) (.fork (.fork
      (.fork (.leaf 0x18e303fc0b7) (.leaf 0x83c8e3a2ed4b97)) (.leaf 0x1fb3445d0db)) (.fork (.fork
      (.leaf 0x225d2f24ba1) (.leaf
      (words [0x3426a4920247c840, 0xcd1c346ca8f2920a, 0xf012403f10fc1393, 0xc84821188459fb44,
      0x7cb8f3e3ba8e9a39, 0x9f52]))) (.leaf 0x19285f5168054b0a93))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e5cb95) (.leaf 0x2399)) (.fork (.leaf 0xf8538c4db9) (.leaf 0x10da))) (.fork
      (.fork (.leaf 0x290c9af) (.leaf 0x4ebd10444090fe3ec0fae)) (.leaf 0x27cd4f753c3))) (.fork
      (.fork (.fork (.leaf 0x2c8407d) (.leaf 0x224c83e0d13)) (.leaf 0x23973eccfa3)) (.fork (.fork
      (.leaf 0x6e2cb9f) (.leaf 0x111d)) (.leaf 0xa46e671)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13904e3938c4e29388) (.leaf 0x894dfad4ec938c3940e453760bbf2cd0b2e2900a3627749a9))
      (.leaf 0x212f3a5ce3d)) (.fork (.fork (.leaf 0x944ca8b)
      (.leaf 0x7ed924743b4f853914e33343cba92c1c9e026f4099023c07b)) (.leaf 0x266f84760ff))) (.fork
      (.fork (.fork (.leaf 0x2eec913) (.leaf 0x99b52924a0927e497925c3a049d0))
      (.leaf 0x2927450d125)) (.fork (.fork (.leaf 0x43fcd0b)
      (.leaf 0x1f9a3ea4e83394ce4538f4e323428c5b2ea4b03270c9a8267c13b))
      (.leaf 0x44811164431102370c9c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e8a3828d8a34) (.leaf 0xf8e38e8b9228f80f5)) (.fork (.leaf 0x25273514d0b)
      (.leaf 0x2c0c841))) (.fork (.fork (.leaf 0x99c4917) (.leaf 0x267e99a8fb92ef0914))
      (.leaf 0x22574efd395))) (.fork (.fork (.fork (.leaf 0x9466517) (.leaf 0x944c13b))
      (.leaf 0x3ea4f8b)) (.fork (.fork (.leaf 0x13af2edcb31)
      (.leaf 0x3f38fba3ec0fae3e2ce5138f8d05316cb9d2c1ca3a26a099e)) (.leaf 0x9a06527)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1106441110244010fe) (.leaf 0x1d01)) (.leaf 0x73f4e1f)) (.fork
      (.fork (.leaf 0x2954a37) (.leaf 0x13804360e513924dbf316c9a92178099)) (.leaf 0x89360ff)))
      (.fork (.fork (.fork (.leaf 0x212f053c0f5) (.leaf 0x9ee8fcd3edcfb336e4b20247c913))
      (.leaf 0x23b3444d0f7)) (.fork (.fork (.leaf 0x999cbbd) (.leaf 0xe8634bcc612c0c9af))
      (.leaf 0x8e7224883d1fa0341c90c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34ccd2d)
      (.leaf 0x895224c341cbbf2ec4baa2e4cb8c2bf4908)) (.fork (.leaf 0x4474dc5) (.leaf 0xfb1)))
      (.fork (.fork (.leaf 0x10e7290c9cd) (.leaf 0x20f2447110243f90e538ecb2027309c9))
      (.leaf 0x83e5fa9))) (.fork (.fork (.fork (.leaf 0x11f302bc087) (.leaf 0x3f00d182f1091c))
      (.leaf 0x9f34fc5)) (.fork (.fork (.leaf 0x1fc12f54b8b) (.leaf 0xb342cc0b2e))
      (.leaf 0x3760dce371085f)))) (.fork (.fork (.fork (.fork (.leaf 0x1bc46f09bc06ef9bbc)
      (.leaf 0x4df137a4de1376)) (.leaf 0x94b4e9b)) (.fork (.fork (.leaf 0xdd72cbcb07) (.leaf
      (words [0x22a28a4028f89dd, 0x8ba12e4cb8f2c1cb, 0x8f4e3336f8d30348, 0x3ee8fa93a58e453,
      0x39c8e58fce3f10fc, 0x6e3ba8ed23b08e9a, 0x8f]))) (.leaf 0x252389ee24b))) (.fork (.fork (.fork
      (.leaf 0x494c90f) (.leaf
      (words [0xd127349a92694920, 0x8b8c2c84afd28e09, 0x944d192f24baa2e4, 0x443790d83ee4fa93,
      0x3a24e7926d43d90e, 0xd1e4273b9b9a6919, 0x8ef23ba8eca3b07e, 0x23d8]))) (.leaf 0x239f496d24d))
      (.fork (.fork (.leaf 0x1a8b350ccb7) (.leaf
      (words [0x9f24a89202458915, 0xa4228e0a3626f49, 0xe50b1a2bf0a86293, 0x63490bc92ef8b9f2,
      0xe33373cdc334d8d2, 0x38f8a3e20e4538f4, 0x3f0cfc03ee8fa23e, 0x24441910443b0fcd,
      0x13a44a4d27e450d1, 0x9a225c84821107ed, 0xe8ec23a88e9a3978, 0xa4827be9a023c])))
      (.leaf 0x8eda3ac8e8a3983954a52))))))

/-- A part of `db6_6`. -/
def db6_6_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c)
      (.leaf 0x9f4a7c89ef8fc32f1891e)) (.fork (.leaf 0x8ed4d25) (.leaf 0x3a0cdbf3168b0326a49a5)))
      (.fork (.fork (.leaf 0x2279) (.leaf 0x27ce9f027ba3f10dbe3490bd224a0920))
      (.leaf 0x20f94ed538b))) (.fork (.fork (.fork (.leaf 0x22868a122828a0227e) (.leaf 0x539c099))
      (.leaf 0x4f24fcd)) (.fork (.fork (.leaf 0x12472e84b29) (.leaf 0x22567ec0d1d))
      (.leaf 0x27cb8f3e3b1)))) (.fork (.fork (.fork (.fork (.leaf 0x3f34fcb)
      (.leaf 0x2e4cafd290099f)) (.leaf 0x5f54e8b)) (.fork (.fork (.leaf 0x592ca57)
      (.leaf 0xdbe2c349a92194847)) (.leaf 0x26837f7dfa9))) (.fork (.fork (.fork
      (.leaf 0x1ce9041c0d7) (.leaf 0xfa92c349c326a099e)) (.leaf 0x211944a50e3)) (.fork (.fork
      (.leaf 0x23b52f3cba9) (.leaf 0x10f638c8b8a274c9c3)) (.leaf 0x2948a4828f8a3426bc840)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3270c9a3260c96) (.leaf 0xa4ae921a4567d79f34fc3))
      (.fork (.leaf 0x10dd38dcdc7) (.leaf 0x23d9))) (.fork (.fork (.leaf 0x275c9c3)
      (.leaf 0x3940e3638c8c5b2c34a4228e085f)) (.leaf 0x6915a31))) (.fork (.fork (.fork
      (.leaf 0x21407b) (.leaf 0x210283e0e3f)) (.leaf 0x944cfad)) (.fork (.fork (.leaf 0x7994bd5)
      (.leaf 0x3940c612e28b0728d89a9)) (.leaf 0x9f367bb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f4d3d1) (.leaf 0xcba32e0cb6)) (.leaf 0x8ec4e55)) (.fork (.fork (.leaf 0x2c84b03)
      (.leaf
      (words [0x4228e0a36278408f, 0x4b9d2cd0b202954a, 0xa60e963a38dd9372, 0xa4e1922e44b8f863,
      0x1fdf4f9139]))) (.leaf 0x848e119))) (.fork (.fork (.fork (.leaf 0x3ecc90d)
      (.leaf 0x25238f4612284820f47e8124d491923d3e64d47341490c)) (.leaf 0x1fdb4a4d22f)) (.fork
      (.fork (.leaf 0x4eccd0f) (.leaf 0xa4ae91ea472914a43a7be9eea3ba89761127ef8f9b34bcd252e8092a))
      (.leaf 0x7ef9fb47ea9fa038c4a38)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a78a9c2a68a98) (.leaf 0xeb)) (.fork (.leaf 0x27d13504d19) (.leaf 0xb8f))) (.fork
      (.fork (.leaf 0xb3527749a5) (.leaf 0x99ea6703eecbba)) (.leaf 0x23db4fa53a3))) (.fork (.fork
      (.fork (.leaf 0x9f5e7d1) (.leaf 0x4f0926e446891d)) (.leaf 0x20f33ebcf91)) (.fork (.fork
      (.leaf 0x2d64b45) (.leaf 0x3940d082c1c07b)) (.leaf 0x947e515)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491d241) (.leaf 0x1faa7e992383ee4f872eb0b0228d09a5)) (.leaf 0x7f04e35)) (.fork
      (.fork (.leaf 0x212d2a64a3f) (.leaf 0x2ea8b922e28b03)) (.leaf 0x8ee6111))) (.fork (.fork
      (.fork (.leaf 0x27bf04ec127) (.leaf 0x9ee8dbe3490bd226a49282450913)) (.leaf 0x252d4505107))
      (.fork (.fork (.leaf 0xe0f32dcc61)
      (.leaf 0x224c7e68fa93e48e503938e4838d0d0a2ea4b932c1cb032950a52269085e))
      (.leaf 0x23be89aa1167f08d31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x38cce31)
      (.leaf 0xa4ae921a454e9b)) (.leaf 0x499cdcd)) (.fork (.fork (.leaf 0x113d2a649c7)
      (.leaf 0x3e18b8f2c34a36)) (.leaf 0x8a0dfdb))) (.fork (.fork (.fork (.leaf 0x13d104e408f)
      (.leaf 0x4e790f6393ce333768dd03718dbf)) (.leaf 0x4e950fd)) (.fork (.fork
      (.leaf 0x21032f24b95) (.leaf 0x18ec53c0a57)) (.leaf 0x4ef12684450fc0346091d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7f05fbf) (.leaf 0x7f29fc87f19fc4)) (.leaf 0xa47ce8f)) (.fork (.fork
      (.leaf 0x3ec4bb5) (.leaf 0x9f3a5127f7dfb23f00fb138dcd223330cc23184b8d2c1cafd))
      (.leaf 0x27cb89ee25f))) (.fork (.fork (.fork (.leaf 0x4f1492d) (.leaf
      (words [0x562950a3626a49a5, 0x8e332f24b972e3ca, 0x8c10dc3e38f8b38e, 0x7ef9fb67eb13844,
      0x8409fc]))) (.leaf 0x267f4a4525d)) (.fork (.fork (.leaf 0x7eacd13) (.leaf
      (words [0x328d89bd26a013b, 0xcd41316cbbf2e28b, 0x360e83394ce3a38c, 0x294b25268f6d1434,
      0xa4a292]))) (.leaf 0x3500d3634b0afc))))))

/-- A part of `db6_6`. -/
def db6_6_118 : Bank ℕ :=
  .fork db6_6_116 db6_6_117

/-- A part of `db6_6`. -/
def db6_6_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb)
      (.leaf 0x94a251e9450faf2ec0908)) (.fork (.leaf 0x89c4d33) (.leaf
      (words [0x82efcb952cd491f, 0xcdc33470d12343cd, 0x388fc43ebce3b373, 0x649e112444891064,
      0x114844a0f67ed938, 0x23b18e9a3a4891a])))) (.fork (.fork (.leaf 0x83dc90f)
      (.leaf 0x9f127ba3a5ce8e36e4d322eec9e024a0915)) (.leaf 0x1fbf4f2d387))) (.fork (.fork (.fork
      (.leaf 0x8976259) (.leaf 0x4d8408f)) (.leaf 0x1375)) (.fork (.fork (.leaf 0x111d2f54b1b)
      (.leaf 0x8910fae3498d22342cb9f2c1c9a4)) (.leaf 0x26778f3e3a9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ec8fb03eb8fac) (.leaf 0x48e123638fcdd1)) (.leaf 0x13e73a5cdd9)) (.fork (.fork
      (.leaf 0x13d32a1c9dd) (.leaf 0x4e00dbf2c34a4c217c07b)) (.leaf 0x252b7f6df9f))) (.fork (.fork
      (.fork (.leaf 0x1a7504e40c1) (.leaf 0x1f9e7e68fb13e2cbb62ec0b8f)) (.leaf 0x1fdf450d0db))
      (.fork (.fork (.leaf 0x239b2eccba9) (.leaf 0x8e6d1203940dc52f50b8b2c1c9a9))
      (.leaf 0x1e3c73a1b946900bab))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2efcbbb)
      (.leaf 0xa4ae921a4567d79f367c1)) (.fork (.leaf 0x3a64dbf) (.leaf 0x9df))) (.fork (.fork
      (.leaf 0x376c9e1) (.leaf 0x9f393d23f14e8034c8d2e2c80a9f2a60a87)) (.leaf 0x64dd53b))) (.fork
      (.fork (.fork (.leaf 0x34f4145) (.leaf 0x49d1256373c9d2)) (.leaf 0x23bd3f44fa5)) (.fork
      (.fork (.leaf 0x787cb8f) (.leaf 0x3940c612e28b0228ec9df270c9a5)) (.leaf 0x99ee677)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4ebd3ad) (.leaf 0x948d13444c9105)) (.leaf 0x226b3a14e47))
      (.fork (.fork (.leaf 0x9efca87)
      (.leaf 0x21024ee0fca3eb0fa33944e3e2e2cb2f2c1ca5227689c62678099023c07b))
      (.leaf 0x27cd849e103))) (.fork (.fork (.fork (.leaf 0xe0b22fc865) (.leaf
      (words [0x912958a38243090a, 0x8bb02c74b0d2bf4a, 0x6f8d0a2f44bb72ec, 0x23a3ce833740dc53,
      0x10c43b90e43e70f9, 0xbd39e4e012834459, 0x4f753cc4f193c44e, 0xdc7f59fbe7ee13e7,
      0xa3d88f4a3ba8ed1f, 0x94b2528947]))) (.leaf 0x1f9b496d22d)) (.fork (.fork (.leaf 0x495cd07)
      (.leaf 0x20ff443d0e2)) (.leaf 0x4f293c04ed93ac375c9de)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2954a53) (.leaf 0x136a4d80b33)) (.fork (.leaf 0x267d3504d0f)
      (.leaf 0xc60))) (.fork (.fork (.leaf 0xa43c92d)
      (.leaf 0x6a293dc44f0e0a3354cb62c68a912a28a88271c8ba)) (.leaf 0x239d4ebd3a3))) (.fork (.fork
      (.fork (.leaf 0x26829a0267e99f267a) (.leaf 0xa444139)) (.leaf 0x1fb93f44f87)) (.fork (.fork
      (.leaf 0x13c12f24b35) (.leaf 0x1f9a3ec0fae3e2ce5138ecd05316cb8b2c1c9a4)) (.leaf 0xa446513))))
      (.fork (.fork (.fork (.fork (.leaf 0x113844d913444c9130) (.leaf 0x1b95)) (.leaf 0x3954e37))
      (.fork (.fork (.leaf 0x1fd12a44a37) (.leaf 0x36fc9a9211c099023c07b)) (.leaf 0x8e5e0f1)))
      (.fork (.fork (.fork (.leaf 0x49c113) (.leaf 0x9ee8dbe3490bbb2bf49a924a0914))
      (.leaf 0x23d3450d0f7)) (.fork (.fork (.leaf 0xa444bcf) (.leaf 0xdd83168b0226a0138))
      (.leaf 0x8eca25e8429fb63464922))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3748dd03738dcc) (.leaf 0x891a2442ed4ba1)) (.fork (.leaf 0x1209383cdd1)
      (.leaf 0xfd1))) (.fork (.fork (.leaf 0x44249cb) (.leaf 0x3f30e3636fcc5a2eccb0d))
      (.leaf 0x8935fa7))) (.fork (.fork (.fork (.leaf 0x1359030408f)
      (.leaf 0x7e68fb23428d063410ba9)) (.leaf 0xa48cfd1)) (.fork (.fork (.leaf 0x2ea4b95)
      (.leaf 0x444110e4429108)) (.leaf 0x4e9125043f0fa8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x79f5e7b) (.leaf 0x6e49b906e31b8a)) (.leaf 0x9eece83)) (.fork (.fork
      (.leaf 0xe512eb4b0d) (.leaf 0x3ea4e553940e3a38ccdbe2eb0b072c0807b)) (.leaf 0x267789ee253)))
      (.fork (.fork (.fork (.leaf 0x1389) (.leaf 0x23b12f24ba8)) (.leaf 0x25234a2d259)) (.fork
      (.fork (.leaf 0x1e553444cd5) (.leaf
      (words [0x8b2c0ca8429309a4, 0xcd1c3448bce2efcb, 0x94ce47370cdbf34b, 0xa3f28fac3e94e833,
      0x9229f527be44b912, 0x2928a492]))) (.leaf 0xa47a7ca99da5223a34a92))))))

/-- A part of `db6_6`. -/
def db6_6_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27309ca27209c6) (.leaf 0xc602c089ae))
      (.fork (.leaf 0x346cd07) (.leaf 0xa44a90e89aa2642f3cb9d24a8928))) (.fork (.fork
      (.leaf 0x944c909) (.leaf 0x64a40b7)) (.leaf 0x21154f3538d))) (.fork (.fork (.fork
      (.leaf 0x8ec63af) (.leaf 0x6f2c13b)) (.leaf 0x7354f8f)) (.fork (.fork (.leaf 0x4d74b35)
      (.leaf 0xb8a2c1c07b)) (.leaf 0x292b8f6e3b9)))) (.fork (.fork (.fork (.fork (.leaf 0x437d0d9)
      (.leaf 0x1e3f)) (.leaf 0x6994e0f)) (.fork (.fork (.leaf 0x692ca0f) (.leaf 0x83edfaa7ea0e49))
      (.leaf 0x29117f25fb9))) (.fork (.fork (.fork (.leaf 0x1e8505340df)
      (.leaf 0xfb736e4cd62ef4915)) (.leaf 0x227744cd0ed)) (.fork (.fork (.leaf 0x2f44bb3)
      (.leaf 0xf923e40e3d3770dda2e70a48)) (.leaf 0x43e10ee43910da))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3450d123440d0e) (.leaf 0x3a60db8351cd0a3418c5a2a789bc)) (.fork
      (.leaf 0x43fcdc3) (.leaf 0x2671))) (.fork (.fork (.leaf 0x2a749c3) (.leaf
      (words [0x872950a5229309af, 0x8b8c2c34a922a28a, 0x498c5b2edcba92e5, 0x393ce473510d303,
      0x2523f44f8a3a18e5, 0x2926a47290e8972]))) (.leaf 0x78b5cd5))) (.fork (.fork (.fork
      (.leaf 0x1101044407b) (.leaf 0x9f5a7cc9f08fc3)) (.leaf 0x99c4fb7)) (.fork (.fork
      (.leaf 0x1f9b2ed4b8f) (.leaf 0xdd9316cb02)) (.leaf 0xa4ae90f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17dc5f697d85f597d4) (.leaf 0x43a10e643910e2)) (.leaf 0x23db3a6ce51)) (.fork (.fork
      (.leaf 0xd0f2eecafd) (.leaf 0x1667)) (.leaf 0x893e245))) (.fork (.fork (.fork
      (.leaf 0x441490f) (.leaf 0xa48d3c649f8dbe3488b0d271c927)) (.leaf 0x492d241)) (.fork (.fork
      (.leaf 0x3364cbb) (.leaf 0x224c83e0faf3948e5038cc865)) (.leaf 0x899225a89422463914a4a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cd0b322cc0b2e) (.leaf 0x131)) (.fork
      (.leaf 0x2927350cd25) (.leaf 0x2117))) (.fork (.fork (.leaf 0x2f3c99f) (.leaf 0x9f14fc4))
      (.leaf 0x4ef53b3))) (.fork (.fork (.fork (.leaf 0xa4ae929) (.leaf 0x1e6469a0bd3))
      (.leaf 0x224b3eccf9b)) (.fork (.fork (.leaf 0x6944bb5) (.leaf 0xe5026a407b))
      (.leaf 0x9ef6669)))) (.fork (.fork (.fork (.fork (.leaf 0x49dd273)
      (.leaf 0x9f3a7c89f11fd47f49fb13f14e9638ccdb9)) (.leaf 0x83dce3f)) (.fork (.fork
      (.leaf 0x8e5ca59) (.leaf
      (words [0xdd26a484004e008f, 0xcb022930a4028f89, 0xe84b932e3cb212c1, 0x438f4e3336f8baa2,
      0x12a43b4fc43ea4e9, 0xad3ca4f0138b4901, 0x8ec23a68e723964f, 0x23db8eea3b4])))
      (.leaf 0x2523849e0f5))) (.fork (.fork (.fork (.leaf 0x277c847) (.leaf 0x3ea4dbe2e2cb0d))
      (.leaf 0x27bd44a5115)) (.fork (.fork (.leaf 0xe953504c5b)
      (.leaf 0x23967e68fa9394ce3f36fcd0a2ea4b072c0c9a4)) (.leaf 0x2f38bc42ee8bb02c1c99e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x394ce4f)
      (.leaf 0x292b8ed22647ee0fca3e28e503920e32316cba92e3cb0d2a289c324b0091))
      (.leaf 0x138738ccddd)) (.fork (.fork (.leaf 0x127f2a1c9d3)
      (.leaf 0x13a04e58e502c34a5528d89e027789cc272008e)) (.leaf 0x8eedfb9))) (.fork (.fork (.fork
      (.leaf 0x162703a40a5) (.leaf 0x8e90fb83444cd632e0c612ef4b8b)) (.leaf 0x1937450d0ad)) (.fork
      (.fork (.leaf 0x22472eccb9f) (.leaf 0x27809de27449ca)) (.leaf 0x4f8128c44e0d3c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x84060fb) (.leaf 0x8a1a2848a0a280)) (.leaf 0x10cf)) (.fork
      (.fork (.leaf 0x10db2e2cb1d) (.leaf 0x373cdb93510b072a209dd26a49a4)) (.leaf 0x8ece39f)))
      (.fork (.fork (.fork (.leaf 0x1a5d24548bf) (.leaf
      (words [0xe0277891f2458912, 0x4bbe2e80b8c2a489, 0x91cdd7351cd2f344, 0xa3ee4f9b3e28e8b3,
      0x3ac4e5538748bd11, 0x713d24f313ca4eb9, 0x7ed1fb27eb1faa4f, 0x4e892a24983e9fc8,
      0x291e9a0226c89a22]))) (.leaf 0x4df535f)) (.fork (.fork (.leaf 0x83dcd09)
      (.leaf 0xe833940b03)) (.leaf 0x6a29a8069d88ba))))))

/-- A part of `db6_6`. -/
def db6_6_121 : Bank ℕ :=
  .fork db6_6_119 db6_6_120

/-- A part of `db6_6`. -/
def db6_6_122 : Bank ℕ :=
  .fork db6_6_118 db6_6_121

/-- A part of `db6_6`. -/
def db6_6_123 : Bank ℕ :=
  .fork db6_6_115 db6_6_122

/-- A part of `db6_6`. -/
def db6_6_124 : Bank ℕ :=
  .fork db6_6_108 db6_6_123

/-- A part of `db6_6`. -/
def db6_6_125 : Bank ℕ :=
  .fork db6_6_93 db6_6_124

/-- A part of `db6_6`. -/
def db6_6_126 : Bank ℕ :=
  .fork db6_6_62 db6_6_125

/-- The clauses of the refutation of the board 6_6. -/
def db6_6 : Bank ℕ :=
  db6_6_126

end RACatalog.S4N0.RA2963
