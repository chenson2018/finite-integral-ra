/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_8 of $2997_{3013}$

The board of the chart 8 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_8.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_8. -/
def board6_8 : Board :=
  ⟨30,
    (words [0x2842108410842101, 0x4431844318443088, 0xad6110820a082218, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x42106306d6b5ad0f, 0x6318def7bdef7908,
        0x26b5ad6b40c6318c, 0xbdef2108f7908318, 0x5ad0318c637bdef7, 0xf7bde418c131ad6b,
        0x6f7bdef7bc84211e, 0xc6098c8b5ad6b40c, 0x10847bdef7bde318, 0x22d6b5ad0f7bdef2,
        0xf7bc6318c6304c64, 0x6b43de4211ef7bde, 0xc63182632108b5ad, 0x3def7bdef18c6318,
        0x18def23def7bc242, 0xffffffffffffcc13, 0x8f7bdef13fffffff, 0xfffffff098c637bc,
        0xbc2fffffffffffff, 0x7ff31bde47bdef7, 0xfffffffffffffe63, 0x6f791ef7bdef1bff,
        0xffffffff9826ffcc, 0xbdef7bc4ffffffff, 0xffe131bff31bde47, 0xf0bfffffffffffff,
        0xfffcdef23def7bde, 0xffffffff98c60fff, 0xbc8f7bdef7bc6fff, 0xffe6304dffffff37,
        0xf7bdef1bffffffff, 0x637fffffcdef23de, 0xc4fffffffffff982, 0xfff37bc8f7bdef7b,
        0xfffffffe1318dfff, 0x47bc6f7bdef0bfff, 0x60ffffffffffffde, 0xdef7bc6ffffff98c,
        0xfffffffff791ef1b, 0x1bfffffe6304dfff, 0xfffde47bc6f7bdef, 0xff982637ffffffff,
        0x1ef1bdef7bc4ffff, 0x8dffffffffffff79, 0x7bdef0bfffffe131, 0xffffffffc8f78c6f,
        0x6ffcc60fffffffff, 0xfff23de31bdef7bc, 0x4dffffffffffffff, 0x78c6f7bdef13ff30,
        0xfffffffffffffc8f, 0xef7bc2ffc2637fff, 0xfffffff47bc631bd, 0xc1fffffffffffff,
        0xfd1ef18c6f7bdef1, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0xf8000000000, 0x0, 0xc000000000000000, 0x1c, 0x0, 0x78200000, 0x0, 0x1e0004000000000, 0x0,
        0x3000000000000000, 0x38000, 0x0, 0x300001c0000])⟩

/-- A part of `db6_8`. -/
def db6_8_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098)
      (.leaf 0x1262496124e4910df02ed8b2129d8a6c)) (.leaf 0x1f95622d875)) (.fork (.leaf 0x4eb4b35)
      (.leaf 0x464917e45a8bad29b479c))) (.fork (.fork (.leaf 0x3aec7b5) (.leaf 0x4e4138e4e29388))
      (.fork (.leaf 0x13cf414cfe3) (.leaf 0x119137c4de629d49ff22fc7a6)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12824a0127e49f127a) (.leaf 0x5459246490923e2cf4a741f387c4))
      (.leaf 0xf363cb0d6127708b0)) (.fork (.leaf 0x13753674d87) (.leaf
      (words [0x29298c9f523e07b1, 0xb992e2cb5a2cd4b, 0xb78eca37c0c8631a, 0xc54010003fb0f213,
      0x7585d39748588961, 0x20cf830de6d6241])))) (.fork (.fork (.leaf 0xfdf280c9e5)
      (.leaf 0x1e704fa929545f5166414cfd437ecbb62e48b342c7ca7729b0a6a29847a0)) (.fork
      (.leaf 0x189b4afd265) (.leaf
      (words [0x7c2d307ce1e740b7, 0x117d3f94ed43348c, 0xe213864e1137e496, 0xc4f953db4f4538e4,
      0x74e5d117305c9971, 0x833d76c5d49])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c73)
      (.leaf 0x15123364c702d1c0b7)) (.leaf 0x13c24a5916a3798931)) (.fork (.leaf 0xd6930f4c29)
      (.leaf 0x61e98705d39744588961853d94ec4988bab28209f4277c8891e9879c))) (.fork (.fork
      (.leaf 0x3f4c8b9) (.leaf 0x118945d4ded2edc9f5)) (.fork (.leaf 0x174745ad12f)
      (.leaf 0x13884df8a07)))) (.fork (.fork (.fork (.fork (.leaf 0x3a9c09b)
      (.leaf 0x4f08f243798a6327fc79d)) (.leaf 0x49891364028ede3218b5a1f4c7ae)) (.fork
      (.leaf 0x13eb3ce4eb7) (.leaf 0x117e2e64b8f27d079c))) (.fork (.fork (.leaf 0x5d3ca6b)
      (.leaf 0x12af4614cd83358c512c7c798)) (.fork (.leaf 0x20cf4fa53d5) (.leaf 0x17534f55384))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27c49ef) (.leaf 0x37e8bb62e70b2829d079d))
      (.leaf 0x3ff8ed23698c7a2d387cb)) (.fork (.leaf 0x176d2ed4b51)
      (.leaf 0x1c1c702128029b4a4d28249e9))) (.fork (.fork (.leaf 0x15e31f4c7bf)
      (.leaf 0x13e54afd2974624de02cac9f5)) (.fork (.leaf 0x18994185005) (.leaf 0x36940b7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58fd63d) (.leaf 0xb8f29d0a08))
      (.leaf 0x5db17585d3973a5cc17264e1125840000c1)) (.fork (.leaf 0x112d3b5cea3) (.leaf 0x1375)))
      (.fork (.fork (.leaf 0x129529849fd) (.leaf 0x13d04f192a645b916840f0f1037a8a611ea87a2)) (.fork
      (.leaf 0x16394f8537d) (.leaf 0x129537c0ba32c7c9eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ce4f37) (.leaf 0x151254414f54e3937b4dc917f3afcc6a2d6ca7729d0a6a28209ea1ee8107))
      (.leaf 0x29c8a6829789c7222075c)) (.fork (.leaf 0x5cfcc7f)
      (.leaf 0x83093e14f591903f38df82eb0b992e3cb3429d07ad))) (.fork (.fork (.leaf 0x1d3d2544929)
      (.leaf 0x83093db4af92ba4ac12ab45f50533aa0df73348b342cc8b242c7ca0527f89fc)) (.fork
      (.leaf 0x13c74a6d237) (.leaf 0x3b70ece30ccc29277c8b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x172b03a40c3) (.leaf 0x1167)) (.leaf 0x4630d7527b8796)) (.fork (.leaf 0x1f9d3cd4f17)
      (.leaf 0x4fa13de4f1d38e4e1137a4dc12903780b331ec07ad))) (.fork (.fork (.leaf 0x112d2d44b21)
      (.leaf
      (words [0x702978a0822d47a0, 0xcb9e2e70b8e2c7ca, 0xae0df437b0dea338, 0xa40f8fe33c84f133,
      0x2ba45e1103414104, 0xb13e04f553c84f0d, 0x7021adc621175858, 0x1fa07955d34]))) (.fork
      (.leaf 0x1f9958e5625) (.leaf
      (words [0x3c2c7ca7529789eb, 0x8de7338cb992d18b, 0xf3529e45c5166411, 0xa61c17485d113d14,
      0x1e6861f987])))))))

/-- A part of `db6_8`. -/
def db6_8_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20b882c) (.leaf 0x104d2ed8b2929d4a63))
      (.leaf 0x20c179a5e5f)) (.fork (.leaf 0x581cb47) (.leaf 0x12a64a9119045e0df03780b1f27f89e1)))
      (.fork (.fork (.leaf 0x11712044799) (.leaf 0x4af92b427f87a6)) (.fork (.leaf 0x1633415cff3)
      (.leaf 0x12a64a912a11e887a0)))) (.fork (.fork (.fork (.fork (.leaf 0x4f353c7)
      (.leaf 0x187a5d3962253d938e4e1137a4dc100a4000ff63fb0bb72e8c9ff))
      (.leaf 0x7e71f9237aca6624e880e)) (.fork (.leaf 0x187537acdb1) (.leaf
      (words [0x327248ae20407b1, 0x8b202c78a7529a0a, 0x790cde2ea0b882cb, 0x1440cfde37d0df13,
      0x7e51e5d48dd17])))) (.fork (.fork (.leaf 0x449c9f5) (.leaf 0x117d4148bad2c7ca6b)) (.fork
      (.leaf 0x20c34acd2a9) (.leaf 0x4a8129545b916637c0ce22c7c9f51ec07a2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37e4df7) (.leaf 0xa7427fc79d)) (.leaf 0x138e4e1137a4dc0a03)) (.fork
      (.leaf 0x12b13354c53) (.leaf 0x40e8f0e3788b8a))) (.fork (.fork (.leaf 0x4a6493b)
      (.leaf 0x58fcd9c3364c702d1c0b7)) (.fork (.leaf 0x1e6b4615163) (.leaf 0x12953780b982ca09f5))))
      (.fork (.fork (.fork (.fork (.leaf 0x498409b) (.leaf 0x5d396224de8df12e607a6))
      (.leaf 0x4a9917a37d8945)) (.fork (.leaf 0x173f3c3ced5) (.leaf 0x4af92bc463d1031e84799)))
      (.fork (.fork (.leaf 0xc352c24af5) (.leaf 0x1f8b7954811)) (.fork (.leaf 0x1f9954354f9)
      (.leaf 0x7e51f8b79553e445c4deb2ed8bb42c80b1e29a0107)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cacb25) (.leaf 0x45f917145a503d3f388bf)) (.leaf 0x3ad0eaa3a80d6030d08af))
      (.fork (.leaf 0x6bc4bb7) (.leaf 0x83092a845b916a3c90ba32e64a75))) (.fork (.fork
      (.leaf 0xa5f24cc889) (.leaf 0x7e81d2a6ff9ad261e974e58893ca4a79046)) (.fork
      (.leaf 0x13dd461510d) (.leaf 0x4a912953c74de02e64b281e887a1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6af1aba) (.leaf 0x13e82e60b8f2d1c9ea)) (.leaf 0x37a8b92299893a2038109)) (.fork
      (.leaf 0x129f3c6cead) (.leaf 0x13cc4a80ba32e3cb2a2c8079d))) (.fork (.fork (.leaf 0x536ca4d)
      (.leaf
      (words [0xbf23808ae1e98753, 0x8b2b2c7ca7629ac9, 0xb50eca3aecdfb378, 0x63fc0fec3f64ede3,
      0x4f052950484118ff, 0x20c07e65]))) (.fork (.leaf 0x18994fad38f)
      (.leaf 0x21f77e2de5d7954b93))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4465117)
      (.leaf 0x833d3eb4e413864e11372499125844e0fe53c84c7d2d6ca742820a0627ac0b9))
      (.leaf 0x58a161e5850c7523a87be)) (.fork (.leaf 0x8334ce1) (.leaf 0x10562ed89c8))) (.fork
      (.fork (.leaf 0xea327cc9e1) (.leaf 0x1e5553d54ec5398f193c4c9e1)) (.fork (.leaf 0x16394ad5251)
      (.leaf 0x4a54bad2e8c9f527a879c)))) (.fork (.fork (.fork (.leaf 0x93d2044753)
      (.leaf 0xf363378bb2)) (.fork (.leaf 0x12654014fd5) (.leaf 0x4644cd82e8c9ea))) (.fork (.fork
      (.leaf 0x49b4b2b) (.leaf 0x11843f28ea13348bb227d09f227c0797)) (.fork (.leaf 0x1e775da573f)
      (.leaf 0x4f593cc2eb4ba22ca8b1f29d09f527ac9e0))))))

/-- A part of `db6_8`. -/
def db6_8_2 : Bank ℕ :=
  .fork db6_8_0 db6_8_1

/-- A part of `db6_8`. -/
def db6_8_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1edc7b5) (.leaf 0xde72ed8b322c80a75))
      (.leaf 0x21f5625588b)) (.fork (.leaf 0x5344b3d)
      (.leaf 0x6bc1ae66b713c149d914a29b4a4327a49e1))) (.fork (.fork (.leaf 0x3fc47c1)
      (.leaf 0x4f592aa45f8dfa)) (.fork (.leaf 0x14f94124fef) (.leaf 0x4f5d3c64644b992c807aa))))
      (.fork (.fork (.fork (.fork (.leaf 0x4af52b9) (.leaf 0xeac2eb0b992ca4a08))
      (.leaf 0x164258e0d9d23c07c4)) (.fork (.leaf 0x1613379cd9b) (.leaf
      (words [0xf527ac8ae1ec479a, 0x4a7029a0a6628089, 0x7e8cde2e70b952ca, 0xb4f413c84a70ea23,
      0x7e51e6])))) (.fork (.fork (.leaf 0x102929349eb) (.leaf
      (words [0x6128247a7042409a, 0xcb992d40b2b2c7ca, 0xa6d17d45d4fe52ed, 0x65cf93db4f453c84,
      0x833dfa17e65f9]))) (.fork (.leaf 0x1e734aed293) (.leaf
      (words [0xb81eb87ab1e9079a, 0x8af1f587cc1f087, 0x1cda73360cd6281, 0xf4f953b84ed93814,
      0x8605cf173a5ce170, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3620d86)
      (.leaf 0x162c4de924e3fd8bb72e64b47)) (.leaf 0x90023d88ec2388887)) (.fork (.leaf 0xfd53144c3d)
      (.leaf 0x11723f38b282c7c7a3))) (.fork (.fork (.leaf 0x44dc903) (.leaf 0x626976e5909516))
      (.fork (.leaf 0x188545f5137) (.leaf 0x1c1c7021bfe4a00a4d28249eb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1055) (.leaf 0x2e609f4)) (.leaf 0x3f707af)) (.fork (.leaf 0x150b3cbcec1)
      (.leaf 0x11722eb4b8f2c7c9eb))) (.fork (.fork (.leaf 0x6214a77)
      (.leaf 0x188561dd3d04ef13904e207aa)) (.fork (.leaf 0x1d4354554e1)
      (.leaf 0x1e6d5d397445cf9618584950c53ad3844df912c44990002e8cb992d44b2b)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x298ca5d) (.leaf 0xc782d308f41f200c3))
      (.leaf 0x10523c98dfa2e88819)) (.fork (.leaf 0x18992ed4b5b)
      (.leaf 0xfde3f50fca3ac8ea830a8af322ec8b5))) (.fork (.fork (.leaf 0x197d1fa47df)
      (.leaf 0x13bc4ac8f1c37e8df02ca48be)) (.fork (.leaf 0x20c9418504d)
      (.leaf 0x12a44a54deb3780b2822fc7a2)))) (.fork (.fork (.fork (.fork (.leaf 0x5dbd769)
      (.leaf 0x20c7)) (.leaf 0x2ca89fe1e98099)) (.fork (.leaf 0x11893cc4ea5)
      (.leaf 0x13c74f08fe43ab0ea22e60a7427ac8be22f07ac1e987a41e7079a))) (.fork (.fork
      (.leaf 0x4e24a09) (.leaf 0x4a5518437c0cd92edca6d29849f5)) (.fork (.leaf 0x17534f55387) (.leaf
      (words [0xde1e9c7a21e70797, 0x8a5e28089ee27809, 0xed8b9c2e28b26299, 0x43f70fd637b0dea2,
      0x3cb4a952954120fe, 0x4f45])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x100c40290084019004) (.leaf 0x62113913b78eb93218b5b2ca4b2129848bf))
      (.leaf 0x117a45c1166311c798)) (.fork (.leaf 0x188f3364c87) (.leaf 0x3720a44245c0df))) (.fork
      (.fork (.leaf 0xb93299c9bd) (.leaf 0xffb27a89e8)) (.fork (.leaf 0x15094ac5243)
      (.leaf 0x12952e8cb8e29d49ea)))) (.fork (.fork (.fork (.leaf 0x6af40e1) (.leaf 0x198f1fec7df))
      (.fork (.leaf 0x1175411cfcf) (.leaf 0x13c645b903d3798b8822fc099))) (.fork (.fork
      (.leaf 0x11792e74b1b) (.leaf 0x187a5d3962253d8ede3b50eca3b00bad2e3cb342c8079c)) (.fork
      (.leaf 0x186f5d0d711) (.leaf
      (words [0x3c2cacb1f29d49eb, 0x51673ae4b8f2d18b, 0xe393884e1137e4aa, 0xe5d2173e4f453c34,
      0x61f987a61d174])))))))

/-- A part of `db6_8`. -/
def db6_8_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2414903)
      (.leaf 0xdfb3780bb62e38b332ca0b2129ac9fe)) (.leaf 0xfd23a987a5)) (.fork (.leaf 0x5c9cb53)
      (.leaf
      (words [0xf823b88e422f08b2, 0x4a6d28e49fb24088, 0x59cdf73144b1f29d, 0x54a9529d463d1854,
      0x9b066899964f352b, 0x79b59ba66d1])))) (.fork (.fork (.leaf 0x13731eec7b1)
      (.leaf 0x28089f827b89c6)) (.fork (.leaf 0x17594145003)
      (.leaf 0x1294464517945a916237a8de63780a6a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150254014fe53f14fa) (.leaf
      (words [0xf81f307b002e009a, 0x8ffa31f0c7231a08, 0xd1170f414d0433ff, 0x65d497505d3974c5,
      0x621187e5d6175]))) (.leaf 0x58d9622586160457e95f049391223b280b9)) (.fork (.leaf 0x7e6cded)
      (.leaf 0x48dd1032cb8b1c28089f01ea8798))) (.fork (.fork (.leaf 0x1237280c9f9)
      (.leaf 0x83092a04a7129145f50533f88fdc3f60fd22e889fe)) (.fork (.leaf 0x15014f55371)
      (.leaf 0xd7e3148b2627e87a2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b5ced5) (.leaf
      (words [0x6227a89e81f1079d, 0xd0533fe0fee29d0a, 0x5c5169449111a445, 0xd4a7d258464d1794,
      0x8745d494ec4f953b, 0x7e25e556211]))) (.leaf 0x189a5db96425458a85)) (.fork
      (.leaf 0x15e53214c71) (.leaf 0x4acd1843350cd2))) (.fork (.fork (.leaf 0x14b723fc8e1)
      (.leaf 0x12a71e80107)) (.fork (.leaf 0x1f9b4645171)
      (.leaf 0x1aca6b091674531144298ca4327d40df)))) (.fork (.fork (.fork (.fork (.leaf 0x13e7)
      (.leaf 0x79b)) (.leaf 0x61818566130b5b)) (.fork (.leaf 0x187f3c84edf)
      (.leaf 0x1f974f192bc462117945d4dea3360b1e28249ff27c07a61e907a21e60099))) (.fork (.fork
      (.leaf 0xdf72e7caff) (.leaf 0x13c34a4d1884614f143784ce32e2cb262c7ca0822d4798)) (.fork
      (.leaf 0x1e555875619)
      (.leaf 0x830d87e61e974e5d2173e498925844b0b8f2d18b3c2cd4a7527ac94524088f8)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e64b93) (.leaf
      (words [0xf127a89e81e740b9, 0x4a7429b4a6127fc9, 0x7c4cdf31e0ba32c8, 0xb3f94fca3b78ec43,
      0x614135049410903, 0x1d38e4e1137e4de9, 0x58715014fad3d74f, 0x6e5d617525d2162c,
      0x20be79d5e5d79557]))) (.leaf 0x4dd924a4478d9a31b88f1)) (.fork (.leaf 0x752cbb5) (.leaf
      (words [0xdc23e07a61e70107, 0xcb992cd4a7527809, 0xae8eaf37dccd32e8, 0x84118f303c4cec23,
      0x12c4499122447111, 0x79258491118545cd, 0x53b14eb4fad3ca4a, 0x3e5871618584950d,
      0x58705d797485d117, 0x21f5830dfa3797])))) (.fork (.fork (.leaf 0x374c921)
      (.leaf 0x357cc3f30d4c2b)) (.fork (.leaf 0x161945a5123) (.leaf 0x2d64aff)))) (.fork (.fork
      (.fork (.fork (.leaf 0x79b5e6b) (.leaf 0xb982ccc9ea))
      (.leaf 0x3f30ea035d0c482c707d61f307c21ee07ae1e90799)) (.fork (.leaf 0x13913b84eb9)
      (.leaf 0x45e4a7127d09f2251c799))) (.fork (.fork (.leaf 0x5874a6d)
      (.leaf 0x3ac8ea830ccc292bfc9db26fc8b5)) (.fork (.leaf 0x1e6d4f853c3) (.leaf
      (words [0x992cf0b2b29ac8f8, 0x112c41410002e8cb, 0x8714f04f513844aa, 0x95d957525d1173e5,
      0x83320c37e55f8])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45fd179) (.leaf
      (words [0xaa1e9c79703000b8, 0x8ba22e07ce1f107, 0x9dca7428249f423c, 0x37b0da72e3cb332,
      0xfe23f60fd23f38ea, 0xa129b499512c414c, 0x4ef13914e192bf4a, 0x7e818705909513])))
      (.leaf 0x74b9d247468caf)) (.fork (.leaf 0x417cd6b)
      (.leaf 0x118f45c116637c0ce32e8cb292c84a6227d48bf1ec47ac))) (.fork (.fork (.leaf 0xee928e49df)
      (.leaf 0x4a9117e45e117145a103c3c40dfa37d0ce32eb4a772984107)) (.fork (.leaf 0x176d4afd259)
      (.leaf
      (words [0xf527a87b11e700b6, 0x8b472caca6128149, 0xf44f0f3ab4c8631c, 0x84a79185412503b3,
      0x6224fad3bf4af12a, 0x20cf79b57525d21]))))) (.fork (.fork (.fork (.leaf 0x2ccc7af)
      (.leaf 0x13da4ab8cd2)) (.fork (.leaf 0x12b94184fd5)
      (.leaf 0x7e79f9c4fad2b44ab9191461517445c8dfb2cc8a6b29808be))) (.fork (.fork
      (.leaf 0x12b32eacb29) (.leaf 0x7e812a64a490462cd0a6b1e9c107)) (.fork (.leaf 0x20c55d7d753)
      (.leaf 0x13de45d4eb63780ba32e64b332cac9f4))))))

/-- A part of `db6_8`. -/
def db6_8_5 : Bank ℕ :=
  .fork db6_8_3 db6_8_4

/-- A part of `db6_8`. -/
def db6_8_6 : Bank ℕ :=
  .fork db6_8_2 db6_8_5

/-- A part of `db6_8`. -/
def db6_8_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e6c799)
      (.leaf 0x4f352a837c0bb62e64b2929d89f4)) (.leaf 0x1fa3626587b)) (.fork (.leaf 0x13cd2e64b35)
      (.leaf 0x187049891363b78bad2e64b5b))) (.fork (.fork (.leaf 0x3ca4823)
      (.leaf 0x62698986251892)) (.fork (.leaf 0x13e5417cfe5) (.leaf 0x119122fc796)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12aa4aa12a64a912a2) (.leaf 0xecc3b28ebf1ee879c02dc098))
      (.leaf 0x12be4ad0d7f27f87a6)) (.fork (.leaf 0x14bf36ecd91)
      (.leaf 0x129437ecb992ca4a6a27d49e1))) (.fork (.fork (.leaf 0x40049e9)
      (.leaf 0x459d03b3fbcfd129849f5)) (.fork (.leaf 0x1d434aed287) (.leaf
      (words [0xad2d1ca6127bc8bf, 0x8ead3a94c8631c8b, 0xc3ced43b40ece3b2, 0x6493916744e11283,
      0x2a84a7928a4a0127, 0x217405cf96124af1, 0x17525d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3354cd3) (.leaf 0xdfa2eb0ba22ca4a6122d479d)) (.leaf 0x13da4ab9182334894f)) (.fork
      (.leaf 0xea13124c35) (.leaf 0x12a14a5516b2e387a3))) (.fork (.fork (.leaf 0x101f245c8bf)
      (.leaf 0x53f14f223807b4)) (.fork (.leaf 0x1765462512f) (.leaf 0x4130df02c7c9ea)))) (.fork
      (.fork (.fork (.fork (.leaf 0xfc9) (.leaf 0x188e61f93de4ac905a2eacb47))
      (.leaf 0x58b16225860ce03358cae3290c9a3240c7123b87c2)) (.fork (.leaf 0x14f73c5cebb)
      (.leaf 0x11033f78eb235fcb2e2c709f01ec4798))) (.fork (.fork (.leaf 0x615ca49) (.leaf
      (words [0x527989c922d4798, 0x4c532cd0b1f29d8a, 0xca0f0e3ab8dfb37b, 0x541310484118f2e3,
      0x3c74ad12b24ab12a, 0x4f85]))) (.fork (.leaf 0x170f52dd4ad)
      (.leaf 0x1f8b7954dfa2e50b1f29a09eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28eca39) (.leaf 0x3fc47d81ec07a6)) (.leaf 0x102e3c08dd632a87fd)) (.fork
      (.leaf 0x18712e3cb5b) (.leaf 0x1f9879d13d74620df03798de43360bad2e64b2b27d49e1))) (.fork
      (.fork (.leaf 0x174120147c9) (.leaf 0x13e14e24bad)) (.fork (.leaf 0x1e75417d03b)
      (.leaf 0x174929b0a6a)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574b) (.leaf 0x1501))
      (.leaf 0x20cc7e81d487071af0626176c59013e84af1064)) (.fork (.leaf 0x11753c54ea3)
      (.leaf 0x13d54a7cdf127d49e01e64109))) (.fork (.fork (.leaf 0x4dcca07)
      (.leaf 0x12a64a852924a40a7127f89fc1e8075d)) (.fork (.leaf 0x17494f2d381)
      (.leaf 0x79553e44a551893c3cc512ed8ba32cc89eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f8cfdf) (.leaf 0x79d588453993c84ef12b24a492903f58ede3ae4df12d6cb2929d0a6a27d08bf))
      (.leaf 0x37d0dea3780c2b)) (.fork (.leaf 0x18573284c89) (.leaf 0x4160f2c3350ba8))) (.fork
      (.fork (.leaf 0x20c12544947) (.leaf 0x162c588937a3fd8bb72d1cb2b)) (.fork
      (.leaf 0x14ef4a55245) (.leaf 0x12952ca4a6b27ac109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x186b) (.leaf 0x0)) (.leaf 0x2ed8bac)) (.fork (.leaf 0x11374034fcf)
      (.leaf 0x8331fa04fa12bc4ac12943780bad2e8cb992c78a6a2980a0927fc7a61e90099))) (.fork (.fork
      (.leaf 0x4554b21) (.leaf
      (words [0x6028209f522d47b0, 0x8ce22e64b352c7ca, 0x5a8f1a37c0dea379, 0xa5d1161853b13c34,
      0x7e79f9]))) (.fork (.leaf 0x20c358dd62d) (.leaf 0x61f93e14f453904614bad2d44b1f29d47b1))))))

/-- A part of `db6_8`. -/
def db6_8_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23988e423888e0)
      (.leaf 0x58896184938bb62d1cb21)) (.leaf 0x3f28e9e35c8c462c68797)) (.fork
      (.leaf 0x162b2e7cb45) (.leaf
      (words [0xf827a49e120b4109, 0xca7529b4a5f280c9, 0x34cbb62ec0ba32c7, 0x14135049379cce33,
      0x2b54a55284464106, 0x353b64ec13a24e71, 0x79c9d3e6b99ae04f, 0x87d60be7e75f97])))) (.fork
      (.fork (.leaf 0x125b1f3c7a7) (.leaf 0x12a94a5c7a7)) (.fork (.leaf 0x173f40ed001)
      (.leaf 0x13c04eb13a24e613844de9370464517537b0dea29b479c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4fa53e5) (.leaf 0xb2a29d09f4)) (.leaf 0x832a0c037dca72251881a)) (.fork
      (.leaf 0x1e5337acde1) (.leaf 0x1752589962249391223fd8c7231c0b472cd4a7523b80b7))) (.fork
      (.fork (.leaf 0x116329849f5) (.leaf 0x461917d410ccd82c7c7a6)) (.fork (.leaf 0x14eb4efd36f)
      (.leaf
      (words [0x6127d49eb24cc0c3, 0x8dbc35a8c3f2ecca, 0x7e0dee3790dd0371, 0x7539918f462503f3,
      0x1e7])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3adceb3) (.leaf
      (words [0xf81f387ad1e74107, 0x8a6027bc9ea27a08, 0x1f0b4e2d30b46298, 0x23fd8fee3790c863,
      0x24e45c5169446900, 0x1137e4de92624961, 0x53b13e54e393864e, 0x305c9971c589961c,
      0x17585d4174e5d217]))) (.leaf 0x61d974a58794f237a8a69)) (.fork (.leaf 0x53bcc69)
      (.leaf 0x4f812b42edcb992e3cb2b29dc9eb))) (.fork (.fork (.leaf 0x4e148fb)
      (.leaf 0x4f913da28087aa)) (.fork (.leaf 0x1e75464516b) (.leaf 0x4a54de02e649f4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4aec09b) (.leaf 0x1e75)) (.leaf 0x61f97525898a75)) (.fork
      (.leaf 0x17613cb4ed3) (.leaf 0x7e71f9279d13c04a7529345d5168440cdeb37809f5))) (.fork (.fork
      (.leaf 0xd732c6cafd) (.leaf 0x1e734ac129348dd1853ae0d5f3378b8b2cb8b1f22d47aa1e88798)) (.fork
      (.leaf 0x21f7544d509) (.leaf 0x13d64f413c91ec07aa)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d24b47) (.leaf 0x3ad8b3222fc7b0)) (.leaf 0x3f80fd63f30d6a30f88bf)) (.fork
      (.leaf 0x7074bb7) (.leaf 0x20c379b589062057445cf950c462516744b112629d40b9))) (.fork (.fork
      (.leaf 0xb9524f4893) (.leaf 0x1e6a79913e14f0d2924614de2)) (.fork (.leaf 0x14f745cd11b)
      (.leaf 0x13c045f117845acde63790de02eb4b8f2ca0a7427d47b01e887a0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x707dc19) (.leaf 0x13d04f2d296462517d45b904d412503b37c0cd922fc79c))
      (.leaf 0x7d81f387b002e009a)) (.fork (.leaf 0x12b53cc4eaf) (.leaf 0x13d04aacdfb))) (.fork
      (.fork (.leaf 0x540ca75) (.leaf 0x5d2529f4961252)) (.fork (.leaf 0x1c1f4fad3af)
      (.leaf 0x7e2de5d7954dfa2e50b1f29a09eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x116a45a11664591162)
      (.leaf 0x1894622988762113904e393884aa5260497900c3b78eaf3218b5b2c84a61))
      (.leaf 0x66b19a26660c8f24207dc)) (.fork (.leaf 0xf0f378cd61)
      (.leaf 0x79a1e6474d1c086b718845d6162c4f213c34aa10534140eb62cc8a08))) (.fork (.fork
      (.leaf 0x3b049e1) (.leaf 0x795587458554f029ac81120147d21ed075b)) (.fork (.leaf 0x17494a7d255)
      (.leaf 0x12952eb49f527a87b1)))) (.fork (.fork (.fork (.leaf 0xa5d201475b)
      (.leaf 0x1bff37c0a4d)) (.fork (.leaf 0x129d4114fd7)
      (.leaf 0x83353eb4f592b54a491913f88dfa37a8b33))) (.fork (.fork (.leaf 0x12952e34b29)
      (.leaf 0x20c245b8f242e8cb3229dc79d)) (.fork (.leaf 0x1f975d8d74f)
      (.leaf 0x4f44b5b2ccca75))))))

/-- A part of `db6_8`. -/
def db6_8_9 : Bank ℕ :=
  .fork db6_8_7 db6_8_8

/-- A part of `db6_8`. -/
def db6_8_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f547d3)
      (.leaf 0x13cc3c70bb62ca4a7528207b0)) (.leaf 0x1e77750dd1d)) (.fork (.leaf 0x15012e8cb3d)
      (.leaf 0x12ba4a8519037c0de02c7c9e1))) (.fork (.fork (.leaf 0x412c81b)
      (.leaf 0x4f0d1663788de0)) (.fork (.leaf 0x161740ecff5)
      (.leaf 0x1f99464516e45ad1664114a6127d4797)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538b)
      (.leaf 0x4f952b84ab92a5498125649312423cb4df72eb0ba22e80b2a2ca07a0))
      (.leaf 0x7069c10373ca4a24787f2)) (.fork (.leaf 0x172b3734da7)
      (.leaf 0x129e37c0de62e64b8e29d09ff27d49e1))) (.fork (.fork (.leaf 0x105129d49eb) (.leaf
      (words [0x6a2820a061ec009a, 0x4cd83358b8f2c7ca, 0x5f5175414cfdf378, 0x84f913c746351854,
      0xe77621173f586961, 0x20c97e65]))) (.fork (.leaf 0x1f994acd29f)
      (.leaf 0x12b84434fcc3a80b1c271c7a01e5c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3794de1) (.leaf 0x37e8a7429849ff278479d)) (.leaf 0xede3b50eca3b009dd)) (.fork
      (.leaf 0x1133320cc47) (.leaf 0x12943ab0ea237d8df42eb4b292c7ca74))) (.fork (.fork
      (.leaf 0x48fc8e7) (.leaf 0x623176058d1508)) (.fork (.leaf 0x1ad545d514d)
      (.leaf 0x129e4a75295379cde02e64b33298c9ea1e9c7a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45b4109) (.leaf 0x129b48dcf263c90f203ab8eac3788c292978a0527f89fc22b87a3))
      (.leaf 0xeb23aa0d5e30c88b1)) (.fork (.leaf 0x16253c74ecd) (.leaf 0x117445c11691e70798)))
      (.fork (.fork (.leaf 0x1d1f297ca55) (.leaf 0x4aa92a84a90f162eb4b352c7ca7527d49eb)) (.fork
      (.leaf 0x1e6d54354ef) (.leaf 0x79553d04a94df02ed8b992cc89eb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29f0a7a) (.leaf 0x37e8bb629d079d)) (.leaf 0x1eb07a21e60753)) (.fork
      (.leaf 0x6b0cb8b) (.leaf 0x12a14a54b2927847a3))) (.fork (.fork (.leaf 0x1e552044807)
      (.leaf 0x4ae12ae27e07a0)) (.fork (.leaf 0x127f454d103)
      (.leaf 0x4a912954598fdc3ad8dea3780b952cccb2027ac8be1ec07aa1e88798)))) (.fork (.fork (.fork
      (.fork (.leaf 0x624588b) (.leaf 0x175345f512c)) (.leaf 0xdae3208b5623f87d2)) (.fork
      (.leaf 0x12593b54eaf) (.leaf 0x11012ca47a0))) (.fork (.fork (.leaf 0x13c929a4a05)
      (.leaf 0x20c04a992a04a7129a4a590533ad8dfb3388cd22edcb8e27f89f51e80798)) (.fork
      (.leaf 0x18754f1d391) (.leaf 0x129527d49eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x411d043) (.leaf
      (words [0x6128207ce1f300c3, 0xeb331f0b4e2d30a, 0xdf1372496125244b, 0xb4f553904e213864,
      0x63c58d1632544d3e, 0xd574e5cc17265c71, 0x79]))) (.leaf 0x13d64f313c231747b0)) (.fork
      (.leaf 0x79dcce1) (.leaf 0x361cc49))) (.fork (.fork (.leaf 0x36fca39)
      (.leaf 0x118645f51742edcb1f)) (.fork (.leaf 0x161d4a7d249) (.leaf 0x13cc2e8cb8f2cd47b0))))
      (.fork (.fork (.fork (.leaf 0x1d39) (.leaf 0x794c80f)) (.fork (.leaf 0x118d4184fcb)
      (.leaf 0x1c086b7119137e8cd82e38a60))) (.fork (.fork (.leaf 0x12472cfcb2b) (.leaf
      (words [0x4037c0a6d277c9bf, 0x926c457915445291, 0x6e999c4a2928049d, 0x7049bf46b99ac86,
      0x74f9d2]))) (.fork (.leaf 0x1e555d25741) (.leaf 0x13d64f30ba32cd4a6222d47a7))))))

/-- A part of `db6_8`. -/
def db6_8_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc)
      (.leaf 0x104c37d0ba22e80b9c22bc893)) (.leaf 0xfee3b08c6a2cf87bb)) (.fork
      (.leaf 0x174d2e54b4f) (.leaf
      (words [0xda27249bd221c75c, 0xa3628d09f827b89, 0x2b8a662970a5628e, 0xe7e5dd3e74accd33,
      0x20b])))) (.fork (.fork (.leaf 0x13c920447ad) (.leaf 0xdfa37d0ded)) (.fork
      (.leaf 0x187d4115005) (.leaf 0x4f291912ccca09)))) (.fork (.fork (.fork (.fork
      (.leaf 0x588561f) (.leaf 0x4f34ded2e3ca7427a879a))
      (.leaf 0x8309c086b719b05d6162c54012a845f0f24)) (.fork (.leaf 0x10593cb4e97) (.leaf 0x1505)))
      (.fork (.fork (.leaf 0x49749fb) (.leaf 0x4a9918845e905337e8cd22e88b1f)) (.fork
      (.leaf 0x16234f2d37b) (.leaf 0x116837b0dea2edcb8f2ca0b2029d4a6227ac7b0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c6cf17) (.leaf 0x5d4974858494f05398c8631c8b5a2d18a611e9879c))
      (.leaf 0x457915445291402c7479a)) (.fork (.leaf 0x58b4c75) (.leaf 0x2eb4b8f2caca6b27d49e1)))
      (.fork (.fork (.leaf 0x174324cc8f7) (.leaf 0x1e6a6fd1ac866713e04ad12a645f917a45a0bb72e88a61))
      (.fork (.leaf 0x20cd464517d) (.leaf 0x12ab4a54fd937e8b342ca4107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15db030c0b9) (.leaf 0xb20)) (.leaf 0x187861b8c8924007d4)) (.fork
      (.leaf 0x1e6b3ca4f13) (.leaf 0x4f1917537c4099))) (.fork (.fork (.leaf 0xfeb2cecb13)
      (.leaf 0xc3330a89db)) (.fork (.leaf 0x1e755905619)
      (.leaf 0x20c361f987a49891363218ba32e3cb462cf0b3529d49eb24080b7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x30a8c28) (.leaf
      (words [0xf227a89e81ee079d, 0x4a6128249ff27d09, 0x7c4ba32c84a7429b, 0xb3f94ede3b10ea03,
      0x171418504d411903, 0x13d74f1d18645e5, 0x5d6574858b161c54, 0x20be79d5e55])))
      (.leaf 0x4e2125c44c0903)) (.fork (.leaf 0x1f972eb4b97)
      (.leaf 0x833d898624988461f8f353c84edb))) (.fork (.fork (.leaf 0xec523ac8b5)
      (.leaf 0x10453c64ded)) (.fork (.leaf 0x162745f5125) (.leaf 0x4df137a4de1376)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7e85f9d) (.leaf 0x20cf))
      (.leaf 0x3ff0ed03690c782d307d61f247c21ee07ae1e9079a)) (.fork (.leaf 0x13c53c5ceb9)
      (.leaf 0x13bd4a7517e459903c3f5cdfb3364b8f2cd0a6c2988a0922e879c))) (.fork (.fork
      (.leaf 0x5c9ca43) (.leaf 0x13cc4f092a645e11743c84f1d3c3cdf437c07a7)) (.fork
      (.leaf 0x1fa14fad3c5) (.leaf 0x79553d04af92a53c3cdf02ed8b992cc8a6c27ac7a6))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12464911242490123e) (.leaf 0x1642494124c2d1ca741ee80b7))
      (.leaf 0x8321f9c79c0ce3256082c)) (.fork (.leaf 0x117b37dcd75)
      (.leaf 0x45d0de72cd4b2929aca0527d48b5))) (.fork (.fork (.leaf 0xf1529ac9e1)
      (.leaf 0x4f4517e37e8bb629dc7a6)) (.fork (.leaf 0x187d4a85265) (.leaf 0x4a54a6027a87a6))))
      (.fork (.fork (.fork (.leaf 0x321c7d7) (.leaf 0x3fb8fec3fa8fe8)) (.fork (.leaf 0x13b340bcfdf)
      (.leaf 0x79d53df4644ba2))) (.fork (.fork (.leaf 0x138f2d6cb33)
      (.leaf 0x4f553c34a44de72cd48b41eb47a6)) (.fork (.leaf 0x1e5561e586f)
      (.leaf 0x4f30de72ed8a7527ac7a6))))))

/-- A part of `db6_8`. -/
def db6_8_12 : Bank ℕ :=
  .fork db6_8_10 db6_8_11

/-- A part of `db6_8`. -/
def db6_8_13 : Bank ℕ :=
  .fork db6_8_9 db6_8_12

/-- A part of `db6_8`. -/
def db6_8_14 : Bank ℕ :=
  .fork db6_8_6 db6_8_13

/-- A part of `db6_8`. -/
def db6_8_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d48750)
      (.leaf 0x7e79f9d7955d4a751128049d926c463cf26379cbb62e60b332c80a7527bc82f))
      (.leaf 0x1f956235879)) (.fork (.leaf 0x13c32e3cb35)
      (.leaf 0x74d1c086b713d44ef929137c0dec338cb9c2ca4a7529b49e122fc796))) (.fork (.fork
      (.leaf 0x3b2c7c3) (.leaf 0x53b94ec53a94e6)) (.fork (.leaf 0x13db415cfdf)
      (.leaf 0x13c84f1917537b0dea)))) (.fork (.fork (.fork (.fork (.leaf 0x4a5d295)
      (.leaf 0x2e60b2a29d09ea)) (.leaf 0x118c4608d7527b8796)) (.fork (.leaf 0x13d137d4d87)
      (.leaf 0x20c379b58745d3d63958616124619175459cdf031a0a75299c9f5))) (.fork (.fork
      (.leaf 0x3fc49e5) (.leaf 0x1e6d794d75e5d4173e53dd3db4f3538e4e20df03218c7c299ca61)) (.fork
      (.leaf 0x19c14aed267) (.leaf
      (words [0xb01eb87ac1e9079a, 0x7d61f307c21ee07, 0xd58b3428108af1f6, 0xa3ae0cd83358b5c2,
      0x38b4e1d0003ff8ff, 0x18945c3d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c87)
      (.leaf 0x187a4e392623b78c862e8cb5b2c84a6124087d6)) (.leaf 0x13c84a7117037b093d)) (.fork
      (.leaf 0xd913194c29) (.leaf 0x4a852952ca47a3))) (.fork (.fork (.leaf 0x3f8c8bf)
      (.leaf 0x2cf47b81ed00df)) (.fork (.leaf 0x175545e5129) (.leaf 0x3aecd61)))) (.fork (.fork
      (.fork (.fork (.leaf 0xed9) (.leaf 0x1e694f413c64efca04))
      (.leaf 0x4108f1637a8b92203c7d61f307c21ee07ae1e9079a)) (.fork (.leaf 0x14b93b74ebf)
      (.leaf 0x12a64a712952ca8a61))) (.fork (.fork (.leaf 0x5d6ca75)
      (.leaf 0x7e812b44130de63378bad2c7ca6b27a87b1)) (.fork (.leaf 0x161753ad4a5) (.leaf
      (words [0xeb23b87cc1f087b1, 0xcb992cf0b3529d49, 0x4991224118df02e8, 0x8494924e45d112c4,
      0x61254313d54f4125, 0x217445cf961c5861, 0x830dfa07e5df895d]))))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2820a062810a02) (.leaf 0x61d0deb29ac109))
      (.leaf 0x100c3b80c882d707d5)) (.fork (.leaf 0x6154b5b) (.leaf
      (words [0x7729a8a62278479c, 0x8dec37a8de42e3ca, 0xf0fe23f60ea437e, 0x64f0917b45cd1684,
      0x13c])))) (.fork (.fork (.leaf 0x161d203c7c5) (.leaf 0xcde33509c8)) (.fork
      (.leaf 0x1d31413502f) (.leaf 0x12a64a7d295)))) (.fork (.fork (.fork (.fork (.leaf 0x5ced739)
      (.leaf 0xdfa29d0a08)) (.leaf 0x7071c086ff985c5cc16044eb128040a00e9)) (.fork
      (.leaf 0x116b3c2cea3) (.leaf 0x830de6b797d6195430cd330aca75))) (.fork (.fork
      (.leaf 0x12a529c49f9) (.leaf 0x4a9917e45ed17345a10533a90dfa3364a77298479c)) (.fork
      (.leaf 0x173f4efd37f) (.leaf
      (words [0x682808944203c7a7, 0xb982e58b262c7ca, 0x7c4c512ed8bb42e7, 0x54a54fd63cb4f0f3,
      0x3e54f1d2b44ab92a, 0xf9f9479b1e5d7955, 0x20c882])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f5cfd5) (.leaf 0x5d11387496112c3b50eb931f0b5123d88f422fc7a41e680b7))
      (.leaf 0xb9e2e50b8a2bcc892)) (.fork (.leaf 0x5d6cc7d) (.leaf
      (words [0x992e3cb3429d0a09, 0x8ec037c0de62eb4b, 0xf412953b78ed43b2, 0x261e974e58894f64,
      0x20c])))) (.fork (.fork (.leaf 0x1e692544933) (.leaf 0x1f9637ecdf1)) (.fork
      (.leaf 0x14a54935243) (.leaf 0x4f292952ca4a6a27ac109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4c0c1) (.leaf 0x12a9)) (.leaf 0x1e70378ca5c24c0804)) (.fork (.leaf 0x110b3f74fcf)
      (.leaf 0x13c74645179459cde733609ff))) (.fork (.fork (.leaf 0x4504b21)
      (.leaf 0x1e5f7954de22e54a5e)) (.fork (.leaf 0x1fa35905623) (.leaf
      (words [0x1f29989fe27f08be, 0x8deb379cce32cb8b, 0x1790484118f0f3a8, 0x4461917c45c50644,
      0xe684f913d14ef92a, 0x833dfa27e49])))))))

/-- A part of `db6_8`. -/
def db6_8_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48af)
      (.leaf 0x45ccdfa2e3cb1f29b0a6228209e1)) (.leaf 0x22e88b02248753)) (.fork
      (.leaf 0x16192e3cb47) (.leaf 0x12bb4ab929d37acb982e58b2a2ca0a0326f47a0))) (.fork (.fork
      (.leaf 0x12431edc7a3) (.leaf 0xfe43f64fd0)) (.fork (.leaf 0x16434194ff7)
      (.leaf 0x4f793cc4aa119145d0f2137c0b331e9c7a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13e04f793dc4f693d8) (.leaf 0x1f894a91293414d0433788b2a29d09f4))
      (.leaf 0x1f9a7e40def)) (.fork (.leaf 0x1adb37dcdc5)
      (.leaf 0x82f9f9279c8f2d338ccd32e78b8a27809de2768750))) (.fork (.fork (.leaf 0x114b290c9f5)
      (.leaf
      (words [0x13334ca6b27848e4, 0xcfee3fb0f233c64f, 0x3b14e6416504340e, 0x979b5e5554014f05,
      0x830df8]))) (.fork (.leaf 0x20cd4afd2a9) (.leaf 0x12954598df027ac8be))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xeae3ab0eaa3aa0ea6) (.leaf 0x162658711694494ff63b28b461f0879d))
      (.leaf 0x61c174458614ec3790a5f)) (.fork (.leaf 0x13db334cc5b)
      (.leaf 0x175849610002edcb992d44b35))) (.fork (.fork (.leaf 0x4dc48e7) (.leaf 0xc533124c2b))
      (.fork (.leaf 0x1e65461516b) (.leaf 0x12953360b992ca4a6b27d08b4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x127f03ac09b) (.leaf 0x2e607a6)) (.leaf 0xffe3fd0fea35a89eb)) (.fork
      (.leaf 0x17533c8cecf) (.leaf 0x4f0916a45a1166440cde6))) (.fork (.fork (.leaf 0xc5d2cc4af5)
      (.leaf
      (words [0xbe1e9c79c1e60109, 0xa6328209fb27c08, 0xeb4b8e2e30b352c7, 0x837b0de63784cde2,
      0xf213c64eb83ad8df, 0x7903c3f58f2e3ca0, 0x463d18545a906441, 0xcc4ad52a44a6d293,
      0x20c279b13e44f793, 0x833]))) (.fork (.leaf 0x1fa3545d4f9)
      (.leaf 0x1f9d4f413c84f10df02ed8b1f29b47b1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b33) (.leaf 0x164259015124184ff83fd8feb3f78fd43f289e5271c8bf))
      (.leaf 0x3f78fd43f28d6830f08b9)) (.fork (.leaf 0x7024ba3)
      (.leaf 0x79b550d53b14e646251674461112))) (.fork (.fork (.leaf 0xa87256c889)
      (.leaf 0x129e45a0f1a3a88b1f29ac9f5)) (.fork (.leaf 0x14ef45a5119)
      (.leaf 0x4a54de02e60b281e88107)))) (.fork (.fork (.fork (.fork (.leaf 0x6bcdaed)
      (.leaf 0x2e60b8f2d1c9ea)) (.leaf 0x7ba1e700c002d8098)) (.fork (.leaf 0x12a53c84ea9)
      (.leaf 0x13cd4f00eb62e64b202c787ab))) (.fork (.fork (.leaf 0x53c4a67)
      (.leaf 0x104c37ecb9e29d8a722244753)) (.fork (.leaf 0x1ad54f353a5)
      (.leaf 0x830df977e2d623543137a49391223fd8f1b2e64a75))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44dd135) (.leaf 0x58b962a5898ff23c84d9a31d4b421f587cc1f107c21ee07ae1e9079a))
      (.leaf 0x5d697505d18c7f23e87ce)) (.fork (.leaf 0xeb53624d61)
      (.leaf 0x4a9929c4a4916e37d87b0))) (.fork (.fork (.leaf 0xeb9281c9df)
      (.leaf 0x7e71f927e25e5337aca66)) (.fork (.leaf 0x170f497525b) (.leaf 0x12953360ba32ccc9ea))))
      (.fork (.fork (.fork (.leaf 0x9f11e6475d) (.leaf 0xdf637b0de2)) (.fork (.leaf 0x129140e4fd5)
      (.leaf 0x13e84f5cfe22e88b332984a0927d47a7))) (.fork (.fork (.leaf 0x49ecb2b)
      (.leaf 0x4f0cde637808b4)) (.fork (.leaf 0x1f895d4d74f) (.leaf 0x13cc2ed8b3227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_17 : Bank ℕ :=
  .fork db6_8_15 db6_8_16

/-- A part of `db6_8`. -/
def db6_8_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147c3)
      (.leaf 0x4f312a03c70bb62ca4b2029d479d)) (.leaf 0x1f9766f59a7)) (.fork (.leaf 0x14e72e3cb3d)
      (.leaf 0x1fa27e81f9a79c5e553c64cde3370bb02e24a5f24c4893))) (.fork (.fork (.leaf 0x40147d3)
      (.leaf 0xba32e64b8f)) (.fork (.leaf 0x15e3401cff3) (.leaf 0x10592e9c8bb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ded375) (.leaf 0x13d04f193c04ef118945d0de02c84a741ec07a2))
      (.leaf 0x18966230db124007d4)) (.fork (.leaf 0x162937d4d9b) (.leaf 0xdfa2ca4a7628089f5)))
      (.fork (.fork (.leaf 0x103f298c9eb) (.leaf 0x118645f4b342c7ca61)) (.fork
      (.leaf 0x1f914ad529b) (.leaf 0x7e813cc4a8118737c0b98))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36f8dbc36e8db8)
      (.leaf 0x61e974e58894f64e393844de93704989258493924440290003fd8fec2edcba3))
      (.leaf 0xc8631f0c7231a09c7)) (.fork (.leaf 0xfff31ecc3f)
      (.leaf 0x129440290003fd8fec37e8b352ca4a6b27d48b5))) (.fork (.fork (.leaf 0x457c92b)
      (.leaf 0x20c58309f96623976258d93de3c90cd22ea0ba62cc8a75)) (.fork (.leaf 0x199b459d13f) (.leaf
      (words [0x9929a49f527847b0, 0x516737c0bad2e8cb, 0x3c94ec53993c245d, 0x61d174f58616125,
      0xc37e5de6d795589, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x1131)
      (.leaf 0x53d94e64f051672cf4b2b2c7c9f5)) (.leaf 0x40e0de02e20807)) (.fork
      (.leaf 0x161b3c4cecd) (.leaf 0x4ab8bac28207b0))) (.fork (.fork (.leaf 0x19b329d4a39) (.leaf
      (words [0x627988ba1ea87a2, 0xba629b0a6a2820a, 0x110fd03f38cde337, 0x74ac129d459d0614,
      0x4f913c]))) (.fork (.leaf 0x1e5553c54ef)
      (.leaf 0x20c35871618584924e4488ff62e8cb992d1cb3529d48ee)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29b4a69) (.leaf 0x5d2151253d518f45cd1263cdcf1d3a949e1041c0b9))
      (.leaf 0x10603cd0cdc2ec082d)) (.fork (.leaf 0x669cb99) (.leaf 0x12a94a547a7))) (.fork (.fork
      (.leaf 0x1abd1ff47e9) (.leaf 0x1d3e74a9d204a2915e295c9df)) (.fork (.leaf 0x21f54185057)
      (.leaf 0x1f9a4a8505e414d0483f64dfb33609fe1e98109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61ed877) (.leaf 0xfe22ed8b8f27d079c)) (.leaf 0x3670c702d108ec1f000b7)) (.fork
      (.leaf 0x12473aeceab) (.leaf 0x4f592a545b90533f38ea237e8ba2))) (.fork (.fork
      (.leaf 0x13b3294ca03) (.leaf 0x4a9929f4a592924a407a0)) (.fork (.leaf 0x176d4fad385)
      (.leaf 0x4a54bad27d49eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x103e40f103a40e1036)
      (.leaf
      (words [0x2129d0a6a28208bf, 0x8eb93a8cdfb2ca4b, 0xb78ed43b28ec03ae, 0xb4efd1754124f0f3,
      0x62258714f053993e, 0x3de7561e974e5d21, 0x83]))) (.leaf 0x12a44a69290314c7a0)) (.fork
      (.leaf 0x1d4b338ccb1) (.leaf 0xbb32248888))) (.fork (.fork (.leaf 0xc4727bc9c7)
      (.leaf 0x539cb3e24cc805)) (.fork (.leaf 0x15e3497d24b) (.leaf 0x12952e8ca7528249ea)))) (.fork
      (.fork (.fork (.leaf 0x6fbc0eb) (.leaf 0x8311f987e41e743784cd8)) (.fork (.leaf 0x117f4144fcf)
      (.leaf 0x11913360b8f27a87a6))) (.fork (.fork (.leaf 0x118d2ec4b1b)
      (.leaf 0x13c33798de0338ca7422f8107)) (.fork (.leaf 0x18815d4d711)
      (.leaf 0x187e61e9870498925c44d8ba32e64b5b2cd47d6))))))

/-- A part of `db6_8`. -/
def db6_8_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4927) (.leaf
      (words [0xb52d68b2b29ac9ef, 0xd0453f30f382ed8b, 0x63d16944b1123414, 0xe4de92bf4a7d2584,
      0x73e58b161c4e1137, 0x2588461f98745d49, 0x83]))) (.leaf 0x3f90eb82cd07ad)) (.fork
      (.leaf 0x17412e24b4d) (.leaf 0x29e8a662970a56292ca3828d09f827b89da))) (.fork (.fork
      (.leaf 0x138b1f4c7ab) (.leaf 0xfe43f68fd022f88bc)) (.fork (.leaf 0x186740bd005)
      (.leaf 0x464516e37b0a08)))) (.fork (.fork (.fork (.fork (.leaf 0x5455513)
      (.leaf 0x5d7962a578d053410cfee31ccb8f29d09ea)) (.leaf 0x6b99ad26b2172657e94ce49d914a3bc80df))
      (.fork (.leaf 0x8334dfb) (.leaf 0x626188e4e3926244d8c87))) (.fork (.fork (.leaf 0x49249fb)
      (.leaf 0x7e553db4f1d04c3f7cf2c3350cd222fc823)) (.fork (.leaf 0x15e34e2537d) (.leaf
      (words [0x227ac7a71e8079c, 0xcb1f29a0a662984a, 0x144bb42e70b982ca, 0xa3f6ceba3a94cd83,
      0x29548f9189459903, 0x14e64f95])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf123c40f0e3c30f0a) (.leaf 0x4ad52ab37eccd9)) (.leaf 0xa582938a4428e89bd)) (.fork
      (.leaf 0x588cc73) (.leaf 0x13c245ad1682e88b992cd4b1f28247ad))) (.fork (.fork
      (.leaf 0x161524c48eb) (.leaf 0x118445f51723a88df03784cd43348bb72c7c9f5)) (.fork
      (.leaf 0x20c1461517b) (.leaf
      (words [0xac1e6410703a4099, 0x4a6329589f527ac7, 0x8dd17536f0b352ca, 0xc66c19a64a752844,
      0xae66b71ad66b49ac, 0x1bfe6fe1]))))) (.fork (.fork (.fork (.fork (.leaf 0x14dd)
      (.leaf 0xa05)) (.leaf 0x4f213be316c7ac)) (.fork (.leaf 0x1d433cdcf03)
      (.leaf 0x1f9779a1e644fa12b04ab9297462117e37e8cd82c78a0927fc7b0))) (.fork (.fork
      (.leaf 0xec52d14b07) (.leaf 0x7021adc66c13c64ef92a845b8f2437e8de62e389ee1e80796)) (.fork
      (.leaf 0x1e6d58d5613) (.leaf 0x1f8b79ad3e045a9166413503e40f0fd13cb8eaf3a5ccd82e4c9e6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb4ba7) (.leaf
      (words [0xf127a89e81e74107, 0xa7429b4a6127fc9, 0x1f8c7c2e8cb502cf, 0xa3b78ec437c4cdf3,
      0x444108fee3f94fc, 0xf937a418504d4119, 0x4f5d3c74e393844d, 0x16544951053d53eb,
      0x173e58b161c58495, 0x20be795576e5d2]))) (.leaf 0x4df925244988f9)) (.fork
      (.leaf 0x1e712ec4b89) (.leaf 0x129645ecf233c4cea23a70de622b87ac))) (.fork (.fork
      (.leaf 0x3abc8b3) (.leaf 0x61e974e58894f63b78ed43b28ec02eb4b8f27fc9f5)) (.fork
      (.leaf 0x162345cd125) (.leaf 0x188c24007d4)))) (.fork (.fork (.fork (.fork (.leaf 0x7e5df91)
      (.leaf 0x1001)) (.leaf 0x4e393844de93703f88eb62cc87ad)) (.fork (.leaf 0x13c13c44eb9)
      (.leaf 0x12aa4a5916a37a8de61eb07a6))) (.fork (.fork (.leaf 0x58b4a77) (.leaf
      (words [0xe627809dc27687a6, 0x8b342cacb1f28149, 0xec8bac2e78b942d6, 0xb4614ed43348c2a2,
      0x62258614f653b13d, 0x79a574e5d11]))) (.fork (.leaf 0x1f994f6d3c5) (.leaf 0xfce2e64b1f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1192464118e463118a)
      (.leaf 0x14e64e40df129d0a6c29a8a0927a80b6)) (.leaf 0x8311f9879b0cd9)) (.fork
      (.leaf 0x113f36ecd75) (.leaf 0xa0927fc9f5))) (.fork (.fork (.leaf 0xf0f297c9dd)
      (.leaf 0x174f54492bb4a7d252418504537a8a6927a4107)) (.fork (.leaf 0x18754a7d25f) (.leaf
      (words [0x5a27d49ea1ec47a4, 0x4f0f3b18ead3218b, 0x96118540ed0023f4, 0x84a7928a4a012764,
      0x3eb4e3938a4af12a, 0x3176058696185851, 0x79b589062]))))) (.fork (.fork (.fork
      (.leaf 0x2d447cf) (.leaf 0x3b08ec03af8eba)) (.fork (.leaf 0x13773fccfdf)
      (.leaf 0x79d129445a916640f0a61))) (.fork (.fork (.leaf 0x13732cf4b33) (.leaf
      (words [0xa32cc8a6a22d47a6, 0xdeb379ccd82eb4b, 0xa4917045b8f2437d, 0xc7e813c34a992964,
      0x20c]))) (.fork (.leaf 0x20c95da5755) (.leaf
      (words [0x7529789e61e8c798, 0x4dea3784ce32ccca, 0x124fe43f70f133ae, 0xa4589064417904d4,
      0x2a44a49290463d17, 0xad3e54f793cc4ad1, 0x7e65e7679])))))))

/-- A part of `db6_8`. -/
def db6_8_20 : Bank ℕ :=
  .fork db6_8_18 db6_8_19

/-- A part of `db6_8`. -/
def db6_8_21 : Bank ℕ :=
  .fork db6_8_17 db6_8_20

/-- A part of `db6_8`. -/
def db6_8_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e9c7a3)
      (.leaf 0x1d4467199c0379cbb62eccb3229d4a38251482c)) (.leaf 0x20c36245885)) (.fork
      (.leaf 0x13df2eb4b33) (.leaf 0x1f927e412a1459cf193c4cead379cce227f87a6))) (.fork (.fork
      (.leaf 0x3f747ab) (.leaf 0x79d9e7479c9e70)) (.fork (.leaf 0x14eb40ecfeb)
      (.leaf 0x119145a4de12e9c9f5)))) (.fork (.fork (.fork (.fork (.leaf 0x4ac52af)
      (.leaf 0x1f9e7e513d44f113c24f013bc4aa9173414cde02e48a7729a07a6))
      (.leaf 0x15125420d9123887b6)) (.fork (.leaf 0x14f537b4d93) (.leaf 0x11753798b2927d49ea)))
      (.fork (.fork (.leaf 0x40149eb) (.leaf 0x40310023fe0fee27a89e8)) (.fork (.leaf 0x1e6d4ab5293)
      (.leaf
      (words [0x5a2d40a611e980b7, 0x8ead3a94bb72e3cb, 0xc3ceca3b10ec03ae, 0xa4dc116744711123,
      0x162c540137])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x338cce1)
      (.leaf 0x79d57585d497484e1137e3b50b992d44b2129849ff)) (.leaf 0x13ea4af91923388959)) (.fork
      (.leaf 0xec931c4c35) (.leaf 0x4a8529545e4b8e27ac7a3))) (.fork (.fork (.leaf 0x104b251c8bf)
      (.leaf 0x164258f16383670c702d100b7)) (.fork (.leaf 0x187345ad139)
      (.leaf 0x15084dc124444607bb)))) (.fork (.fork (.fork (.fork (.leaf 0x3ffc0c3)
      (.leaf 0x4e393884e1137a4dc0de62cd0a6227d479c)) (.leaf 0x79d1e6a3784dda3740dc636f0a60)) (.fork
      (.leaf 0x14fd3c8cebb) (.leaf 0x1e74462516937989f5))) (.fork (.fork (.leaf 0x61d4a6d)
      (.leaf 0x1e7479a8de63790a60)) (.fork (.leaf 0x187953d54b9) (.leaf
      (words [0x3c2caca6b298c9eb, 0xbad2e8cb992d18b, 0xdf913644b1126378, 0x539938e4e213844,
      0xe5561f973e58714f, 0x79b5]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2934a4b) (.leaf
      (words [0x6128209ef27a879d, 0x4b1d29b0a6a29a4a, 0x38cbb52eb4b9d2ca, 0xc40e4fdf37b8dea3,
      0x18f45d116e411503, 0x894f24f5d2aa4a91, 0x61e97525d3962c58, 0xa37e65e55621187e, 0x1f])))
      (.leaf 0x10423c58dea2e4880f)) (.fork (.leaf 0x187f2e8cb59) (.leaf 0x3f58fcc3584c3d30cc8bf)))
      (.fork (.fork (.leaf 0x175f208c7c9) (.leaf 0x4f2516e37a8099)) (.fork (.leaf 0x1fa1417d045)
      (.leaf 0x12ab4a8129e459cdfa37c0bad2d40b3428248bf1ec07a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d8d75f) (.leaf 0xba2)) (.leaf 0xc2a2bd09c8)) (.fork (.leaf 0x117d3c94ea3)
      (.leaf 0x4ef92944a4903c40e90383f8cf102e20a61))) (.fork (.fork (.leaf 0x4dfca05)
      (.leaf 0xdf837b8de42ec8ba826f8892)) (.fork (.leaf 0x17534f5537f) (.leaf
      (words [0x982c7ca6127ac7a7, 0x4c512ed8bb42e70b, 0x62503c3cb4f0f37c, 0x37e51e554f952954,
      0x21f783220c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fe4ff3) (.leaf
      (words [0x7429a8a0827d08bf, 0x8eb93a8cdf12ca4a, 0xb78ed43b28ec03ae, 0x44a492903f58f0f3,
      0x61c53993bf4ef138, 0x617525d2162c5899, 0x79d58845d]))) (.leaf 0xf263c70f1230d48b4)) (.fork
      (.leaf 0x61ecc89) (.leaf 0x48dd10d440cc49))) (.fork (.fork (.leaf 0xb1127949bd)
      (.leaf 0x58cd3db4df0a09)) (.fork (.leaf 0x14f74a7d245) (.leaf 0x1e744a54fe32eb4b2929a89eb))))
      (.fork (.fork (.fork (.leaf 0x1999) (.leaf 0x2e60a6b)) (.fork (.leaf 0x116340ecfd1)
      (.leaf 0x4f291913360ba22e64a6a27fc8bf))) (.fork (.fork (.leaf 0x116b2e3cb21)
      (.leaf 0xdf73798de0)) (.fork (.leaf 0x20cd590562d)
      (.leaf 0x187e58d96264f853d14615124448911c4134fe529d49eb1f107b1))))))

/-- A part of `db6_8`. -/
def db6_8_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e88f823d88f4)
      (.leaf 0x13c02ed8ba32e3cb2b2c80a7429b0a09)) (.leaf 0x3f30ea035d0c482c7079d)) (.fork
      (.leaf 0x163b2edcb47) (.leaf 0x7521d424fad3b64ec106140bcfdf))) (.fork (.fork
      (.leaf 0x129d20447a3) (.leaf 0x20c47e61e6b)) (.fork (.leaf 0x174f411d003)
      (.leaf 0x4ad5297459ccd9)))) (.fork (.fork (.fork (.fork (.leaf 0x14da53614d653514d2)
      (.leaf 0x2e3ca7427d09ea)) (.leaf 0xba62e48b882d30b422ce0b242c68b06)) (.fork
      (.leaf 0x1f8937d4deb) (.leaf 0x14b936bc0b9))) (.fork (.fork (.leaf 0x116d29ac9f5)
      (.leaf 0x79554f253b529d4a5524048f8a6b)) (.fork (.leaf 0x14f34f1d36d) (.leaf
      (words [0x3322d48051ea87a7, 0x4a0428089eb27789, 0xcc8b2629a0a66298, 0xc2e60b962e28b882,
      0xc522ed8bb42e78b9, 0xc8df13618d733360, 0x419904c3f6ceb43a, 0x844de92a54a55189,
      0x161c4fa93e44f1d3, 0x20cf79dde6c5d2])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xecc3b28ec83b18ec4) (.leaf 0x58754f1)) (.leaf 0x188a5d796325418a7b)) (.fork
      (.leaf 0x53dcc6b) (.leaf 0x12a74a687a0))) (.fork (.fork (.leaf 0x4f1493b)
      (.leaf 0x13c3379cce228207b0)) (.fork (.leaf 0x1f974625173)
      (.leaf 0xdfa37c0d7f2ca4a4303a809b)))) (.fork (.fork (.fork (.fork (.leaf 0x4e840e1)
      (.leaf 0x27fc7a6)) (.leaf 0x409901c4048b11)) (.fork (.leaf 0x18773c5cedb)
      (.leaf 0x188137d4a75))) (.fork (.fork (.leaf 0xda52d34afd)
      (.leaf 0x79c52ae461503e40f0de13584cde30a8b8b2c94a0828188b51eb47a0)) (.fork
      (.leaf 0x188158a55e3) (.leaf 0x621187a2e3cb5b24088fe1f587d2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d74b5b) (.leaf 0x1e75584d512)) (.leaf 0x4db12404450d9031908e7))
      (.fork (.leaf 0x74bcba3) (.leaf
      (words [0x6927808f8041c0c1, 0x8ba32e64b352ca4a, 0x118f1c3abcea5369, 0x744b112644611124,
      0x2a54a7918545b116, 0xe150c53b13ca4ad5, 0x61fd7585d1173e58, 0x830df977e2de6d])))) (.fork
      (.fork (.leaf 0x31d48ef) (.leaf 0x1fa0462517337b49f5)) (.fork (.leaf 0x150d461d119)
      (.leaf 0x1e5f7954a5d)))) (.fork (.fork (.fork (.fork (.leaf 0x1d4a7521d467511d42)
      (.leaf 0x831587e589961c58493db4e393884018fe53218c681ec07a6)) (.leaf 0xdfa37c0ddc37200ea))
      (.fork (.leaf 0x137d3b34eb9) (.leaf 0x4a5917e45d0de62e3cb342ca8a63))) (.fork (.fork
      (.leaf 0x584ca5d) (.leaf
      (words [0xab2d68b3c2cac9db, 0x8f2d3c5ced23580b, 0x8613de4ac9122416, 0x97e598755d796225,
      0x8309f9]))) (.fork (.leaf 0x1e554f253bf)
      (.leaf 0x830df977e2589161f987c61e98784f5d3c74e39388))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45cd16f) (.leaf 0x53993be4e40df12e60b2a29d0a6c27a80b7))
      (.leaf 0x6b69ad06b18c9d24507e8)) (.fork (.leaf 0xfe93644d69) (.leaf 0xb342cc8b25))) (.fork
      (.fork (.leaf 0x3b3c9dd) (.leaf
      (words [0xee20bc8051e90797, 0xca5f27e49e424c48, 0xe24b2a2ca0b1f29a, 0x43780d6b3144bb62,
      0x433ce0f193c4cde, 0xc92bb464117d45c5, 0x5d4962c589961853, 0xbe7e49e6d7955874, 0x83260])))
      (.fork (.leaf 0x17534a9525b)
      (.leaf 0x188c61e987861d13c74e393884a8526244e11363ae4c862d70b5624088bf)))) (.fork (.fork
      (.fork (.leaf 0xa8520b475b) (.leaf 0x101036e0c8c)) (.fork (.leaf 0x12a9414cfd9)
      (.leaf 0x4f593c04a5519137d8df437c0b3329b49fe))) (.fork (.fork (.leaf 0x12a52e74b25)
      (.leaf 0x187a498900a2edcba32d6cb35)) (.fork (.leaf 0x1fa35db5749)
      (.leaf 0x4f30bb62e38a7527d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_24 : Bank ℕ :=
  .fork db6_8_22 db6_8_23

/-- A part of `db6_8`. -/
def db6_8_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc87f0) (.leaf 0x2ed8b3229d4a6d))
      (.leaf 0x21f5750dd3d)) (.fork (.leaf 0x15152ed4b3d) (.leaf 0x74dd867413502f29d49e9))) (.fork
      (.fork (.leaf 0x112f1f3c79d) (.leaf 0x12962e8cb992cac7a6)) (.fork (.leaf 0x161d4114ff9)
      (.leaf 0x20cc4aa11914140a7629d49f5)))) (.fork (.fork (.fork (.fork (.leaf 0x4f053bd)
      (.leaf 0x17525cf93844ac529f4a4d25745a4c8631c879c02d8098)) (.leaf 0x79d9e6c3784a62)) (.fork
      (.leaf 0x174d37b4da7) (.leaf 0x13cd4a7129a37b0dea))) (.fork (.fork (.leaf 0x444c9f5)
      (.leaf 0x461917d2c7ca61)) (.fork (.leaf 0x1fa14afd29f)
      (.leaf 0x4f952b83f30f2d3a80cd22eb0b2e2c70a021ea87a01e5c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37c4deb) (.leaf 0x833dfa1621187e5db962c58a962658495e35458c73))
      (.leaf 0x44d112a448111635d09ef)) (.fork (.leaf 0x1237316cc51) (.leaf 0xb292c7c7a3))) (.fork
      (.fork (.leaf 0x498c903) (.leaf 0x545950c23987ba)) (.fork (.leaf 0x1d45463515b)
      (.leaf 0x4f412a04a58df03798b992c84a62)))) (.fork (.fork (.fork (.fork (.leaf 0x124b02dc099)
      (.leaf 0x58f9626401cf353c84c7531c0c672d1c7c21ee07ae1e9079a)) (.leaf 0x136c4900d9031908e3))
      (.fork (.leaf 0x16373cbcecb) (.leaf 0x4ac129d37acb982e58b2e2c709f927c07aa1e88798))) (.fork
      (.fork (.leaf 0x1d432a1ca59) (.leaf 0x12b54a5cde62eb4b8e298c7b0)) (.fork
      (.leaf 0x1e75545d4ed) (.leaf 0x7e813d04f090462e8cb992ca8b2029ac7aa)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c80b1e2c70b1a) (.leaf 0x13e54f4519337e8bb629dc7a6))
      (.leaf 0x2cc0b262c70afe2bd0891)) (.fork (.leaf 0x6b84ba7) (.leaf
      (words [0xbf20647b61e8c75d, 0xcb3c2ca4b2129d49, 0xed43a88cd92ea, 0x9461917245a11184,
      0xc561f9763497918, 0x2])))) (.fork (.fork (.leaf 0x1f952094811)
      (.leaf 0x12a74a7928a4a0127649892584938fd827e07a0)) (.fork (.leaf 0x12b14615103)
      (.leaf 0x61e974e58894f64f292954118dfa2e64b2b28249eb1e88109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6619984) (.leaf 0x8335fa37e2587e61e987861d16425899516))
      (.leaf 0x3730ca0292091c1fc00eb)) (.fork (.leaf 0x12933c2ceaf) (.leaf 0x21f7221c750))) (.fork
      (.fork (.leaf 0x13d529d4a09) (.leaf
      (words [0xe024087d61e8c798, 0xca7629989f927989, 0x348b942cd0b242c7, 0x837ecdf037b8cdf3,
      0xf1c3c50f0e3aacea, 0xd8ff03fb0fe53f64, 0x440d05341210463f, 0x97490123e48dd16e,
      0x92bc4ad52a54a692, 0x3d94ec53993eb4af, 0x4588961858494f85, 0xf9261f187a61c162, 0x7e89])))
      (.fork (.leaf 0x18854f5d38f) (.leaf 0x129537c09eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x105c41690584159054) (.leaf 0xff23b18d9a31b8b421f587cc1f107c21ee07ae1e9079a))
      (.leaf 0x53f14f253a0c6923807b4)) (.fork (.leaf 0x7e84ce1) (.leaf 0x104d2e8ca75295c9e9)))
      (.fork (.fork (.leaf 0x3794a63) (.leaf 0x7e81d2a6ff9ad261e974e58893d045d104637c07b1)) (.fork
      (.leaf 0x16274aad24b) (.leaf
      (words [0xb01eb47a01e70753, 0x89f024cc8bf221c7, 0xe8cb8a2e20a68297, 0x545d117037b0bb22,
      0x38e4e1137a4ab929, 0x162c54515004f5d, 0x79d1c1c6bc19c459, 0x20cd8309fa0]))))) (.fork (.fork
      (.fork (.leaf 0x7e6c107) (.leaf 0xd69357cc29)) (.fork (.leaf 0x12373f7cfd5)
      (.leaf 0x1c086b711913360a60))) (.fork (.fork (.leaf 0x12632d74b29)
      (.leaf 0x13d14ad52ab45eccd9)) (.fork (.leaf 0x1e6d5d7d73f) (.leaf 0x13cc2ed8ba32cc89eb))))))

/-- A part of `db6_8`. -/
def db6_8_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x277c9dd) (.leaf 0x61d5749))
      (.leaf 0xff83b30c742d207c1)) (.fork (.leaf 0x17592e8cb51) (.leaf 0x4404c51))) (.fork (.fork
      (.leaf 0x14c91f9c7b7) (.leaf 0x24008f623b08e2)) (.fork (.leaf 0x18814135007)
      (.leaf 0x11912d1ca09)))) (.fork (.fork (.fork (.fork (.leaf 0x163858d963458c9630)
      (.leaf 0x17482e3ca7427a80c3)) (.leaf 0x12bc4aa129e4a2928049d9262496124e3f60099)) (.fork
      (.leaf 0x11133b0cea3) (.leaf 0x542137531f4bac))) (.fork (.fork (.leaf 0x126728e49ff)
      (.leaf 0x20c34ad119137e8cde2eb4b3429dc9f5)) (.fork (.leaf 0x16274f4537d)
      (.leaf 0x129545989eb22f879c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c9cf21)
      (.leaf 0x17444e1d25844b10023b50eb931f0b511eb87a41e680b7)) (.leaf 0x1860615984c6108b5b))
      (.fork (.leaf 0x1643338cc75) (.leaf 0xde42edcbad2e3ca74))) (.fork (.fork
      (.leaf 0x187724ec8ff) (.leaf 0x4f8129c4a6917e37e8bb729dc7a7)) (.fork (.leaf 0x138b497d237)
      (.leaf 0x4aa92952cd0b29)))) (.fork (.fork (.fork (.fork (.leaf 0x589c0b7) (.leaf 0x116a))
      (.leaf 0x1f9e79c8cdf256882e)) (.fork (.leaf 0x1f893c84f17)
      (.leaf 0x4ad12a0464516e37eccd82e64b342ccc79d))) (.fork (.fork (.leaf 0x11132cf4b21)
      (.leaf 0x83220be37dcdec3788b942e28a7029a0a5e2040107)) (.fork (.leaf 0x1f9558e561d)
      (.leaf 0x187c61e987445c4c822d6cb1f23f880f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3170c5a) (.leaf
      (words [0x2129d0a6127fc79d, 0xdf131e0c652cf0b, 0x1350043f94f353b5, 0x74e393844df90604,
      0x51053ad3eb4f5d3c, 0x3974859096135459, 0x1e75795587a5d]))) (.leaf 0x4eb12804550dd0329091d))
      (.fork (.leaf 0x20c32eb4ba1) (.leaf 0xa712248888))) (.fork (.fork (.leaf 0xf1724ec8af)
      (.leaf 0x61e974e58894f63b78ed43b28ec02eb4b8f2cac9f5)) (.fork (.leaf 0x1643464d125)
      (.leaf 0x3194c29)))) (.fork (.fork (.fork (.fork (.leaf 0x830e0c1) (.leaf 0x1e6b))
      (.leaf 0x49690023b58c7e2d487cb1eb879a)) (.fork (.leaf 0x13d53c9ceb7) (.leaf 0xdaf))) (.fork
      (.fork (.leaf 0x5cfca5f) (.leaf 0x21f57e25e5537ecb9f2e28b8829d8a7029788ae)) (.fork
      (.leaf 0x20c34f853d5) (.leaf 0x150053b12444460c682e64b3d2cd48e4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x496d255) (.leaf
      (words [0xaa1e9c7a21e800b7, 0xca7428248e61ee87, 0xafceaf3a8cb3c2cc, 0xe3f94fce3b28ec43,
      0x15e455114a419105, 0x19243464917c45c9, 0x5459512544139149]))) (.leaf 0x3378cd430a49c8))
      (.fork (.leaf 0x12713724d7f) (.leaf 0x12af27e87a2))) (.fork (.fork (.leaf 0xf352a149db)
      (.leaf 0x79dd87e461917d45d0f263c90f103c28dfa2ed8ba229a8a6127a88b422c879c)) (.fork
      (.leaf 0x18854aa5263) (.leaf 0x162658896184f4517d3b28bad2d1cb332cac0b9)))) (.fork (.fork
      (.fork (.leaf 0x3a9479b) (.leaf 0x44e113644d1132)) (.fork (.leaf 0x13cb411cfe3)
      (.leaf 0x11912e888be))) (.fork (.fork (.leaf 0x4e74b31)
      (.leaf 0x4f953b84ed93a44e8927a463d14b3cdceb737e8bb52c7495924308931e58108)) (.fork
      (.leaf 0x1e756265873) (.leaf 0x13cc2ed89eb))))))

/-- A part of `db6_8`. -/
def db6_8_27 : Bank ℕ :=
  .fork db6_8_25 db6_8_26

/-- A part of `db6_8`. -/
def db6_8_28 : Bank ℕ :=
  .fork db6_8_24 db6_8_27

/-- A part of `db6_8`. -/
def db6_8_29 : Bank ℕ :=
  .fork db6_8_21 db6_8_28

/-- A part of `db6_8`. -/
def db6_8_30 : Bank ℕ :=
  .fork db6_8_14 db6_8_29

/-- A part of `db6_8`. -/
def db6_8_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x13cc379cbb629d49f5))
      (.leaf 0x1f976245875)) (.fork (.leaf 0x4edcb35)
      (.leaf 0x45f916e459cdfa37c0b2a2c84a6228249e122fc79d))) (.fork (.fork (.leaf 0x3b047bb)
      (.leaf 0x4f593d44f413ce)) (.fork (.leaf 0x13d74144fe3) (.leaf 0x13c84f1917945a8dec37a879c))))
      (.fork (.fork (.fork (.fork (.leaf 0x4a55291) (.leaf
      (words [0xaa1e9c7a21e800b7, 0x4a0223988bf1ee87, 0xcf0b332c84a74298, 0xf3abcea33218b502,
      0xfe53b78eca3b10eb, 0xd17c45c90644178, 0x4e2d3844df924649, 0x1654495104e4138e,
      0x833d89461e95]))) (.leaf 0x10624160d6b27988ba)) (.fork (.leaf 0x13bd3784d87) (.leaf
      (words [0x527d48911ec4107, 0x4b352ca4a75298ca, 0xc84df031a0ba32e6, 0xa41190003fd8fec3,
      0x74e5d2162258713c, 0x20cf830df9779b5])))) (.fork (.fork (.leaf 0xfe528249eb)
      (.leaf 0x11183b00bad2e64b8f2cf4b2b)) (.fork (.leaf 0x19a54a7526b)
      (.leaf 0x79dd62c4de91674470f0f3b28ec43a94b8f2d1cb2b29840b7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31fcc7d) (.leaf 0x1622586124e3b28bab2d1cb21)) (.leaf 0x13c64a6916e37a893b))
      (.fork (.leaf 0xd7d3144c29) (.leaf 0x45ecf213a84a7629d09f127809de))) (.fork (.fork
      (.leaf 0x3f648bf) (.leaf 0x1e6a4fad3c13784b33)) (.fork (.leaf 0x174f45cd12f)
      (.leaf 0xfea3af8c662ce87b5)))) (.fork (.fork (.fork (.fork (.leaf 0x3b140b9)
      (.leaf 0x117e459cde02e607a7)) (.leaf 0x4e4100c3b80c882d707d91e9079a)) (.fork
      (.leaf 0x14a53b14ebb) (.leaf 0x13df3364bb72ca89f4))) (.fork (.fork (.leaf 0x5d4ca73)
      (.leaf 0x12a6414cdfb2c7ca6a)) (.fork (.leaf 0x15db52bd4a5)
      (.leaf 0x830df975d4974f5430ba32e64b462cf0a75)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27ec9f9) (.leaf 0x37e8bb62ca0a74)) (.leaf 0x100a3b78c862d687d3)) (.fork
      (.leaf 0x6124b5b) (.leaf
      (words [0x7629a8a622784798, 0x4de32e3cb2e2c7ca, 0xf50f1637e8df637d, 0x4a5929448dd03c3,
      0x3cc4f213c24ef12a, 0x1])))) (.fork (.fork (.leaf 0x161320147c5)
      (.leaf 0x12a145c116e37b0dea)) (.fork (.leaf 0x1bff4125029)
      (.leaf 0x129545f8f1c379cb2127ac79c)))) (.fork (.fork (.fork (.fork (.leaf 0x590d63f)
      (.leaf 0xdec29d0a08)) (.leaf 0x189a621987c61a185e6151390499100c)) (.fork
      (.leaf 0x11673c4ce9d) (.leaf 0x129c45bcdec))) (.fork (.fork (.leaf 0x129d29a49fb)
      (.leaf 0x117b45ccf263c90f123c40f0a3a90df5378c8b4)) (.fork (.leaf 0x170f4e4537f) (.leaf
      (words [0xeb24cc8e31ee87a7, 0xb9c2e60b1f29849, 0xafcdf13144bb62ed, 0x5462503c40e8f0f3,
      0x5124f953c74a9529, 0x21f7833df947955])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f3cfcd) (.leaf 0x1e75622d73f58f15095398a61)) (.leaf 0x29c8a6829789c9222075c))
      (.fork (.leaf 0x5d3cc7d) (.leaf 0x4f412a04a58df03798b992e3cb21))) (.fork (.fork
      (.leaf 0x1e5324ec931)
      (.leaf 0x83093db4af92b04aad19045f50533aa8ea837dcce03348b342c7c9fe27f07a6)) (.fork
      (.leaf 0x13db4abd237) (.leaf 0x4a54dfa2cd0b29)))) (.fork (.fork (.fork (.fork
      (.leaf 0x174904240c1) (.leaf 0x4f793d0)) (.leaf 0x6230db124007d4)) (.fork
      (.leaf 0x20c53cc4f27) (.leaf
      (words [0xff1eb47a61e90099, 0x8de62eb4ba32c789, 0xac117045b916a37e, 0xe4e1137a4dc12bc4,
      0x79d13e84f2938])))) (.fork (.fork (.leaf 0x44ecb1d) (.leaf 0x12911e88109)) (.fork
      (.leaf 0x1fa358f561d) (.leaf 0x4a9129f1e887a0))))))

/-- A part of `db6_8`. -/
def db6_8_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2248890) (.leaf 0x104d2ed8b8e2cc8a75))
      (.leaf 0x22e08ae2240751)) (.fork (.leaf 0x16152e24b43)
      (.leaf 0x1d4a7521d3474a92bb4a5528b4184dd8375892a))) (.fork (.fork (.leaf 0x118d20b4797)
      (.leaf 0x4aa929645b916a37a8de61eb07a6)) (.fork (.leaf 0x163f4184ff1)
      (.leaf 0x13c24a592944644fcf3798a09)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13d64f513d24f413ce) (.leaf 0xdfa2ca8a74)) (.leaf 0x7e71f9237b4a6624e880e)) (.fork
      (.leaf 0x187f37d4db1) (.leaf 0x830d6274aad25e48dcfde3ac8cd331e0c6e3190b2e27fc9c91ec4099)))
      (.fork (.fork (.leaf 0x113b28dc9f5) (.leaf
      (words [0x233c64f1329ac9e1, 0x504340ecfee3fb0f, 0x4014f053b14e6416, 0x37e25e6d79555045,
      0x20c]))) (.fork (.leaf 0x20c34acd2ab) (.leaf 0x4a5516637c09eb22f879c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xea43a88ea03a78e9c) (.leaf 0x37e8a74298479d))
      (.leaf 0x13884df93744da8a07)) (.fork (.leaf 0x138b320cc5b)
      (.leaf 0x188461e938e498900a2edcb5b))) (.fork (.fork (.leaf 0x4ab494f)
      (.leaf 0x150a53d94ec3b00b3d28209f4222479c)) (.fork (.leaf 0x1e654625169)
      (.leaf 0x12953780b28)))) (.fork (.fork (.fork (.fork (.leaf 0x1271037c09b)
      (.leaf 0x187f4f453864e1137e4de904d3f94a06)) (.leaf 0x4ae918e3378959)) (.fork
      (.leaf 0x17493c5ced5) (.leaf 0x1fa0464917e45a8deb2e6079c))) (.fork (.fork
      (.leaf 0xc492c74af5) (.leaf 0x48dd1853378c5b2c709fb27c0798)) (.fork (.leaf 0x1fa354554f1)
      (.leaf 0x161d4a7d24e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cd0b322cc0b2e)
      (.leaf 0x20cd5405061414503b3f78fd43f28cdf29848bf)) (.leaf 0x3ae0eae3a908b1)) (.fork
      (.leaf 0x6fe4b95) (.leaf 0x12bd4a5518f379ccdc))) (.fork (.fork (.leaf 0xa73251c889)
      (.leaf 0x461917245a112c44891183a88b1f)) (.fork (.leaf 0x14eb45a5113)
      (.leaf 0x13d44f2929537e8de02e3cb282c80a6227847a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6b55ad1) (.leaf 0x20cd831576e5d8175e589d5134fad38e4e212b9)) (.leaf 0xdfa2e88a76))
      (.fork (.leaf 0x129d3c54eaf) (.leaf 0x187a4e3900a2ed4ba32d6cb2b))) (.fork (.fork
      (.leaf 0x539ca63) (.leaf
      (words [0xdc26fc7a61d4c099, 0xcb1f29d8a6b27809, 0x788cdf3364c292e2, 0xc3f64ebb3aacdfb3,
      0x2524118ff63fc0fe, 0x1f994ad529f4a5d, 0x83]))) (.fork (.leaf 0x19b94f75397)
      (.leaf 0x1295))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x112e44b112a44a1126)
      (.leaf 0x59016224e413864dc924e3fd8fe531c8b472c84a0828188ee22d40b9))
      (.leaf 0x5d6174e5d10c7b23e07cc)) (.fork (.leaf 0xe9735acd61)
      (.leaf 0x3f30eb73aa8ea83a80afd28109fb271c9be22bc7a41e6875d))) (.fork (.fork
      (.leaf 0xead27f49e1) (.leaf
      (words [0x3123e08af20bc7b0, 0xa6b297c9e927849, 0xe88ba02e24b2a2ca, 0x83c64f133780bb62,
      0x2a5464105940ecf3, 0xd175858654f24aed, 0x20c979dde5561]))) (.fork (.leaf 0x16414afd24f)
      (.leaf 0x4a54ba32d68b502cf09f527a80b7)))) (.fork (.fork (.fork (.leaf 0x9512094753)
      (.leaf 0x198f1fa40df)) (.fork (.leaf 0x12714074fd9) (.leaf 0x4644cd82e8cb34))) (.fork (.fork
      (.leaf 0x49dcb2b) (.leaf 0x7e593c34a8129e4a5117e37ecde62edcb3222d47ad1e8079c)) (.fork
      (.leaf 0x1e775db5745) (.leaf 0x4f30bb62cd4b3227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_33 : Bank ℕ :=
  .fork db6_8_31 db6_8_32

/-- A part of `db6_8`. -/
def db6_8_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f107c21f007be)
      (.leaf 0x37c0bb62c84a7629b09ff)) (.leaf 0x1be7663d985)) (.fork (.leaf 0x5394b3d)
      (.leaf 0x79ddc127021ae66b719ba66c13c12cacb1f29b4a5627a49e1))) (.fork (.fork (.leaf 0x3fec7c9)
      (.leaf 0x1239314cc47)) (.fork (.leaf 0x1503414cfef)
      (.leaf 0x1e74464517f45c116e45b0deb338079c)))) (.fork (.fork (.fork (.fork (.leaf 0x4afd2bd)
      (.leaf 0x37e8b2a29d0a08)) (.leaf 0x17685d78da723d07c8)) (.fork (.leaf 0x161d37c4d9b)
      (.leaf 0x37e8b2929d8a7528089f5))) (.fork (.fork (.leaf 0x1033295c9eb)
      (.leaf 0x12a64a912951e887a0)) (.fork (.leaf 0x1e754af5297) (.leaf 0x4a54cd827a87a6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3674d9b) (.leaf 0x2ca4a74298479d))
      (.leaf 0x90423e88f02398889)) (.fork (.leaf 0xff131d4c3d)
      (.leaf 0x116a40290003fd8fec2edcba32e64b352ca4a6b))) (.fork (.fork (.leaf 0x44ec90b)
      (.leaf 0x9512224750)) (.fork (.leaf 0x188f4625137) (.leaf 0x45d51673780b982ca09eb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x44740b9) (.leaf 0x53d93d14e1137a4dc104d3c84b502d18b2b2820a06))
      (.leaf 0x4040db832307df)) (.fork (.leaf 0x15133cdcebf) (.leaf 0x4f90cdc3360bad27f87a6)))
      (.fork (.fork (.leaf 0x199d298ca39)
      (.leaf 0x4a9529d4a5ceac3a98dfb3798bad2e64b8e2ca0a6022d47b0)) (.fork (.leaf 0x1e5553dd4e7)
      (.leaf 0x1e554f412ae4a94df02ed8b992cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29b0a6a29a0a66) (.leaf
      (words [0xef27a88af1e74107, 0x4a6c29a8a6128209, 0xed4bad2e74b292c7, 0x53f7cdee37a8ce32,
      0x2a445d116e413104, 0x4962c4f5d2b94aa9, 0x795588461f97585d, 0x1f99])))
      (.leaf 0x10563ca8cd22e98823)) (.fork (.leaf 0x665cb89) (.leaf 0x3c94de02e78b9829d49eb)))
      (.fork (.fork (.leaf 0x19911ff47df) (.leaf 0x4f0516a3798de0)) (.fork (.leaf 0x20cd419d051)
      (.leaf 0x4f0129637c0dec3798de02ccc9eb22e88b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x187261c186e61b186a) (.leaf 0x2e60a0827d09ea)) (.leaf 0xd863168b2e28087aa)) (.fork
      (.leaf 0x12373accea9) (.leaf 0x7e25e5d7954819))) (.fork (.fork (.leaf 0x139f28fca03)
      (.leaf 0x4a9905337eccd92edcb1f2984891)) (.fork (.leaf 0x17654f85387)
      (.leaf 0x4a54ba327ac7a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4055013)
      (.leaf 0x4ef92bc4a8116a4598fd837c0b2929847ac)) (.leaf 0x117e45d116a312479c)) (.fork
      (.leaf 0x7484cb1) (.leaf 0xd7c3140b291e8009b))) (.fork (.fork (.leaf 0xbb32a1c9bf)
      (.leaf 0x833dfa17e2589b621187e61e18744f453cd4e39388)) (.fork (.leaf 0x15134afd23f)
      (.leaf 0x129545f4ba329d49ea)))) (.fork (.fork (.fork (.leaf 0x1ad104240e1)
      (.leaf 0x198765f47df)) (.fork (.leaf 0x11794134fcb)
      (.leaf 0x1e5f4f312a04a5117c45e11672e8cb8f1e74099))) (.fork (.fork (.leaf 0x117f2e8cb21)
      (.leaf 0x83313d145f8dfa3798b8e)) (.fork (.leaf 0x18755d25711) (.leaf 0x2ed8b3229d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90d) (.leaf 0x411cde02e889ea))
      (.leaf 0x3f88eb62cc87ab)) (.fork (.leaf 0x5cecb51)
      (.leaf 0x19c266e19a24e612a549b926c49a926644fcdbc3248c903144b1f2724798))) (.fork (.fork
      (.leaf 0x137b1f0c7b1) (.leaf 0x7e25e5d7954945)) (.fork (.leaf 0x17634175001)
      (.leaf 0x4644dec379cb3227d09f0)))) (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x187845bd04337a8c6829dca7427a8099)) (.leaf 0x5d917505d197325ca171e496912e3b580c3))
      (.fork (.leaf 0x830cdfb) (.leaf 0x31ccb481f100b7))) (.fork (.fork (.leaf 0x49149fd)
      (.leaf 0x83120c2461117a45e0dfb3350cd2)) (.fork (.leaf 0x15114f9536d)
      (.leaf 0x4a55189459904c3f6ccd82cc89eb22d479c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bccef1) (.leaf 0xdfa29d079d)) (.leaf 0x92a24809162430893)) (.fork (.leaf 0x586cc73)
      (.leaf 0x40f8de62e389e1))) (.fork (.fork (.leaf 0x14f524f48e3) (.leaf 0x27a89e0)) (.fork
      (.leaf 0x1fa34645173) (.leaf
      (words [0xbc22c87aa1e8c108, 0x4a70298c9f527ac8, 0x6f0cde2e70b942ca, 0x43aa0df737acde73,
      0x17945d516744e8fd, 0x993a24e612a44a41, 0x66c19a666813ac4e, 0xe06b71ad66b49acc,
      0x5c087009bfe6fe1a, 0x1f9779b]))))) (.fork (.fork (.fork (.fork (.leaf 0x53240e1)
      (.leaf 0xa08)) (.leaf 0x411103a30f48ba)) (.fork (.leaf 0x188d3cb4edd)
      (.leaf 0x7e5d2b04ab929f))) (.fork (.fork (.leaf 0xeb32cbcb07)
      (.leaf 0x4f593c94ef117e45e91703ad4de63624b342cc88b51e987a2)) (.fork (.leaf 0x1e5f58ad617)
      (.leaf 0x13d04a94df12ed8b1f29809eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e8cb9d) (.leaf
      (words [0xf227a87cc1ee079d, 0x4b2129d0a6d29849, 0xa80df12e8cb342ca, 0xb3f94fd43b78ec43,
      0x179418504d411903, 0x713e04f5d3c745f1, 0x79d57585d2162c58, 0x20be])))
      (.leaf 0x1384496112c31f08f5)) (.fork (.leaf 0x1e5f2e7cb8b)
      (.leaf 0x14f64dc12443fb0bb72e8cb3d))) (.fork (.fork (.leaf 0x3a748b5)
      (.leaf 0x187a49891363b78bad2e3cb5b)) (.fork (.leaf 0x161945a5125)
      (.leaf 0x10063b68c822d587d3)))) (.fork (.fork (.fork (.fork (.leaf 0x79dde73) (.leaf 0x9e7))
      (.leaf 0x3f40ea42c807d61f307c21ee0797)) (.fork (.leaf 0x13bf3c3ceb5) (.leaf
      (words [0x6327e87a61e84099, 0x4b8e2cd0b2a2ca4a, 0x93917e37eccd92e6, 0x84a8529e49892584,
      0x13e44f592a])))) (.fork (.fork (.leaf 0x589ca71) (.leaf
      (words [0xe01ea87a31e8009b, 0x8a6627f89fc27989, 0xe38b8c2cd0b1f29d, 0x43348c2a2ec8b992,
      0xdee3790ce23380cd, 0xe0f0e3b54eae37ec, 0x4000ffa3f94fd43c, 0x5341210464029004,
      0x1237461516e41690, 0xf6d2b94ac929a4a4, 0x258614f653b13eb4, 0xf9679a587c61e962, 0x7e65])))
      (.fork (.leaf 0x1e774fad3c3) (.leaf
      (words [0x462cf0b2b29ac8f8, 0x10504000ba32e64b, 0x3c13d44e112a844b, 0x25d1173e587150c5,
      0xc37e55f89624175, 0x8332])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x118846191844609180) (.leaf 0x5398df12e60b2a29d0a6c27a80b7))
      (.leaf 0x8309f9679a8cd5)) (.fork (.leaf 0x110d3624d75)
      (.leaf 0x4a7d1743f88fdc37c0b2927847b1))) (.fork (.fork (.leaf 0xefd29349df)
      (.leaf 0x20c97e74ba62e4ca6c29a882f)) (.fork (.leaf 0x18714a55263)
      (.leaf 0x150053b13704460b992cf4b2b23907b8)))) (.fork (.fork (.fork (.leaf 0x2cf47bb)
      (.leaf 0x4f08c5d2e8cb992cd47b0)) (.fork (.leaf 0x12bb417cfdb)
      (.leaf 0x12944a0127649b11913c6ca6b29849ff))) (.fork (.fork (.leaf 0x12bb2eccb27)
      (.leaf 0x8331fa04f813c34a992964a4918f459cdf037accd82eb4ba32cd0a6022d4107)) (.fork
      (.leaf 0x20c55d8d759) (.leaf 0x58716123218c681f607b01e980b7))))))

/-- A part of `db6_8`. -/
def db6_8_36 : Bank ℕ :=
  .fork db6_8_34 db6_8_35

/-- A part of `db6_8`. -/
def db6_8_37 : Bank ℕ :=
  .fork db6_8_33 db6_8_36

/-- A part of `db6_8`. -/
def db6_8_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e8c7a1)
      (.leaf 0x1fa2463d1712ed8bb42e60b962c80b1e26f4796)) (.leaf 0x20c3624587f)) (.fork
      (.leaf 0x13d52e84b35) (.leaf 0x13c34a811903f88fdc3f38df02c7c9e1))) (.fork (.fork
      (.leaf 0x3f4c7a3) (.leaf 0x7489d207479d1c)) (.fork (.leaf 0x14a53fd4feb)
      (.leaf 0x4a7919145f11754114deb29889f5)))) (.fork (.fork (.fork (.fork (.leaf 0x4aa52a7)
      (.leaf 0xb982ca8a74)) (.leaf 0x13e44f68d8928087aa)) (.fork (.leaf 0x14e7379cd91)
      (.leaf 0x129537e8de62e389ff27d49eb))) (.fork (.fork (.leaf 0x40149e5)
      (.leaf 0x1f965d394e74a791723c68b992e3cb5a2d40109)) (.fork (.leaf 0x1e554a75293)
      (.leaf 0x12953360b5027a87a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3388ce03378cdc)
      (.leaf 0x7e653d62edcb8f28207b0)) (.leaf 0x13dc4ac11843350951)) (.fork (.leaf 0xeb53174c35)
      (.leaf
      (words [0xf823b87d61f307c2, 0xa7529a49c924088, 0x498dee334cc6430a, 0xc53d918545e51734,
      0x75c5d11622586150, 0x20c37e5df8b61c1])))) (.fork (.fork (.leaf 0x103b24cc8bb)
      (.leaf 0xf253c58a75)) (.fork (.leaf 0x186f459d135)
      (.leaf 0x7e6550254014f746251124134fec3f3cf2d3c8cf173b08ec03a84e97)))) (.fork (.fork (.fork
      (.fork (.leaf 0xfe7) (.leaf 0x37c0b982ccc9f4)) (.leaf 0x7521d3e74d0dee3790dd7295892a)) (.fork
      (.leaf 0x14f53c64ebf) (.leaf 0x28e890d))) (.fork (.fork (.leaf 0x61c4a63) (.leaf
      (words [0x6629789c722ec8b5, 0xcde3354b8b2bfca, 0x7e0dee37b4de136f, 0x63ad0eae3aa8ea03,
      0x3e40f0f2e3ca0eb, 0x95237415d0484119, 0x79a1c0c6b813e14a, 0x8325f9c79d9e74]))) (.fork
      (.leaf 0x174953c54af) (.leaf 0x61f987a61c163e58e16324e393884618ba32e64b5b2cacb1f1f58797))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a43)
      (.leaf 0x4ef92aa4a7cdf137a8de22e887a6)) (.leaf 0x103e3c48de62e38805)) (.fork
      (.leaf 0x18752e64b5b)
      (.leaf 0x83220be79c9e6837e0dee37b0de73768dd03718dbc2e50a7029a0a5e24c4107))) (.fork (.fork
      (.leaf 0x174b203c7c9) (.leaf 0x79d0de12eb4b8e2e28b88)) (.fork (.leaf 0x1f954165045)
      (.leaf 0x12aa4a54fe23ab4dfa37acb3322d0796)))) (.fork (.fork (.fork (.fork (.leaf 0x5d6d755)
      (.leaf 0x175b)) (.leaf 0x8922220752)) (.fork (.leaf 0x11733c6cea5)
      (.leaf 0x4f5d2a02e8cb8f2c807a6))) (.fork (.fork (.leaf 0x4deca07)
      (.leaf 0x1ae66b49ac849d914a290c9df)) (.fork (.leaf 0x17514f2d385)
      (.leaf 0x13e54abcc512ed8bb42c7ca022798888))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3fb4feb) (.leaf
      (words [0x7429849f41f100b9, 0x8dec37a8b482ca4a, 0x9411223f60fd63b2, 0xc4e452b24a792904,
      0x5fa57c14e64f213b, 0xd573f58b16265811, 0x79]))) (.leaf 0xf223c60f0e30cc8b0)) (.fork
      (.leaf 0x61d4c85) (.leaf 0xc9228e8a3628d090e))) (.fork (.fork (.leaf 0xaf3271c9bd)
      (.leaf 0x621175858b15004e393844de93702edcb992cac9e9)) (.fork (.leaf 0x14f14a7d241)
      (.leaf 0x1e744f0d29548dd167440cf363a5cb292c80b1e29b0a6a27ac796)))) (.fork (.fork (.fork
      (.leaf 0x1889) (.leaf 0xb9829ac107)) (.fork (.leaf 0x116940f4fcf)
      (.leaf 0x7e253e84f593d44f293c84f1138e4e1137a3f88b992c80b1e))) (.fork (.fork
      (.leaf 0x11632e24b1d) (.leaf
      (words [0x827d48b51ec07a0, 0x8b992cd4b1f2980a, 0xc68df037a8de6338, 0x853b13c345a903e3,
      0x1f9a5d1161]))) (.fork (.leaf 0x20cd590d627)
      (.leaf 0x5d897444f4537e496112c401cfe52d44a7527ac0b7))))))

/-- A part of `db6_8`. -/
def db6_8_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ee23b08ea)
      (.leaf 0x83310502e8cb8f2cccb2129d0a6c)) (.leaf 0x3f30ea035d0c482c70799)) (.fork
      (.leaf 0x16372eacb47) (.leaf
      (words [0xe922fc8af20b0109, 0x4a5628e0a0327ec9, 0xec0b932e24a7029b, 0xb3758ce3334cbb52,
      0xf373c98f2437dcde, 0x8505041250463f50, 0x4ec12b94ad528441, 0x9774f93cd4f293b6,
      0x21f583220be7e75f])))) (.fork (.fork (.leaf 0x12891ff47a3)
      (.leaf 0x1e6a4f08f252e60b1f298c9eb)) (.fork (.leaf 0x174b410cffd)
      (.leaf 0x119145b8dec2ca4797)))) (.fork (.fork (.fork (.fork (.leaf 0x52b94ac)
      (.leaf 0xb8f2ca8a74)) (.leaf 0x83220be37eca702510818)) (.fork (.leaf 0x7994de3)
      (.leaf 0x1e5f622987053b124e4488ff63790bad2e8cb8f2d1cb3529b4a5f23b87c2))) (.fork (.fork
      (.leaf 0x117129a49f1) (.leaf 0x1f9c7e49e5337aca66)) (.fork (.leaf 0x14e74efd373)
      (.leaf 0x87dd513463d18944611123cbcebe3ae8ea5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ae4eb7) (.leaf
      (words [0x7427a89e81f3879d, 0x90534008fee2d18a, 0x5e517145a512e446, 0xc4f953bd498d1934,
      0xe556211874589961, 0x7e25]))) (.leaf 0x620975658a94fe37d8a71)) (.fork (.leaf 0x53c4c67)
      (.leaf 0x129f4a5d0493ab0b28))) (.fork (.fork (.leaf 0x4e74919) (.leaf 0x1eb47a3)) (.fork
      (.leaf 0x1f97462516d) (.leaf 0x12953780ce2)))) (.fork (.fork (.fork (.fork (.leaf 0x4dfc0c1)
      (.leaf 0xde3)) (.leaf 0x5da963e5448a85)) (.fork (.leaf 0x186f3c3cedd)
      (.leaf 0x464917537c0bad2c8479c))) (.fork (.fork (.leaf 0xd872cbcafd) (.leaf 0xa7d2224752))
      (.fork (.leaf 0x186d58555e3) (.leaf 0x1e6b79553d04a94dec37a8de62ed8b1f29d4a6327ac7b1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d4cb51) (.leaf
      (words [0xd137c4c822e4ca6d, 0x926241850043f94f, 0xe393884e113824df, 0x53c93eb4f5d3c74,
      0x76f5c3d63c587951, 0x795588461f9]))) (.leaf 0x1372491911a31a88e1)) (.fork (.leaf 0x7494b95)
      (.leaf
      (words [0x2927809dc1ec40b7, 0x8eaf37c0ba32e64b, 0x118f303c84ecc3b0, 0x5494117444891184,
      0x62258614ec4f412a, 0x20c37e2d75358e5])))) (.fork (.fork (.leaf 0xbb3256c893)
      (.leaf 0x79d0de63364a60)) (.fork (.leaf 0x15094625113) (.leaf 0x4a54de02ca0a7529887a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x1d2c74a9d287499d24) (.leaf 0x117d2e60b2a27d09ea))
      (.leaf 0x7d81f387b01e980b8)) (.fork (.leaf 0x13713b0ceb7)
      (.leaf 0x79d52a64a78dfb3364b2829aca631ec47a6))) (.fork (.fork (.leaf 0x57c4a3b)
      (.leaf 0x5d24bb22e78b992d68b582d40b302c98b121f107a61e70109)) (.fork (.leaf 0x1d454f953b3)
      (.leaf 0x87de0cc830df977e2576558714f04f513844aa10504000ba32e64b3c2caca6b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x45ad169) (.leaf 0x129d4a4c09b))
      (.leaf 0x6b69ad06b18c9724507e8)) (.fork (.leaf 0xf2337dcd61)
      (.leaf 0x14f64dc12443fb0bb52e8cb3d))) (.fork (.fork (.leaf 0x3b349df)
      (.leaf 0x589961254512bc46410614010f383b28ce32ed49e920447bf)) (.fork (.leaf 0x17494a7d25b)
      (.leaf 0x12952eb49f527a879c)))) (.fork (.fork (.fork (.leaf 0xa71206475b)
      (.leaf 0x3c84dfa37d89eb)) (.fork (.leaf 0x129f411cfdb) (.leaf 0x4a5519137e8ba2))) (.fork
      (.fork (.leaf 0x129d2e54b27) (.leaf 0x4a9929237c0b2829b4a0927d48b5)) (.fork
      (.leaf 0x1fa15dad749) (.leaf 0x4f312a04a58b2129d4a0927d479c))))))

/-- A part of `db6_8`. -/
def db6_8_40 : Bank ℕ :=
  .fork db6_8_38 db6_8_39

/-- A part of `db6_8`. -/
def db6_8_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d7)
      (.leaf 0x6b212764528bb629b4a43)) (.leaf 0x1f9d7515d27)) (.fork (.leaf 0x150b2eacb3f)
      (.leaf 0x4f412a64a9117f))) (.fork (.fork (.leaf 0x11251f1479d) (.leaf 0x3c88f183c388b0))
      (.fork (.leaf 0x161f410cff3) (.leaf 0x464517f3ce8f381e80107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ae4eb13aa4ea13a6) (.leaf
      (words [0x7429ac9ea0300098, 0x4ec337dcc7c2ca8a, 0xac52ae4a7d2443cb, 0x45d214e64f952b84,
      0x187]))) (.leaf 0x7511d3a3774a5224987fa)) (.fork (.leaf 0x17413784da5)
      (.leaf 0xb982ca4a6127d49e1))) (.fork (.fork (.leaf 0x110b280c9ef)
      (.leaf 0x79dd73e459d0613fecb5a2c7ca61)) (.fork (.leaf 0x1f994ad52a1)
      (.leaf 0x4a4916e37d87b0042409b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde5)
      (.leaf 0x1fa179d562c589962253b14e64de91683c40eca2e64b8f2d1cb2129d09ff))
      (.leaf 0x100a4000ff63fb09e7)) (.fork (.leaf 0x45b4c49) (.leaf 0x2cd4b1f298c9ff27847a3)))
      (.fork (.fork (.leaf 0x493c8f1) (.leaf 0x3220c7e31d0c6a)) (.fork (.leaf 0x1c17463d155)
      (.leaf 0x1295379cde02e64b2827d47a2)))) (.fork (.fork (.fork (.fork (.leaf 0x118b) (.leaf
      (words [0x462cf8b2b28187ba, 0x50493f94f212d40b, 0xf213c64e1137a413, 0x353d94f453c13d14,
      0x7e8d87a61d162]))) (.leaf 0xfd63f30d6a30f88bb)) (.fork (.leaf 0x16273c84ecd)
      (.leaf 0x48dd1032cb8b1c27e49f01ea8798))) (.fork (.fork (.leaf 0x1d3729d4a57)
      (.leaf 0x4aa92a84a912a045d0f162eb4b2a2c7ca6027ac79c)) (.fork (.leaf 0x1e7754454e7)
      (.leaf 0x1e554f412a537c0bb62e8cb322c7c9eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bf8afc) (.leaf 0x2ed8a7429a879d)) (.leaf 0xa0227e09ee2718889)) (.fork
      (.leaf 0x6b34b99) (.leaf 0x13d64f313c24aa8dfa2e8c9f4))) (.fork (.fork (.leaf 0x1e7120b4805)
      (.leaf 0x62158774f413ce4ef13904e207aa)) (.fork (.leaf 0x129d45c5103)
      (.leaf 0x12a44a54dec3780b2827ac7a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x189a62618966251892) (.leaf 0x7e2587e61e987861d1752413504931f0c681ec07a6))
      (.leaf 0xdc83270a4424600df)) (.fork (.leaf 0x12933c3ceab)
      (.leaf 0xfde3f50fca3ac8ea82ec0ba62c1c9db27248b5))) (.fork (.fork (.leaf 0x13cd29b4a09)
      (.leaf 0x3b147c2)) (.fork (.leaf 0x18814f55389) (.leaf
      (words [0x3c2cac94722447a6, 0x8bb72eb0ba82d68b, 0x4890003fd8ed43b2, 0x258613844de917d4,
      0x82f974e5d1162])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4125047)
      (.leaf 0x162658713e44efd3904e1937c4dc8c8631f0a611ec40c0)) (.leaf 0x53f14f253a0c6723807b4))
      (.fork (.leaf 0x7e5ccd7) (.leaf 0xa0428089ff27c09ee))) (.fork (.fork (.leaf 0x374ca4d)
      (.leaf 0x4af8bad27f87a6)) (.fork (.leaf 0x16234a7d24f)
      (.leaf 0x14f653b13704460ba32cf4b2b23907b8)))) (.fork (.fork (.fork (.leaf 0x1e6f)
      (.leaf 0x3c98f1c3c488b4)) (.fork (.leaf 0x118f417cfd1) (.leaf
      (words [0x1e2c74a7529b49e0, 0xcd82e78b9c2e28b, 0xf012b34644df137b, 0x279c1d347021adc4,
      0x20c88311f9])))) (.fork (.fork (.leaf 0x12572d3cb27)
      (.leaf 0x1e554f253c33f88fdc3ad8de62e387aa)) (.fork (.leaf 0x1e5d5d4d73f)
      (.leaf 0x4f30bb62e8cb322ca8b1f27d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27809de27709da) (.leaf 0xffb1f6079d))
      (.leaf 0xff83b30c742d207bf)) (.fork (.leaf 0x17532e8cb4f) (.leaf 0x119037c0de02c7c9e1)))
      (.fork (.fork (.leaf 0x13e520b47ab) (.leaf 0x189a624188c36c47d3)) (.fork
      (.leaf 0x187d411d00b) (.leaf 0x119128247a6)))) (.fork (.fork (.fork (.fork (.leaf 0x5895621)
      (.leaf 0xdec2e3ca7427a80c3)) (.leaf 0xbb22e78b942d60b4e2d10b302c98b12)) (.fork
      (.leaf 0x11033aacea1) (.leaf 0x54353754610c87))) (.fork (.fork (.leaf 0x498c9ff)
      (.leaf 0x1fa07e592aa464117e40f0fce37d0dec2e88b1f29d09ff27847a6)) (.fork (.leaf 0x16294f45377)
      (.leaf 0x12954598eb62cccb1f27ac7a41e887a0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c74f1b) (.leaf 0x12644030ee03220b5c1f607d61eb879a))
      (.leaf 0x4ed13aa4e813962cc47ac)) (.fork (.leaf 0x16393364c75)
      (.leaf 0x464517e2eb4b992e3cb3429d0a09278479c))) (.fork (.fork (.leaf 0x1757251c8f7)
      (.leaf 0x117d3a88b1f)) (.fork (.leaf 0x20cf464d17f) (.leaf 0x4a8529537ecb292c84107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x161d04240b7) (.leaf 0x1155)) (.leaf 0x1d2e7490caf)) (.fork
      (.leaf 0x1e753ce4f13) (.leaf 0x13c6464517537e8cd8))) (.fork (.fork (.leaf 0x103b2e2cb13)
      (.leaf
      (words [0xb51e987a01e6009b, 0x8ba32e78b1f29808, 0x5a0eb537c0dec338, 0xa4f0d2a14a592944,
      0x13e]))) (.fork (.leaf 0x1f8958a561f) (.leaf 0x4f40bb62cc8a7529809eb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x30fcc3d) (.leaf
      (words [0x2129d0a6127fc9e8, 0xcf353b78c862e8cb, 0x17903b3fb8fe53f6, 0x14e393884de90604,
      0xe7561e9643588950, 0x1]))) (.leaf 0x4e6126c4500dbc324090b)) (.fork (.leaf 0x1fa12edcb97)
      (.leaf 0x187744e1134412104640290043f78fd43f3cf19357cc83311c8bb))) (.fork (.fork
      (.leaf 0xedb23fc8af) (.leaf 0x14f64460ec02eb4b8f2cf4b2b)) (.fork (.leaf 0x1637461d125)
      (.leaf 0x53c4df1)))) (.fork (.fork (.fork (.fork (.leaf 0x7e8dfa1) (.leaf 0xcd8))
      (.leaf 0x44b10003b50c7c2d407cb1eb87a4)) (.fork (.leaf 0x13cb3c6ceb9)
      (.leaf 0x833d3d04ef52393aa8dee3364b992cd0a6c28249f527a88b41e9c7a21e80797))) (.fork (.fork
      (.leaf 0x5cd4a55) (.leaf
      (words [0xc922d47a21e80107, 0x8df4334cb1f29849, 0xae0eac3aa8ea637d, 0xc3cb8f283c84f0f3,
      0x2b545e116e416503, 0xb1e644f813de4f19, 0x1e7479]))) (.fork (.leaf 0x1fa14fa53cd) (.leaf
      (words [0xe422b881b1ec4798, 0xa0327fc9f024cc8, 0xf78eaf3378b2e2c7, 0x64a952a14a4d1033,
      0x50053c94f053b14e, 0x5de6d795550d5409, 0x7e])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x493d24d) (.leaf 0x176b49692562d44a741ee80b6)) (.leaf 0xbb62eb0afd)) (.fork
      (.leaf 0x12493674d7d) (.leaf 0x1174379cb992cd4b2929d49f5))) (.fork (.fork
      (.leaf 0xf2329cc9dd) (.leaf 0x104c40f48bf)) (.fork (.leaf 0x187f4aa525f)
      (.leaf 0x584929545f4df03360b5a2d409ea1e980b7)))) (.fork (.fork (.fork (.leaf 0x3a74799)
      (.leaf 0x4149050413104a)) (.fork (.leaf 0x13c340f4fe3) (.leaf 0x119137e8ba2))) (.fork (.fork
      (.leaf 0x13912d74b35) (.leaf 0x1d4a75213e5463d15f2ccc959)) (.fork (.leaf 0x1e5d61fd873)
      (.leaf 0x1fa04f793cc4eb13a24e60eb6379cb3429d0a0927ac7b0))))))

/-- A part of `db6_8`. -/
def db6_8_43 : Bank ℕ :=
  .fork db6_8_41 db6_8_42

/-- A part of `db6_8`. -/
def db6_8_44 : Bank ℕ :=
  .fork db6_8_40 db6_8_43

/-- A part of `db6_8`. -/
def db6_8_45 : Bank ℕ :=
  .fork db6_8_37 db6_8_44

/-- A part of `db6_8`. -/
def db6_8_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e7079a1e60796)
      (.leaf 0xb9429d4a68201c107)) (.leaf 0x1fa16255875)) (.fork (.leaf 0x13c52e64b33)
      (.leaf 0x104c3c9cba3))) (.fork (.fork (.leaf 0x3b547cf) (.leaf 0x61a18666189860)) (.fork
      (.leaf 0x13e94194fe3) (.leaf 0x46450503c90dfa29d49ff)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a8529b) (.leaf 0x2e60b322ca8a74)) (.leaf 0x12ba4ac0d7d27e87a2)) (.fork
      (.leaf 0x14ad3694d91) (.leaf 0x379cb2928089f5))) (.fork (.fork (.leaf 0x3fc49eb)
      (.leaf 0x20c882f9f8937eca7024cc80f)) (.fork (.leaf 0x1bfd4a7527f)
      (.leaf 0x163c4f753773360cd62d088ea1ef80b9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3298ca43288ca0) (.leaf 0x1e7558b1622587137a4938eca3364ba32d1cb2129848ee))
      (.leaf 0x13d64aa917e37e8945)) (.fork (.leaf 0xdaf320cc29)
      (.leaf 0x4aa92a14a5917b37e8de62e389eb22b87a3))) (.fork (.fork (.leaf 0xfff23dc8bb)
      (.leaf 0x20cc79d8df737d0de629d0a62)) (.fork (.leaf 0x175345f512f) (.leaf 0x5324dc5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3c5c107)
      (.leaf 0x4ef93bc4a5d18945e0f1c3c68f133ae4eac3a98dea2cd0a6322b87b01e8879c))
      (.leaf 0x4e6926e4508dbe324890f24088f823b88e422f08b2)) (.fork (.leaf 0x14e73c3cec3)
      (.leaf 0x3ab8b342ca89ea1ec079c))) (.fork (.fork (.leaf 0x6124a39) (.leaf
      (words [0x5c28149e62780798, 0xb1f29d8a682980a, 0xe98b942e38b8c2cd, 0xe414cf1337ecce32,
      0x29a4a5d18645b905, 0x853c94afd2b44a95, 0x4f]))) (.fork (.leaf 0x161d53cd4a5) (.leaf
      (words [0x3c2cd4a7527ac7b1, 0xcc682ed4ba32e64b, 0x5d10463ce0df0338, 0x4e112bc49892584,
      0x73e54515124f553d, 0x20cf7e8df895d21]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2824a05) (.leaf
      (words [0xbd23b87a61e68107, 0xca622980a0827a89, 0xe98b352c74a7029a, 0xc3788de0338cbb52,
      0xf193c4ceb73a94de, 0x49061414d0433f7c, 0x493918f449911c44, 0xb94aa92a44989252,
      0x14f253993eb4f212, 0x1d17585d4962c540, 0x77e25e55621187e6, 0x20c97e8df9])))
      (.leaf 0x101c3bc0dc432607e9)) (.fork (.leaf 0x6174b5d)
      (.leaf 0x12a9414904a3f78fd63f50fca3ad0eaa3a80e9537d4aff22fc8af))) (.fork (.fork
      (.leaf 0x1633208c7bf) (.leaf 0x3624d75316cc49)) (.fork (.leaf 0x1e5d412d03b)
      (.leaf 0x12962e38b1f28249e1)))) (.fork (.fork (.fork (.fork (.leaf 0x5d15741) (.leaf 0xa71))
      (.leaf 0x1fa074a9bfe6b4987a5d396224f2929e4118107)) (.fork (.leaf 0x116b3c4cea5)
      (.leaf 0x82f9f9279c9e6b3cc0f123c28ce3334cb9e2e28a5f27809de2768750))) (.fork (.fork
      (.leaf 0x12ab29dc9ff) (.leaf 0x22fc8b5)) (.fork (.leaf 0x173f4efd385) (.leaf
      (words [0x227b89e422d47aa, 0xa682998a5e2970a, 0xe70b982e58b8a2e2, 0x13618d732ed8bb42,
      0xfd43ac8ea837c4de, 0x1d2a5463105e3f8c, 0x7e51e554fa93e44f, 0x21f583220be])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3f6cfd7) (.leaf
      (words [0x7429a8a0827d08bf, 0x4df12d68b462ca4a, 0xa411183f58ed43ae, 0xf4ef13844dc92924,
      0x748589961c53993b, 0x79d57585d49]))) (.leaf 0x2e88b982e38af5)) (.fork (.leaf 0x17653364c7f)
      (.leaf 0x4f84b992e3cb342ccc7ad))) (.fork (.fork (.leaf 0x1f8b251c93d)
      (.leaf 0x1e5f3c98f243c3c93322d08b2)) (.fork (.leaf 0x14e74a4d241)
      (.leaf 0x1237459d10d440cde12e38b8c2c80b1e)))) (.fork (.fork (.fork (.fork (.leaf 0x1843)
      (.leaf 0x13bd)) (.leaf 0x8318df9)) (.fork (.leaf 0x11253fe4fd1)
      (.leaf 0x464517e45e5167379ccd82e8c7a6))) (.fork (.fork (.leaf 0x452cb21)
      (.leaf 0x1f9e7e25e5f4f213c345e104937d8de63784b8e2e2cb352c7c9f522d4798)) (.fork
      (.leaf 0x20c358e5627) (.leaf
      (words [0xfe27f09eb22d47a4, 0x8ba32c7ca6628209, 0xc84ea237acde72ed, 0xd4aa517c45c50483,
      0x833df924f453c])))))))

/-- A part of `db6_8`. -/
def db6_8_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x2ed8b322ca0a74))
      (.leaf 0x9ea278075b)) (.fork (.leaf 0x161d2e64b47) (.leaf 0x102d))) (.fork (.fork
      (.leaf 0x124d1f047a3) (.leaf 0xfd03a90b1f)) (.fork (.leaf 0x173f40e4ffb)
      (.leaf 0x119137c0dec2ccc797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f7d3dd)
      (.leaf 0x17525cf8c8631a07ba1e701070300098)) (.leaf 0x832a0c037d4a72251881a)) (.fork
      (.leaf 0x1d21379cddb)
      (.leaf 0x20c379ad7645d4961253b52bb4488ff631f8b8f2d40b352ca4a7529b48ee))) (.fork (.fork
      (.leaf 0x116329849ef) (.leaf 0x1e5553c14eb410d03b29ac9e9)) (.fork (.leaf 0x21f54ae52af)
      (.leaf 0x13c84a5517337b0dea1e987a0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ab4eab)
      (.leaf 0x5d397445cc17265c713e54e193844df925844b0ed431f0c7a31e0b4e2d307ad))
      (.leaf 0x61d974a58794f237a8a67)) (.fork (.leaf 0x14b7320cc65)
      (.leaf 0x4989258493924437c0bad2e64b8f29d09f527847a6))) (.fork (.fork (.leaf 0x4dec8ef)
      (.leaf 0x123730acb1c27c0798)) (.fork (.leaf 0x1e73463d167) (.leaf 0x12953780ba22e649f4))))
      (.fork (.fork (.fork (.fork (.leaf 0x129b041c099) (.leaf 0xb8f)) (.leaf 0x5cf96125398a61))
      (.fork (.leaf 0x17533c8ced5) (.leaf 0x20cc4f853d537dca09))) (.fork (.fork
      (.leaf 0xd5f2c1cafd) (.leaf 0x79c9e68797de553784a5e)) (.fork (.leaf 0x20c55435503)
      (.leaf 0x1f974f412a04a7d0483c58eb637c0ce32ca8a7527fc9eb24f4109)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cfcb3d) (.leaf
      (words [0xea27a09da1ee0796, 0xa0227fc9f427c89, 0x9d0a682998a61281, 0xc3f50f1c37c4ba32,
      0x3844aa117c45e504, 0xe94f64f5d3c74e39, 0x82f9e7561]))) (.leaf 0x3f80fd63f30d6a30f88bb))
      (.fork (.leaf 0x704cbad) (.leaf 0x20c37e5df8b79b574f58616125431189459d1224470a75))) (.fork
      (.fork (.leaf 0xb4f23dc893) (.leaf 0x4f80bb728207b0)) (.fork (.leaf 0x14f545c5117)
      (.leaf 0x12a64a8103e37ecb982ca09f527ac8be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c006ff9bfc6fe9bf8) (.leaf 0x13cb4a912a04a5918945e4f1c3a8cb98298c9ea1e887a0))
      (.leaf 0x7ba1e9879c03000b6)) (.fork (.leaf 0x12ab3c9ceaf) (.leaf 0x7e5d3e04a7cb21))) (.fork
      (.fork (.leaf 0x53dca6d)
      (.leaf 0x1f895d597525d4174e5d3173e414d0434000ffe3fe8c292e64b4f2bfcaf5)) (.fork
      (.leaf 0x1be94ecd3a7)
      (.leaf 0x830df977e2d623543124e4488ff63c84f1b3ad0eaa3a80cd32e64a7522d47b1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x452d147) (.leaf
      (words [0x7427848ba1e9c0b7, 0x8c682e3cb5a2ccca, 0x598fe23c74f0f321, 0xc4e2d3844df92464,
      0x61853c14eb4f593b, 0x5d497485869]))) (.leaf 0x61f987461a8c87)) (.fork (.leaf 0xec93674d61)
      (.leaf 0x40ecb8922c0892))) (.fork (.fork (.leaf 0x3aec9dd) (.leaf
      (words [0x828189ea22e87aa, 0xcde72ed8b8929c0a, 0xf91053410cfdf37d, 0x279a1e5554014f34,
      0x1e7]))) (.fork (.leaf 0x17454a5525b) (.leaf
      (words [0xbf1ec07ad0304099, 0x495924cc8f423808, 0xd44b1f2998a6127d, 0x537c4dec37a8bb72,
      0x3cc4e393844de929, 0xe95e353d94e74f6d, 0x61d17695d6163e58, 0xa37021adc66c187a,
      0x20cd8309f]))))) (.fork (.fork (.fork (.leaf 0xa051eb475d) (.leaf 0x37ecde7)) (.fork
      (.leaf 0x129740f4fd9) (.leaf 0x4a5518c37e8b3329dc9f5))) (.fork (.fork (.leaf 0x4a14b2b)
      (.leaf 0x45d51673c748b5)) (.fork (.leaf 0x1f975d85749) (.leaf 0xbb62cc89eb))))))

/-- A part of `db6_8`. -/
def db6_8_48 : Bank ℕ :=
  .fork db6_8_46 db6_8_47

/-- A part of `db6_8`. -/
def db6_8_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f347cb)
      (.leaf 0x13d64f513cc413503f22fc7b0)) (.leaf 0x1d456bb5abb)) (.fork (.leaf 0x14f12e64b3b)
      (.leaf 0x4f092ba4a8519037c0b892c7c9e11ec409b))) (.fork (.fork (.leaf 0x40b47fb)
      (.leaf 0x13e14610cd9)) (.fork (.leaf 0x161540ecff1)
      (.leaf 0x1e6937d0dec3788b942e24a68256c8901d4c107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13864e113824e0137e) (.leaf 0x129346251683364099)) (.leaf 0x19be66d0dbd)) (.fork
      (.leaf 0x58ecd9d) (.leaf 0x45f91742e3cb342ca8a08))) (.fork (.fork (.leaf 0x104929b49eb)
      (.leaf 0x590963823c07c4)) (.fork (.leaf 0x1f974ab529d)
      (.leaf 0x1fa17e613e44a5517845b8df637d09ea))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3770dda3760dd6) (.leaf 0x117f459879d)) (.leaf 0xc8831f8c7431a89c9)) (.fork
      (.leaf 0x1103314cc49) (.leaf 0x129445a0eac3a88dec37a8bad2ca4b1f))) (.fork (.fork
      (.leaf 0x45b493b) (.leaf 0x5d4962636b8a7523f87d2)) (.fork (.leaf 0x19a945d5143)
      (.leaf 0x14ec4460ec02eb4b992cf4b2b)))) (.fork (.fork (.fork (.fork (.leaf 0x453c0eb) (.leaf
      (words [0x527807a31e8009b, 0xf213ab8c2a2c90a, 0x8dd12c4134fe53f5, 0x14e1537a4ae52584,
      0x7305c9971c58993d, 0x174e5d11]))) (.leaf 0x4158cd22e98825)) (.fork (.leaf 0x161d3c5cecb)
      (.leaf 0x1f987e41e7437b0de1338cbb6))) (.fork (.fork (.leaf 0x1ad529b4a45)
      (.leaf 0x1e7279a1e5f3784a5e2044753)) (.fork (.leaf 0x1e6954254eb)
      (.leaf 0x1e554f412a537c0bb62e8cb992cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29dca71) (.leaf 0xdfa2ed8ba229d079d)) (.leaf 0x1ea87a01e58751)) (.fork
      (.leaf 0x66ecbab) (.leaf 0x12a14a54f1c3c48b2927847a3))) (.fork (.fork (.leaf 0x1d3d20947fd)
      (.leaf 0x1ae66b49ac85c995fa53392764528ef2)) (.fork (.leaf 0x124d4485103)
      (.leaf 0x4a9129537d0deb3798de02ca07a2)))) (.fork (.fork (.fork (.fork (.leaf 0x621d885)
      (.leaf 0x12a93798bad2e38a091e9c107)) (.leaf 0x3698c7a2d388f61f280c1)) (.fork
      (.leaf 0x124f3b34ead) (.leaf 0x13d64f30dfa3798ba32cc8a77))) (.fork (.fork
      (.leaf 0x13c12984a07) (.leaf 0x1e755d3962253d92a64a5517237d8de63364bb72e64b1f298c9eb)) (.fork
      (.leaf 0x18774f25389) (.leaf 0x129537ecb1f27ac7a6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40f503b) (.leaf 0xb982ca8a7428209ea)) (.leaf 0x13d24f213be316c7ac)) (.fork
      (.leaf 0x79accd7) (.leaf 0x40487df))) (.fork (.fork (.leaf 0xc5b280c9c7)
      (.leaf 0x16184ac129b45f517437ecbb72e64b1f)) (.fork (.leaf 0x16174a55249)
      (.leaf 0x12952eb4ba32e3cb202984a08278479c)))) (.fork (.fork (.fork (.leaf 0x1d1b)
      (.leaf 0x79d1e6a3784b8e)) (.fork (.leaf 0x117d4144fd1)
      (.leaf 0x20cc74d1c086b713e84a411742e38a7528249f527a87a7))) (.fork (.fork
      (.leaf 0x11912ed4b21) (.leaf 0x4f0cdfa3798de0338c107)) (.fork (.leaf 0x1e535d3d73f) (.leaf
      (words [0x6b1e987a31e700b6, 0xcf103ae8bad2cf0a, 0x3993c844850393f3, 0xe58e163558854ec5,
      0xf9e7e71e6d5d1173, 0x1])))))))

/-- A part of `db6_8`. -/
def db6_8_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b)
      (.leaf 0x151454492bc463d169448911c3ce0df02ed8bb52d1cb2b)) (.leaf 0xfec3b00c682cf07b5)) (.fork
      (.leaf 0x17452e3cb51) (.leaf
      (words [0x6d28e0a0327ec9c9, 0x5173459d13f2c7ca, 0xa7526c499918f461, 0x64f353984ad52a54,
      0xe6d66e99b4668999, 0x7e5d])))) (.fork (.fork (.leaf 0x13b11ff47ab) (.leaf 0x123f27f89fc))
      (.fork (.leaf 0x186d40e5007) (.leaf 0x119145b8a09)))) (.fork (.fork (.fork (.fork
      (.leaf 0x161a58616165851612) (.leaf 0x620517b44cc7d31e7079a))
      (.leaf 0x1d3e74a9d205ce960e538928a4578f06)) (.fork (.leaf 0x103b3c3ce97)
      (.leaf 0x3f90fdc3f688be1ec079c))) (.fork (.fork (.leaf 0x494c9fb)
      (.leaf 0x13c84f1917337b0dea)) (.fork (.leaf 0x161b4f0537b) (.leaf
      (words [0x3323e08bb22d47a7, 0x49fb27ac9de271c9, 0x354c522cc8b26298, 0xd3ad0df136f0cde3,
      0x4d40fcfea3f58f2, 0xbd2a54a551894185, 0x6b8174854493844d, 0x21f779ddc0c])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xf1c3c68f183c58f14) (.leaf 0x4f6d237440cba727c47b1))
      (.leaf 0xf023be0eee3b90b09)) (.fork (.leaf 0x589cc71) (.leaf 0x13e045c91682ed8b2b2c7c798)))
      (.fork (.fork (.leaf 0x163d25648eb) (.leaf 0x4f4518745f4ea22e64b1f)) (.fork
      (.leaf 0x20c5461d17d) (.leaf 0x12aa4a54de0)))) (.fork (.fork (.fork (.fork (.leaf 0x14fb)
      (.leaf 0x13d5)) (.leaf 0x14f05398c69)) (.fork (.leaf 0x1e5f3c8cf0f)
      (.leaf 0x7e81f964f1917e45d4dfa37d0b2b28249ff1e98099))) (.fork (.fork (.leaf 0xf212e74b07)
      (.leaf 0x13c3379cbad2cc88b51e8079d)) (.fork (.leaf 0x1e7558fd613)
      (.leaf 0x79ad3d02ed8b8e2cc8a7529b09eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ed4bb1) (.leaf 0x176e5db164254493e54e1137e4184ffe3fe8fe53364c702d40b3c1e740c3))
      (.leaf 0x138e498913632188ff)) (.fork (.leaf 0x1f892e74b93)
      (.leaf 0x795587761b5048411903e40f1007))) (.fork (.fork (.leaf 0x3adc8b5)
      (.leaf 0xfe23ad8a081e9c798)) (.fork (.leaf 0x162745f5121) (.leaf 0xf303cb8f2c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7e65f95) (.leaf 0x104b))
      (.leaf 0x3fb8ec231a8b3e1eec7ae1e9079a)) (.fork (.leaf 0x13c93c54eb7)
      (.leaf 0x37ecce22e64b8f2ca8b2029dc9fe))) (.fork (.fork (.leaf 0x58eca87)
      (.leaf 0xbb72eb4a6b)) (.fork (.leaf 0x1f954f753c9) (.leaf
      (words [0xf527ac8be1e70798, 0x8dfa2ed8b9429dc9, 0x5a904640f8f183ad, 0x24f092aa4a692964,
      0xbfe6b4987a5d3962, 0x1fa374a9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464518f)
      (.leaf 0x539926537c4b982ca8a7429b09ea)) (.leaf 0x8329f9e79c8cdf256882e)) (.fork
      (.leaf 0x1167378cd75) (.leaf 0x45fcdfa2c849f5))) (.fork (.fork (.leaf 0xf13298c9e1) (.leaf
      (words [0xe122e88b81ea8107, 0x4a0828189f927a89, 0x378ba62cd4a6a298, 0xf3adcdee37a8d6b3,
      0x29340e4fdf3c74f0, 0x212bb4a952a04a69, 0x621187e4f913d74e, 0x7e2de77]))) (.fork
      (.leaf 0x187b4a7d263) (.leaf
      (words [0xea1ec47a41e680b7, 0xb5a2d44a6127d49, 0xf44f0f3ab4c8631f, 0x49d9185412503b3,
      0x2bc4aa129e4a2928, 0x9961c4fad3db4efd, 0x5d917605d7973e58, 0x833de6d]))))) (.fork (.fork
      (.fork (.leaf 0x31cc7c3) (.leaf 0x3cc0f2e3cb0f28)) (.fork (.leaf 0x138f4014fdf)
      (.leaf 0x4a791912e88b32))) (.fork (.fork (.leaf 0x13852d44b33)
      (.leaf 0x1fa04f553c34a44dec379cb3229ac9ff22d07a6)) (.fork (.leaf 0x21f55da575f)
      (.leaf 0x13e84f793d44f2903f3ad8b33))))))

/-- A part of `db6_8`. -/
def db6_8_51 : Bank ℕ :=
  .fork db6_8_49 db6_8_50

/-- A part of `db6_8`. -/
def db6_8_52 : Bank ℕ :=
  .fork db6_8_48 db6_8_51

/-- A part of `db6_8`. -/
def db6_8_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec47ab)
      (.leaf 0x1bff419105a412503c29e8a6d2970a5628e09f827b89ea27a475b)) (.leaf 0x20cd626d885))
      (.fork (.leaf 0x13e92edcb33) (.leaf 0x67119ba66c13c149b114029b4a3927a49e1))) (.fork (.fork
      (.leaf 0x3fb47b9) (.leaf 0x4f312a045d0df0)) (.fork (.leaf 0x14f7411cfed)
      (.leaf 0x119145f11684114de12e3ca6c)))) (.fork (.fork (.fork (.fork (.leaf 0x4ad52b1) (.leaf
      (words [0x6b27847a61e700b6, 0xcec33a8cc8631c8a, 0x3993c14910f193c4, 0x1795587458714f25,
      0x1fa]))) (.leaf 0x163e58d0d9b23b07c0)) (.fork (.leaf 0x15db369cd9d)
      (.leaf 0x13d54f1d3bf3c94eb629d48b0))) (.fork (.fork (.leaf 0x101528e49eb) (.leaf
      (words [0xf522fc7cc1e9c109, 0xb3c2caca7728249, 0xb50eca2edcb992d4, 0xe3fb8fe53f44ede3,
      0x29b414104a4120ff, 0x615164f6d3d14f21, 0x7e6587e61c174f58, 0x833dfa1]))) (.fork
      (.leaf 0x1e6b4ab5297) (.leaf 0x173e539916744e112e3c3cec03ae8ea529849ef))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35d0d72) (.leaf 0x1e755d617524e1137e3b50b992d44b2129849ff))
      (.leaf 0x7d21f207be1ed075b)) (.fork (.leaf 0xf2d3354c35) (.leaf 0x12a14a54c492e387a3)))
      (.fork (.fork (.leaf 0x448c8f1) (.leaf 0x164258f0d9c3364c702d1c0b7)) (.fork
      (.leaf 0x187545bd139) (.leaf 0x118645f117240fcea22c7c9f5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1031) (.leaf 0xb982ca479d)) (.leaf 0x83320c274d1c086b719b037dca74)) (.fork
      (.leaf 0x150b3cb4ebb) (.leaf 0x20c24aa0f2429d49f5))) (.fork (.fork (.leaf 0x61fca71)
      (.leaf 0x4af92bc4ae92b8)) (.fork (.leaf 0x1ad153d54cd) (.leaf 0x163c31c0b4423c40b7))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a57)
      (.leaf 0x174a58b162258610454014ec437a8a6924ec8ee203c7b01e98107))
      (.leaf 0x10443c60dec2e50811)) (.fork (.leaf 0x188f2eacb5b) (.leaf 0x3780b352c7c9e1))) (.fork
      (.fork (.leaf 0x1877203c7d3)
      (.leaf 0x4af12b24aa129e4a5128a4a0127649b1262496124e4910b2a1e8c09b)) (.fork
      (.leaf 0x1fa1417d049) (.leaf 0x4aad2a0459cdf02eb4b512cd0b2a28248bf1ec07a6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5d95763) (.leaf 0xb9f)) (.leaf 0x27a88be)) (.fork
      (.leaf 0x11853cb4ea1) (.leaf 0x4f7ccd92edcb2a27d07a2))) (.fork (.fork (.leaf 0x4e14a09)
      (.leaf 0x7e25e534a41170414cdfb37b0cd92edcb1f29b4798)) (.fork (.leaf 0x17534f45385)
      (.leaf 0x12952ed8ba32cc89eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10024000ffe3ff0ffa) (.leaf
      (words [0x7429a89f423e88bf, 0x8ed43ae4df12ca4a, 0xac92924a40fd63b7, 0x85cf94e64f213bc4,
      0x79d58845d4974]))) (.leaf 0x104c410903830fc8b8)) (.fork (.leaf 0x621cc87)
      (.leaf 0xa7b221c750))) (.fork (.fork (.leaf 0xb2527e49bd)
      (.leaf 0x5d697585d493d14e193844df80c3)) (.fork (.leaf 0x14ff4a9d243)
      (.leaf 0x4a54ba32ca49eb)))) (.fork (.fork (.fork (.leaf 0x19b7)
      (.leaf 0x29c0a6629709c92248752)) (.fork (.leaf 0x11714114fcd) (.leaf 0x4130de62e389ea)))
      (.fork (.fork (.leaf 0x11732e5cb1f) (.leaf 0x4f0d29e3798de0338ca7422d47ad)) (.fork
      (.leaf 0x21f758fd635) (.leaf
      (words [0x70298c9eb22d47a6, 0x4cde2e8cb2b2c7ca, 0xa88dfa37d0de6378, 0x7414104a3c68f143,
      0x2a94a8118945c116, 0x79ad])))))))

/-- A part of `db6_8`. -/
def db6_8_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x241090224008fe)
      (.leaf 0x45f8dfa37c0bb62c84a6c28249ff)) (.leaf 0x3f50ea835f0c502c907a3)) (.fork
      (.leaf 0x5c74b51) (.leaf
      (words [0xf527a492a224c109, 0xddc29b4a5628e09, 0x12503c3f44dfa37c, 0xe49e927045cd05a4,
      0xfa074a93a64e7129, 0x1])))) (.fork (.fork (.leaf 0x12b920b47a1) (.leaf 0x117845b8796))
      (.fork (.leaf 0x17594145001) (.leaf 0x7e81f964f2d17537b0a09)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53bd4ed) (.leaf 0xa7428209ea)) (.leaf 0x12b24a792944a0127649b125849392443ab009b))
      (.fork (.leaf 0x7e5cdef) (.leaf 0x1f607ce1e740b8))) (.fork (.fork (.leaf 0x117b29cc9f1)
      (.leaf 0x13c64ef117e414d0393f60fd63f48dfa37807aa)) (.fork (.leaf 0x14f14f2d373) (.leaf
      (words [0x3320147a71e8079c, 0xca682984a0227ac9, 0xe60b962e28b2b2c7, 0x83144bb62ed0b9c2,
      0xfdb3ae8ea537c4cd, 0x9529548f918940e8, 0x53993e54f1d36e4a, 0x1e7779b1e55])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xed63b50ed23b40ece) (.leaf
      (words [0x7429889ea27a079d, 0x5166414cf132d18a, 0xf3529f464d17945a, 0x258b162653993e54,
      0x18845d6175]))) (.leaf 0x188c5d816345420a7d)) (.fork (.leaf 0x150d3364c6b)
      (.leaf 0x13c74f089fe1eb079d))) (.fork (.fork (.leaf 0x4f8c959) (.leaf 0x1fa07e64df037b8bad))
      (.fork (.leaf 0x1fa3463d16d) (.leaf
      (words [0xf527ac75b03a809b, 0xd7f2ca4a6329309, 0x4e8dfa37dcdf036f, 0x253c139845d51674,
      0x9a666899a054314f, 0x1f9766c1]))))) (.fork (.fork (.fork (.fork (.leaf 0x4f14107)
      (.leaf 0xb29)) (.leaf 0x13aa4e813962cbc7ac)) (.fork (.leaf 0x187b3c6cee1)
      (.leaf 0x7e5d3c64645175336079c))) (.fork (.fork (.leaf 0xde32e2caff) (.leaf 0xd7d3144b25))
      (.fork (.leaf 0x1e53588d613) (.leaf 0x62297585d397485cf925849490002e8cb8f2d44b3527d47cc))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e3cb89) (.leaf
      (words [0xff27c49ea27a079d, 0x4ba32cf0a6d29849, 0xf94fca37c4c78319, 0x44df906141350423,
      0x3eb4f5d3c74e3938, 0x21613545951053ad, 0x7975e5561f97585d, 0x83220be7e8de75])))
      (.leaf 0x4dd924a4478d9a31b88ed)) (.fork (.leaf 0x750cbb3)
      (.leaf 0x5d8550d53b14af49111183cc0f283b58ed02eb4b992cf47a61e700b6))) (.fork (.fork
      (.leaf 0x324c90d) (.leaf 0x35ccc5a3124b2e28087aa)) (.fork (.leaf 0x15e344cd11f)
      (.leaf 0x4a54de02ca0a6229787a2)))) (.fork (.fork (.fork (.fork (.leaf 0x7979e5c)
      (.leaf 0x12b54a5cde23780cd9)) (.leaf 0x27909da27189bc1eb87a41e6875d)) (.fork
      (.leaf 0x13873b5ceb9) (.leaf 0x4fad2a637eccd92e64a6327fc7a6))) (.fork (.fork
      (.leaf 0x5864a63) (.leaf 0x61dd86f37d0de3)) (.fork (.leaf 0x1e654f853bf) (.leaf
      (words [0x992d18b3c2caca6b, 0x12a841410002e8cb, 0x87150c53c13d44e1, 0xc830df977e258905,
      0x87de0c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45d5173) (.leaf
      (words [0x521f387a7030c0b8, 0xeaf369cc7c2e88b, 0xf88fdc3f60fd23b5, 0x245e912e44b10533,
      0x2be4a99265495919, 0x713d14e193844e05, 0x5d6d7445cc17265c, 0x83097685d8975e])))
      (.leaf 0x7019bfc6fc8ca724787f2)) (.fork (.leaf 0x10393784d69)
      (.leaf 0x37e8b2129d0a6d27d479c))) (.fork (.fork (.leaf 0x3b549e1)
      (.leaf 0x4a9518645f51742c7ca60)) (.fork (.leaf 0x17654ad525b) (.leaf
      (words [0xd03ab49f527a8905, 0x8ff83fc0fd13c3ce, 0x9d924e461503b3fe, 0xc4aa129e4a292804,
      0x7465d1174058d12b, 0x1e6d6231]))))) (.fork (.fork (.fork (.leaf 0x2c8479b)
      (.leaf 0x4e393844de93702820a06)) (.fork (.leaf 0x12a94144fdb) (.leaf 0x12954644ba22ccc9fe)))
      (.fork (.fork (.leaf 0x12ab2e8cb2b) (.leaf 0x174e49610002edcba32d44b35)) (.fork
      (.leaf 0x1fa35dbd751) (.leaf 0x5d217445cf93d144b10002e64b512cccb2b29d48f8))))))

/-- A part of `db6_8`. -/
def db6_8_55 : Bank ℕ :=
  .fork db6_8_53 db6_8_54

/-- A part of `db6_8`. -/
def db6_8_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x201c805)
      (.leaf 0x4134bb62ca4b2029d4a63)) (.leaf 0x1f9179ade55)) (.fork (.leaf 0x57ccb47) (.leaf
      (words [0xf927a89c92564890, 0xca7529b4a5f280c9, 0x34cbb52e8cb272c7, 0xb3f58df5379cde03,
      0x18d461504d412503, 0xd93b04aed2b54aad, 0x74f9d2874913cd4e, 0x9d7e5df8979dde55,
      0x20c882f9f])))) (.fork (.fork (.leaf 0x11451f9c799) (.leaf 0x12b54610cd9)) (.fork
      (.leaf 0x16274134ff9) (.leaf 0x118645f9171455114a450112c44891183a8879c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f0d3c1) (.leaf 0x13d637e8b992c84a7427d49e11e887a0))
      (.leaf 0x79d9e6c378ca62)) (.fork (.leaf 0x184d370cdb1) (.leaf
      (words [0xb81ec47ae1eb0109, 0x9e0277880f1f307, 0x1ccb2929d4a6d27c, 0xf3b58df437b0dea3,
      0xfe53c84f1a3c50f0, 0x1d3bf4e212bb45c4, 0x833d8715da93d04f])))) (.fork (.fork
      (.leaf 0x44749f5) (.leaf 0x79dd2a04a7d18645f50463ab4bad2c7c7a6)) (.fork (.leaf 0x1fa34afd2a1)
      (.leaf 0x4a812954598df02eb4b1f27d49eb22d479c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37e8df837d8df4) (.leaf 0x1e6a37e8ba22984a0927fc79d)) (.leaf 0x1264496925049189fb))
      (.fork (.leaf 0x12693234c51) (.leaf 0x1f9e7e51f8b37b4a68))) (.fork (.fork (.leaf 0x49b490f)
      (.leaf 0x175558994a5364ca75)) (.fork (.leaf 0x1e5545c5167) (.leaf 0x12953780b992ca07a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x12550304099) (.leaf 0x13c5)) (.leaf 0x126644e890d))
      (.fork (.leaf 0x170f3b6ced1)
      (.leaf 0x4f4117f45d11733c84eb53ac8deb2e8cb982cd4b1f29d48b51e70798))) (.fork (.fork
      (.leaf 0x1f9f2a1ca69) (.leaf
      (words [0x8e2c7ca6322d47a0, 0x4dee3798cde2eb4b, 0xa912a04a7929c3c6, 0x79b13be4ad52a84,
      0x8331fa]))) (.fork (.leaf 0x1f9754354f7)
      (.leaf 0x1fa074a9bfe6b4987a5d396224f410494118eac2ca07b11ea87a4)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c84b1d) (.leaf 0x37e8bb62ca4a6b298079c))
      (.leaf 0x2cc0b262c70afe2bd0893)) (.fork (.leaf 0x6b9cbad)
      (.leaf 0x7e2588161e987861d104d41249eb))) (.fork (.fork (.leaf 0x21f720bc825)
      (.leaf 0x442d101)) (.fork (.leaf 0x13b3456d10b) (.leaf 0xf1c37e8df629d8a6c27848b4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x19b266c19ae66b19aa) (.leaf 0x2e60b8f27a87a6))
      (.leaf 0xde22e28a5e24c8806)) (.fork (.leaf 0x129f3c74ea7) (.leaf 0x3f60eac2ca079d))) (.fork
      (.fork (.leaf 0x531ca39) (.leaf
      (words [0x1f29ac7ba1e98109, 0x8ed43b28b3c2cacb, 0xfc0fee3fb0fd93b7, 0x353c14a5410cff63,
      0xf9961c174458614f, 0x1]))) (.fork (.leaf 0x18854f55391) (.leaf 0x7e613d04ab9295))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x4195061) (.leaf 0x53e14eb29b4107))
      (.leaf 0x58b16225860c6f23b87c2)) (.fork (.leaf 0x830ccd9) (.leaf 0x1f9c0e9))) (.fork (.fork
      (.leaf 0x37c4a6b) (.leaf
      (words [0x327e49ea27989c9, 0xccb032b8b272960a, 0xf7cfd83f58fd235a, 0xc4a21284440d0333,
      0x4ecd28]))) (.fork (.leaf 0x162f4aad251) (.leaf
      (words [0xe22e8cb472cc87ad, 0xfe23b24ea43a70c, 0xaf1295448911e447, 0xc54515004f5d2be4,
      0xc1c6bc19c4590162, 0x20cd8309fa079d1]))))) (.fork (.fork (.fork (.leaf 0x8ed1f04753)
      (.leaf 0x414904840f88be)) (.fork (.leaf 0x12513fc4fd5) (.leaf 0x4644cd82e88a60))) (.fork
      (.fork (.leaf 0x499cb25) (.leaf 0x4f0cde637807a3)) (.fork (.leaf 0x1e6d5d95747)
      (.leaf 0x2ed8ba32cc89eb))))))

/-- A part of `db6_8`. -/
def db6_8_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5)
      (.leaf 0x4a98df52e88ba02c74afd)) (.leaf 0x3ff8ed23698c7a2d387c9)) (.fork
      (.leaf 0x17632eb4b51) (.leaf 0x3ac8ea83578aff2bcc8af))) (.fork (.fork (.leaf 0x14e720147bb)
      (.leaf 0x4f2129c45c0dec)) (.fork (.leaf 0x187f414500d) (.leaf 0x12aa4a54b321ec07a3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58dd635) (.leaf 0x29d09ea))
      (.leaf 0x151654094f853914da53413724918fee)) (.fork (.leaf 0x11213b24ea1)
      (.leaf 0x4dd4c8731a09f4))) (.fork (.fork (.leaf 0x128929549fb)
      (.leaf 0x4a9917a414cdfa2e88b1f)) (.fork (.leaf 0x16334f75375)
      (.leaf 0x13c04a852953ad8dec37a8b33))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cbcf2d)
      (.leaf
      (words [0x7229d0a6a28209ea, 0x11723f6cdec37a8c, 0xded3704a792924a4, 0x45d4974853c13844,
      0x188]))) (.leaf 0x7511c186bb19c02ecc82c)) (.fork (.leaf 0x5cfcc79)
      (.leaf 0x12583b50bad2e64b8f2d44b21))) (.fork (.fork (.leaf 0x1aeb2564917)
      (.leaf 0x27989dc27209be)) (.fork (.leaf 0x13bd4a45237) (.leaf 0x129c4a54ce22cd0b29)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58fc0b9) (.leaf 0x13a3)) (.leaf 0x3cd0d6127688ae)) (.fork
      (.leaf 0x1f973cc4f1b) (.leaf 0x2e64b8f2ca0b1f28247ad))) (.fork (.fork (.leaf 0x111d2d1cb21)
      (.leaf
      (words [0x9c29c0a5e22d47a0, 0x4df437b0dea3360b, 0xf8fe33c84f133a9, 0x9463d167414104a4,
      0x75858b13e04f212b, 0x55d347021adc6211, 0x8331e7679d1e6b79]))) (.fork (.leaf 0x1f9958cd61d)
      (.leaf 0x53b13704460ba32e64b3d2cac8e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31acc69) (.leaf
      (words [0xf127a07cc1ee079d, 0xcb2929d0a6829849, 0xb10ec03a80df12e8, 0x53f6cede3b50eca3,
      0x17c418104d40ecfe, 0x6174e58b16224f5d, 0x82f9e75795587a5d])))
      (.leaf 0x4ed928a4578dda32b8929)) (.fork (.leaf 0x20cd2edcba1) (.leaf 0x13c94a852952ca47a3)))
      (.fork (.fork (.leaf 0xf3525648af) (.leaf 0x1fa07e5929e45c8f1a37b4109)) (.fork
      (.leaf 0x174545a512d) (.leaf 0x3198b3a23887b6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x833e0c9) (.leaf 0xde5)) (.leaf 0x4028ede3218b5a1f547ae1e9079a)) (.fork
      (.leaf 0x13dd3cb4eb5) (.leaf 0x2c7c9f4))) (.fork (.fork (.leaf 0x5d1ca61)
      (.leaf 0x4a9905337ecb2a2c7ca6a)) (.fork (.leaf 0x20c94f953d1) (.leaf
      (words [0xc823908bb1eb479c, 0xbad2e2cb3c29ac9, 0xf8cfd63f30ea5378, 0x8444904c4128fec3,
      0x3704a9518945a911, 0x5550d53c14ec5399, 0x20c37e25e6d79])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x12644989260497925c) (.leaf
      (words [0x2129d07c41ec00c0, 0x8ede2d70b502d18b, 0xf453cc4e2d246459, 0x661e987054594eb4,
      0x625188]))) (.leaf 0xce23360c2b)) (.fork (.leaf 0x1293378cd7f)
      (.leaf 0x129e4a5100a4000ff63fb0dfa3780b352ca4a6027d48b5))) (.fork (.fork (.leaf 0xfd127d49eb)
      (.leaf 0x7e71f927e25e7037b4de12e28a662978a5c251481b)) (.fork (.leaf 0x18874aad265)
      (.leaf 0x1622586961845f5167447103b3c3ceca3b10ea52e3cb472cac0b7)))) (.fork (.fork (.fork
      (.leaf 0x3ab47a5) (.leaf 0x45f917c45e9178)) (.fork (.leaf 0x13cb411cfe5)
      (.leaf 0x13e84f513ca3f88b33))) (.fork (.fork (.leaf 0x4e8cb35) (.leaf 0x13d54f0cde0)) (.fork
      (.leaf 0x1f8b61fd877) (.leaf 0x4f30df02ca4a7527d49e1))))))

/-- A part of `db6_8`. -/
def db6_8_58 : Bank ℕ :=
  .fork db6_8_56 db6_8_57

/-- A part of `db6_8`. -/
def db6_8_59 : Bank ℕ :=
  .fork db6_8_55 db6_8_58

/-- A part of `db6_8`. -/
def db6_8_60 : Bank ℕ :=
  .fork db6_8_52 db6_8_59

/-- A part of `db6_8`. -/
def db6_8_61 : Bank ℕ :=
  .fork db6_8_45 db6_8_60

/-- A part of `db6_8`. -/
def db6_8_62 : Bank ℕ :=
  .fork db6_8_30 db6_8_61

/-- A part of `db6_8`. -/
def db6_8_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6)
      (.leaf 0x4a84eaf37c0bb62ccca751e887a0)) (.leaf 0x1f97622d875)) (.fork (.leaf 0x4ee4b33)
      (.leaf 0x13d44ef93bc4ae92a64a5929245a8dfa37c0b332caca6229809e122fc107))) (.fork (.fork
      (.leaf 0x3aec7bb) (.leaf 0x4ee13b64ec93b0)) (.fork (.leaf 0x13d5414cfe3)
      (.leaf 0x13cc4aa92a445e0df437b0de62cd0b2b1ec07a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12964a512924a4128e) (.leaf 0x5459246490923e2cf4a741f380b6))
      (.leaf 0x10624160d6927988ba)) (.fork (.leaf 0x13813694d87)
      (.leaf 0x620575354014ec49111183fb0c682e8cb992d68b462cd48e4))) (.fork (.fork
      (.leaf 0xfdd28149eb) (.leaf 0x11363b78bad2e64b8f2d6cb2b)) (.fork (.leaf 0x199d4a5526d)
      (.leaf 0x1e7758b137a463d11c3c3ceca3b10ea52e3cb472caca6120bc0b7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31fcc79) (.leaf
      (words [0xf227a07cc1ee079d, 0xcb2929d0a6829849, 0xb10ec03a80df12e8, 0x53f6cede3b50eca3,
      0x17c418104d40ecfe, 0x3962c58894f64f5d, 0x82f9e75795587a5d]))) (.leaf 0x13be4a491663788933))
      (.fork (.leaf 0xd73311cc29) (.leaf 0x118445acde12eb4b8e2c84a6b))) (.fork (.fork
      (.leaf 0x3f648bd) (.leaf 0x13df4610cd9)) (.fork (.leaf 0x174f45cd12d) (.leaf 0xf123c40f0e))))
      (.fork (.fork (.fork (.fork (.leaf 0xeb1) (.leaf 0xb982ccc7a6))
      (.leaf 0x4e4100c3b80c882d707d31e9079a)) (.fork (.leaf 0x14a33b14ebb)
      (.leaf 0x123930a89fa1e88099))) (.fork (.fork (.leaf 0x5d44a6b)
      (.leaf 0x13da4ad12b24ab1185338ccd63144b1f2814798)) (.fork (.leaf 0x20cf4fad3d7) (.leaf
      (words [0x3c2cd4a751f307b1, 0x900037c0ba32e64b, 0x94917444b1126411, 0xe54313d04e112584,
      0x87a5d397485d1173, 0x20c37e81f977e25]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d49f1) (.leaf 0x188461f98745d497485cf9053410cc6829ac7b01e98109))
      (.leaf 0xffa3b387cd)) (.fork (.leaf 0x176d2ed4b53)
      (.leaf 0x4f313c84f093bd4a6904a40e4dfa37d8df53380b8f2cb8b1f29889e11e80798))) (.fork (.fork
      (.leaf 0x161520147bf) (.leaf 0x464118645f117245a113644b11224460b1f)) (.fork
      (.leaf 0x189b419500b) (.leaf 0x3c70de72e8cb3527ac8b51ec07a7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x590d63d) (.leaf 0x3788de02e8cb3229d07a6))
      (.leaf 0x5db17585d3973a5cc17264e1125840000c3)) (.fork (.leaf 0x11353b74ea1)
      (.leaf 0x13e14ab8ce327e09ee))) (.fork (.fork (.leaf 0x1297298c9ff) (.leaf
      (words [0x6128208ba22e07b0, 0x8cd82e3cb1f29d0a, 0xc40f0a3a90dec37a, 0x340f0fe23f70f263,
      0x2a645ed173459905, 0x7e41]))) (.fork (.leaf 0x163d4f95377)
      (.leaf 0x83312a82e8ca7528249eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f3cfcb)
      (.leaf 0x4e1137b4dc0fdb37c4a7729d0a6a28209ea)) (.leaf 0x29d8a6c29889c7)) (.fork
      (.leaf 0x5d24c79) (.leaf 0x12a037c0bad2e64b8f2cd0a742984a0927d49e1))) (.fork (.fork
      (.leaf 0x1d43256492b) (.leaf 0x3148b2628149fe27f09fa1e88099)) (.fork (.leaf 0x13c94a75239)
      (.leaf 0x831587758cd62e58b161c4f453cb415d0493fd8ff03f94109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d040c1) (.leaf 0x13de4f41052)) (.leaf 0x4f70d8928107ac)) (.fork
      (.leaf 0x20c33ca4f21) (.leaf 0x4648bad27d079c))) (.fork (.fork (.leaf 0x11372d6cb21)
      (.leaf 0x20c64f0d17c3c90dfa37d0de63388b3529d4a6028207b0)) (.fork (.leaf 0x1fa158fd61d) (.leaf
      (words [0x3c2c7ca7529789eb, 0xcce32e64b502d18b, 0xa791714599046379, 0x5d217444f453cd4,
      0x79a187])))))))

/-- A part of `db6_8`. -/
def db6_8_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2220886)
      (.leaf 0x4f54bb62e38b3229d47b0)) (.leaf 0x20c17e55f8b)) (.fork (.leaf 0x5844b47)
      (.leaf 0x1e5337a8b892998109))) (.fork (.fork (.leaf 0x117b206c799)
      (.leaf 0x13bd45a91663798de2)) (.fork (.leaf 0x16374174ff7)
      (.leaf 0x13de4f413cd4eb13a24e613844de93703ad87aa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f353c9) (.leaf 0x37e8b992984a0927d49eb)) (.leaf 0x7e81f9637aca6a)) (.fork
      (.leaf 0x187937b4db1) (.leaf 0x138a4e20fe53220b3524148b51f587b11eb87a4))) (.fork (.fork
      (.leaf 0x44dc9f5) (.leaf 0x61e1871410d03b29ac9e9)) (.fork (.leaf 0x20c54acd2a9)
      (.leaf 0x4f0116b3ad8cd92ca0a7427d079c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf9) (.leaf 0x13d64f453c64f0d2b54598dfa37a8cd92cac9eb22d479d))
      (.leaf 0x138e4e1137a4dc0a05)) (.fork (.leaf 0x12bb337cc53)
      (.leaf 0x12953798b352ca49f527807a0))) (.fork (.fork (.leaf 0x4a8c945)
      (.leaf 0x1628587961423c47be)) (.fork (.leaf 0x1e6d4615163) (.leaf 0x12953780b282c7c9f5))))
      (.fork (.fork (.fork (.fork (.leaf 0x499c09b) (.leaf 0x5d38df12e607a6))
      (.leaf 0x4f692ae334894f)) (.fork (.leaf 0x17513c64ecf) (.leaf 0x1e744a5916a459903c3788a61)))
      (.fork (.fork (.leaf 0xc3f2c4caf5) (.leaf
      (words [0x1f298c9fb22d4798, 0x8bad2e38b2a2ca0b, 0x7b8de63784cde30a, 0x440f0fe33c68df83,
      0x2a64a7929c463d04, 0x593c84f193c44aa9, 0x7e2de7479553eb4f, 0xcc8309fa07e71f9a, 0x20])))
      (.fork (.leaf 0x1fa354454f1) (.leaf 0x79553d037c0bb62cc89eb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2cacb27) (.leaf 0x1d347021adc66c0bb72ca4a6d28249e9))
      (.leaf 0x3ac8ea83a78d5e30c88b1)) (.fork (.leaf 0x6fbcb8b)
      (.leaf 0x1fa074a9bfe6b493ca4a7904629ac107))) (.fork (.fork (.leaf 0xa6924f4889)
      (.leaf 0x2a148871d6c753)) (.fork (.leaf 0x14a54485117) (.leaf 0x4a912953780b992ca07a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x6b2dac7) (.leaf 0x7e8d87e61e98745db97525458bb72d18109))
      (.leaf 0xdf42e70a702510818)) (.fork (.leaf 0x12a13c54ead)
      (.leaf 0x174e4e112584000bb52e8cb51))) (.fork (.fork (.leaf 0x539ca5d)
      (.leaf 0x40f903c2e24b1122ec891)) (.fork (.leaf 0x199d4f05399) (.leaf 0x13d04a54a6c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4495121)
      (.leaf 0x174e4f593874000fe53c84eb63ad0bb72d44b291eb879a)) (.leaf 0x58b96245868c7523c07c4))
      (.fork (.leaf 0x833cce1) (.leaf 0x7e24de22e28a5e206c753))) (.fork (.fork (.leaf 0xea927e49db)
      (.leaf 0x7e8de777955874590161c53c94f053992bc4640f383c64f13338cbb529ac9e1)) (.fork
      (.leaf 0x163d4ae524b) (.leaf 0x116837b0dea2edcba32e3cb2828207b0)))) (.fork (.fork (.fork
      (.leaf 0x947206c753) (.leaf 0xcdc33489c6)) (.fork (.leaf 0x12654034fdb)
      (.leaf 0x7e51f924f953d04aed2a04a7929248dd16637c4de22e70a682998a611ea87a0))) (.fork (.fork
      (.leaf 0x49dcb29) (.leaf 0x186f3c3cee03b78de3)) (.fork (.leaf 0x1e735dad743)
      (.leaf 0xbb62cc8b2a27d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_65 : Bank ℕ :=
  .fork db6_8_63 db6_8_64

/-- A part of `db6_8`. -/
def db6_8_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eec7b7)
      (.leaf 0xba32e64b2b2c80a6328249ff)) (.leaf 0x1abb663d97b)) (.fork (.leaf 0x536cb3d)
      (.leaf 0x79dd9ba66c13c149b114029b4a3927a49e1))) (.fork (.fork (.leaf 0x3fdc7c5)
      (.leaf 0x7ac1e88798)) (.fork (.leaf 0x15014144fed) (.leaf 0x7e6519145c11674114dec27d4797))))
      (.fork (.fork (.fork (.fork (.leaf 0x4af52bb) (.leaf 0x2e3cb2a29d0a08))
      (.leaf 0x176a5d80da523d87ca)) (.fork (.leaf 0x1617378cd9d)
      (.leaf 0x79acdfa2ca4a7629d4a0227d47b1))) (.fork (.fork (.leaf 0x103329649e9)
      (.leaf 0x62118705d793db44d90023fb8fe53b78bb72e64b5b2caca0927a89e8)) (.fork
      (.leaf 0x1e754afd295) (.leaf
      (words [0xb81eb87ab1e9079a, 0x8af1f587cc1f087, 0x69ccd83358b34281, 0x14e0500a4010eb83,
      0x70f4f953b84ed939, 0x18605cf173a5ce1])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x364cd91) (.leaf 0x2ca4a7429b4a61282079d)) (.leaf 0x8fe23d08ea2380889)) (.fork
      (.leaf 0xfe93194c3d) (.leaf 0x4a58b8e2cc8b1f27847a3))) (.fork (.fork (.leaf 0x44e4903)
      (.leaf 0x61fca74)) (.fork (.leaf 0x188745fd139)
      (.leaf 0x4f092aa45a0ea237e8b992ca0b1f27ac7b0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4404099) (.leaf 0x12a137a8b8f2c7ca6d27d47a6)) (.leaf 0x40107d7)) (.fork
      (.leaf 0x15133cd4ebb) (.leaf 0x5da1384496112c31f0c7a2d380b9))) (.fork (.fork
      (.leaf 0x624ca87) (.leaf
      (words [0x1f29ac9f522d47b0, 0xcde62eb4b992e38b, 0xa5d1753ab0ea637a, 0xc83193d74a9529d4,
      0x20c]))) (.fork (.leaf 0x1e5353e54e7)
      (.leaf 0x74a9bfe6b493d04a9516940f8f133ab0bb62e88b282c7c9eb22f87b1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x298ca5f)
      (.leaf 0x1e777071af0671164058492bc41850393fecf38338ca61)) (.leaf 0x104e3c88df62e7881b))
      (.fork (.leaf 0x189b2ed4b5b) (.leaf 0x4f793ca4f013844de93703ad8b33))) (.fork (.fork
      (.leaf 0x19871fcc7df) (.leaf 0x3c48de62e389eb)) (.fork (.leaf 0x20cf417d04d)
      (.leaf 0x4f0116b416503b3ae4de63780ba22ccc8b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5dbd76b) (.leaf 0x2e60b8f28209ea)) (.leaf 0x35f8c522c989fa1e8809b)) (.fork
      (.leaf 0x11933ce4ea3) (.leaf 0x129f37c4ba227ac109))) (.fork (.fork (.leaf 0x139528d4a03)
      (.leaf 0x13c84a7117b3c38df42e48b8a2998a5e22ec799)) (.fork (.leaf 0x175b4f5d387)
      (.leaf 0x4a54bb62e8c9eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x403500b)
      (.leaf 0x4af116940f4b982ca4a6122fc79c)) (.leaf 0x117845b91643124796)) (.fork
      (.leaf 0x189b338cc89) (.leaf 0xd7d35ccc29))) (.fork (.fork (.leaf 0xb9f29cc9bf)
      (.leaf 0x82f9f9e7e49e72337ccd92a1c75d)) (.fork (.leaf 0x150d4ad5247) (.leaf
      (words [0xaa1e907a21e74099, 0xa6627e89ea271c7, 0xe78b932e28b332c7, 0x37c4dec3348bb02,
      0xf9c4110fcc3c3cea, 0x1]))))) (.fork (.fork (.fork (.leaf 0x6b0c0e1) (.leaf 0x6af47df))
      (.fork (.leaf 0x1173411cfd1) (.leaf 0x79d13c645e505037e0de62e20a6a28249ff27a8099))) (.fork
      (.fork (.leaf 0x117d2e84b1f) (.leaf 0x13c337e8de63780ce32988107)) (.fork
      (.leaf 0x18775d2d70f) (.leaf
      (words [0x3c2cacb1f29d49eb, 0xceb92e3cb502d18b, 0xe213844df92a9459, 0x85cf93d14f0d38e4,
      0x61e98745d3974])))))))

/-- A part of `db6_8`. -/
def db6_8_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c909) (.leaf 0x2ed8b282c84a74))
      (.leaf 0x3f58eaa35f8c522c987a7)) (.fork (.leaf 0x5cccb51) (.leaf 0x12672ca8b28))) (.fork
      (.fork (.leaf 0x13791f047ad) (.leaf 0x7e24a67206c753)) (.fork (.leaf 0x175f415cffd)
      (.leaf 0x464516e37b0b33)))) (.fork (.fork (.fork (.fork (.leaf 0x150c54295085419504)
      (.leaf 0x7955878410cc6829dca7427a810902dc099)) (.leaf 0x5d8974e5d117305c9971c496112c3b500c1))
      (.fork (.leaf 0x7e6cdf1) (.leaf 0xc692cf87ba))) (.fork (.fork (.leaf 0x48fc9f9)
      (.leaf 0x461917d4130b1f)) (.fork (.leaf 0x15094f7536f)
      (.leaf 0x20cf79dd63f58713e54de91893fd8f2f3afcea53348b1f22d47ba1e9079c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b7cedb) (.leaf 0x116637e8a7729d079d))
      (.leaf 0x18965da963e5448a87)) (.fork (.leaf 0x584cc71) (.leaf 0x103a37b48bf))) (.fork (.fork
      (.leaf 0x14eb24cc8e3) (.leaf 0x45e0de033789ee1e80796)) (.fork (.leaf 0x1fa14645173)
      (.leaf 0x49c126637e8df035fcb29295c0e0)))) (.fork (.fork (.fork (.fork (.leaf 0x52b40c1)
      (.leaf 0xb35)) (.leaf 0x3c80f1630cc8ae)) (.fork (.leaf 0x187f3c9cedf)
      (.leaf 0x7e5d2b04a7129a4620cd82cac9ff1e88099))) (.fork (.fork (.leaf 0xe972c4cb09)
      (.leaf 0x4f0cde71e84799)) (.fork (.leaf 0x1e5d58b5613)
      (.leaf 0x79c9e68795573e4a94df12ed8b8f2cf0b1f29d4a6d27ac107)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e88ba02e78b9c) (.leaf
      (words [0xea27a07cc1ee079d, 0x4a612810a0227c89, 0xe8cb292c84a7429b, 0x43b78ec43a80df12,
      0x4d411903b3f94fd, 0x1137e4de91794185, 0x54053d74f1d38e4e, 0x555d6174858b161c,
      0x82f9e757975e]))) (.leaf 0x137c494112431d08f1)) (.fork (.leaf 0x1e552e54b8b)
      (.leaf 0x4a8529537e8b2929d47a3))) (.fork (.fork (.leaf 0x3a748af)
      (.leaf 0x136c4900d9031908e4)) (.fork (.leaf 0x1613459d125) (.leaf 0x3b74d61)))) (.fork (.fork
      (.fork (.fork (.leaf 0x79dde71) (.leaf 0x2ed8b99)) (.leaf 0x44d912c44891183f38ea22c78797))
      (.fork (.leaf 0x13a73be4eb7) (.leaf 0x1237464919044351033a84cd22eb0a0527d09f2))) (.fork
      (.fork (.leaf 0x588ca6d) (.leaf 0x12b948dceab3348c5130a8b9d28149fe27f09e6206c7a3)) (.fork
      (.leaf 0x1e754fad3c1) (.leaf
      (words [0x3c27208e422ec7ad, 0x8fcc3a94bad2e2cb, 0x461112414cfec3f5, 0x74f1d370462517b4,
      0x4f653c14ec53993d, 0xb5e5554354fc53e1, 0x20c379])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45fd17b) (.leaf
      (words [0xce1f107aa03000b8, 0x89f423c08ba22e07, 0xccca7729d0a0927f, 0x731f0ba22e3cb522,
      0xeaf3a80dfa37b0da, 0x70fd83f48fce3b50, 0x459912c414cfe23f, 0x9e4a4d2504921246,
      0xd3bc4e453864a812, 0x90963c58d1632544, 0xf5d117305c9971c5, 0x8335fa061c176])))
      (.leaf 0x8309f9679a8cd3)) (.fork (.leaf 0x110335fcd75)
      (.leaf 0x45c1166379ccd82e8cb322ca4b2129889f5))) (.fork (.fork (.leaf 0xef3290c9df)
      (.leaf 0x4f5d2a64a9529245c4bb628207a7)) (.fork (.leaf 0x186d4a4525f)
      (.leaf 0x62118704e3938844d8ede3218b992d6cb2b)))) (.fork (.fork (.fork (.leaf 0x2cd47af)
      (.leaf 0x13aa4e813962cc87ac)) (.fork (.leaf 0x12bf4194fd9) (.leaf 0x13ca4644ba22cc8a60)))
      (.fork (.fork (.leaf 0x12b52eb4b2b)
      (.leaf 0x20cc74d1c086b713c34a9929245f917445a905037c0b342ca8a75)) (.fork (.leaf 0x20c55d8d753)
      (.leaf 0x4f793cc4aa517a40f8de72e8cb332cac9f427ac798))))))

/-- A part of `db6_8`. -/
def db6_8_68 : Bank ℕ :=
  .fork db6_8_66 db6_8_67

/-- A part of `db6_8`. -/
def db6_8_69 : Bank ℕ :=
  .fork db6_8_65 db6_8_68

/-- A part of `db6_8`. -/
def db6_8_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e7479b) (.leaf 0x13e44af4ce3))
      (.leaf 0x20c3622d87f)) (.fork (.leaf 0x13d52e84b33)
      (.leaf 0x13ca4f0d29e3f38f1d3c68dec379cb1e29aca081e80107))) (.fork (.fork (.leaf 0x3f3c79d)
      (.leaf 0x66c99b066b99ac)) (.fork (.leaf 0x13e94194fe5)
      (.leaf 0x1f99464517e45c116e45b104637b09f41e70107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4aa52a5) (.leaf 0x13c04e1137a4dc0ea22e60b332c84a7427d49eb))
      (.leaf 0x13e64f70d8728107ac)) (.fork (.leaf 0x14d3373cd91)
      (.leaf 0x12943798b992cd4b2929b09f5))) (.fork (.fork (.leaf 0x3fec9eb)
      (.leaf 0x13cb41210444108fe5)) (.fork (.leaf 0x1d434aed28b) (.leaf
      (words [0xb01eb87ac1e9079a, 0x7d61f307c21ee07, 0xd58b3428108af1f6, 0x3ae0cd83358b5c2,
      0x38b4df4ff63fd0ff, 0x1894578d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3364cd3)
      (.leaf 0x174e4e112584000bb72e8cb51)) (.leaf 0x13e04ad1188336094f)) (.fork
      (.leaf 0xeab314cc35) (.leaf
      (words [0x7529a49c923e07cc, 0x8cd331b8c6430a0a, 0x3d918545e517337b, 0x77e2d74e5d116225,
      0x1f9])))) (.fork (.fork (.leaf 0x103524b48bf) (.leaf 0x22ec890)) (.fork
      (.leaf 0x176b463d12b) (.leaf 0x162e58b16264f4537c4de80b9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f5c09b) (.leaf 0x13be4ef12ba4a8117d40f0dea3798b332ca8b2829a8a6327d07a41e8879c))
      (.leaf 0x7521d3e37e0dee3790dd7295892a)) (.fork (.leaf 0x14f93c64ebb)
      (.leaf 0xde62e38b3527fc9f527807a0))) (.fork (.fork (.leaf 0x619ca57)
      (.leaf 0x3ad4ea93624d75)) (.fork (.leaf 0x173f539d4af) (.leaf 0x163e58f163923b08ea))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x290ca3f) (.leaf
      (words [0x9429d0a66282079d, 0x8de02ed8ba22e80b, 0xc98f2437c0dee378, 0xc7e498754f2cfdf3,
      0x8325f9]))) (.leaf 0x10383c30de02e20805)) (.fork (.leaf 0x18772e4cb57)
      (.leaf 0x4644b2e2c98b1f))) (.fork (.fork (.leaf 0x173f20147cf) (.leaf 0x4e247b0)) (.fork
      (.leaf 0x1f894135043) (.leaf 0x16184938eca37c0bad2d1cb21)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4574f) (.leaf 0x162f)) (.leaf 0x1d70752)) (.fork (.leaf 0x11713c54ea5)
      (.leaf 0x4f5529f37c49f51e64109))) (.fork (.fork (.leaf 0x4dd4a03)
      (.leaf 0x13cd4ef0f213c74eb63ad07aa)) (.fork (.leaf 0x17494f2d383) (.leaf
      (words [0x227ac8e41e9c7a4, 0xb242c7ca662984a, 0xed0b9c2e60b962e2, 0xa3aa0cd63140bb62,
      0x1894184fd43c3ceb, 0x1d37a4ae52a54a55, 0x5d2161c53d93db4f, 0xcf830df9279dde6c, 0x20]))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f94fe3) (.leaf 0x79d57605d7973f58f16375398a61))
      (.leaf 0x37e8df03798c2b)) (.fork (.leaf 0x61c4c89)
      (.leaf 0x3f58fcc3adceb43aa8ea83a80afd2bd48af))) (.fork (.fork (.leaf 0x21f5256494f)
      (.leaf 0x176c5d6174e5ce97305c993844961000)) (.fork (.leaf 0x14ed4a55247)
      (.leaf 0x1e744f0d29548dd10b440cf363a5cb2929b0a6a27ac796)))) (.fork (.fork (.fork
      (.leaf 0x61e4109) (.leaf 0x3a40df)) (.fork (.leaf 0x113b4054fd1)
      (.leaf 0x1191379ccd82e8c7a6))) (.fork (.fork (.leaf 0x4584b1f)
      (.leaf 0x1f894f213c337d8de63784ce32e38b3522d48051e60797)) (.fork (.leaf 0x20c558dd62d)
      (.leaf 0x17524f4537e401cfe531f8b5229d49eb1f380c3))))))

/-- A part of `db6_8`. -/
def db6_8_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e1)
      (.leaf 0x187a5d3962258614f62ed8b8f2c849ff)) (.leaf 0x3f38ea22c78797)) (.fork
      (.leaf 0x16272e8cb47) (.leaf 0x67119b066593984a551672c7ca6d28e49e9))) (.fork (.fork
      (.leaf 0x12651f647a7) (.leaf 0x13c34598de7)) (.fork (.leaf 0x173f40ed003)
      (.leaf 0x119145b8f2137b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4fad3e9)
      (.leaf 0x2ca0a0927ac9e1)) (.leaf 0x833a0c437dca76)) (.fork (.leaf 0x1e5d37d4de1)
      (.leaf 0x14ec5399293490d16b440c9f5))) (.fork (.fork (.leaf 0x116b298c9f5)
      (.leaf 0x79ccb89297c82f)) (.fork (.leaf 0x14ed4f05371)
      (.leaf 0x79dd4e6463d18940fcdf837b8de43740dc636f0d6a30fcbb329849f527ac933))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3adceb5) (.leaf 0x621187a498d19345a51393364c861f5879d))
      (.leaf 0x18745d2161c53c0a6b)) (.fork (.leaf 0x53b4c6b) (.leaf 0x3f38b992ca0b1f27d47ac)))
      (.fork (.fork (.leaf 0x4e3c905) (.leaf 0x2e38a61)) (.fork (.leaf 0x1f8945e516f)
      (.leaf 0x129537c0de7338cb982ca4a75)))) (.fork (.fork (.fork (.fork (.leaf 0x4dd40b7)
      (.leaf 0xde6)) (.leaf 0x622975e58c8a7b)) (.fork (.leaf 0x176b3cd4ecf)
      (.leaf 0x1f974a9529d464517537accd82c809f5))) (.fork (.fork (.leaf 0xd7d2c94afd)
      (.leaf 0xa85256c750)) (.fork (.leaf 0x175558a55d9)
      (.leaf 0x13d04f3518645a8dec37a8de63788b1f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d44b4d) (.leaf
      (words [0x2129849ff27a89e8, 0x4ede3218bb72e8cb, 0xe2137a40ecfee3f9, 0x358895014fad38e4,
      0x1e7561e964]))) (.leaf 0x4db92424458d9231988e1)) (.fork (.leaf 0x7484b8f) (.leaf
      (words [0x2929d49f01e60107, 0x111237acde72e70b, 0x4b1126448911c446, 0x34f292a14a551894,
      0x20c])))) (.fork (.fork (.leaf 0xb9f251c893)
      (.leaf 0x1f965d3962253d93cc4a99295461916837c0b992cc87a7)) (.fork (.leaf 0x14ff45ed117)
      (.leaf 0x4f012a64a79296378cde02ca0a621ec07a21e8079c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x707dc1d) (.leaf 0x13cb462517e3c74ea32e60a6327a879c)) (.leaf 0x7d81f387c41ec009a))
      (.fork (.leaf 0x12bb3cdceab) (.leaf 0x12a045e0df02cd0a6d1ec07a6))) (.fork (.fork
      (.leaf 0x5414a7d) (.leaf
      (words [0xbf1ee07ae1e90753, 0xcb1f29d89e027709, 0x7ecbab2e64b5b2ca, 0xa4010ffa3fc0fe53,
      0x388414d048411900, 0x187c61e98704f1d, 0x83]))) (.fork (.leaf 0x1d2d4f353b9)
      (.leaf 0x4a9529f3c70f183c58f143ab0eaa3a988ae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45a5167) (.leaf 0x12b8499125a49412461e887a0)) (.leaf 0x66a99a06658c91)) (.fork
      (.leaf 0xf1937b4d61) (.leaf 0x1e5337a8ba22e38a76))) (.fork (.fork (.leaf 0x3b149dd)
      (.leaf 0x7955874586161453c917140ed0053fb0ec03790de02c7ca6b297c811201475b)) (.fork
      (.leaf 0x174f4a7d259) (.leaf 0x13bc4a80df02c7c9f527a879c)))) (.fork (.fork (.fork
      (.leaf 0xa67203c75b) (.leaf 0x6fa5991)) (.fork (.leaf 0x129f4124fd9)
      (.leaf 0x12954644dfa2e88b8f))) (.fork (.fork (.leaf 0x12972e3cb2b)
      (.leaf 0x4f0d16e3c90de73364ba32cc879d)) (.fork (.leaf 0x1f995d8d74f)
      (.leaf 0x1e744f593cc4aa4b3329d49f527ac8e4))))))

/-- A part of `db6_8`. -/
def db6_8_72 : Bank ℕ :=
  .fork db6_8_70 db6_8_71

/-- A part of `db6_8`. -/
def db6_8_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f5c7d5)
      (.leaf 0x3ac8ea82c4cb072bcc8af)) (.leaf 0x1e77750dd21)) (.fork (.leaf 0x150b2eb4b3d)
      (.leaf 0x4f593d045cd0503c90df037b8ba32cacb1f29d4a6a))) (.fork (.fork (.leaf 0x111b1eec79d)
      (.leaf 0x4f412a445e0df4)) (.fork (.leaf 0x161d410cff1) (.leaf 0x464517e45b904537b0797))))
      (.fork (.fork (.fork (.fork (.leaf 0x139a4e613964e51392)
      (.leaf 0x58495134a7cec337e8b2a29d09f427a80b7)) (.leaf 0x7511d3a3764a5224987fa)) (.fork
      (.leaf 0x1735376cda7) (.leaf 0xb2928089f5))) (.fork (.fork (.leaf 0x10612a149e5)
      (.leaf 0x15124184ff02d6c9e91ec009a)) (.fork (.leaf 0x1f974ab52a1)
      (.leaf 0x189461e9870617185261211363b78905))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3794de3) (.leaf 0xa7429849ff278479d)) (.leaf 0xee03b58ecc3b089e1)) (.fork
      (.leaf 0x115d32b4c49) (.leaf 0x2ca4b1f27ac7a3))) (.fork (.fork (.leaf 0x49248f1)
      (.leaf 0x58a161e5850c6e23c47be)) (.fork (.leaf 0x1bf3459d153) (.leaf 0x12953780b28298c7a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x1177) (.leaf
      (words [0x2b2c7ca6c2820a06, 0x8ce03190b982d68b, 0x6151714134f2137b, 0x64e213844de91924,
      0x4f04f453cc4f213c, 0x7e8d74e5889]))) (.leaf 0xeb23aa0d5e30c88b5)) (.fork
      (.leaf 0x16293c84ec7) (.leaf
      (words [0x6827e09ee22b8107, 0xcbb62e70b8929c0a, 0xaccdf437acde2338, 0x57e51e7679d1e723,
      0x21f])))) (.fork (.fork (.leaf 0x1d2b29b4a57) (.leaf 0x13bf4aa0eb62eb4b8e2ccca6027ac7b0))
      (.fork (.leaf 0x1e75544d4e7) (.leaf 0x4f40df02ca8a6d27d47b1)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2bd0af2)
      (.leaf 0x4af12a04a2928049d9262496124e45b904d4124fd83f38fcc37d8df037a8796))
      (.leaf 0xa0227e09ee2718887)) (.fork (.leaf 0x6b34b93)
      (.leaf 0x12aa4a8529645b8f193c4cdec37a8de622d47a3))) (.fork (.fork (.leaf 0x1e5f206c807)
      (.leaf 0x12ba464cb21)) (.fork (.leaf 0x1293459d103) (.leaf 0x14f64dc0fec2edcba32cf4b2b))))
      (.fork (.fork (.fork (.fork (.leaf 0x624588d) (.leaf 0x62293db2d1cb3328248f61f607a6))
      (.leaf 0x36f8c9228e890e)) (.fork (.leaf 0x12633b84ead) (.leaf 0x17585d392584000bb52d44b35)))
      (.fork (.fork (.leaf 0x13c529aca09)
      (.leaf 0x48dd1033fe8ff03f30ea03378cd42ec8b1c28148ae1f587ae1e90797)) (.fork
      (.leaf 0x187b4f2d391) (.leaf 0x5d3974458896184e1117d44890003b50eca2edcbab2d68b3c2cac7a6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x411d045)
      (.leaf 0x174e5d317484f1d3864e113824df925a496117544b100031f0bb72d448f8))
      (.leaf 0x53f94f453a8c6523887b6)) (.fork (.leaf 0x7e44cd5) (.leaf 0x663c7fb))) (.fork (.fork
      (.leaf 0x3724a43) (.leaf 0x4a9d2a44a69178378079c)) (.fork (.leaf 0x161d4a7d24b)
      (.leaf 0x459cb8f2d68b502c7ca6127d40b7)))) (.fork (.fork (.fork (.leaf 0x794c107)
      (.leaf 0x104440e88ba)) (.fork (.leaf 0x1191419cfcf) (.leaf 0x119137eccd82e3ca60))) (.fork
      (.fork (.leaf 0x12492d1cb2b) (.leaf 0x13c337ecde63780b8f27d07a3)) (.fork
      (.leaf 0x1e555d25745) (.leaf 0x1f9979558905d3974a5d217405cf96385848bad2cf0a61))))))

/-- A part of `db6_8`. -/
def db6_8_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6)
      (.leaf 0x61f916a3ce0f1c37e8de02ed8ba22cccb2029aca601e74107)) (.leaf 0x3fd0ec83670c702d107bf))
      (.fork (.leaf 0x174f2e64b51) (.leaf 0x3cd8f2c27708b0))) (.fork (.fork (.leaf 0x13db208c7ab)
      (.leaf 0x1f8b797493d)) (.fork (.leaf 0x1875410d00b) (.leaf 0x11912c84a0927fc79d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x589561f) (.leaf 0x400cb8f2d18a7427a80c3))
      (.leaf 0x1fa079d1c1c6bc19c45db164054512bc4640f38)) (.fork (.leaf 0x105f3cd4e97)
      (.leaf 0x150c4dd5189321cb50))) (.fork (.fork (.leaf 0x49949fd)
      (.leaf 0x7e81f964f812a6464503c3f38dfa37d0dee3378cdc2cd4b1f29dc9e11ec07a2)) (.fork
      (.leaf 0x16254f3537d) (.leaf 0x4aa916837e8dec37a8bb72e8cb8f2ca0b2029889f527ac7b0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c6cf19)
      (.leaf 0x1e7558494f053993704910f0f3b00eba3a8cc8631c8a611e9879c))
      (.leaf 0x128449e92704998b29)) (.fork (.leaf 0x16353354c71) (.leaf 0x20c24f4119145fca74)))
      (.fork (.fork (.leaf 0x174b24ec8f5) (.leaf 0x461d17d3a88b1f)) (.fork (.leaf 0x20cf464517d)
      (.leaf 0x4aad2a64a54b342ca4107)))) (.fork (.fork (.fork (.fork (.leaf 0x58540b7)
      (.leaf 0x1141)) (.leaf 0x19a06658c91)) (.fork (.leaf 0x1e6d3cc4f13)
      (.leaf 0x4f0919145d4dfa3360b992ca8b1e))) (.fork (.fork (.leaf 0x40b4b13)
      (.leaf 0x3f78fd43f28f0f3ac8ea83388cde30a8b9e2e508b5)) (.fork (.leaf 0x1e775905619) (.leaf
      (words [0x7527ac90223e0819, 0xcb8f2d18b3c2cd4a, 0x98925844d912c2e8, 0xa61d174e5d2173e4,
      0x20c361f987]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30d0c32) (.leaf
      (words [0xf227a87cc1ee079d, 0x4b2129d0a6d29849, 0xa80df12e8cb342ca, 0xb3f94fd43b78ec43,
      0x171418504d411903, 0x5d3c7461917c45e5, 0x5d2162c58713e04f, 0x82f9e75])))
      (.leaf 0x139049911383220905)) (.fork (.leaf 0x1f9d2ec4b93) (.leaf 0xedd36c4c85))) (.fork
      (.fork (.leaf 0xecd23c48b5) (.leaf 0x1e744efd29745c903c3c68ede3b50eca3b00df027fc9f5)) (.fork
      (.leaf 0x16354615121) (.leaf 0x539cde7)))) (.fork (.fork (.fork (.fork (.leaf 0x7e85f9f)
      (.leaf 0x20c3)) (.leaf 0x4e112584000ed431f0b501f2c79a)) (.fork (.leaf 0x13c93c54eb9) (.leaf
      (words [0xbf1e9c7a21e80797, 0xa6c28249f527a88, 0xa90cd92e64b8f2cd, 0x4ef523945eceaa3,
      0x833d3d])))) (.fork (.fork (.leaf 0x5cc4a4d) (.leaf 0x4a907a0041c099)) (.fork
      (.leaf 0x1f9d4f953c7) (.leaf 0x79553d04ab92a53c3cdf02ed8b992cc89eb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1250493924c4929248)
      (.leaf 0x164258f163254595104fad38b4e1d0644178ffe3f94a0223e87aa)) (.leaf 0xbb02e98afd26f0890))
      (.fork (.leaf 0x12393624d7f) (.leaf 0x1174379cb352ca4a6b28149f5))) (.fork (.fork
      (.leaf 0xf1d29b49e1) (.leaf 0x12a645f917845c516e45990533f88fdc37e8de22ed8a7729848b81ea87a3))
      (.fork (.leaf 0x18814aa525d) (.leaf 0x12963f88dfb2e64b3327f87a6)))) (.fork (.fork (.fork
      (.leaf 0x32247d7) (.leaf 0x40d103240b902c)) (.fork (.leaf 0x13c140f4fe3)
      (.leaf 0x4aad2964a50eac3a98dfa2e888be1e887a0))) (.fork (.fork (.leaf 0x13892d6cb35)
      (.leaf 0x4f553c34a44de72cd48b4)) (.fork (.leaf 0x1e5d61fd86f) (.leaf 0x4f30bb629d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_75 : Bank ℕ :=
  .fork db6_8_73 db6_8_74

/-- A part of `db6_8`. -/
def db6_8_76 : Bank ℕ :=
  .fork db6_8_72 db6_8_75

/-- A part of `db6_8`. -/
def db6_8_77 : Bank ℕ :=
  .fork db6_8_69 db6_8_76

/-- A part of `db6_8`. -/
def db6_8_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d7075a) (.leaf
      (words [0x2029d47a61e907a0, 0x8de72ed8b982cccb, 0xa0127649b118f3c9, 0x54afd29a4a292844,
      0x7e79f9d79553e]))) (.leaf 0x1f97624587b)) (.fork (.leaf 0x13c92e54b31)
      (.leaf 0x4f513be4a44dfa37c0ba32ca4a7529b49e122fc796))) (.fork (.fork (.leaf 0x3b3c7cf)
      (.leaf 0x543150a5421504)) (.fork (.leaf 0x13e14174fe5) (.leaf 0x464516837988bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4a7529b) (.leaf 0x3ab8b2a2ca49eb))
      (.leaf 0x11924620d7527d079c)) (.fork (.leaf 0x14a3366cd91) (.leaf 0xfce3a88b1e1e7079a)))
      (.fork (.fork (.leaf 0x3fdc9e9) (.leaf
      (words [0x3223d87a41e68109, 0x4b5a2d18a7029849, 0x7c0de231f0bb72e6, 0x24004f1a3b78eca3,
      0x3884a79172412104, 0xf93db4f453cd4e39, 0x61f97605d7974e5c, 0x20cf7e59884]))) (.fork
      (.leaf 0x19c74aed267) (.leaf 0x129545f8cd82d409ea1e980b7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x324cc91) (.leaf
      (words [0x6127c87cc1ee079d, 0x4ba32ca4a7429b4a, 0xb28ec43b00ea037c, 0xb3f94fdb3b78ed43,
      0x3d7461917c413503, 0x20be79d562c4f81]))) (.leaf 0x13d04a9117837d0945)) (.fork
      (.leaf 0xd9d31c4c2b) (.leaf 0x4a7917845acdfb2e38b2827ac7a6))) (.fork (.fork
      (.leaf 0xfef239c8bf) (.leaf 0x5d5962a53f8df629d0a70)) (.fork (.leaf 0x175945f512d)
      (.leaf 0x3fa4d69)))) (.fork (.fork (.fork (.fork (.leaf 0xf0d)
      (.leaf 0x7e813cb3c4ceb937a8ce02cd0a6328249f41ec07a21e8079c))
      (.leaf 0x2cb8b242c68afc2bc890223e08ee23908bc22c8893)) (.fork (.leaf 0x14eb3c3cebf)
      (.leaf 0xfd028249ff22f88bc))) (.fork (.fork (.leaf 0x5d9ca85) (.leaf
      (words [0x527809de2724798, 0xcb9f2c7ca7629d0a, 0xca0eb63ad0eab30c, 0x44ac92ac4a94f2e3,
      0x4f852b]))) (.fork (.leaf 0x161f53cd4a3)
      (.leaf 0x7e8187a5d393d04e1125845d10464000df02ed4ba32e64b5a2cf07b1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2824a03) (.leaf
      (words [0xea20147a61d4c107, 0x8b3529aca5f28209, 0x7b0de0338cbb52e9, 0xf3c64f133adcea53,
      0x1124185053410cfd, 0x89252463d1624499, 0x4f212b94aa92a449, 0x53c94f053993eb,
      0x98745d617525cf95, 0xe5de77795588461f, 0x21f58325fa37]))) (.leaf 0x10103b90db832307dd))
      (.fork (.leaf 0x6174b5b) (.leaf 0x187a5d3962253d92a045f8f243c40dfa2e8cb8f2c7ca6a27847a6)))
      (.fork (.fork (.leaf 0x162920647bf) (.leaf 0x45e91704598798)) (.fork (.leaf 0x1e55411503b)
      (.leaf 0xf0b)))) (.fork (.fork (.fork (.fork (.leaf 0x5d0d73f) (.leaf 0x2edca74))
      (.leaf 0x1d4874d1d2a619973a58393b64a29032)) (.fork (.leaf 0x11633c3cea5) (.leaf
      (words [0xbc1ec47a41e64750, 0x8a75297c9f527808, 0xc28df13790cd32c7, 0x74aa1293462516b3,
      0xe6b797d50c4f553c, 0x7e49])))) (.fork (.fork (.leaf 0x12ab29d49fd)
      (.leaf 0x12a6414cdfa2e88b1f)) (.fork (.leaf 0x173f4f0d383) (.leaf
      (words [0x682808944203c7a7, 0xb982e58b262c7ca, 0x7c4c512ed8bb42e7, 0x54a54fd63cb4f0f3,
      0x3e04f793c74ad12a, 0x51e6c7975e554f95, 0x83220be7e])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f6cfd5) (.leaf
      (words [0x7427d08f623d00c3, 0x8da72e3cb512ca4a, 0xf60fd637dcdec37a, 0x64e112b24a792903,
      0x5164f213bc4e4538, 0x5d617525909]))) (.leaf 0xb9c2e48b882bd4890)) (.fork
      (.leaf 0x175f334cc79) (.leaf 0x4f4117f37d8df4))) (.fork (.fork (.leaf 0x1e73256c933)
      (.leaf 0x1fa24ad52aa4a54f2637b4b2822d07a1)) (.fork (.leaf 0x14e14a25243)
      (.leaf 0x13cc4a8129637d8df01e98796)))) (.fork (.fork (.fork (.fork (.leaf 0x5d7c0c1)
      (.leaf 0x13df)) (.leaf 0x20c037d4a72251881a)) (.fork (.leaf 0x111b3fbcfd1)
      (.leaf 0x117437c0a6d28249ff))) (.fork (.fork (.leaf 0x4514b1d)
      (.leaf 0x794d3bc3c70df63798a6027ac7a2)) (.fork (.leaf 0x20c358cd627)
      (.leaf 0x4a44a7229a0a622980a5e27f89fc22207a3))))))

/-- A part of `db6_8`. -/
def db6_8_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b3)
      (.leaf 0x45cd05237a8b982e3cb322c7ca6c29889e1)) (.leaf 0x9e427689c626f075b)) (.fork
      (.leaf 0x161f2e4cb43) (.leaf 0x1d4340b8f373758ce3))) (.fork (.fork (.leaf 0x12471eec7a7)
      (.leaf 0x1f957e25e69)) (.fork (.leaf 0x170f401cffd) (.leaf 0x4f4119137c0dec2ccc797)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4f7d3db) (.leaf 0x129e3788b2a29d09f4))
      (.leaf 0x7e79f9437c4a6824f0810)) (.fork (.leaf 0x1c0737dcdcf) (.leaf
      (words [0x352ca4a5f27d4799, 0xcc6a2e8cb5a2cf0b, 0xaed16b3798c8831c, 0x61c961c54314ee4,
      0x830d89])))) (.fork (.fork (.leaf 0x115529349f5) (.leaf
      (words [0xed31a0bad2c7ca6b, 0xeb73a8ce9737d4d, 0x8f9059410cfee3fb, 0x53b52a74a552464,
      0x79b54f]))) (.fork (.leaf 0x20cd4af52ab) (.leaf 0x2ca0b2027ac9e1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3ab4ea9) (.leaf
      (words [0x332cac9ea27a079d, 0xcb992d40b462cf0b, 0x5a511a3fb8c7c2ed, 0x658713e549611934,
      0x621162]))) (.leaf 0x186a5cf96125398a61)) (.fork (.leaf 0x13e53374c5b)
      (.leaf 0x13c23798a6327fc9f5))) (.fork (.fork (.leaf 0x4dd48ed) (.leaf 0x7d81f3879d1e600b8))
      (.fork (.leaf 0x1e6d462516b) (.leaf 0x4a54de03360ba22e649f4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a2409b) (.leaf 0xb98)) (.leaf 0x173858314e03760a55)) (.fork (.leaf 0x17533c84ed3)
      (.leaf 0x4a5cb992e3cb282c807ad))) (.fork (.fork (.leaf 0xc7b2d3caf5)
      (.leaf 0x1e5f7954de22e7ca5e)) (.fork (.leaf 0x20c35435501)
      (.leaf 0x13d04a94df02ed8b322c7c9eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf4b3b) (.leaf 0x164259015124184ff83fd8ff03facfde3f50fca337cc7431c88bf))
      (.leaf 0x3f90fda3f408b9)) (.fork (.leaf 0x7034bad)
      (.leaf 0x20c379b575258e56185849189459d1224470a75))) (.fork (.fork (.leaf 0xb4523b4893)
      (.leaf 0x4f593bf4a551872c7ca6a27d47a6)) (.fork (.leaf 0x14ed45a511b)
      (.leaf 0x4a54de02e60b2827847a2)))) (.fork (.fork (.fork (.fork (.leaf 0x6bcdaf1)
      (.leaf 0x4f2d2934625168412503b3f50df033648bf)) (.leaf 0x7c41ee879c0300098)) (.fork
      (.leaf 0x12a93c9cead) (.leaf 0xde63364bb729ac7ab1e74109))) (.fork (.fork (.leaf 0x53c4a6d)
      (.leaf 0x1f8958a962658916225881612414d0433fd8ff43fc0c292e64b452bfcaf5)) (.fork
      (.leaf 0x1aed4f9539f) (.leaf 0x20c35d496393c84ed63b50ece3ad0eaa3a80cd331f8c7c29d48b5)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1142450113e44f113a) (.leaf 0xb982ca8b2929d0a08))
      (.leaf 0x620187661b0c8523f87d2)) (.fork (.leaf 0xebf364cd61) (.leaf 0x1e5f7954de22e28a5e)))
      (.fork (.fork (.leaf 0xeb928249e1) (.leaf
      (words [0x2f20147b01ea8109, 0x89e124c48ba22e08, 0x980a5f2820a0627a, 0x92ca8b2829aca622,
      0xde02ed8ba22e80b8, 0x7cf383c64f1337ac, 0x4a95252449903b3f, 0x77795561953c92bb, 0x8325e])))
      (.fork (.leaf 0x17454a55259) (.leaf 0x61d4a6a)))) (.fork (.fork (.fork (.leaf 0x9fb1e8c75d)
      (.leaf 0xf2237d8b9e)) (.fork (.leaf 0x129540f4fd9) (.leaf 0x103d2e88b8827848bf))) (.fork
      (.fork (.leaf 0x4a2cb29) (.leaf 0x1f9637acce23380bb72e8cb8f)) (.fork (.leaf 0x1f955d95749)
      (.leaf 0x2ed8b3227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_80 : Bank ℕ :=
  .fork db6_8_78 db6_8_79

/-- A part of `db6_8`. -/
def db6_8_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f2c7c9)
      (.leaf 0x2ed8b322c7ca7529b49ff)) (.leaf 0x1d276b3dabb)) (.fork (.leaf 0x14f12e64b39)
      (.leaf 0x13e04a5917045b8df037b4ce32e8ca6a27f87b1))) (.fork (.fork (.leaf 0x40147d9)
      (.leaf 0x79d1e6a378cb8e)) (.fork (.leaf 0x161340e4ff1) (.leaf 0x2e9c94f224c752)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4df5377) (.leaf 0x544d29f4910ec337e8b2a29d09f427a80b7))
      (.leaf 0x67099b836e4a3624287de)) (.fork (.leaf 0x162737ecd9d) (.leaf 0x37e8b2928089f5)))
      (.fork (.fork (.leaf 0x104529a49e7) (.leaf
      (words [0x1f29a8a0828189e8, 0x8fdf3784cd83358b, 0x4910534008ff83fb, 0x7463518545f51754,
      0x61858495104f913c, 0x20c962117685869]))) (.fork (.leaf 0x1f994ab529b)
      (.leaf 0x83312aa461cdfa37e0ba22c84a09))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3714dc3) (.leaf 0xb2929d079d)) (.leaf 0x3208c7831b8c6430a09c9)) (.fork
      (.leaf 0x10613374c3d) (.leaf 0x2edcba32cd4a6d27fc9eb))) (.fork (.fork (.leaf 0x458c931)
      (.leaf 0x112d2d4479c)) (.fork (.leaf 0x19a945cd13b)
      (.leaf 0x45d117045b916c45a8f213c74ea43a8079c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45140e1) (.leaf 0x48dcfd43ad4eae3ab0ea630a8b24276c7a31e8009b))
      (.leaf 0x3c88df62e7881b)) (.fork (.leaf 0x16233c64ec5)
      (.leaf 0x79d1d206fd1ac84a50a6128249eb))) (.fork (.fork (.leaf 0x1ac9298ca43) (.leaf
      (words [0x627987aa1e9c797, 0x8a6c29a8a5e2820a, 0x788cde3370ba629c, 0xe40f0fd03c38eae3,
      0x167419105e412503, 0x1d2b04a7519245cd, 0x7e8de7679d13e44f]))) (.fork (.leaf 0x1e6b54254e7)
      (.leaf
      (words [0x1f29aca6327ac797, 0xcb992d18b3c2cacb, 0xe1137e3780bad2e8, 0xe5cf94e64e393884,
      0x1e6d795587]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70)
      (.leaf
      (words [0x827bc9ea1e74107, 0x4b292c74a6a2984a, 0x7a8ce32ed4bad2e7, 0xc3f7cf1d37b8dec3,
      0x2aa4a9117a45b904, 0x4962c53c13d74ae5, 0x7e6588461f97585d]))) (.leaf 0x10603cd0cdc2ec082f))
      (.fork (.leaf 0x66d4ba7) (.leaf
      (words [0xa32e38a6327fc7a3, 0x8dee3784cd82eb4b, 0xaa929645b90503c8, 0xc7e81f9079d13ea4,
      0x20c])))) (.fork (.fork (.leaf 0x1be71fec7f1) (.leaf 0x1c126ff9bf45cc160453612804550efc))
      (.fork (.leaf 0x12394435103) (.leaf 0x13df4a912952ccc7a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61f587b) (.leaf 0x45f113644b11223f38b8f2c8479c)) (.leaf 0x3668c6e2d088ea1ef80b9))
      (.fork (.leaf 0x12473b0ceaf) (.leaf 0x4a7cdf12e88109))) (.fork (.fork (.leaf 0x13bd2974a03)
      (.leaf 0x12a6414cdfb3364bb72c7ca61)) (.fork (.leaf 0x186d4ef538b) (.leaf 0x12952ed89eb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x40f5039) (.leaf
      (words [0xbf1ee87a61e9079c, 0x8b3c2c84a0823988, 0xae4ea337ecc862d6, 0x43b38eca3b10ebf3,
      0x24e492117c45c8ed, 0x495124fad3724961, 0x5d11622587161858, 0x5d39748])))
      (.leaf 0x12aa4a81296314c7a6)) (.fork (.leaf 0x7994cd5) (.leaf 0xdce3288a4a24780e9))) (.fork
      (.fork (.leaf 0xc5127e49c7) (.leaf 0x7e8574458614ec4ac129b45f517437ecbb72e64b1f)) (.fork
      (.leaf 0x15e34975251) (.leaf 0x4a54ba329d49ea)))) (.fork (.fork (.fork (.leaf 0x1bfd04240eb)
      (.leaf 0x1fa27e60a6b)) (.fork (.leaf 0x117b412cfd1) (.leaf 0x119133607a6))) (.fork (.fork
      (.leaf 0x11912ed4b1f) (.leaf 0x119045ecfce2c84a7427d479c)) (.fork (.leaf 0x1d235d1573b)
      (.leaf 0x174e5d1173e49612524000ba32e64b512cd49f5))))))

/-- A part of `db6_8`. -/
def db6_8_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931)
      (.leaf 0x54512bf4af12593ce0ce32ed4b5a2cf0b2b)) (.leaf 0x3f78eb23618c5a2cb87b1)) (.fork
      (.leaf 0x17432e2cb4f) (.leaf 0x7e5dd3e74accd332b8a7d29549c9))) (.fork (.fork
      (.leaf 0x13a11fa47ad) (.leaf 0x1631)) (.fork (.leaf 0x186d40ed005) (.leaf 0x119137ecded))))
      (.fork (.fork (.fork (.fork (.leaf 0x57695d8) (.leaf 0x4a7d2904121044410903b22fc7a7))
      (.leaf 0x7049bfe6fd173058114d84a011543bf00e9)) (.fork (.leaf 0xfeb3afce97)
      (.leaf 0x3fe0ecc31d0b47))) (.fork (.fork (.leaf 0x493c9ff)
      (.leaf 0x8335e6a6fd1ac866712b44a9919245f917a45a105337e8cd22e88a61)) (.fork
      (.leaf 0x16134efd37b) (.leaf 0x4a9529d3aa48ae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c4cf0f) (.leaf 0x4f90fd63aa8ba72ca4b1c27bc7ac1ea8797)) (.leaf 0xa582938a4428e89bf))
      (.fork (.leaf 0x588cc75) (.leaf 0x12974640b992e3cb1f29d8a0922f07a0))) (.fork (.fork
      (.leaf 0x161f24ec8eb) (.leaf 0x3c58dfa2e888b5)) (.fork (.leaf 0x20c3462517d)
      (.leaf 0x19b066993984a1127a4098fd936f0b29298ca3927d47de)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53c4109) (.leaf 0x137b)) (.leaf 0x14fc53c8c6523807b4)) (.fork (.leaf 0x1e533c54f13)
      (.leaf 0x4f793ca4e1137a4dc12bb4a7928a4a012764989258493917a45a8dfb37b0b33))) (.fork (.fork
      (.leaf 0xf0f2e2cb09) (.leaf 0x4f593c34a8117c3c90de73388ba327d47b0)) (.fork
      (.leaf 0x1e6d58e561b) (.leaf
      (words [0x5e27e89eb22d4798, 0xde63784cd82e38a, 0x5c51624110f1437b, 0xf79553e04a5917a4,
      0x79ade5]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ed8bb42ec8bb0) (.leaf
      (words [0xf127a89e81e74107, 0xa6d2984a0927fc9, 0x1f0ba32d40b3c29d, 0xe3b10df1337cc7e3,
      0x443fb8fe53f28ed, 0x19171418504d4119, 0x53d53eb4f5d3c746, 0x1254595125441508,
      0x97485cf962c58716, 0x82f9e555db]))) (.leaf 0x4e0925644a8da631e88fb)) (.fork
      (.leaf 0x1e752edcb8d) (.leaf 0x1e5561f187a61d186f37d0de3))) (.fork (.fork (.leaf 0x3ab48b5)
      (.leaf 0x1fa061e974e58893ca4a78f1637a8b99)) (.fork (.leaf 0x162745f511d)
      (.leaf 0x625188a23f87d2)))) (.fork (.fork (.fork (.fork (.leaf 0x7e65f93) (.leaf 0x100b))
      (.leaf 0x3fb0ec031a0b3c1edc7ae1e9079a)) (.fork (.leaf 0x13c73c5ceb3)
      (.leaf 0x11783798cd92edca6b1e8079d))) (.fork (.fork (.leaf 0x58c4a7b) (.leaf
      (words [0xfe27f07ac1ea87a6, 0x8bb72e64b342c7c9, 0x7ecce23380cd230a, 0x3c38ed43aacea83,
      0x5341210463f94f2, 0x69237461516e4169, 0x53b12b94ac92a54a, 0x4e5d1162258614f6,
      0x5f9679a587c61e97, 0x7e6]))) (.fork (.leaf 0x1f934f6d3c7)
      (.leaf 0x7e61e5f79552a845f0f0f379cbb629d4a6c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x464518d) (.leaf 0x1516491924248f8cd92d68b501f607b0030809a))
      (.leaf 0x8339fa279d8cdd)) (.fork (.leaf 0x114f374cd73) (.leaf 0xde72ca4b1c29d4a0227d479d)))
      (.fork (.fork (.leaf 0xf0b29849e1) (.leaf 0x162354492bb4a7d248418504537a8a6a27a4107)) (.fork
      (.leaf 0x18794a75261) (.leaf 0x173e589961c58493bf4e413863218c7c2984a051ec40c0)))) (.fork
      (.fork (.fork (.leaf 0x2d6c7d9) (.leaf 0x3c48f103c38f0a)) (.fork (.leaf 0x1387400cfe5)
      (.leaf 0x12b33364bac2ca4a08))) (.fork (.fork (.leaf 0x137d2d1cb33)
      (.leaf 0xfda3ab8b2a1e987a4)) (.fork (.leaf 0x20cd5dbd759) (.leaf 0x4f30bb629d4a6327ac79d))))))

/-- A part of `db6_8`. -/
def db6_8_83 : Bank ℕ :=
  .fork db6_8_81 db6_8_82

/-- A part of `db6_8`. -/
def db6_8_84 : Bank ℕ :=
  .fork db6_8_80 db6_8_83

/-- A part of `db6_8`. -/
def db6_8_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec07ae1eb07aa)
      (.leaf 0x19a7379cbb62eccb322c80a75)) (.leaf 0x20c96255881)) (.fork (.leaf 0x13e52ec4b2f)
      (.leaf 0x104d3c98f243a54df730a8af5))) (.fork (.fork (.leaf 0x3f747b1)
      (.leaf 0x833a0cc83220c6)) (.fork (.leaf 0x14e740ecfef)
      (.leaf 0x464517045b9166416504537b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4ad52af)
      (.leaf 0x7e858745d2173e53993c14910f1c3c64f133b0cea33780a7429ac9e11e980c0))
      (.leaf 0x15165430d9323987ba)) (.fork (.leaf 0x14ff37dcd93) (.leaf 0x45d4b2928089f5))) (.fork
      (.fork (.leaf 0x101528e49e9) (.leaf 0x162c4de8ff62edcb992d1cb2b)) (.fork
      (.leaf 0x1e6b4ad5295) (.leaf 0x1612539916744e11243c3cec03ae8ea529849ef))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3584d5f) (.leaf 0x58d0c6e2d088ec23a80b9))
      (.leaf 0x13e64ae918e337895b)) (.fork (.leaf 0xed331ecc35) (.leaf 0x13bf4a5516a))) (.fork
      (.fork (.leaf 0x106125648b9) (.leaf 0x14af5294d93)) (.fork (.leaf 0x187945c5135)
      (.leaf 0x118645f117244d912c44891182e3cb1f)))) (.fork (.fork (.fork (.fork (.leaf 0x40740e1)
      (.leaf 0xb2929b47b0)) (.leaf 0x7e89f9837b4dda3740dc636f0a6c)) (.fork (.leaf 0x15013c84ebb)
      (.leaf 0x3c5cdf037b09eb))) (.fork (.fork (.leaf 0x61eca6d) (.leaf 0x4a592944a49290)) (.fork
      (.leaf 0x19a553d54c3) (.leaf
      (words [0x1f29aca6327ac797, 0xcb992d18b3c2cacb, 0xe1137e3780bad2e8, 0xe53c14e64e393884,
      0x79b5e5561f973]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2960a562950a52)
      (.leaf 0x4f913be334ca692820a0628089c9)) (.leaf 0x10483c70df02e6080f)) (.fork
      (.leaf 0x18852e8cb5b) (.leaf 0x13d73780b2f2c7c9e1))) (.fork (.fork (.leaf 0x18611ff47d9)
      (.leaf 0x4ad0bb727f87a6)) (.fork (.leaf 0x1fa14195047)
      (.leaf 0x4aad2a04a7916737e8df02eb0b3322fc7a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d8d761) (.leaf 0xdf6)) (.leaf 0x30a8afe)) (.fork (.leaf 0x117f3c94ea3)
      (.leaf 0x7e253c74ef92a045c516e414904d3f8cf103798b8f29dca6a28209eb22f87a6))) (.fork (.fork
      (.leaf 0x4e1ca07) (.leaf 0x12a6414cdfb37b4cd92edcb982c7ca612244798)) (.fork
      (.leaf 0x17554f45381) (.leaf 0x12954624f0f2ed8ba32cc89eb))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3fe4ff5) (.leaf 0x15124e112583b50ece3afcea331f07c81ee87a61e700b6))
      (.leaf 0x104e411103a30f48ba)) (.fork (.leaf 0x61fcc85)
      (.leaf 0x8308dfa3798a7629b0a6a28249f527847a7))) (.fork (.fork (.leaf 0xb1b27bc9bd)
      (.leaf 0x1e5f58b162658696184f453bf4de9374414d03b3fe4fe5)) (.fork (.leaf 0x14f94a85247)
      (.leaf 0x1e744a54bad2ca49eb)))) (.fork (.fork (.fork (.leaf 0x668c107) (.leaf 0x1f89794c93b))
      (.fork (.leaf 0x116b40fcfd1) (.leaf 0x13ca4644cd82e88b9929a89ff))) (.fork (.fork
      (.leaf 0x11712e54b1d) (.leaf 0x13c33ae0de62e388b51ec07a0)) (.fork (.leaf 0x20cf590d62f)
      (.leaf 0x16184f853d1461504d3f94bad2d1cb2b2c7ca7527ac7b1))))))

/-- A part of `db6_8`. -/
def db6_8_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f5) (.leaf 0x830df9879b0cd8))
      (.leaf 0x3f60eac2ca07a1)) (.fork (.leaf 0x16412edcb47) (.leaf
      (words [0x327ec95925148bf, 0xcb1f29f4a6d2958a, 0x79cce3334cc492e8, 0x14124fdb3cdcdf83,
      0x2954a11167442d06, 0xf53b64ec12b94ad5, 0x74a1d244fad3cd4e, 0x9d7e5dd487509d3e,
      0x21f5833df])))) (.fork (.fork (.leaf 0x12af208c7a1) (.leaf 0xf043760cac)) (.fork
      (.leaf 0x17554134ffd) (.leaf 0x4f2d17537b0dea)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14ee53b14ea53a14e6) (.leaf 0xa7429849f4))
      (.leaf 0x461917245a1154452914044b11224460ea2)) (.fork (.leaf 0x7e44deb) (.leaf 0x36bcd91)))
      (.fork (.fork (.leaf 0x117529b49f5) (.leaf 0x118645f503b3360b1f)) (.fork
      (.leaf 0x14f14f3536f) (.leaf
      (words [0xeb24cc7aa1e9c7a0, 0x8b1f29a0a6128089, 0xed0b9c2e60b962c9, 0xf37c4cd83144bb62,
      0x3c40e8fd63cb4f0, 0x1d2b44a952954625, 0x7975e5553993e54f, 0x79dde6c])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b2cec9) (.leaf 0x5d6174e496519345a512f3364c7c1f3079d))
      (.leaf 0x18905d916385430a7b)) (.fork (.leaf 0x5404c6b) (.leaf 0x4f0129437c0b9829849f5)))
      (.fork (.fork (.leaf 0x4f3c945) (.leaf 0x4ae92b027e87a2)) (.fork (.leaf 0x1f97461d175)
      (.leaf 0x7fc)))) (.fork (.fork (.fork (.fork (.leaf 0x13b5) (.leaf 0x7a6))
      (.leaf 0x115a45411462c74796)) (.fork (.leaf 0x18793c64edd)
      (.leaf 0x13c84f193c44a7919137b4de63360b992c80a7429ac79c))) (.fork (.fork (.leaf 0xdb12d64aff)
      (.leaf
      (words [0x1f28208b51e88798, 0x4ce33358b8b2c98b, 0xf0f2e3ca0eb8378, 0x14ad5237461503e4,
      0x1e7]))) (.fork (.leaf 0x1d37589d60d) (.leaf 0x54014f6491111831a0b8f2cf4b3523907b8))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e2cb89) (.leaf
      (words [0xf127a89e81e74107, 0xcb3c29b4a6127fc9, 0xf28df131e0c652e8, 0xe418504d4108fe53,
      0x3d74f1d38e4e1137, 0x4d51654414eb4fad, 0x795587e5d6174858, 0xc882f9fa379d5e5d, 0x20])))
      (.leaf 0x137a493912231c88eb)) (.fork (.leaf 0x74fcbab) (.leaf
      (words [0x6927808f8041c0c1, 0xcb992cd4b2929d4a, 0xc70eaf3a94da62e8, 0xc449911844490463,
      0x29e461516c459d12, 0x314ec4f292b54a95, 0x79b57445cf963854, 0x20c37e5df8b])))) (.fork (.fork
      (.leaf 0x321c905) (.leaf 0xeb83ab8ea3)) (.fork (.leaf 0x1513463d117) (.leaf
      (words [0xc21ee07ae1ea87a7, 0xcb1c28089e71f307, 0x348bb22eb0b2e2c9, 0x24ab90583a80cd43,
      0x4f952b84ad12b]))))) (.fork (.fork (.fork (.fork (.leaf 0x752dd49)
      (.leaf 0x20c561f987458716124f6d38e4e2104d3f94c681ec07a6)) (.leaf 0xdba3238a3624287de)) (.fork
      (.leaf 0x13853b3ceb5) (.leaf 0x4ac92a64a8529e4a0127649b125849392443f64b8e2ca8a741e987a4)))
      (.fork (.fork (.leaf 0x584ca63) (.leaf 0x13cf)) (.fork (.leaf 0x1e5d4f453bd) (.leaf
      (words [0x3c2caca6b27ac109, 0x911c4140ba32e64b, 0x939248463d189448, 0x44e1137a4aa129f4,
      0xf89624150c53c13d, 0xde0cc830dfa37e5d, 0x87])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45cd171) (.leaf 0x13d64a8129e4a692934598dfa1e80798)) (.leaf 0x1c086ff9bf4328c920))
      (.fork (.leaf 0xff3366cd69) (.leaf 0x8308dfa2e8cb292c84a6d27d479c))) (.fork (.fork
      (.leaf 0x3b5c9df) (.leaf
      (words [0x61ea87a41e5c107, 0xca0828189f920bc8, 0xca8b282c7ca7029a, 0x337d0de72ed8b892,
      0x171410cfdf3ce0f1, 0xc93e44aed19045f5, 0x5d4962c589961853, 0xbe7e49e7279b5e55, 0x83260])))
      (.fork (.leaf 0x17614ac5257) (.leaf 0x17525d20c862d68b501ec40b7)))) (.fork (.fork (.fork
      (.leaf 0x2c7c79b) (.leaf 0xfe22edcba32e64b33)) (.fork (.leaf 0x12ab4144fd9)
      (.leaf 0x1fa14a551912e88b3329849fe))) (.fork (.fork (.leaf 0x12a92e8cb29)
      (.leaf 0x150053d92443fb0bb72cf4b35)) (.fork (.leaf 0x1fa15dbd74f)
      (.leaf 0x174e5d2173e4e1137e4000b8f2d44b2b29d49f5))))))

/-- A part of `db6_8`. -/
def db6_8_87 : Bank ℕ :=
  .fork db6_8_85 db6_8_86

/-- A part of `db6_8`. -/
def db6_8_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ff47fb)
      (.leaf 0x4134bb62e38b352ca4a75298c79d)) (.leaf 0x1f897975e53)) (.fork (.leaf 0x15172edcb3f)
      (.leaf
      (words [0x327e49ea272481b, 0xca8729d4a6d297ca, 0x79cde02e8cb272c7, 0xd40ecfdf3f58df53,
      0x2ab4a2918d461504, 0x353b64ec12bb4ad5, 0x74f9d2a74a1d244f, 0x9d79dde5f7529d48, 0x87d5f]))))
      (.fork (.fork (.leaf 0x11391f6479d) (.leaf 0x4110f1837b0b94)) (.fork (.leaf 0x16294134ff3)
      (.leaf 0x20c94a911913ce8f381e80107)))) (.fork (.fork (.fork (.fork (.leaf 0x4f053bf)
      (.leaf 0x584ca60)) (.leaf 0x79c9e68378ca5e24c8806)) (.fork (.leaf 0x175337ecda7)
      (.leaf 0x5d214f03c98f243c3ced53b04c861e9879c))) (.fork (.fork (.leaf 0x44749ef)
      (.leaf 0x1e744f1917e45c9053411903c3c68cd82ca8a6b27d49e11eb07aa1e987a3)) (.fork
      (.leaf 0x1f9b4af52a1) (.leaf 0x45cd16640f8dfb37c0b1f27d48be))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37c4ded) (.leaf 0x40f0dfa2cd0a6c2984a0927fc79d))
      (.leaf 0x4981256493124235f89f9)) (.fork (.leaf 0x125731ecc53) (.leaf 0xdf02e609ff27d47a3)))
      (.fork (.fork (.leaf 0x4994903) (.leaf 0x5d5562653f54a53674a75)) (.fork (.leaf 0x1e5345d5163)
      (.leaf 0x4a8129e4a692953780b992ccca6b2988a5f27d09ea1e70797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x124d02e409b) (.leaf 0x174e58894f74e10df12e607a6)) (.leaf 0x136c4900d9031908e7))
      (.fork (.leaf 0x163f3cd4ec5)
      (.leaf 0x4a75185440cfde3f58eb53ac8deb3378b982e58b2e2c709fb27c07ad1e9c798))) (.fork (.fork
      (.leaf 0x1e732a1ca5f) (.leaf 0x12a3)) (.fork (.leaf 0x1f8953f54f3)
      (.leaf 0x7e81d2a6ff9ad261e974e58893d04a590462ca8a771ec47aa)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c84b1b) (.leaf 0xbb629d0a61)) (.leaf 0x2cd0b2a2c80891)) (.fork
      (.leaf 0x6b84bad) (.leaf
      (words [0x3d23908191e8c75d, 0x4b212c1ca7526fc9, 0xea0ba62e54b322ca, 0x43268c9031a0bab2,
      0xce03364cd632b8ca, 0xea23a84e97357c, 0x3b78ed43b28ec23b, 0xf63fb0f2d3c8cee0,
      0x916841350494000f, 0x3b12a5462518645c, 0x961ed50453d94f05, 0x8315f997e59f8])))) (.fork
      (.fork (.leaf 0x20c1209481b) (.leaf 0x10383780b88)) (.fork (.leaf 0x1375448510b)
      (.leaf 0x4f012a44a54f1a3ad8dfa37b4b992ca0a6b28249eb1e88109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x199e667199a6661996) (.leaf 0xdf137a8bb72e3c9f427a879c)) (.leaf 0xdd632a8a5224987fa))
      (.fork (.leaf 0x12953c44eaf) (.leaf 0x464118645f117244d912c44891182e3cb1f))) (.fork (.fork
      (.leaf 0x13db29eca03) (.leaf 0x1f9961e98705d2563244d8ede2e64b462cf0b2b)) (.fork
      (.leaf 0x187f4f45391) (.leaf 0x4f35295))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x416d057) (.leaf 0x175f3ff4cd231e08f623d00b7)) (.leaf 0x54094f853b8c6b23987ba))
      (.fork (.leaf 0x7e8cce1) (.leaf 0x1fa47df))) (.fork (.fork (.leaf 0x37bca6b)
      (.leaf 0x20c979c5e552e24a62298082f)) (.fork (.leaf 0x16274aad24d)
      (.leaf 0x61e98704e3938844d8ede3218ba32d6cb2b)))) (.fork (.fork (.fork (.leaf 0x20bd)
      (.leaf 0x1fcc0e9)) (.fork (.leaf 0x12453fbcfd9) (.leaf 0x2e88a75))) (.fork (.fork
      (.leaf 0x125d2d6cb2b) (.leaf 0x13d14f312ab45ed05240f8fd63f50fd237c0dec3364bb72c7ca7427d47a6))
      (.fork (.leaf 0x1e6b5d8d745) (.leaf
      (words [0xeb27809dc271c892, 0xb2b2c7ca6b298c9, 0xeb4ba32e64b462cf, 0xe44d8f2137acde02,
      0x87e4e393884e1137, 0x1f8979b5])))))))

/-- A part of `db6_8`. -/
def db6_8_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27a89e827989e4)
      (.leaf 0x20c961d576c4f552a6410cf263c90eb22ed8b2829d0a621e74109))
      (.leaf 0x3fd0ec83670c702d107c5)) (.fork (.leaf 0x175d2eb4b51) (.leaf 0x4148dfa2e889e1)))
      (.fork (.fork (.leaf 0x14e7201c7b5) (.leaf 0x4f812b44620cd8)) (.fork (.leaf 0x187f412d00d)
      (.leaf 0x1191)))) (.fork (.fork (.fork (.fork (.leaf 0x58dd633) (.leaf 0x61d0b8f29d09ea))
      (.leaf 0x4fa13d44f293b64eb13a24e393844de8fe2)) (.fork (.leaf 0x11173aecea5)
      (.leaf 0x5435375))) (.fork (.fork (.leaf 0x1271290c9ff) (.leaf 0x833d3cc4f08bad29dc7b0))
      (.fork (.leaf 0x162d4f5537d) (.leaf 0x117d459879d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c9cf23) (.leaf 0x13904e1937b4dc8a08)) (.leaf 0x1d2a6ff9ad26698b93)) (.fork
      (.leaf 0x1721325cc7f) (.leaf 0x124e3b28bad2e64b8f2d1cb21))) (.fork (.fork
      (.leaf 0x187f2514901) (.leaf 0x117d45d0de72edcb1f)) (.fork (.leaf 0x13ab49ed237)
      (.leaf 0x129537ecb342ca47a3)))) (.fork (.fork (.fork (.fork (.leaf 0x58cc0b7) (.leaf 0x8bd))
      (.leaf 0x1f9e79c8ce3256882e)) (.fork (.leaf 0x1f953cb4f19) (.leaf 0x464917537c0bad27d079c)))
      (.fork (.fork (.leaf 0x111b2cfcb21) (.leaf 0x13c33ae0de72cd4a6022d47a0)) (.fork
      (.leaf 0x1f9758d561d) (.leaf
      (words [0x3c2c7ca7529788b0, 0xcce33208b992d18b, 0x118f223b80eda379, 0xc61e93ca4a791714,
      0xe55626989061f987, 0x1f8979a1]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31a8c683198c64) (.leaf 0x5440fef3f94fdb3f44ec031a8c682cf07ae1e9079a))
      (.leaf 0x4e9927a4538921)) (.fork (.leaf 0x20c52eb4ba3) (.leaf 0x12373124c2b))) (.fork (.fork
      (.leaf 0xf2125148af) (.leaf 0x35fcc5d3124b2e28087aa)) (.fork (.leaf 0x173f459d129)
      (.leaf 0x626989024107d8)))) (.fork (.fork (.fork (.fork (.leaf 0x20ce83320ca83220c6)
      (.leaf 0x1f97)) (.leaf 0x4018eda36b8c822d587d51f307c21ee07ae1e9079a)) (.fork
      (.leaf 0x13d53c94eb9) (.leaf 0x1893))) (.fork (.fork (.leaf 0x5d14a61) (.leaf
      (words [0x7429847aa1e80107, 0x8cde2ca8b2829d8a, 0xc84f0f3ab0ea637d, 0x545b903c3cb8f283,
      0xe6c79913c64aed2b, 0x79d1]))) (.fork (.leaf 0x20c34f7d3d7)
      (.leaf 0x1e5d79552ae4a94f0e37c0bb62e64b1f29d4a6c27ac8b5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x496d257) (.leaf 0x37c4b982ca8a7429b09ea)) (.leaf 0x3370cd230ac9c6)) (.fork
      (.leaf 0x12853774d7f) (.leaf 0x13c945a904640290003fd8fec37e8b992cd4b2929ac8b5))) (.fork
      (.fork (.leaf 0xfcd27c49e7) (.leaf 0x4120df02e609e1)) (.fork (.leaf 0x187f4a95265)
      (.leaf 0x4a54df0338cb5027a87a6)))) (.fork (.fork (.fork (.leaf 0x3a9c7a3)
      (.leaf 0x458115e457115a)) (.fork (.leaf 0x13cd411cfe3) (.leaf 0x4f5517d37e8df4))) (.fork
      (.fork (.leaf 0x4e94b33) (.leaf 0x1c1e70713e5379cddc2ccc95924b09172438893)) (.fork
      (.leaf 0x1f89621d875) (.leaf 0xbb627ac7a6))))))

/-- A part of `db6_8`. -/
def db6_8_90 : Bank ℕ :=
  .fork db6_8_88 db6_8_89

/-- A part of `db6_8`. -/
def db6_8_91 : Bank ℕ :=
  .fork db6_8_87 db6_8_90

/-- A part of `db6_8`. -/
def db6_8_92 : Bank ℕ :=
  .fork db6_8_84 db6_8_91

/-- A part of `db6_8`. -/
def db6_8_93 : Bank ℕ :=
  .fork db6_8_77 db6_8_92

/-- A part of `db6_8`. -/
def db6_8_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8)
      (.leaf 0x4a84df02ed8b332ca8b2829d49f4)) (.leaf 0x1f996235875)) (.fork (.leaf 0x13bf2e2cb31)
      (.leaf 0x4f0cde02ca0b1e))) (.fork (.fork (.leaf 0x3b147c1) (.leaf 0x4fa93e84f913e2)) (.fork
      (.leaf 0x13d54144fe5) (.leaf 0x79d519145a0de629d48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a55293) (.leaf 0x4e2d38628240c3)) (.leaf 0x118e4610d7327c0798)) (.fork
      (.leaf 0x13c737acd87) (.leaf 0x1f9779b5e5554354f253c14ec5399175459c9f5))) (.fork (.fork
      (.leaf 0x3fbc9e9) (.leaf 0xdf02eb4b992caca6127d49e1)) (.fork (.leaf 0x19b94ac526b)
      (.leaf 0x62513dd4e2ccd83358b5623f87d2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x321cc83) (.leaf 0x187a5d3962253d8ede3b50eca3b00bab2c84a6127fc7a6))
      (.leaf 0x13cc4a8117437c093b)) (.fork (.leaf 0xd87316cc29)
      (.leaf 0x4f0929e45e10463c84f1a37ecded3788b9f29b0a6b29788ae1e80796))) (.fork (.fork
      (.leaf 0x3f8c8bd) (.leaf 0x14fc53c8c6423807b4)) (.fork (.leaf 0x175345f5127)
      (.leaf 0x3214c2b)))) (.fork (.fork (.fork (.fork (.leaf 0x3b3c0c3)
      (.leaf 0x13ea4fa12a946491791eac799)) (.leaf 0x44e100c3b80c882d707d91eb87a4)) (.fork
      (.leaf 0x14af3b4cebf) (.leaf 0x1f9e7e51e5537c4de22e70a7029a0a61))) (.fork (.fork
      (.leaf 0x5d64a75) (.leaf 0x1fa04a990533798a6b28249f527ac7a2)) (.fork (.leaf 0x15e552e54a5)
      (.leaf 0x830df977e256235430ba32e64b502cf0a75)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27fc9f9) (.leaf 0xbb62ca0a74)) (.leaf 0x4018eda36b8c822d587d5)) (.fork
      (.leaf 0x6124b5d) (.leaf 0x13cc4f193c24a9916e45a103c3c40dea29847b01ea879c))) (.fork (.fork
      (.leaf 0x161f203c7bf) (.leaf 0x4a8517337b0dea)) (.fork (.leaf 0x1d2b4125033)
      (.leaf 0x13c34a49166)))) (.fork (.fork (.fork (.fork (.leaf 0x5c4170e) (.leaf 0x37b0a74))
      (.leaf 0x6bc1adc6b498525c995fa4e8927640780df)) (.fork (.leaf 0x11693c44ea3)
      (.leaf 0x2cb8b242c68af22718893))) (.fork (.fork (.leaf 0x129f29ac9ff)
      (.leaf 0x4a9905337e8cd82e88b1f)) (.fork (.leaf 0x170f4e25387) (.leaf 0x35d4c49))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3f44fcf)
      (.leaf 0x17525d21626587161253c14e63218b5a2d18a611e9879c)) (.leaf 0x29d8a6c29889c9)) (.fork
      (.leaf 0x5d3cc7f) (.leaf 0x20c24f413c040f0de62eb4b992e3cb3429d0a6a28249e1))) (.fork (.fork
      (.leaf 0x1e5d2514931) (.leaf
      (words [0xb72ca0b1f27f89fc, 0x8dec37a8ce03348b, 0xa4118545f516637e, 0x67e412a64a592924,
      0x8309f9]))) (.fork (.leaf 0x13dd4ac5239) (.leaf 0x74d1c086b713d44a550503c90dfa2ca4a75))))
      (.fork (.fork (.fork (.fork (.leaf 0x1749041c0c3) (.leaf 0x13d7)) (.leaf 0x7508ddb)) (.fork
      (.leaf 0x21f73cdcf2d) (.leaf
      (words [0x927fc7b01eb47a6, 0xde02eb4ba32c78a, 0xa4117e45e917537c, 0x84f1d2b04ab92924,
      0x20cc79b53e])))) (.fork (.fork (.leaf 0x450cb1f) (.leaf 0x7e25e534f1ca6c29a8a0828187ad))
      (.fork (.leaf 0x1fa3590561d) (.leaf 0x1f92794d061412104637aca66))))))

/-- A part of `db6_8`. -/
def db6_8_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae)
      (.leaf 0x4f312a03798ba32e3cb1f298c9e1)) (.leaf 0x8be22d0751)) (.fork (.leaf 0x16172e2cb45)
      (.leaf
      (words [0xea224082c206009a, 0x4a6d297ca0327e49, 0xe8cb892cd4b1f29d, 0x5379ccdc2ed4bb02,
      0x185413504940ecdf, 0x352bb4ad52954635, 0x7955d3e74a1d244f, 0xc882f9f9d7e5df89, 0x20]))))
      (.fork (.fork (.leaf 0x12371eac7a1) (.leaf 0x40b8f023758caa)) (.fork (.leaf 0x16434184ff1)
      (.leaf 0x4f5d19145d4df037b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f5d3d1)
      (.leaf 0x16265848f353c84ecc3b28ec23b00df637b4c3530a4b9f29d07ba02dc098))
      (.leaf 0x7e81f9637b4a6a)) (.fork (.leaf 0x19af37dcdbb)
      (.leaf 0x5d1161853b13c83c3cdf12ca4a7529b49f52780799))) (.fork (.fork (.leaf 0x114128e49f5)
      (.leaf
      (words [0xad2c7ca6b22d07a4, 0xcdf537b4c6a31a0b, 0x10cfee3fb0f193ad, 0xa4a9d244490d0594,
      0x542950453c14e]))) (.fork (.leaf 0x20c94ae52a5)
      (.leaf 0x4f0129645b8eb637d8dea3348b331e98796))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a94ea1) (.leaf 0xa74298479d)) (.leaf 0x61c174458614ec3790a5d)) (.fork
      (.leaf 0x4f14c5d) (.leaf 0x1884498900a2edcb992d6cb35))) (.fork (.fork (.leaf 0x4adc959)
      (.leaf 0x12b7)) (.fork (.leaf 0x1e6b4625169) (.leaf 0x4f293c04aa129e3364b332ca49f4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x127d03a4099) (.leaf 0x5888df12e607a6))
      (.leaf 0x3b38ec43ae89df)) (.fork (.leaf 0x174f3c6ced7) (.leaf 0x7e81f964a78f1a37ac9f5)))
      (.fork (.fork (.leaf 0xc532c9caf5) (.leaf
      (words [0xbe1eb47aa1e60109, 0xa6328209fb27c08, 0xe38b8c2cd4b282c7, 0x83798de23378bad2,
      0xeb53ac8eac3a98df, 0xf0fe33cb8f283c64, 0x463d185419105e40, 0xde4f312b54a6d237,
      0x20cc8309e6c4f913]))) (.fork (.leaf 0x1fa1545d4f7) (.leaf 0x161d37ac109)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cccb2f) (.leaf 0x100527a89e8))
      (.leaf 0x3ac8ea83a78d5e30c88b5)) (.fork (.leaf 0x6ffcb99) (.leaf 0x12be4af12b827e07a0)))
      (.fork (.fork (.leaf 0xa7d2544889) (.leaf 0x4ac929e4a5128049d926c496124e4910eac)) (.fork
      (.leaf 0x14e7459d119) (.leaf 0x4a54dfa3780b982ca09e01e88107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1af26bc1aee6bb1aea) (.leaf 0x187e2e60b8f2d1c9ea)) (.leaf 0xcdc2ec0a84256082c))
      (.fork (.leaf 0x129f3c6ceaf) (.leaf 0x4ab8ce21ec07ac))) (.fork (.fork (.leaf 0x53b4a63)
      (.leaf 0x15e352bcda7)) (.fork (.leaf 0x1abb4ecd39f) (.leaf 0x20c35d7975258e4a75))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x44bd12d) (.leaf
      (words [0x6a28209eb22d47ba, 0xcb3c2ca4b2129d0a, 0x5d4fcf3c74ebf37e, 0x4fad3c74e413724,
      0x51254414f853d94f, 0x39748588961c5459, 0x833d87a5d]))) (.leaf 0x5d5174a5d00c7f23d07c8))
      (.fork (.leaf 0xeab35fcd61) (.leaf 0x4a54dfa2ccca7727d47a41e887a0))) (.fork (.fork
      (.leaf 0xeb3280c9db) (.leaf
      (words [0xb820bc7b01ea8107, 0xa0627a89e122e88, 0xca0a6b2988a60282, 0x62e88ba02e24b2a2,
      0xf1337d0dec3780bb, 0x9903b3f7cf383c64, 0x58652bb4a9525244, 0x8325e72]))) (.fork
      (.leaf 0x170f4995253) (.leaf 0x7e5cde12ed8ba3)))) (.fork (.fork (.fork (.leaf 0x95b20bc753)
      (.leaf 0xa7429a8a60)) (.fork (.leaf 0x127b40a4fdb)
      (.leaf 0x4f092a02eb4ba22e3cb282c7ca0927d49eb1ec07ad))) (.fork (.fork (.leaf 0x4a04b29)
      (.leaf 0x4f0cde63780b3227d48b4)) (.fork (.leaf 0x1f895d5574b)
      (.leaf 0x4f853d14a9917e411903e3ab0bb62ca0b1f29ac9fe27d48be1e987a4))))))

/-- A part of `db6_8`. -/
def db6_8_96 : Bank ℕ :=
  .fork db6_8_94 db6_8_95

/-- A part of `db6_8`. -/
def db6_8_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147bf) (.leaf 0x4f3529f37b0dea))
      (.leaf 0x1e6d66f599f)) (.fork (.leaf 0x14e72e3cb3b)
      (.leaf 0x7e89fa07e69e717954f193378cdc2ec0a842560893))) (.fork (.fork (.leaf 0x3fec7cf)
      (.leaf 0x4ef92924598de2)) (.fork (.leaf 0x15114184fe9) (.leaf 0x464517045b904537b0797))))
      (.fork (.fork (.fork (.fork (.leaf 0x4dcd371) (.leaf 0xb2a2c80b1e280879c))
      (.leaf 0x176e5d90da723e87ce)) (.fork (.leaf 0x161d37c4d9d)
      (.leaf 0xdfa2e8cb8f2cd0b2929d09f5))) (.fork (.fork (.leaf 0x103b297c9e7)
      (.leaf 0x12a64a5517e37e8b3429dc7a41e887a0)) (.fork (.leaf 0x1f8b4a95299)
      (.leaf 0x129527a87a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x369cda5)
      (.leaf 0x2ca4a74278479d)) (.leaf 0xb5a2d40b462cf09bf)) (.fork (.leaf 0xff531c4c3f)
      (.leaf 0xf2537e8de029d49eb))) (.fork (.fork (.leaf 0x452c917)
      (.leaf 0x590162c588937a4938ff62d1c0b7)) (.fork (.leaf 0x18954635133)
      (.leaf 0x129e4a752953c70de73780b992ccca6327a879c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x449c0c3) (.leaf 0x162253d94e64f453c14e1137a459d04d3c84b5a2d40b2b2c7ca0828189f5))
      (.leaf 0x3c10dd832b07fd)) (.fork (.leaf 0x15e33b6cec7)
      (.leaf 0x4aa929637a8de62ca0a631e9879c))) (.fork (.fork (.leaf 0x19a729b4a39)
      (.leaf 0x20c47e61e6c3798a63)) (.fork (.leaf 0x1e5553d54eb)
      (.leaf 0x830d7485d1173e496125244b11264000ba32e64b5a2d18b3c2cd4a75)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29b4a67) (.leaf 0x187a5d3962253d8dee29b0a6a))
      (.leaf 0x10563ca8cd22e98825)) (.fork (.leaf 0x6674b8f) (.leaf 0x54054e7))) (.fork (.fork
      (.leaf 0x1ab31fcc7e9) (.leaf 0x7e55f8979c9e68797de55378ca712978823)) (.fork
      (.leaf 0x20cd4195053) (.leaf 0x1f927e412aa45c4de43364a6127f87a6)))) (.fork (.fork (.fork
      (.fork (.leaf 0x61cd871) (.leaf 0x61d0bb62e3cb212988a6027fc7a6)) (.leaf 0xd923198b3a23887b6))
      (.fork (.leaf 0x12433afceab) (.leaf
      (words [0x5e28109c722e87a0, 0x8b8a2ca8b2829c0a, 0xf40fce37dcde2334, 0x979552b84a94fd53,
      0x8321f8])))) (.fork (.fork (.leaf 0x13a92924a03) (.leaf 0xf1d3c388b5)) (.fork
      (.leaf 0x176d4fad37f) (.leaf 0x4a54bad2e389eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40bd02d) (.leaf
      (words [0xa61e9079c1e680b7, 0x8c682d68a0822fc7, 0x124ed43ae4dfb321, 0xf4dc925849111184,
      0x618544d4eb4fad3b, 0x397485d197445869, 0x20cf79d5e6d5d]))) (.leaf 0x12a64a7129231447a2))
      (.fork (.leaf 0x1d3b334ccab) (.leaf 0x3174c282cd0b322814892))) (.fork (.fork
      (.leaf 0xc3d27949c7) (.leaf 0x17465d117422d4893320140c1)) (.fork (.leaf 0x15e3498d249)
      (.leaf 0x4a54ba32ccca7527a879c)))) (.fork (.fork (.fork (.leaf 0x6bbc0e1)
      (.leaf 0x79c0de1297093d24c080f)) (.fork (.leaf 0x117d414cfcf) (.leaf 0x79ad2b04ab9295)))
      (.fork (.fork (.leaf 0x11872eb4b1f) (.leaf 0x8331fa04f453ca4f0d19045f917c3798b351e8079c))
      (.fork (.leaf 0x18815d5570f) (.leaf 0x184d3224905))))))

/-- A part of `db6_8`. -/
def db6_8_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c921) (.leaf 0x4f94bb52d6cb33))
      (.leaf 0x3f78eb23618c5a2cb87ad)) (.fork (.leaf 0x5cecb53) (.leaf 0x19964a5526d459cb1f)))
      (.fork (.fork (.leaf 0x13831f2c7ad) (.leaf 0x4a992911e88109)) (.fork (.leaf 0x176d4184ffb)
      (.leaf 0x119145b8f2137b0a08)))) (.fork (.fork (.fork (.fork (.leaf 0x5455511)
      (.leaf 0x5d5974c5c3d632414d0433ff8fee321cb8f29d09ea))
      (.leaf 0x189061f18726179854612926444e0ee0)) (.fork (.leaf 0x831cdf7)
      (.leaf 0x5421370491111836447bb))) (.fork (.fork (.leaf 0x49149ff) (.leaf 0x45f4b1f)) (.fork
      (.leaf 0x15174fad373) (.leaf 0x87de0c3544d50c53d94ec3cb4cde23908e223807b8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c14f03) (.leaf 0x7e653e84f292b537eccd92e64b28298c9fe27a879d))
      (.leaf 0x2950a4a2900a3626f475c)) (.fork (.leaf 0x5864c75)
      (.leaf 0x13e045a0b992ca0b1f28207b0))) (.fork (.fork (.leaf 0x14ff251c8e3)
      (.leaf 0x20c282f92b14a9d17d45c8ea237b4bb72c7c9f5)) (.fork (.leaf 0x1fa14645175)
      (.leaf 0x74f9d3474a93b64a28cae298ca5727d492a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x534c0eb) (.leaf 0xeb7)) (.leaf 0x45e116e311c796)) (.fork (.leaf 0x1aeb3cdceef)
      (.leaf 0x4f091752e8cb992ca87b0))) (.fork (.fork (.leaf 0xebb2cf4b07)
      (.leaf 0x13c33ae08b51ea8799)) (.fork (.leaf 0x1e6b58cd613) (.leaf 0x13d037c4bb62c7c9eb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb0baa2ea0ba6) (.leaf
      (words [0x6127fc9ea27a0107, 0xcb932d40b3c29b4a, 0x218c7e31f0bb72e8, 0x53f44ede37a8cdf3,
      0x37a41850493fb8fe, 0xd53eb4f1d38e4e21, 0x5871612544951053, 0xa379557485cf9643, 0x1f])))
      (.leaf 0x1384496112c31f08f7)) (.fork (.leaf 0x1e6b2eb4b8d)
      (.leaf 0x174e58894f6496124e491116a4000ff63fb0bb72e8cb992d68b2a))) (.fork (.fork
      (.leaf 0x3a9c8af) (.leaf 0x17625d397445cc17265c7125844b0ed4)) (.fork (.leaf 0x162145c5121)
      (.leaf 0x4ad12b24ac12ae)))) (.fork (.fork (.fork (.fork (.leaf 0x7e29f88) (.leaf 0xff7))
      (.leaf 0x3f58eaa35f8c522c987d61f307c21ee07ae1e9c79a)) (.fork (.leaf 0x13c33c44eb7)
      (.leaf 0x4f913d64a9d2a14a79262496124e37eccd92e64b8e2cd0b2a2ca4a6327e87a6))) (.fork (.fork
      (.leaf 0x589ca77) (.leaf 0x162258614f653b11853584bab2d68b502cacb1f27809dc27687a6)) (.fork
      (.leaf 0x1f894f453c7) (.leaf
      (words [0xb01eb47a01e70798, 0xc9fe27d49eb22d47, 0xe64b202c70a6c29a, 0xa3a94df0379cbb62,
      0x3e3f8cfcc3c3cea, 0x913c24ab92a545a9, 0x7e25e5d795573e4f, 0x20c3])))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4625185) (.leaf 0x4e412be499125a4918df13218b5b29dca742984a0927a80c2))
      (.leaf 0x82f1f907990cd7)) (.fork (.leaf 0x112b369cd75) (.leaf 0x45d4df02c849f5))) (.fork
      (.fork (.leaf 0xf07295c9df) (.leaf 0x14f653c14eb3c74f0f2784107)) (.fork (.leaf 0x18754a6d25d)
      (.leaf 0x4a54b5027d49ea)))) (.fork (.fork (.fork (.leaf 0x2d1c7c5) (.leaf 0x3a90ea23a80e9c))
      (.fork (.leaf 0x136d3fa4fdf) (.leaf 0x20cc7e80cd92e88a6a))) (.fork (.fork
      (.leaf 0x12bf2edcb2b) (.leaf 0x13d04f353c3)) (.fork (.leaf 0x20cd5dbd753) (.leaf
      (words [0x7529789e622c08ae, 0x8e9c37a8de13378a, 0xcb8f1c3c68eb93a8, 0x2463d18941350423,
      0x3984e1137a4dc129, 0x293c64f113ac4e89, 0x1e684f793cc4f])))))))

/-- A part of `db6_8`. -/
def db6_8_99 : Bank ℕ :=
  .fork db6_8_97 db6_8_98

/-- A part of `db6_8`. -/
def db6_8_100 : Bank ℕ :=
  .fork db6_8_96 db6_8_99

/-- A part of `db6_8`. -/
def db6_8_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e9c7a1)
      (.leaf 0x1d4a7511af167199c02ecc82c)) (.leaf 0x20c5623587f)) (.fork (.leaf 0x13db2e9cb2f)
      (.leaf 0x4f0cde0))) (.fork (.fork (.leaf 0x3f647a5) (.leaf 0x7529d487511d42)) (.fork
      (.leaf 0x14e740ecfe9) (.leaf 0x464517c45c116e45b11664114dec37acd7327d47a0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4aad2a9) (.leaf 0xba22e64b8f29d09f4)) (.leaf 0x13ea4f80d8928207b0))
      (.fork (.leaf 0x14f137c4d91) (.leaf 0x45d4de62ca4a6327d49ea))) (.fork (.fork
      (.leaf 0x402c9e9) (.leaf 0x1041)) (.fork (.leaf 0x1e5f4a9d293)
      (.leaf 0x4fa13cd4ef0fe22ccc7aa))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x338ccdd)
      (.leaf 0x54014ec4dc0b992cf4b2127fc7b8)) (.leaf 0x13e44ae118c3370959)) (.fork
      (.leaf 0xebf319cc35) (.leaf 0x4a852953124b8e27a87a3))) (.fork (.fork (.leaf 0x104524f48bb)
      (.leaf 0x3fd8eca31c8b461f107c2)) (.fork (.leaf 0x187345a5137) (.leaf 0x37c0de02c7c9e1))))
      (.fork (.fork (.fork (.fork (.leaf 0x3fd40b9)
      (.leaf 0x61e974e58894f64e393884e1137a4dc117444d8b8f2cd079c))
      (.leaf 0x79c9e6837e0dee3784dda3740dc636f0a5e24c8806)) (.fork (.leaf 0x14f13c64ec3)
      (.leaf 0xcb0295c92c))) (.fork (.fork (.leaf 0x61d4a67) (.leaf 0x13e14a9905337ecb1f)) (.fork
      (.leaf 0x175553f54ad) (.leaf 0x5d257403780c89298c9001f500c3)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2934a49) (.leaf
      (words [0xb529849ef1f6079d, 0xd1344458f3835d0b, 0x3993eb4af125845a, 0xa5d497485cf95145,
      0xfa079dde7479ad88, 0x1]))) (.leaf 0x103a3c38de22e28807)) (.fork (.leaf 0x187f2e8cb57)
      (.leaf 0x30f4b1127949c9))) (.fork (.fork (.leaf 0x1749203c7cf)
      (.leaf 0x833118745fcdfa37e0b21)) (.fork (.leaf 0x1f994175049)
      (.leaf 0x1262493924437c0bad2d40b21298c9e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17645d897605d7975c) (.leaf 0x1887)) (.leaf 0x2bf8af426f8892)) (.fork
      (.leaf 0x117f3c84e9d) (.leaf 0x4a7cdf11e64109))) (.fork (.fork (.leaf 0x4deca09)
      (.leaf 0x1ae66b212764528a6d290c9df)) (.fork (.leaf 0x174f4f2d387) (.leaf
      (words [0x1f29a0a0227987a7, 0xb9c2e20b262c90b, 0xaa0df437c4bb62ed, 0x54f953c74a94fd43,
      0x87d5f947975e5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fbcfed)
      (.leaf 0x4ad12b249348ec1e8c0b9)) (.leaf 0xf203c58f0c30d48ae)) (.fork (.leaf 0x61f4c87)
      (.leaf 0x1237442d103311cb2e28087aa))) (.fork (.fork (.leaf 0xb07276c9bd)
      (.leaf 0x5d7d3db4e1137e415d0003fe8fe5)) (.fork (.leaf 0x14f54a75243)
      (.leaf 0x1e744f0d295459cf353a5cb292c80b1e29b0a6a27ac796)))) (.fork (.fork (.fork
      (.leaf 0x65ec0df) (.leaf 0x83320c237dcba2)) (.fork (.leaf 0x116b40f4fcf)
      (.leaf 0x4f291913360b9929ac7a6))) (.fork (.fork (.leaf 0x11692e34b1f)
      (.leaf 0x4f0ceb82e38b3522d47a0)) (.fork (.leaf 0x20cf58fd627)
      (.leaf 0x61f98744f853d1461504d4124fe52eb4b462cf0b1f29d49eb22b87b1))))))

/-- A part of `db6_8`. -/
def db6_8_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48eb)
      (.leaf 0x13ca45d116a45791544528dfb2ed8b3329ac79c)) (.leaf 0x3f40ea42c80799)) (.fork
      (.leaf 0x16392eb4b49) (.leaf 0x1e5f3370bb02e60b962e24a5f256093d222082c))) (.fork (.fork
      (.leaf 0x1293201c7a3) (.leaf 0xdda2edcbad2e8ca60)) (.fork (.leaf 0x1751411d001)
      (.leaf 0x464516e37b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x14c653114c253014be)
      (.leaf 0x20c882f9f897975e5537dca70)) (.leaf 0x7ce1f107ba1e9879c)) (.fork (.leaf 0x79acde7)
      (.leaf 0x5440d923198b3a23888e0))) (.fork (.fork (.leaf 0x116d299c9f5)
      (.leaf 0x61c529d4a5525c410d03b35f4c8630f4c2b29ac9e9)) (.fork (.leaf 0x14f14f2d36d)
      (.leaf 0x87dde77539918f46251184448f2f3c3ceba3a94a61))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b04ebf) (.leaf
      (words [0x7429889ea27a079d, 0xcf1c3c4cc7c2d18a, 0x64d17945a5166414, 0x64f953cd4a692584,
      0x62c589961c53b14e, 0x62117585d21]))) (.leaf 0x187e5d4962653e8a75)) (.fork (.leaf 0x53e4c69)
      (.leaf 0x12a73c8ceae3ab0ea6))) (.fork (.fork (.leaf 0x4ec4929) (.leaf 0x4f912b84630cdc))
      (.fork (.leaf 0x1f954615171)
      (.leaf 0x1f977069c006ff9bf854314f653c14da5360ca2292891e041c0e9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x138d) (.leaf 0x13c3)) (.leaf 0x3c08ef83bb8b07)) (.fork (.leaf 0x18713c44ee1)
      (.leaf 0x20cc4f092b04ab92ac37d4bad2e64b2029dca0927d47b0))) (.fork (.fork (.leaf 0xd912ce4afd)
      (.leaf 0x79c4bb32e2c893)) (.fork (.leaf 0x1877587d5e3)
      (.leaf 0x1e6b4f412a537b0dea3798bb62c7ca75298c9eb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d6cb57) (.leaf
      (words [0x6127fc79d041c0b8, 0x4ba32e4cb3c29b4a, 0xf94fd137c4c78319, 0x44df90614010ffa3,
      0x3eb4f5d3c74e3938, 0x21642545951053ad, 0x795587e5d617525d, 0x7e8de75])))
      (.leaf 0x1370491111831a08e3)) (.fork (.leaf 0x74acb99) (.leaf
      (words [0xe01ec47a3041c0b7, 0x4b2929d4a69280c9, 0xa94df02e8cb992cd, 0x24118f1c3c40f0a3,
      0x167448911c446111, 0x292b54a9529e4615, 0x53993eb4f753d54f, 0x6d586161254314ec,
      0x20c37e8df977e2de])))) (.fork (.fork (.leaf 0x31cc8ef) (.leaf 0x11843a84d742ec8b1c27c0798))
      (.fork (.leaf 0x150b461d119) (.leaf 0xf1737b0b94)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d3674d1d3274c1d2e) (.leaf 0xb982ca89ea)) (.leaf 0xdfa3770dd204200e0)) (.fork
      (.leaf 0x137b3b34eb7) (.leaf 0x12a03798b2b29b0a6227fc7a6))) (.fork (.fork (.leaf 0x5814a4d)
      (.leaf
      (words [0x911e987a41d4c099, 0xcaf529aca0527708, 0xcbcb2b2c7cb122bf, 0x930a4bb72e2cb5a2,
      0xeba37ecded337ccd, 0x690534120f133b50, 0x4a5d252492123741, 0xd64f413c74ad52b2, 0x83013])))
      (.fork (.leaf 0x1e534f1d3bd) (.leaf
      (words [0x3c2caca6b27ac109, 0x911c4140ba32e64b, 0xaa124e463d189448, 0xc53c13d44e1137a4,
      0xf977e25890587150, 0x21f783320c37e8d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45d516d) (.leaf 0x61e96224a7d25b4914dee29b0a6a)) (.leaf 0x1adc6b49ac83264916))
      (.fork (.leaf 0xfd535f4d69) (.leaf 0x58f163223a87be))) (.fork (.fork (.leaf 0x3b2c9e1) (.leaf
      (words [0xad2c7cb132bf49e1, 0x8fec3c64f1335acb, 0x39917141650073fb, 0xd795587954114f55,
      0x1e6]))) (.fork (.leaf 0x17554a95255) (.leaf 0xc8631f0b471ec40b7)))) (.fork (.fork (.fork
      (.leaf 0xa7b208c75b) (.leaf 0x1d3674c0ba3)) (.fork (.leaf 0x12a54134fd5)
      (.leaf 0x12964644de629d8a742980a09))) (.fork (.fork (.leaf 0x129f2e64b29)
      (.leaf 0x119346109f5)) (.fork (.leaf 0x1fa35da5749) (.leaf
      (words [0x992d44b2b29d48f8, 0x912c44990464000b, 0x4313ca4e1137e4a7, 0x77e2d7485d1173e5,
      0x7e81f9])))))))

/-- A part of `db6_8`. -/
def db6_8_103 : Bank ℕ :=
  .fork db6_8_101 db6_8_102

/-- A part of `db6_8`. -/
def db6_8_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f7c7dd)
      (.leaf 0x667126c4500bb629b4a39)) (.leaf 0x20cf752dd37)) (.fork (.leaf 0x15112ec4b39) (.leaf
      (words [0x327e49ea27989c9, 0xccae2c9cb1f29b4a, 0x40cfdf3f58de735a, 0x54a2928446351854,
      0xd214f353b64ec12b, 0x21d3e74a9d287491, 0x87d5f9d79ddd4a75])))) (.fork (.fork
      (.leaf 0x112b1f2c799) (.leaf 0x28109fa27c09c8)) (.fork (.leaf 0x1625411cff7)
      (.leaf 0x83313d44aa10502e8ca75)))) (.fork (.fork (.fork (.fork (.leaf 0x13c24f013be4ef13ba)
      (.leaf 0x161237e8b2a29d09f427a80b7)) (.leaf 0x79c9e683784a5e24c8806)) (.fork
      (.leaf 0x174b37acda5) (.leaf 0x2e60b2929d09f5))) (.fork (.fork (.leaf 0x444c9ef)
      (.leaf 0x1e775cf91674184b5a2c7ca6127a47c41ec009a)) (.fork (.leaf 0x1f9f4aed29d)
      (.leaf 0x116f459d04c3f408bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37b4deb)
      (.leaf 0x833dfa1621187e5d617565d4973e5c3d6425458c7d)) (.leaf 0x10043fe8ff03f989e9)) (.fork
      (.leaf 0x118d3374c47) (.leaf 0x12a04a5117445a0de22e60b3529dca6a27fc9f527848bf1e9879c)))
      (.fork (.fork (.leaf 0x49648f9) (.leaf 0x13ea4fa13e4)) (.fork (.leaf 0x1d3d461515d)
      (.leaf 0x4a78ce22e64b2b29dca6b28249f5)))) (.fork (.fork (.fork (.fork (.leaf 0x4904099)
      (.leaf 0x13d14e2104d3f94f212d6cb2b)) (.leaf 0xfd63f30d6a30f88bf)) (.fork
      (.leaf 0x16373cb4ec5) (.leaf 0x13d045fcdfb))) (.fork (.fork (.leaf 0x1d432a1ca53)
      (.leaf 0x1e6c4e1137a4dc129e45a8f163798bad2e64b33298c8b5)) (.fork (.leaf 0x1e7754554e7)
      (.leaf 0x1e554f412a537c0bb62cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c20b06) (.leaf 0x2ed8a74282079d)) (.leaf 0x28209fe27d0889)) (.fork
      (.leaf 0x6b5cba3) (.leaf 0x20c57e596364f78f2d3c90ecf3364c7231a0c352ea0ba62cc8a75))) (.fork
      (.fork (.leaf 0x1f89206480f) (.leaf 0x104c411c8bf)) (.fork (.leaf 0x12a545e5101)
      (.leaf 0x2edcb992caca7728249eb)))) (.fork (.fork (.fork (.fork (.leaf 0x626d899)
      (.leaf 0x14f64dc0b8f2cf4b2127fc7b8)) (.leaf 0x3738ca2292891e1fc80e9)) (.fork
      (.leaf 0x12953c4cead) (.leaf 0x11742e8cb8f2c8479c))) (.fork (.fork (.leaf 0x13cf29dca05)
      (.leaf 0x3b14ebb)) (.fork (.leaf 0x187f4f4538f) (.leaf
      (words [0x6127bc9e01ea87a6, 0xcb332cacb202c78a, 0x218bb72eb0b9f2e3, 0x23aacea837d0de23,
      0x3fd8f213c3ceb, 0xb918545f5167440d, 0x5d396224f953d14a, 0xcf7e25e5561f987a, 0x20]))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x414504d) (.leaf
      (words [0x7429a8a081e680b7, 0xdfb31a0b5a2ca4a, 0xffa3f94f213ad, 0x64f1d17540290044,
      0x61c544d4eb4fad3d, 0x79d574e5d21]))) (.leaf 0x54014f653b0c6723907b8)) (.fork
      (.leaf 0x7e6ccdf) (.leaf 0x4aa92a84a992a4))) (.fork (.fork (.leaf 0x3774a57)
      (.leaf 0x13c24a9129a45f504637e8de02ed8a7729ac79c)) (.fork (.leaf 0x16234a7d251) (.leaf
      (words [0x332cac9f523b87ad, 0x8bb72e8cb8f2d1cb, 0xde917f459ceca37e, 0x2587161a58613d14,
      0x162]))))) (.fork (.fork (.fork (.leaf 0x7e4c107) (.leaf 0xf3427688ae)) (.fork
      (.leaf 0x11914194fd1) (.leaf 0x13e84f5138e4e1137a37b0dea2eb4ba32e3cb352c7c7b0))) (.fork
      (.fork (.leaf 0x12532d44b2b) (.leaf 0x83092ab45f917c3c58dfa2e3cb322c84a6a27d479c)) (.fork
      (.leaf 0x1e5f5d5d743) (.leaf 0x13d64f30ea22ed8ba32cacb1f29d0a6027d48ae))))))

/-- A part of `db6_8`. -/
def db6_8_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x277c9db)
      (.leaf 0x463cbb62ed0bb02c80b1e27bc890)) (.leaf 0x3fd0ec83670c702d107c1)) (.fork
      (.leaf 0x17532e7cb51) (.leaf 0x45e8dea3798de02c7c107))) (.fork (.fork (.leaf 0x14af1f2c7b7)
      (.leaf 0x61d974a588d4f237a8a6a)) (.fork (.leaf 0x187d412500d) (.leaf 0x11913c44a09)))) (.fork
      (.fork (.fork (.fork (.leaf 0x162e58b162a58a1626) (.leaf 0xdec2e3cb4729d09ea))
      (.leaf 0x1064414104640c9028407900a4000ff63f88fd8)) (.fork (.leaf 0x11173afcea1)
      (.leaf 0x4dd4c862cf87ba))) (.fork (.fork (.leaf 0x126b28dc9fb)
      (.leaf 0x13e04a9918845e904640f0fce37e8dee3360ba22c7c9e1)) (.fork (.leaf 0x16274f4537b)
      (.leaf 0x83313d44aa0ba329d49eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c8cf21)
      (.leaf 0x13c74a912903f58eaa2c987a3)) (.leaf 0x14dc53494c852f8b3d)) (.fork
      (.leaf 0x1641338cc73) (.leaf 0x83093d045f8bad2e64b8f2caca7428247a6))) (.fork (.fork
      (.leaf 0x184d244c905) (.leaf 0x79d9e6c3790a62)) (.fork (.leaf 0x1377492d237)
      (.leaf 0x4aa929c4a54dfa2e38b2127ac796)))) (.fork (.fork (.fork (.fork (.leaf 0x161d041c0b9)
      (.leaf 0xfce)) (.leaf 0x1f907990cd7)) (.fork (.leaf 0x1f8b3c84f15) (.leaf 0x4f1919145d4cd8)))
      (.fork (.fork (.leaf 0x11172cecb1d)
      (.leaf 0x4fa93c33ae0df4379cce23380c2a2e64b2929808b51e8c7a0)) (.fork (.leaf 0x1f89589d623)
      (.leaf 0x4f40bb62cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3148c50)
      (.leaf
      (words [0x7429849ff1e740b8, 0xc652d18b3c2c84a, 0xf94f353b50df131e, 0x44df906041350043,
      0x3eb4f5d3c74e3938, 0x963c545951053ad, 0x795587a5d3974859])))
      (.leaf 0x4e892764528dc63268913)) (.fork (.leaf 0x20bf2e9cb9d) (.leaf
      (words [0xb72ca47d61e9079a, 0xede3b6cd873218b, 0x28fcf3cd4f213b8, 0xe4f5538849812374,
      0x833d898624987])))) (.fork (.fork (.leaf 0xf03249c8af) (.leaf 0x162258611223b28bad2d1cb2b))
      (.fork (.leaf 0x163d463511f) (.leaf 0x53ccdeb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x830e0bf) (.leaf 0xcd5)) (.leaf 0x496112c4000ed431f0b501f2c7ae)) (.fork
      (.leaf 0x13d13c84eb3) (.leaf 0xd93))) (.fork (.fork (.leaf 0x5ceca57)
      (.leaf 0x7e89fa07e690644179053412104637ec109)) (.fork (.leaf 0x20bf4f6d3d1) (.leaf
      (words [0xf027809dc1ec4798, 0x8b1c29d4a0327fc9, 0xf78df02eb4b992cb, 0x14a4d12244611033,
      0x618584950c53b12a, 0x2de6d795574f5871, 0x830df977e])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x494524f) (.leaf 0x189a5dbd63c58c9381499519229d0a0224108e61f387ba1ea87a703000b8))
      (.leaf 0xbb62eb0aff)) (.fork (.leaf 0x125f36bcd7d) (.leaf 0x1174379cb2928089f5))) (.fork
      (.fork (.leaf 0xf2729dc9e1) (.leaf 0x13d04f192a045e116637d0de21ea8796)) (.fork
      (.leaf 0x187f4a95261) (.leaf 0x13e84f793ca4f00fe23c9cb33)))) (.fork (.fork (.fork
      (.leaf 0x3a8c79b) (.leaf 0x4199064418105e)) (.fork (.leaf 0x13c7410cfdf)
      (.leaf 0x119145a0ba22cac8bf))) (.fork (.fork (.leaf 0x4e64b35)
      (.leaf 0x13e54ee13b64eb93ac49c118f4554f373adcde72ed4b1d256490c224c796)) (.fork
      (.leaf 0x1e75624d86d) (.leaf 0x79d0a6128249eb))))))

/-- A part of `db6_8`. -/
def db6_8_106 : Bank ℕ :=
  .fork db6_8_104 db6_8_105

/-- A part of `db6_8`. -/
def db6_8_107 : Bank ℕ :=
  .fork db6_8_103 db6_8_106

/-- A part of `db6_8`. -/
def db6_8_108 : Bank ℕ :=
  .fork db6_8_100 db6_8_107

/-- A part of `db6_8`. -/
def db6_8_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e6c797) (.leaf 0x4f30de72ed8a75))
      (.leaf 0x1fa36265875)) (.fork (.leaf 0x13cb2e64b33) (.leaf 0x174e5d1125844b0ed42eb4b51)))
      (.fork (.fork (.leaf 0x3c2c805) (.leaf 0x6219884620187e)) (.fork (.leaf 0x13eb417cfe3)
      (.leaf 0x119127f88bf)))) (.fork (.fork (.fork (.fork (.leaf 0x4a8529d)
      (.leaf 0x13cb4120fcf37c4b2129d0a6127ac8be)) (.leaf 0x12b84ab8d7f27e07a0)) (.fork
      (.leaf 0x14b736bcd91) (.leaf 0x13cc4a792943798b352ca4a6b27d49eb))) (.fork (.fork
      (.leaf 0x3fec9e5) (.leaf
      (words [0x6123ec8f61eb47a4, 0x8b4e2d30b462c7ca, 0x7c0c7a31e0bb72d6, 0xd45d512e41090013,
      0x3db4f3538e4e2117, 0x2173e5cc97285c79, 0x5d917605d7974e5d, 0x833df96]))) (.fork
      (.leaf 0x1d374aad28d) (.leaf
      (words [0xaf1eb87ac1e980b9, 0x8b502ccca6127848, 0xa94cd83358b8f2d6, 0x4f9518f3c74f0f3,
      0x79dd4f])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x32c4cab)
      (.leaf 0x79d574e5d213844960ed42e8cb512c84a6123e07cc)) (.leaf 0x13d24a9917a37d8947)) (.fork
      (.leaf 0xe9530f4c33) (.leaf 0x4aa92a14a5917b45acde62e38b2827ac7a3))) (.fork (.fork
      (.leaf 0x100d24148bf) (.leaf 0x18745d214f02d1ca6b)) (.fork (.leaf 0x1761461512b)
      (.leaf 0x6134dc3)))) (.fork (.fork (.fork (.fork (.leaf 0xf2b)
      (.leaf 0x61fd18945c91684168f2d3a88ea12eacb212c1c9df)) (.leaf 0x37e0dee3790bb22ea0aff26f8892))
      (.fork (.leaf 0x14f13c64ebb) (.leaf 0xb1f1e640e9))) (.fork (.fork (.leaf 0x6134a3f) (.leaf
      (words [0x7327989c922d4798, 0xcc532cd0b322c7ca, 0xad0eae37d0ded316, 0x63cb8f283c38eb63,
      0x2ac4a9504c412104, 0x13e14f1d2b44ac9]))) (.fork (.leaf 0x162b53fd4a5)
      (.leaf 0x1e554f412ae4a94f0e37c0bb62e8cb992c7ca6a27ac8b5)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x28e4a35) (.leaf
      (words [0x827bc7a61e74107, 0xb1d29c0a6b2988a, 0x7b0de72ed8bb02c8, 0x33f7cf193c4cea53,
      0x24e492118445e905, 0xe52aa4a912624949, 0x58b150053c93c84a, 0x8461f98745d61752,
      0x20c97e5df8979558]))) (.leaf 0x102e3c08dd632a87fb)) (.fork (.leaf 0x61a4b5b)
      (.leaf 0x79d1e704aed2a94a991913f44de029d8a0927d47a7))) (.fork (.fork (.leaf 0x17111f547cb)
      (.leaf 0x48dcd87316cc2b)) (.fork (.leaf 0x1e69416503b) (.leaf 0x4a6d2951e987a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748) (.leaf 0xdf9))
      (.leaf 0x8331d347021adc621175858b13d44aa1050)) (.fork (.leaf 0x11733c6cea3) (.leaf
      (words [0xe027789322060799, 0xcb3529b49f827d49, 0x788ce3334cbad2e8, 0xe3cc0f0a37c4de43,
      0x23e45f117145acfd, 0x1d2b54aa12934911, 0x7e51f9279913d54f])))) (.fork (.fork
      (.leaf 0x12b92a149f9) (.leaf 0x2e7ca73251c891)) (.fork (.leaf 0x173f4efd387)
      (.leaf 0x21f7830de7758fd622586961846251672ecc9f523b87c2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xfe43f88fe03f78fdc)
      (.leaf 0x79d5e6d617185261214e649891363b78cd92d70a6124107d8)) (.leaf 0x37d8dec3788c29)) (.fork
      (.leaf 0x176d338cc7d) (.leaf 0x13cd4a85173))) (.fork (.fork (.leaf 0x1f9d256493b)
      (.leaf 0x18844e3900a2edcb992d6cb2b)) (.fork (.leaf 0x14e74a4d245)
      (.leaf 0xf363a5ccde27989dc22c0888)))) (.fork (.fork (.fork (.fork (.leaf 0x615c0e9)
      (.leaf 0x1290)) (.leaf 0x1e7037e0dee379cdda3740dc636f0a5c24c0804)) (.fork
      (.leaf 0x112f400cfd1) (.leaf 0x119145f9167379ccd82e8c7a6))) (.fork (.fork (.leaf 0x453cb1d)
      (.leaf 0x1f9e7e25e5f4f213c337d8de63784b8e2cd494722d48061e60797)) (.fork (.leaf 0x20c558d5627)
      (.leaf 0x4f312a93798ba32ca8b2027f89f527ac7a0))))))

/-- A part of `db6_8`. -/
def db6_8_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f48bb)
      (.leaf 0x457915445291402ed8b8f2caca6d)) (.leaf 0x9e627709c826f875d)) (.fork
      (.leaf 0x16272e8cb43) (.leaf 0x7e752b94a74bb12e60b962ca8b28))) (.fork (.fork
      (.leaf 0x12551f247a1) (.leaf 0x3c70df02e609eb)) (.fork (.leaf 0x173f40fcfff)
      (.leaf 0x11914110df037b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f853df)
      (.leaf 0x1fa15d496265398f353c64c8629809df1ee879c041c098)) (.leaf 0x833a0c437d4a76)) (.fork
      (.leaf 0x750cddd) (.leaf 0xebb27809de))) (.fork (.fork (.leaf 0x1167297c9f1)
      (.leaf 0x4a9d18645f4de73360b1f)) (.fork (.leaf 0x14af4e0d36f) (.leaf
      (words [0x227b893322d47aa, 0xa682998a5e2970a, 0xe70b982e58b8a2e2, 0xe334cbb62ed0ba82,
      0xdf13784d8635cccd, 0x84fde3f50eb23aa0, 0x7e513db4f1d2a541])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3abcead) (.leaf
      (words [0x6027bc9ea27a08ee, 0x8de43218c722988a, 0x4b512444690023fb, 0xe4de926249391694,
      0x53b138]))) (.leaf 0x61e974e58894f637b8a67)) (.fork (.leaf 0x539cc67)
      (.leaf 0x20cf4f313c24ab8ce22edcb992e3cb2929dc9f527ac7a3))) (.fork (.fork (.leaf 0x4df48ef)
      (.leaf 0x4aa529c4a690533ab0b28)) (.fork (.leaf 0x1e75464d169)
      (.leaf 0x116a2e8cb992ca4a6b28249eb)))) (.fork (.fork (.fork (.fork (.leaf 0x4a9c09b)
      (.leaf 0xf17)) (.leaf 0x175658a94fe37d8a71)) (.fork (.leaf 0x175f3cb4ecf)
      (.leaf 0x20cc4f512a83c70f122e8ca75))) (.fork (.fork (.leaf 0xd692c44afd) (.leaf
      (words [0x1f298ca0822d47a7, 0x8cde3370bad2e38b, 0xa7929b3c64df8379, 0xa79d13eb4f0d2b54,
      0x20cc7e81f9]))) (.fork (.leaf 0x20cd545d501) (.leaf 0xdf12ed8b992cc89eb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d1cb43) (.leaf 0x1e7279a104d40f903c40e8de129788ba))
      (.leaf 0x3f70fd23f208bd)) (.fork (.leaf 0x705cbb7) (.leaf 0x30c0b9))) (.fork (.fork
      (.leaf 0xb8b24cc893) (.leaf 0x4f313c24a54df02cd4a6a28247b0)) (.fork (.leaf 0x14f745cd119)
      (.leaf 0x3780a61)))) (.fork (.fork (.fork (.fork (.leaf 0x1c1e7071c1a7061c16)
      (.leaf 0x4f3116f2e389ea)) (.leaf 0x7c41ee87a61e700c0)) (.fork (.leaf 0x12b53ca4ead)
      (.leaf 0x4f74b2127f87a6))) (.fork (.fork (.leaf 0x5404a75)
      (.leaf 0x174e5d1112c3b50bab2d447a6)) (.fork (.leaf 0x1c014f353af)
      (.leaf 0x7975e554f913d04a94f0f37c0bb62e64b3229b09eb22d47a6))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4555151) (.leaf 0x4008ffe3ff07cf)) (.leaf 0x621987c61c8c8924107d8)) (.fork
      (.leaf 0xedb36bcd5f) (.leaf 0x621175858b15004f512a845f10503c90dfa37e0a76))) (.fork (.fork
      (.leaf 0x3b0c9df) (.leaf 0x1e5561d57505d3961440ed00437acde031a8c3d2e24a5f27a49312014109))
      (.fork (.leaf 0x17494a7d253) (.leaf 0xde12e38a7427848bf)))) (.fork (.fork (.fork
      (.leaf 0xa3f1f9c75b) (.leaf 0xa7629b0a62)) (.fork (.leaf 0x129740fcfdb)
      (.leaf 0x83353eb4f592b54aad29a4644fe237a8b33))) (.fork (.fork (.leaf 0x12912e24b25)
      (.leaf 0x20ce79a93c34a4516737c0deb3364bb72ccca6027d08b5)) (.fork (.leaf 0x1f995d7d749)
      (.leaf 0x13d02ed8b1f29d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_111 : Bank ℕ :=
  .fork db6_8_109 db6_8_110

/-- A part of `db6_8`. -/
def db6_8_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7cd) (.leaf 0xbb62cc8b2029d4a6d))
      (.leaf 0x1f976ba5ad3)) (.fork (.leaf 0x14f12e64b3d) (.leaf 0x4a7129a4a4104d40ecfda22fc7a7)))
      (.fork (.fork (.leaf 0x410480f) (.leaf 0xb2a27f87a6)) (.fork (.leaf 0x161540e4ff3)
      (.leaf 0x464517e45b904537b0b9927d0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d385)
      (.leaf
      (words [0x222d07aa1e80099, 0xbac2e50b2e2c70a, 0x6251713c98ea337b, 0x979553e54ae12934,
      0x1f9]))) (.leaf 0x6bb9ae43714a4024507e8)) (.fork (.leaf 0x171136c4da7)
      (.leaf 0xb8f2ca4a0227d49eb))) (.fork (.fork (.leaf 0x105129d49e9)
      (.leaf 0x4f1d0453f7ca6c29a8a0327a89e8)) (.fork (.leaf 0x1f974acd29f)
      (.leaf 0x545950c3198b3d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3798de43788de0)
      (.leaf 0x117e45d117245a503d3f388bf)) (.leaf 0xede3b50eca3b009db)) (.fork
      (.leaf 0x110d3174c49) (.leaf 0x4a50de62eb0ba32cd4b1f29d49ff27ac8b0))) (.fork (.fork
      (.leaf 0x460494f) (.leaf 0x13e3)) (.fork (.leaf 0x19c3463d13f)
      (.leaf 0x13c245a8dfa2e8cb992cd0b2a27d47a7)))) (.fork (.fork (.fork (.fork (.leaf 0x1159)
      (.leaf 0xb9829887a6)) (.leaf 0x3cd8cde2ec882f)) (.fork (.leaf 0x161d3c64ecd)
      (.leaf 0x79d9e5f7954de2338cb89))) (.fork (.fork (.leaf 0x1bf5298ca4d)
      (.leaf 0x4ad529d4a5cde62eb4b8e298c7b0)) (.fork (.leaf 0x1e6d54154ed) (.leaf
      (words [0x942c7ca6827ac8b5, 0x8dfa37c0bb62e88b, 0xa9516a459904640f, 0xe6b4987a5d396224,
      0x7e8de5574a9bf]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca73)
      (.leaf 0xfd837e8ce32eb4ba32ca4a77298479d)) (.leaf 0x1ec07a61e70751)) (.fork (.leaf 0x6714bb5)
      (.leaf 0x7e813c94a8516e4118de629b0a60))) (.fork (.fork (.leaf 0x1d4320b47fd)
      (.leaf 0x79913bf4ac118945acb21)) (.fork (.leaf 0x126144d5103)
      (.leaf 0x12a44a54df437acde02ca07a2)))) (.fork (.fork (.fork (.fork (.leaf 0x623588b)
      (.leaf 0x45f90533f94fdb)) (.leaf 0x3690c782d308f41f200c3)) (.fork (.leaf 0x12573b4ceab)
      (.leaf 0x14f64910fec2ed4ba32cf4b35))) (.fork (.fork (.leaf 0x13c3298ca09)
      (.leaf 0x12a64a7118445a8de63364bb7298c9fe)) (.fork (.leaf 0x18774f1d38b)
      (.leaf 0x12952c7c9eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x104841190444109040)
      (.leaf
      (words [0x4c2984a081f387cc, 0x912c4498c7c2d38b, 0xe2137c4dc9258494, 0x2544d3eb4f553904,
      0x74e5cf963c58d163, 0x1e755d8d]))) (.leaf 0x13d04f193bc31747aa)) (.fork (.leaf 0x79d4ce1)
      (.leaf 0xf362eb09c6))) (.fork (.fork (.leaf 0xc8f28dc9c9)
      (.leaf 0x58612b045f517437ecbb72e64b1f)) (.fork (.leaf 0x16134a4d251)
      (.leaf 0x12952eb4ba32e3cb2027a879c)))) (.fork (.fork (.fork (.leaf 0x74a4109)
      (.leaf 0x3788b8a297894524c881b)) (.fork (.leaf 0x11854164fcd)
      (.leaf 0x119137e8cd82e38a7429809eb))) (.fork (.fork (.leaf 0x12472cf4b29)
      (.leaf 0x13be4a44109)) (.fork (.leaf 0x1e555d3d73f)
      (.leaf 0x187a61c126249711363218ba32e3cb5b2cd47d6))))))

/-- A part of `db6_8`. -/
def db6_8_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x254094e) (.leaf
      (words [0x6b2988a60224c79d, 0x8bb62cccb202c78a, 0xce0f193c4cde4378, 0x945c516a414d0453,
      0x62c53c94e64a7d17, 0x1187e61d17585d49, 0x8325e5562]))) (.leaf 0xfec3b00c682cf07b7)) (.fork
      (.leaf 0x174b2e4cb4d) (.leaf 0x6ffd05a412504640f10143f60fce29b4a5628e09e9))) (.fork (.fork
      (.leaf 0x13bf201c7ad) (.leaf 0x620562637d4a75)) (.fork (.leaf 0x18774115005)
      (.leaf 0x119137b47ad)))) (.fork (.fork (.fork (.fork (.leaf 0x586d617)
      (.leaf 0x13cd37b4b8f29d09ea1e680c3)) (.leaf 0x1f966ff9ad2669974e58894f64a791723c68107))
      (.fork (.leaf 0x10453c64e97) (.leaf 0x62696424e112584000c7d2edc0b9))) (.fork (.fork
      (.leaf 0x49649ff) (.leaf 0x7e593db4a99188415d05337e8df437b8cd82c7ca77)) (.fork
      (.leaf 0x161b4f0d37d) (.leaf 0x4a551894598cd82cc89eb22f879c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c64f15) (.leaf 0x12af4164ff03f6cb512ca49e91ee879c))
      (.leaf 0x1030409901c4048b13)) (.fork (.leaf 0x58bcc73) (.leaf 0x13e1461cb1f))) (.fork (.fork
      (.leaf 0x172b24748fb) (.leaf 0x461d17d45c8ea22e64b1f)) (.fork (.leaf 0x20c5462517f)
      (.leaf 0x795529545a8f132cd09eb22d47ac)))) (.fork (.fork (.fork (.fork (.leaf 0x150f)
      (.leaf 0xb2b)) (.leaf 0x14fc53c8c6b23807b4)) (.fork (.leaf 0x1e6b3cbcf11)
      (.leaf 0x1f964ad119145d4dfb3360b2828249fa1e8879c))) (.fork (.fork (.leaf 0xfd72c9cb13)
      (.leaf 0x13c33ae0de7338cb3229808b51e987a0)) (.fork (.leaf 0x1e7758fd613) (.leaf
      (words [0x6328209ff27ac9e0, 0xdf43798ba32cc8a, 0xf212a845c5050412, 0x45d6162c4f593cc4,
      0x1e68799188]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ed4bb3) (.leaf
      (words [0xea27a09c71e74107, 0x4a6128249ff27c49, 0xd40b3c2c84a7429b, 0x131f8c7c3198ba32,
      0xfca3b78ec43a80df, 0x190443ff8fee3f94, 0x4619171418504d41, 0x853e13d74f1d18d,
      0x1612545951254415, 0xdb17485cf962c587, 0x82f9e72795576e5]))) (.leaf 0x138e49891363218901))
      (.fork (.leaf 0x1f932e9cb93) (.leaf 0x4f913891eb07aa))) (.fork (.fork (.leaf 0xebb238c8b5)
      (.leaf 0xea33378c492c80b1e27b87a71e60099)) (.fork (.leaf 0x162d45f5123)
      (.leaf 0x150c5429508)))) (.fork (.fork (.fork (.fork (.leaf 0x1fa27e81f9e7e71f9a)
      (.leaf 0x7d7)) (.leaf 0x4938ff63b28c722d187c11eb879a)) (.fork (.leaf 0x13cd3c54eb7)
      (.leaf 0x45f0fce2edcb992c7c9f5))) (.fork (.fork (.leaf 0x5c74a3b)
      (.leaf 0x104c37c0bb62e64b1f29a8a61)) (.fork (.leaf 0x1f974f7d3cd)
      (.leaf 0x3ab0bad2e64b29))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464d191)
      (.leaf 0x53993eb4e4526437c4a7729d0a6128249ea1f380b6)) (.leaf 0x8339fa279d8cdf)) (.fork
      (.leaf 0x117137b4d75) (.leaf 0x12964a51174379cba22e38b2927d47b1))) (.fork (.fork
      (.leaf 0xf1929a49dd) (.leaf 0x7ab1e70798)) (.fork (.leaf 0x18754a7d265)
      (.leaf 0x129527d49ea)))) (.fork (.fork (.fork (.leaf 0x31d47c3) (.leaf 0x3f40fce3f30fca))
      (.fork (.leaf 0x138b4014fe5) (.leaf 0x11912e88b32))) (.fork (.fork (.leaf 0x137f2d44b35)
      (.leaf 0x7e5d3e04a5917045b8df03360bad2e8cb3227f87a6)) (.fork (.leaf 0x1d3761fd867)
      (.leaf 0x7e79f947e2de5537aca68))))))

/-- A part of `db6_8`. -/
def db6_8_114 : Bank ℕ :=
  .fork db6_8_112 db6_8_113

/-- A part of `db6_8`. -/
def db6_8_115 : Bank ℕ :=
  .fork db6_8_111 db6_8_114

/-- A part of `db6_8`. -/
def db6_8_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec47af)
      (.leaf 0x66c19a64e713984aed2844511064414104640c8fdb2ca4a4327a492a22fc893))
      (.leaf 0x20cd6265887)) (.fork (.leaf 0x5314b3d)
      (.leaf 0x7071c1270213c14a0115429b4a4d27a49e1))) (.fork (.fork (.leaf 0x3fbc7b9)
      (.leaf 0x4aa92a04a587a6)) (.fork (.leaf 0x14f14114fef) (.leaf 0x464517d37dc9f5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x12be4af12ba4ae12b6) (.leaf 0xb8f2ca8a7729d0a08))
      (.leaf 0x163c58c8d9d23a87be)) (.fork (.leaf 0x15e536c4d9d)
      (.leaf 0x13bf37e8df637b0b292c709f027ac8ae1ec4109))) (.fork (.fork (.leaf 0x101f290c9eb)
      (.leaf
      (words [0x33f94fd129849f5, 0xd050412904841110, 0xe393884e1137e459, 0x254593d14f213c44,
      0x8745d617525cf964, 0x85f89621187e61e1, 0x20cf7e]))) (.fork (.leaf 0x1e6d4ad5297)
      (.leaf 0x4a54b5027a87a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35f8d7c)
      (.leaf 0x150053b13702e64b3d2c849ff)) (.leaf 0x7d41f287c01ed875d)) (.fork (.leaf 0xfcb311cc3d)
      (.leaf 0x12a14a54de731247a3))) (.fork (.fork (.leaf 0x44b48fb) (.leaf 0xc3f2bf4af5)) (.fork
      (.leaf 0x187d45d5139) (.leaf 0x1af06b71ad24e89276290c9eb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4114109) (.leaf 0xb9829889f4)) (.leaf 0xfca35c8c462c68797)) (.fork
      (.leaf 0x15093cb4ebf) (.leaf 0x3c84dea379c9eb))) (.fork (.fork (.leaf 0x61fca77)
      (.leaf 0x13d64f513d0)) (.fork (.leaf 0x1bfd53d54d7) (.leaf 0x6229765544918f46249f5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x297ca5d) (.leaf
      (words [0xe922bc7ae1e9079d, 0x8eb7334cc862ed49, 0x1150393f7cf0f3b7, 0xb61c98704fad0614,
      0x7e8d87]))) (.leaf 0x104c3c80df42e70819)) (.fork (.leaf 0x18912eb4b5d)
      (.leaf 0xde02c7c9e1))) (.fork (.fork (.leaf 0x187f206c7d9) (.leaf 0x3618c5a2c787b01ea879c))
      (.fork (.leaf 0x1fa3419d049) (.leaf 0x40ecde637809e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5dad769) (.leaf 0x1c09)) (.leaf 0xb2027d079c)) (.fork (.leaf 0x11873cc4ea3)
      (.leaf 0x13d64f4129f3c40eb637c4a7727ac7b0))) (.fork (.fork (.leaf 0x4e24a05)
      (.leaf 0x4a5518437c0cd92edca6d27f89f5)) (.fork (.leaf 0x175b4f55385)
      (.leaf 0x4a54ba32cc89eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4004fff) (.leaf
      (words [0x423b08ea1f600b9, 0x4cd231c8b472ca49, 0xad12b24488ff83ae, 0x85d7963c544137a4,
      0x176]))) (.leaf 0x1052412103e30fc8be)) (.fork (.leaf 0x6214c89) (.leaf 0x82f2094753)))
      (.fork (.fork (.leaf 0xb3128149bf)
      (.leaf 0x7e592b54aa92a44a5529045c8f2637b4bb72ca0a6b22d0109)) (.fork (.leaf 0x15034aa5245)
      (.leaf 0x4a54b29)))) (.fork (.fork (.fork (.leaf 0x1ab103a40df)
      (.leaf 0x1d443774dd6334ca5224987fa)) (.fork (.leaf 0x1173411cfcf)
      (.leaf 0x13ca4644cd829807a6))) (.fork (.fork (.leaf 0x11732e5cb21)
      (.leaf 0x4f0d19045f0fce2cd4b2829d079c)) (.fork (.leaf 0x18695cd570f)
      (.leaf 0x7e653cd4aa517c37b0dea3798de12ed8b202c7c9fe27ac8b5))))))

/-- A part of `db6_8`. -/
def db6_8_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24148ff)
      (.leaf 0x13ca2ed8ba22e38b2129ac9ff)) (.leaf 0x3f60eac2ca07a3)) (.fork (.leaf 0x5c9cb51)
      (.leaf
      (words [0xe124a88932040109, 0x8a38280c9f827a49, 0xc7ca7a29b4a5c295, 0xa37c0ddc35ccb932,
      0x173416904940f0df, 0x8939c4a7927a49c1, 0x7e813cd4eb13a64e])))) (.fork (.fork
      (.leaf 0x136d1ed47ab) (.leaf 0x12a645e8df6)) (.fork (.leaf 0x17534135003)
      (.leaf 0x13c1464516e37b0b33)))) (.fork (.fork (.fork (.fork (.leaf 0x53d54f3)
      (.leaf 0x1f9979b518945f879c)) (.leaf 0x150a53d94ec53614ce53112444460ec0)) (.fork
      (.leaf 0x7e5cdf1) (.leaf 0x2cf47b7))) (.fork (.fork (.leaf 0x117d29d49f5)
      (.leaf 0x13bd4a6917d414d04640e4fe23f70dfa2ed8a7729ac79c)) (.fork (.leaf 0x14f94f35373) (.leaf
      (words [0x227ac7a71e8079c, 0xb2b2c7ca682984a, 0x360c512ed0b9c2e6, 0x640e8fdb3ae8ea53,
      0x3e54a5523e462516, 0x1e555399])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b54ed3)
      (.leaf
      (words [0xef27a89e81f1079d, 0xc8631f0a6229809, 0x45cff83fb8fe5379, 0x845a5139449111a4,
      0x38e4e1137e498925, 0x53b13e54f6d]))) (.leaf 0x18945da163c5440a85)) (.fork
      (.leaf 0x1517338cc6b) (.leaf 0x4af12954a2928049d8fd829d09ff))) (.fork (.fork
      (.leaf 0x14a523b48e3) (.leaf 0x45f917445a879c)) (.fork (.leaf 0x1f9b464516f)
      (.leaf 0x82f9f9e7e49e72338ccd329ec750)))) (.fork (.fork (.fork (.fork (.leaf 0x13d3)
      (.leaf 0x7b1)) (.leaf 0x13aa4e813962cd47ac)) (.fork (.leaf 0x18813c84edb)
      (.leaf 0x12bc4aa129e4a51262496124e4910bad2ca47a61e90099))) (.fork (.fork (.leaf 0xded2e54aff)
      (.leaf 0x13c34ad52934614de1338cb8b2c98b1f28208b51e88798)) (.fork (.leaf 0x1e555875615)
      (.leaf 0x20c361f987a4988b8f2d18b3c2cd4a7527ac90223f80b7)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e60b962e50b92) (.leaf
      (words [0xf127a89e81e74107, 0x4a7429b4a6127fc9, 0x7c4cdf31e0ba32c8, 0xb3f94fca3b78ec43,
      0x614135049410903, 0x1d38e4e1137e4de9, 0x58715014fad3d74f, 0x555d617525d2162c,
      0x82f9e757975e]))) (.leaf 0x137c494112431d08ed)) (.fork (.leaf 0x7524bb5) (.leaf
      (words [0xf81e9879c041c0c1, 0xcb992cd4a7d29d48, 0xf303ca0f132e8, 0x344b112644610464,
      0x29e4961244461517, 0xf950d53b14eb4f29, 0x7e2d75e5d217445c, 0x20c3])))) (.fork (.fork
      (.leaf 0x36fc90d) (.leaf 0x82f9f92334ca7b221c75b)) (.fork (.leaf 0x1617459d121)
      (.leaf 0x118645f117245a113644b11224460b1f)))) (.fork (.fork (.fork (.fork (.leaf 0x79ade69)
      (.leaf 0xb982ccc9f427a87a6)) (.leaf 0x28109e627709c826f87a41e6875d)) (.fork
      (.leaf 0x138f3b84eb7) (.leaf 0x4f0cf1322d4799))) (.fork (.fork (.leaf 0x5874a67) (.leaf
      (words [0xfc27989e027787a3, 0x8aff29d8a0527f89, 0xa4b8e2e30b342cc, 0x13c38eae37eccd23,
      0x2a54a412373f50f2, 0x4ae5]))) (.fork (.leaf 0x1e6b4f853c1) (.leaf
      (words [0x992cf08f123b8109, 0x8ca43268c902e8cb, 0x9390503fd8ce3335, 0x258613d44de92a84,
      0x7e2574958b162])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45ed179) (.leaf
      (words [0xaf369cc7c2d480c3, 0xd12e44b10023b50e, 0xc9971c4e19384496, 0x85d8975e5d117305,
      0x176]))) (.leaf 0x1d3474a9d2032ac92a)) (.fork (.leaf 0x104537b4d6b)
      (.leaf 0x37e8ba32e3cb2129d09f51ec479c))) (.fork (.fork (.leaf 0x3b849df)
      (.leaf 0x117a45e0de029848ba)) (.fork (.leaf 0x176f4ae5253) (.leaf 0x18904fad39124107b1))))
      (.fork (.fork (.fork (.leaf 0x2ca47a7) (.leaf 0x48e510335fcd73)) (.fork (.leaf 0x12af415cfd5)
      (.leaf 0x12954644ba2))) (.fork (.fork (.leaf 0x12b12ea4b27)
      (.leaf 0x4f0d2a64a5929245c116e3c90df7379cbb72e8cb3227d48b5)) (.fork (.leaf 0x20c35d85753)
      (.leaf 0x13cc2ed8b2a29d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_118 : Bank ℕ :=
  .fork db6_8_116 db6_8_117

/-- A part of `db6_8`. -/
def db6_8_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2068818)
      (.leaf 0x104d2ed8b8e2ca4a75298c7b0)) (.leaf 0x1f9579a5e55)) (.fork (.leaf 0x57f4b47) (.leaf
      (words [0x327e49ea272482c, 0xcb1f29d4a6d297ca, 0x370cd32ed8ba32c9, 0x937d4de73780cde3,
      0x4d412503b3f58f1, 0xed2b54aad18d4615, 0x74a13cd4ed93b04a, 0x977e25e727955d3e,
      0x9fa27e81f9d7e69f, 0x20c882f])))) (.fork (.fork (.leaf 0x1167201c799) (.leaf 0x1ec47a7))
      (.fork (.leaf 0x162d4144ff9) (.leaf 0x4f793d04f0ceb62ccc7aa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f253c7) (.leaf 0x2e64b8f29d09f4)) (.leaf 0x79c9e68379ca5e24c8806)) (.fork
      (.leaf 0x186f378cdb1) (.leaf
      (words [0xe01f487ce1f30799, 0x4b2929d4a6d27d49, 0x1f0c7a31e0c682d4, 0x3c3ced63b00df13,
      0x18714f2139])))) (.fork (.fork (.leaf 0x449c9ef) (.leaf 0x1e774f1918645f50532c7c7b1)) (.fork
      (.leaf 0x20c14ac52a7) (.leaf 0x4a812954598df033609eb22d479c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37e4df5) (.leaf 0x61e94f64989258493924440290003fd8fec2edcb9929dca09))
      (.leaf 0x4979254492924035f09ff)) (.fork (.leaf 0x128732acc51)
      (.leaf 0x4f012943c40a6127d49eb))) (.fork (.fork (.leaf 0x4a3c931) (.leaf 0x82d208c75b))
      (.fork (.leaf 0x1e5f45fd163) (.leaf
      (words [0xb022b87aa1e88798, 0xa0828189f027708, 0xa98e972ed8ba62c7, 0xe3ae0eb63ab0ea83,
      0x4f912b54164f2]))))) (.fork (.fork (.fork (.fork (.leaf 0x1257030c09b)
      (.leaf 0x61ed3d14f2d388)) (.leaf 0x4ef12903780931)) (.fork (.leaf 0x17433c4cecf)
      (.leaf 0x45d4dfb2ca49f5))) (.fork (.fork (.leaf 0x21f72a1ca7d)
      (.leaf 0x4ef929b33789ee1e80796)) (.fork (.leaf 0x1f99542d4f7)
      (.leaf 0x461917945d1154452914044b11224460ea21e70798)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ca8b282c98b24) (.leaf 0x2ed8a74)) (.leaf 0x2cd0b2a2c80893)) (.fork
      (.leaf 0x6bacbb7) (.leaf
      (words [0xf820648111e8c75d, 0xc9df27209bf24f48, 0xca4b2129d4a6727a, 0x62e8cb952cc8b2f2,
      0xc9031a0c2a2ea0ba, 0x80cd93358ca43268, 0x3a84df737b8dec33, 0xcf3cb4f233c5cea2,
      0x9168444904d4124f, 0xac92a5462518645c, 0x97e5974454114ec4, 0x8315f9])))) (.fork (.fork
      (.leaf 0x9bf224c889) (.leaf 0x8331d347021adc4f5105029d49ff)) (.fork (.leaf 0x13c945c510d)
      (.leaf 0x187a5d3962253d93ca4a490463f38f1d3c68ded2c78a6c1ea87a21e80109)))) (.fork (.fork
      (.fork (.fork (.leaf 0x67159c3) (.leaf
      (words [0xb723c47be1e800b7, 0x138e4e212be4aa4b, 0x8d163258995134fa, 0x361f987a61d163d5,
      0x1fa]))) (.leaf 0x37b0b9429a093c2040107)) (.fork (.leaf 0x129d3c64eab) (.leaf 0x794c93b)))
      (.fork (.fork (.leaf 0x5344a43) (.leaf 0x1e5f7954de22e7ca5e251481b)) (.fork
      (.leaf 0x188b4f6d38b) (.leaf 0x4f412953c3ca6c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x443110a) (.leaf
      (words [0x6a27ac9021ec40b7, 0xcc682d6ca7429b4a, 0x4d8fe53c74ebe37e, 0x74ef126449891754,
      0x61c53ad3eb4f593c, 0x5d21]))) (.leaf 0x58b16225860c7123b87c2)) (.fork (.leaf 0x831ccdf)
      (.leaf 0x3ac0e1))) (.fork (.fork (.leaf 0x37eca75) (.leaf 0x14f14f2d370)) (.fork
      (.leaf 0x16354ac524d) (.leaf 0x4a54ba327a87b1)))) (.fork (.fork (.fork (.leaf 0x933201c753)
      (.leaf 0xdf02e60a6c)) (.fork (.leaf 0x125b3fecfd5) (.leaf 0x79d12972e8cb202984a091ec0099)))
      (.fork (.fork (.leaf 0x49b4b29)
      (.leaf 0x7e598845d6162c54013c04a7929440f0bb72e64b342c80a74282479c)) (.fork
      (.leaf 0x1e755dad73f) (.leaf 0x4f593cc2eb4ba22ca8b1f29ac9f527ac9e0))))))

/-- A part of `db6_8`. -/
def db6_8_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e7)
      (.leaf 0x20c97e253c64a6918c45f916a4130f263c90b942e38b8922fc891))
      (.leaf 0x10023b58c7e2d487c9)) (.fork (.leaf 0x17652eb4b53)
      (.leaf 0x1c1c70213ac4a00a6d29349e9))) (.fork (.fork (.leaf 0x14ff206c7b7) (.leaf 0x1ec479d))
      (.fork (.leaf 0x188b4165005) (.leaf 0xedc3b38eba30ccb07277c8b5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x58e5637) (.leaf 0x2e60a74)) (.leaf 0x590962e589161058195fc4df12503fe00b7))
      (.fork (.leaf 0x11233b14ea5) (.leaf 0x4dd4c87))) (.fork (.fork (.leaf 0x129129749f9)
      (.leaf 0x4a9919145f905337e8cd829dc9ee)) (.fork (.leaf 0x16394f75375)
      (.leaf 0x4a5516627ac8be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cdcf35) (.leaf
      (words [0xea23987ba1e80107, 0x8b3c29d0a6a28209, 0xafcdea31a8b5a2d1, 0x44ded3724a94f1d3,
      0x51254414f54f1d38, 0x20cd62117585d49]))) (.leaf 0x1d427059aea66f8bb5)) (.fork
      (.leaf 0x5d14c7d) (.leaf 0x83093ea4f693d04644b992e3cb3429d0a0927847a2))) (.fork (.fork
      (.leaf 0x1c172564923) (.leaf
      (words [0x242c7ca0527f89fc, 0xdf73348b342cc8b, 0xaad23745f50533aa, 0x24f6d2be4ae92b04,
      0x20c]))) (.fork (.leaf 0x13c54a75237) (.leaf 0x129537e8ce32cd0b29)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5c5c0c3) (.leaf 0x13cb)) (.leaf 0x4160d6b27988ba)) (.fork
      (.leaf 0x1f973cbcf1d) (.leaf 0x119145d4cd82c7c9f5))) (.fork (.fork (.leaf 0x112f2d44b1f)
      (.leaf
      (words [0x1f29c08b51e8009b, 0xccd62e78b9c2e38b, 0x7d0dec37a8de6338, 0xa3f8cf213ae0df83,
      0x3d64f213c3414104, 0x718845d6162c4f81, 0x7e69e5574d1c086b, 0x1fa0]))) (.fork
      (.leaf 0x1f9758e5623) (.leaf 0x7e81d2a6ff9ad24f2929e4118a6b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31d4c6f) (.leaf
      (words [0x21298490223b87d6, 0x4eca2edcba32d40b, 0xe3937a498924e3cd, 0xe590d62c588961c4,
      0x8335e7561e973]))) (.leaf 0x13bc4a411643780931)) (.fork (.leaf 0xd5f30ccc29)
      (.leaf 0x16225860eca2eacb4728209f4222479c))) (.fork (.fork (.leaf 0x3f448bd)
      (.leaf 0x1f965d3962253d929e45c8f1a2e64109)) (.fork (.leaf 0x173f459d12f)
      (.leaf 0x151023807b4)))) (.fork (.fork (.fork (.fork (.leaf 0x87da1f4)
      (.leaf 0x13c23798b8f2cd0b2a298c7a6)) (.leaf 0x4e3900a3b78c862d687d51e9079a)) (.fork
      (.leaf 0x13e13cc4eb9) (.leaf 0x117e45d0b8f27d079c))) (.fork (.fork (.leaf 0x5d24a69) (.leaf
      (words [0x762978a0527988ae, 0x8b8a2e20b342cc8a, 0xaccdfb37b4b982e5, 0x541210463f58f213,
      0x1f579553e54f1d18, 0x2]))) (.fork (.leaf 0x20cd4fa53d5) (.leaf 0x4f413cb1eb07aa))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x4995263) (.leaf
      (words [0x2129d07c41ec00c0, 0x91663b78b462cccb, 0xf3138b4e1137e491, 0x654414eb4f953d14,
      0x87a61c164258f151, 0x833d]))) (.leaf 0xf363cb0d5f27708b0)) (.fork (.leaf 0x12a537d4d7d)
      (.leaf 0x17485cf8f213b54c8631a07ba1e9879c))) (.fork (.fork (.leaf 0xfd727ec9e7) (.leaf
      (words [0x5c1eb07a71e80099, 0xca7029b0a6a2978a, 0x784bb62e28b342c7, 0xb4a54fd43a8cdfb3,
      0x3ea4f453bf4ab129, 0x7e25e7079b1]))) (.fork (.leaf 0x188b4abd25f)
      (.leaf 0x833d87e61e98704f953db4f4517d3b78c862edcb5b2cccb2b)))) (.fork (.fork (.fork
      (.leaf 0x3abc7a5) (.leaf 0x4649190463918c)) (.fork (.leaf 0x13d74134fdd)
      (.leaf 0x45bd167413103b3f408bf))) (.fork (.fork (.leaf 0x4ebcb33)
      (.leaf 0x4f452a64a4917e37e8bb62cd0b2b29809e122fc107)) (.fork (.leaf 0x1f8b61fd87b)
      (.leaf 0x13cc4f08ba328207b0))))))

/-- A part of `db6_8`. -/
def db6_8_121 : Bank ℕ :=
  .fork db6_8_119 db6_8_120

/-- A part of `db6_8`. -/
def db6_8_122 : Bank ℕ :=
  .fork db6_8_118 db6_8_121

/-- A part of `db6_8`. -/
def db6_8_123 : Bank ℕ :=
  .fork db6_8_115 db6_8_122

/-- A part of `db6_8`. -/
def db6_8_124 : Bank ℕ :=
  .fork db6_8_108 db6_8_123

/-- A part of `db6_8`. -/
def db6_8_125 : Bank ℕ :=
  .fork db6_8_93 db6_8_124

/-- A part of `db6_8`. -/
def db6_8_126 : Bank ℕ :=
  .fork db6_8_62 db6_8_125

/-- A part of `db6_8`. -/
def db6_8_127 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26c099) (.leaf 0x13cc379cbb62ca4a75))
      (.leaf 0x1f956245875)) (.fork (.leaf 0x4edcb33) (.leaf 0x1e9c79d))) (.fork (.fork
      (.leaf 0x3aec7b7) (.leaf 0x4e693984e59394)) (.fork (.leaf 0x13d54144fe3)
      (.leaf 0x4ad52aa45f4dec33647a61e60796)))) (.fork (.fork (.fork (.fork
      (.leaf 0x128c4a292884a19284) (.leaf
      (words [0x741f387a71e887a0, 0x8ede2d40b332c84a, 0xafd25a491924248f, 0x54f4538b4de93784,
      0x768578d51654413e, 0x20cf61e98705db9]))) (.leaf 0x10604158d6927908b8)) (.fork
      (.leaf 0x1377366cd87) (.leaf
      (words [0x352ca48ee224479c, 0x8c682e8cb8b2d68b, 0x488ff63c84ecb321, 0xc586161253b14e64,
      0x7485cf962c588961, 0x20cf830de6d6241])))) (.fork (.fork (.leaf 0xfdd280c9eb)
      (.leaf 0x13cd45f5166410cdfb2ed8b1f2988a61)) (.fork (.leaf 0x199b4a4d26b)
      (.leaf 0x4a54df027a87a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f8c7c31e8c78)
      (.leaf 0x58b1622587161858495124de924e3b28cd92e8cb472c848ee)) (.leaf 0x13bc4a411643780933))
      (.fork (.leaf 0xd6b30fcc2b) (.leaf 0x12a14a54cd23174bac2ea8b2927209bf1e8c797))) (.fork (.fork
      (.leaf 0x3f4c8bb) (.leaf 0x1f964a78f1a29ac9f5)) (.fork (.leaf 0x174d45c512b)
      (.leaf 0x534cdcf)))) (.fork (.fork (.fork (.fork (.leaf 0x3aa4099)
      (.leaf 0x4ad52aa4a5cde22ccc79d)) (.leaf 0x4030ee03220b5c1f547ae1e9079a)) (.fork
      (.leaf 0x13eb3ceceb9) (.leaf 0x1f9979b52b54aa87a6))) (.fork (.fork (.leaf 0x5d3ca6d)
      (.leaf 0x4afd2a84a992a44a8917837d0ce3)) (.fork (.leaf 0x20cd4fa53d7)
      (.leaf 0x16274f5537a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49ef) (.leaf
      (words [0x6226f48af1e74109, 0x8b9d2ca0af329d0a, 0x10cf263c90eb22ed, 0x961d53d54a990614,
      0x20c]))) (.leaf 0x10003b50c7c2d407cb)) (.fork (.leaf 0x176d2edcb51)
      (.leaf 0x1d4874d128a29b4a5728249e9))) (.fork (.fork (.leaf 0x15e51f547c1)
      (.leaf 0x1e74462516937849f5)) (.fork (.leaf 0x18954185007) (.leaf 0x4a952952cc879d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x590563d) (.leaf 0x2e3ca74))
      (.leaf 0x5db975a5d4173c5cc97284e1925a40080c1)) (.fork (.leaf 0x112f3b5cea5)
      (.leaf 0x959224082d))) (.fork (.fork (.leaf 0x129529849ff) (.leaf
      (words [0xb21eb47a71e80798, 0xca742978a0322d08, 0xa90dec3360b8a2c7, 0xb459903a3f58eb83,
      0x3bc4a992954a4917, 0x41e6c4f913e04f5d, 0x20c97e]))) (.fork (.leaf 0x16434f95375)
      (.leaf 0x4a5517c37c4b8e27d49eb22d47a0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfd03f38fcc3f28fc8)
      (.leaf 0x151254414f54ded37245fcebf31a8b5b29dca7429a8a0827a88e61ee8107))
      (.leaf 0x29d0a6a29809c7)) (.fork (.leaf 0x5d14c7f) (.leaf 0x2edcbad2e3ca74))) (.fork (.fork
      (.leaf 0x1d452564927) (.leaf 0x4aed18d1ea87a3)) (.fork (.leaf 0x13c54a6d239)
      (.leaf 0x8309f9674f9c126b9988e62293de4ac905a3cb4ec5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ce40c3) (.leaf 0xfda)) (.leaf 0x4f70d8728107ac)) (.fork (.leaf 0x1f9f3cdcf19)
      (.leaf 0x464517533609f5))) (.fork (.fork (.leaf 0x11392d6cb1f)
      (.leaf 0x4f0cf213ae0df7338cb8e2cd48b51e80107)) (.fork (.leaf 0x1fa158f561d)
      (.leaf 0x5d697585d217445cf93d14f353844df925845c50002eb4ba32e64b512cacb1f))))))

/-- A part of `db6_8`. -/
def db6_8_128 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20bc82d) (.leaf 0x2ed8b2929d4a63))
      (.leaf 0x20c979c5e5d)) (.fork (.leaf 0x583cb47) (.leaf 0x4a992a44640df03780b1f27f89e1)))
      (.fork (.fork (.leaf 0x11792064797) (.leaf 0x4f0929645a8de6)) (.fork (.leaf 0x1637416cff7)
      (.leaf 0x20cc4aa519137b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f2d3c9)
      (.leaf 0x37e8b2a29d09f4)) (.leaf 0x7e79f9437aca6824f0810)) (.fork (.leaf 0x187537c4db1)
      (.leaf 0x1237440cfde3ac8c492cb87b1))) (.fork (.fork (.leaf 0x44b49f5) (.leaf 0x128f)) (.fork
      (.leaf 0x20c34ad52a9) (.leaf 0x4a8129545b916637c0ce227d49eb1ec07a2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37ecdf7) (.leaf 0x4f58dfa29d0a61278479d))
      (.leaf 0x13904e1937c4dc8a03)) (.fork (.leaf 0x12b93374c51)
      (.leaf 0x20c24f6d2b34aa92a64a9118537d8df4))) (.fork (.fork (.leaf 0x4a6493d)
      (.leaf 0x163658896183b28b4728209f4222479c)) (.fork (.leaf 0x1e6b4625163)
      (.leaf 0x4f092953a88bad2e64b1f27d49eb)))) (.fork (.fork (.fork (.fork (.leaf 0x49a4099)
      (.leaf 0x174e4de8df12e607a6)) (.leaf 0x4a9917a37d8947)) (.fork (.leaf 0x17473c4ced7)
      (.leaf 0x79d1e6a4a5116a378c8bf))) (.fork (.fork (.leaf 0xc3d2c44af3) (.leaf
      (words [0x1f298c9fb22d4798, 0x8bad2e38b2a2ca0b, 0xc68df83798cde30a, 0xc463d04440f0fe33,
      0x3c44aa92a64a7929, 0x553eb4f593c84f19, 0x7e71f9a7e2de7479, 0x83320c27e81f9e]))) (.fork
      (.leaf 0x1fa1544d4f1) (.leaf 0x1e554f412a437c0bb62e8cb982ca49eb)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ca4b27) (.leaf
      (words [0x427e89ef27688bf, 0xb9c29a0a662984a, 0x1790524130df12eb, 0xd82f9f9c45e50664,
      0x20c]))) (.leaf 0x3ae0eae3a908af)) (.fork (.leaf 0x6bccbb5)
      (.leaf 0x4f08fd03a90ba32e64b2a2c807a0))) (.fork (.fork (.leaf 0xa6724ec887)
      (.leaf 0xd6b3584aff)) (.fork (.leaf 0x13e5463510b) (.leaf 0x12a44a547a21e80107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1aca6b21ac66b11ac2) (.leaf 0x61e91362e3cb5b2caca09))
      (.leaf 0x37c0b9829b0109)) (.fork (.leaf 0x129f3c74ead) (.leaf 0x1fa27e58ce22e8cb8f))) (.fork
      (.fork (.leaf 0x538ca57) (.leaf 0x4a40de32e38b8c2cbcaff)) (.fork (.leaf 0x189b4fad391)
      (.leaf 0x79553d04ab9295))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11244489120447911c)
      (.leaf
      (words [0x6d29a8a0827ac8b5, 0x4dfb2ca4b2129d0a, 0x5d50534118fe53c7, 0x858714e64fad3c74,
      0x833d74]))) (.leaf 0x58a96205858c7523b07c0)) (.fork (.leaf 0x8334ce3)
      (.leaf 0x66c19a6667101028d890c24287de))) (.fork (.fork (.leaf 0xea527d49e1) (.leaf
      (words [0xe124c48f81ec009a, 0x4b892a1ca5f27a49, 0xecf383780ce32ed, 0x14af119041850594,
      0x74e5d1164058654f, 0x1fa35d61]))) (.fork (.leaf 0x16414afd249)
      (.leaf 0x12953360ba327d49ea)))) (.fork (.fork (.fork (.leaf 0x9452064751)
      (.leaf 0x10563348ba6)) (.fork (.leaf 0x12614014fdb) (.leaf 0x1e744f0d16640f0a61))) (.fork
      (.fork (.leaf 0x49c4b25) (.leaf 0x150153b94ec3c84f0f3b08ec0)) (.fork (.leaf 0x1e775dad73f)
      (.leaf 0x1fa24a81178419105e411903e37c0de6338cb982ca09f527ac8be))))))

/-- A part of `db6_8`. -/
def db6_8_129 : Bank ℕ :=
  .fork db6_8_127 db6_8_128

/-- A part of `db6_8`. -/
def db6_8_130 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eec7b5) (.leaf 0x379cbb62cc8a75))
      (.leaf 0x1ab3661d97d)) (.fork (.leaf 0x5364b3d) (.leaf 0x413502c2e8ca75295c9e9))) (.fork
      (.fork (.leaf 0x3fc47c5) (.leaf 0xb342ca8b20)) (.fork (.leaf 0x14fd4134fe9)
      (.leaf 0x1f9979b519145f917045a91684114dec27d4797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4afd2b9) (.leaf 0x2ca8a742984a08)) (.leaf 0x17685d78da523d07c8)) (.fork
      (.leaf 0x16153784d9b) (.leaf 0x1e6b37e8b2929d8a7528089f527ac7b1))) (.fork (.fork
      (.leaf 0x1033295c9e9) (.leaf 0x5cf918545f51753f94df02cacb1f2984a09)) (.fork
      (.leaf 0x1e754af5295) (.leaf 0x1384496112f3b50ea531f0bad2e3cb512cac8f822fc79a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3648d90) (.leaf 0x40f0b2929d0a6c298479d))
      (.leaf 0x90423e88f02398887)) (.fork (.leaf 0xfdf316cc3d)
      (.leaf 0x4a9917340f8dfb37c0b1f27d48be))) (.fork (.fork (.leaf 0x44dc905)
      (.leaf 0x1f107ba1ec40c0)) (.fork (.leaf 0x188745f5137) (.leaf 0x1af06b71ad249d8a4328249eb))))
      (.fork (.fork (.fork (.fork (.leaf 0x1063) (.leaf 0x2e6079d)) (.leaf 0x3ae87b9)) (.fork
      (.leaf 0x150d3cbcec1) (.leaf 0x187a5d3962253d91223ae4bb52eb4ba32e3cb2b28249eb))) (.fork
      (.fork (.leaf 0x621ca75) (.leaf 0x20cd4fa53d0)) (.fork (.leaf 0x1e5353dd4e7)
      (.leaf 0x79553d04ab92a537c0bb62e8cb992cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2984a5f) (.leaf 0x5d6174e5d1162341150053b38dea29a893b23e080f1e74107))
      (.leaf 0x104c3c80df42e7081b)) (.fork (.leaf 0x18992edcb5b) (.leaf 0x12aa37e8a7728249f5)))
      (.fork (.fork (.leaf 0x19851fc47dd) (.leaf 0x13d74ef0f273c5ceb63ad07aa)) (.fork
      (.leaf 0x20cd417d04d) (.leaf 0x3780b2827ac9e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5db576b) (.leaf 0xdea2e3cb3227d09ea)) (.leaf 0x35f0c502c909f81e8009b)) (.fork
      (.leaf 0x118f3cdcea1) (.leaf 0x4f593bf45c8f103a88b982cc8a7429a89f527ac7a6))) (.fork (.fork
      (.leaf 0x4e3ca09) (.leaf 0xf1b3c388b5)) (.fork (.leaf 0x17594f55387)
      (.leaf 0x12952ed8ba327d49eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x402d007)
      (.leaf 0x3f6cb9829dca7428209ea)) (.leaf 0x117e45d116a311c79c)) (.fork (.leaf 0x18913364c89)
      (.leaf 0x3624c5b311cc29))) (.fork (.fork (.leaf 0xb9529a49bf) (.leaf 0x17465d1173e40ecfff))
      (.fork (.leaf 0x150d4acd245) (.leaf 0x4af92bc46111033388ce03378b332c709f81ea8798)))) (.fork
      (.fork (.fork (.leaf 0x6b140df) (.leaf 0x1abd663c7df)) (.fork (.leaf 0x11714104fd1)
      (.leaf 0x1e7440f0a6128249ff))) (.fork (.fork (.leaf 0x117b2e7cb1d) (.leaf 0x464918827d079c))
      (.fork (.leaf 0x18755d2570f)
      (.leaf 0x175a5d6174e5d2173e4f453c34e1137e459d0002eb4ba32e3cb512cacb1f))))))

/-- A part of `db6_8`. -/
def db6_8_131 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243890c2428908)
      (.leaf 0x105337e8bb62c84a7729d0a0927f879d)) (.leaf 0x3f50ea835f0c502c907a7)) (.fork
      (.leaf 0x5cc4b51) (.leaf 0x19c266e19a24a9526944fcdbc3248c903144b1f272490a2420798))) (.fork
      (.fork (.leaf 0x13771efc7ab) (.leaf 0x7e24a7029b0a6a2998a5c221881b)) (.fork
      (.leaf 0x175b414d003) (.leaf 0x1fa0464516e37b0b33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54054fd) (.leaf 0x188461f987c61e98785d617525cf9053410d00431f47b002dc09a))
      (.leaf 0x58e1624586960657f15f249411243b300b9)) (.fork (.leaf 0x7e84def)
      (.leaf 0x3ac8ea82c1cafd2bcc8b5))) (.fork (.fork (.leaf 0x123928149fb)
      (.leaf 0x118645f504c37e8b1f)) (.fork (.leaf 0x15034f5d373) (.leaf
      (words [0x6828089f924f07a2, 0x8bb42e70b262c7ca, 0x40cdf437c4c522ed, 0x47975e554f952a54,
      0x1f9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xee03b78edc3b68ed8)
      (.leaf 0x58494eb45a5139449111c445cf133b58ec23a949e11f1079d)) (.leaf 0x18945da163c5440a87))
      (.fork (.leaf 0x584cc6f) (.leaf 0x7e813ca4ac929e3ab0ba22ca4a7427fc9eb))) (.fork (.fork
      (.leaf 0x14e724cc8e1) (.leaf 0x464117c3f38b992c7c9f5)) (.fork (.leaf 0x1f9f463d171) (.leaf
      (words [0xee23908bc22c80df, 0xca4327d490223e08, 0x5d516737dcdc6298, 0xe6b314f54e892764,
      0x6b71ad66b49ac]))))) (.fork (.fork (.fork (.fork (.leaf 0x528c0b7) (.leaf 0x9e1))
      (.leaf 0x7509c166ba8bb5)) (.fork (.leaf 0x187f3c8cedf) (.leaf 0x4a6d17037b0099))) (.fork
      (.fork (.leaf 0xe952c44b07) (.leaf 0x1eb4799)) (.fork (.leaf 0x1e55587561b)
      (.leaf 0x830d87a5d397485cf926249612522e3cb462cf0b3529d49f527ac94524088f8)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e64b95) (.leaf
      (words [0xea27a07cc1ee079d, 0x4a7429b4a6127c49, 0x7c4cdf2e8cb292c8, 0x53f28ede3b10ea03,
      0x4d411904240ecfe, 0x1137e4de918d4185, 0x54053d74f1d38e4e, 0x555d6174858b161c,
      0x82f9e757975e]))) (.leaf 0x4de124c4480d9c31c08f1)) (.fork (.leaf 0x1e532e4cb89)
      (.leaf 0x161853b11224460df02eb4b992d68b5027fc9df))) (.fork (.fork (.leaf 0x377492b)
      (.leaf 0x174853c0b992d40b432cf0a6b)) (.fork (.leaf 0x161b45a5123) (.leaf 0x3208b5623f87d2))))
      (.fork (.fork (.fork (.fork (.leaf 0x1e7679d1e7279c1e6e) (.leaf 0x2e609ea))
      (.leaf 0x3f30ea035d0c482c707d61f307c21ee07ae1e9079d)) (.fork (.leaf 0x139d3bbceb7)
      (.leaf 0x1237442cc282cd0b322814892))) (.fork (.fork (.leaf 0x588ca6b) (.leaf
      (words [0x7629989e020647a6, 0x8b342cacb1f2bfca, 0xeb0b9e2e50b922d6, 0x23380cd230a4bb22,
      0xeab37ecdee3790ce, 0x94f233c5ced53ac8, 0x41310434000ffa3f, 0xb94ac9237461505a,
      0x94ec4f6d3bf4df92, 0x9a5875588961853d, 0x7e65f967]))) (.fork (.leaf 0x1e714f953bd)
      (.leaf 0x830df957e2589161f987c61e98784f5d3c74e39388))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45f517b) (.leaf 0x5db976c5da964254593e84e45381)) (.leaf 0x82f9f927998cd32538822))
      (.fork (.leaf 0x110135f4d73) (.leaf 0x11704598df0338cba32cc8b292c84a6227d48b4))) (.fork
      (.fork (.leaf 0xee928e49e1) (.leaf 0x79d13c3459903c3788a61)) (.fork (.leaf 0x176f4afd25b)
      (.leaf 0x12952d409f527a87b1)))) (.fork (.fork (.fork (.leaf 0x2ccc7b1) (.leaf 0x44ecb1e))
      (.fork (.leaf 0x12bf417cfd9) (.leaf 0x4f291912e88b3229808be))) (.fork (.fork
      (.leaf 0x12b32eb4b29) (.leaf 0x7e81f984a992964a4918f45c0ba32cd0a6b27ac107)) (.fork
      (.leaf 0x20c55d85753) (.leaf 0xcd82caca0427d0799))))))

/-- A part of `db6_8`. -/
def db6_8_132 : Bank ℕ :=
  .fork db6_8_130 db6_8_131

/-- A part of `db6_8`. -/
def db6_8_133 : Bank ℕ :=
  .fork db6_8_129 db6_8_132

/-- A part of `db6_8`. -/
def db6_8_134 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e74799) (.leaf 0xde72ed8b3229d47a0))
      (.leaf 0x1fa3626d87d)) (.fork (.leaf 0x13d12e74b2f)
      (.leaf 0x13d44f0d29145a8dfa37c0b292c78a7629808b4))) (.fork (.fork (.leaf 0x3ca4825)
      (.leaf 0x667999c6669996)) (.fork (.leaf 0x13e9417cfe5) (.leaf 0x46448bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a9d2a5) (.leaf 0xeae2e60b2a29d09f4)) (.leaf 0x13e44f68d8728087aa))
      (.fork (.leaf 0x14c93714d91) (.leaf 0x12943798b992ca4a6a27d49ea))) (.fork (.fork
      (.leaf 0x400c9e9) (.leaf
      (words [0xd12984a0927d49e8, 0xd03b4008fee3f94f, 0xf6d3d14e21185414, 0x5d7973e58b16264,
      0x79b588461f976]))) (.fork (.leaf 0x1d454ae5287) (.leaf 0x4a54cd82d68b5027a87a6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x335ccd3) (.leaf 0x4aa0dfa3364ba329dca6127fc8b022b879d))
      (.leaf 0x13dc4ac1184335094f)) (.fork (.leaf 0xea93144c33)
      (.leaf 0x129a4a5916a3798b8e27a87ac))) (.fork (.fork (.leaf 0x102924848bf)
      (.leaf 0x3218c7c31c8c68)) (.fork (.leaf 0x17694635129) (.leaf 0x117c3f38b992c7c9f5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f4c099)
      (.leaf 0x74f9c126b9988e5d4d3de4ac905a3cb4f232d68b462c1c9df))
      (.leaf 0x545950c37e0dee3790dda3740dc636f0d9123987ba)) (.fork (.leaf 0x14f73c64ebb)
      (.leaf 0x3f58fcc35a8c3e22f88bc))) (.fork (.fork (.leaf 0x6174a4d)
      (.leaf 0x48dcfd43ad4eab3140c292c907a3)) (.fork (.leaf 0x171152e54af)
      (.leaf 0x188a5d397485d1173e4e1137e44b11264000ba32d44b2b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2904a3f) (.leaf 0x1e5f79553e44f093c040ecfdf3788bb62e28a0828189e8))
      (.leaf 0x10303c10dd832b07fd)) (.fork (.leaf 0x18752e64b57)
      (.leaf 0x7e61e744fa13d74f0118840e4dfb37c0de43360bad2c7ca0927847b0))) (.fork (.fork
      (.leaf 0x1743201c7cb) (.leaf 0x4e247ad)) (.fork (.leaf 0x1e77419d03f)
      (.leaf 0x14ec4910ec02eb4b992cf4b21)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574d)
      (.leaf 0x162d)) (.leaf 0x1d68750)) (.fork (.leaf 0x11753c6cea3)
      (.leaf 0x4aad18e45e8dfa2cc89fe27847a6))) (.fork (.fork (.leaf 0x4dc4a09)
      (.leaf 0x79552a64a4929045c10533c74dfb3364bb72c7ca6d27f89fc251c8911e80798)) (.fork
      (.leaf 0x174b4f1d381) (.leaf 0x87d50613ac8ea830a8bb62ed09e422d4891))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3f94fdf)
      (.leaf 0x16184e413864dc924e4488eca3ae4c722d1ca0828188ee22fc0b9)) (.leaf 0x37d8dec3788c2b))
      (.fork (.leaf 0x61c4c87) (.leaf 0xfd63f30eb73aa0d5e30f48af))) (.fork (.fork
      (.leaf 0x20c92564945) (.leaf 0x15004dc0fec2edcb992cf4b2b)) (.fork (.leaf 0x14e74a4d247)
      (.leaf 0x4a54b2927ac109)))) (.fork (.fork (.fork (.leaf 0x61d4107)
      (.leaf 0x8309f9679a8cde3370c2b)) (.fork (.leaf 0x1137402cfd1)
      (.leaf 0x464517e379ccd82e8c7a6))) (.fork (.fork (.leaf 0x457cb1f)
      (.leaf 0x1f894f213c337d8de63784b8e2cd48b520387981e5c109)) (.fork (.leaf 0x20c358e562d)
      (.leaf 0x61f93e14f451854134fe53c84bad2d18b3c2c7ca7527ac7b1))))))

/-- A part of `db6_8`. -/
def db6_8_135 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x238c8e1)
      (.leaf 0x5d392582ed8b8f2d44b21)) (.leaf 0x3f30ea035d0c482c70797)) (.fork
      (.leaf 0x16272e7cb47) (.leaf
      (words [0x7d29b4a56280c9fb, 0x8fdb3cdcdd6338ca, 0xae52b54a1104940b, 0x874913cd4ed93b04,
      0xd4a7521d3e74a9d2, 0x21f57e75])))) (.fork (.fork (.leaf 0x12611f547a3) (.leaf 0x37c4de7))
      (.fork (.leaf 0x173f40e5003) (.leaf 0x119145f8dec37a8de22e3cb3329b4a611ea879c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4fad3e5) (.leaf 0xb2a29d0a61)) (.leaf 0x83320c237dca74)) (.fork
      (.leaf 0x1e5537b4de3) (.leaf 0x58f96343674c6e2d088ec23a80b9))) (.fork (.fork
      (.leaf 0x116929849f5) (.leaf 0x2e24a8524c4805)) (.fork (.leaf 0x14e74efd371)
      (.leaf 0x79dd18f462503f37e0dee3790dd03718dbc35a8c3f2ecca6127d49eb24cc0b7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3ae4eb3) (.leaf
      (words [0xe823e07ce1e74107, 0x8a7429889ef27a89, 0xfb8c7c2d38b4c2d1, 0xe45c5169414d0023,
      0x3bd4e19262496124, 0x7162658714ec4f95, 0x5d617485cc17265c, 0x1f896211874])))
      (.leaf 0x61e974e58894f637b8a69)) (.fork (.leaf 0x539cc6b) (.leaf 0x2edcb992cd4a7727fc9eb)))
      (.fork (.fork (.leaf 0x4e1c8f9) (.leaf 0x13e44f7ca09)) (.fork (.leaf 0x1e77464d16b)
      (.leaf 0x4af5295379cce3)))) (.fork (.fork (.fork (.fork (.leaf 0x136b) (.leaf 0xf25))
      (.leaf 0x175658a94fe37d8a77)) (.fork (.leaf 0x17633cbced5) (.leaf
      (words [0xfe27d47b01eb4798, 0xcd82c80a6c28249, 0xab0ea83a98dec378, 0x4615168440cf193,
      0x2aa4aa129d4a4929, 0x5de644fa12b04ab9, 0x7e])))) (.fork (.fork (.leaf 0xd752c74aff)
      (.leaf 0xc332c1c9db)) (.fork (.leaf 0x170f578d5d9)
      (.leaf 0x4f593cc3798b352c7ca0827ac7b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d48b502d38b4c) (.leaf 0x83220be7975e5545e4dec2eb0b9c29a0a6128109fa27bc8b4))
      (.leaf 0x4db12404450d9031908e1)) (.fork (.leaf 0x707cbb5) (.leaf
      (words [0x1c4118deb29d4107, 0x516744b112644891, 0x84950c4f2929e462, 0xe6b497445cf96185,
      0xc37e2de6d74a9bf, 0x2])))) (.fork (.fork (.leaf 0xb9d2514891)
      (.leaf 0x20cc83120c24f412af4614ba2)) (.fork (.leaf 0x14f945d511b)
      (.leaf 0x13c04a7917c45e116b3798de43780b2829d0a6227d47b01e887a0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7075c1b) (.leaf 0x2e60b332ca8a6227d09ea)) (.leaf 0x7d81f107b0030809a)) (.fork
      (.leaf 0x12b93cd4ea9) (.leaf 0x4a84df02cac9ff))) (.fork (.fork (.leaf 0x5414a7b)
      (.leaf 0x187e61f187a61d13c74e21053412104640290043f94b5c1f60109)) (.fork (.leaf 0x1d1d4ef53b3)
      (.leaf 0x12a03c74eb93a94df0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45ad163)
      (.leaf 0x53993eb4ef939037c4b982d6cb2a29dca7427a80b7)) (.leaf 0x19b0669999c323c90c)) (.fork
      (.leaf 0xf1737acd5f) (.leaf 0x79a1e6474d1c086b718845d6162c4f213c34aa10534140eb62cc8a63)))
      (.fork (.fork (.leaf 0x3b149db) (.leaf
      (words [0x627e482f1ea8109, 0xb1f29c0a6b2820a, 0x79cbb62e24b2a2ca, 0xd45c5103410cf133,
      0xe5553c93e44a9517, 0x20c979c9]))) (.fork (.leaf 0x17494a7d257)
      (.leaf 0x4a54dfa27d49ea1ec07a7)))) (.fork (.fork (.fork (.leaf 0xa5f201c75d)
      (.leaf 0x22f88b4)) (.fork (.leaf 0x129f411cfd9) (.leaf 0x8330dfa3364ba2))) (.fork (.fork
      (.leaf 0x12952e3cb29) (.leaf 0x116a2e8cb9927d079c)) (.fork (.leaf 0x1f975d9574f)
      (.leaf 0x174e5d2173e4f450002e3cb512cccb2b29d49f5))))))

/-- A part of `db6_8`. -/
def db6_8_136 : Bank ℕ :=
  .fork db6_8_134 db6_8_135

/-- A part of `db6_8`. -/
def db6_8_137 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d3)
      (.leaf 0x2ed8b292c84a7527d079c)) (.leaf 0x1e77750dd1f)) (.fork (.leaf 0x150b2eacb3d)
      (.leaf 0x4a8519037c0de02c7c9e1))) (.fork (.fork (.leaf 0x11031e8c799)
      (.leaf 0x83092a845f0f242e8ca75)) (.fork (.leaf 0x161340ecff9)
      (.leaf 0x119137c0a6d29809f51e80107)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538f)
      (.leaf 0x8321f8979c9e6879552af4a9529337dcde729c07a2)) (.leaf 0x1c167030dd1)) (.fork
      (.leaf 0x1735375cda7) (.leaf 0x2e64b2928089f5))) (.fork (.fork (.leaf 0x105329dc9eb)
      (.leaf 0x4014b5b)) (.fork (.leaf 0x1f914abd2a1)
      (.leaf 0x4f952bf4aa92a8464918e419105e4134fd83f48fcc3f2cea03348b1c1e80797))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x379cde1) (.leaf 0x79d4df02c84a7429b0a6128249ff2784902))
      (.leaf 0xed83b38ec43ae89df)) (.fork (.leaf 0x113f323cc49)
      (.leaf 0x79a93ea4a50df03798ce22ca4b1f29849eb22d47a0))) (.fork (.fork (.leaf 0x49148e7)
      (.leaf 0x625176858f1510)) (.fork (.leaf 0x1aeb463d14b)
      (.leaf 0x12a64a54de02e64b33298c9ea1e9c7a2)))) (.fork (.fork (.fork (.fork (.leaf 0x45bc107)
      (.leaf 0x5421192445cce031a8c683190b3e1ee87b6)) (.leaf 0xea63a708b3)) (.fork
      (.leaf 0x16273c8cec5) (.leaf 0x13cd4efcf213c74f0f3ad87aa))) (.fork (.fork
      (.leaf 0x1d21298ca57) (.leaf
      (words [0x1f29809f527ac7b0, 0x8de22eb4b8e2ca8b, 0x5e91663c58ea2379, 0xa4aa12a44a8129e4,
      0x4f092a]))) (.fork (.leaf 0x1e7554454e7)
      (.leaf 0x79a1e554aa0df0338cba32e60b322c7ca75298c9eb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a18a84) (.leaf 0x13c24af0fd837d8df42e64b352ca47b0))
      (.leaf 0x1ec07a61e70753)) (.fork (.leaf 0x6b24b8f)
      (.leaf 0x4aa92a14a590453c70ea23a70dfa37a8b8e27ac8b022b87a3))) (.fork (.fork
      (.leaf 0x1e5d2064805) (.leaf 0xd8935fcd75)) (.fork (.leaf 0x12894575103)
      (.leaf 0x17585d393844000bb72d44b2b)))) (.fork (.fork (.fork (.fork (.leaf 0x623d88d)
      (.leaf 0x162745f5122)) (.leaf 0x3220b5c24107d8)) (.fork (.leaf 0x125b3b5ceaf)
      (.leaf 0x4180f343370bb0))) (.fork (.fork (.leaf 0x13cb29aca07)
      (.leaf 0x12be4af12393ab8eac3a98cd22ec8a0527f89fc)) (.fork (.leaf 0x18754f2d391)
      (.leaf 0x12952e649eb1e987a2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4125043)
      (.leaf 0x18955d8d63458c9513)) (.leaf 0x53f14f253a0c6523807b4)) (.fork (.leaf 0x7e44cd3)
      (.leaf 0x1be71fec7e9))) (.fork (.fork (.leaf 0x371ca43) (.leaf 0x45f4de62eb4b1f29aca62))
      (.fork (.leaf 0x16234a6d249) (.leaf 0x61e98704e391363b78c862e8cb5b2cac902)))) (.fork (.fork
      (.fork (.leaf 0x1d47) (.leaf 0x20ce8320dfb)) (.fork (.leaf 0x11914194fcf)
      (.leaf 0x7021adc4644cd82e38a60))) (.fork (.fork (.leaf 0x12512d1cb29) (.leaf
      (words [0xae1e9079a1e60107, 0xb3229d8a7427d07, 0xeb0b9f2e60b962cd, 0x37b8deb3790bb22,
      0x393f3cea137e0df, 0x7915445291404115, 0x4a0127649b118445, 0xc866713db4f2528a,
      0x1f9c7e55d206fd1a]))) (.fork (.leaf 0x1e555d35743)
      (.leaf 0x14f649111182e8cb8f2cf4b3523907b8))))))

/-- A part of `db6_8`. -/
def db6_8_138 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf
      (words [0x202c789ef2798890, 0x8bb52d68b3c2cacb, 0xfb8f3837c0c7c2ed, 0xc463d16944b10533,
      0x3844df937a4afd2b, 0xb162254515125441, 0x832588461f974e58])))
      (.leaf 0x3fc8ec63668c6e2d087bf)) (.fork (.leaf 0x17492e64b51) (.leaf
      (words [0x2a2c7ca0327e09e1, 0xcce3334cbb62e24b, 0xce0f2637dcdf037a, 0x54a9519046151673,
      0x3a64e8939c4e612b, 0xad3cd4ed93b04eb1, 0x6b99ae066e99b44f, 0xcf82f9f9d79b5d3e, 0x20]))))
      (.fork (.fork (.leaf 0x13d120647ab) (.leaf 0x1f897974df42e70a70)) (.fork
      (.leaf 0x1877410d007) (.leaf 0x11912cc87ad)))) (.fork (.fork (.fork (.fork (.leaf 0x588d61f)
      (.leaf 0x7a01e7079b)) (.leaf 0x1f9679a9c126b999ba5d8963654292b24618f2e)) (.fork
      (.leaf 0x10613cd4e95) (.leaf 0x446510d440ca0427e89f427a8799))) (.fork (.fork
      (.leaf 0x498c9fd) (.leaf 0x8311f974f812b54118fce37e8cd83358ba22c7c7b0)) (.fork
      (.leaf 0x16234f2d37d) (.leaf 0x174e4e110002edcba32d44b2b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c74f17) (.leaf
      (words [0xe927708ba22e07c2, 0x4a7429a89f427c89, 0xaa8c722d18b322ca, 0x4e392be3f6ceca3,
      0x5d4974858494f]))) (.leaf 0x1158453914444e8b1f)) (.fork (.leaf 0x1633334cc6f)
      (.leaf 0x4644bad2e64b8f2caca7428249f527b89e1))) (.fork (.fork (.leaf 0x173f24cc8fb)
      (.leaf 0x83120c279a93e04ad118445f917a45e11683350cd22edcba22e60a74)) (.fork
      (.leaf 0x20cd464d17d) (.leaf 0x12ab4a7929537e8b342ca4107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57940b9) (.leaf 0xb1f)) (.leaf 0x19ac6688c8f24207dc)) (.fork (.leaf 0x1e6b3cbcf13)
      (.leaf 0x13c646451753360b2b))) (.fork (.fork (.leaf 0x40b4b11)
      (.leaf 0xfde3f50fca3c3cd6830d4b9e2e50b112c248ae)) (.fork (.leaf 0x1e75590d619)
      (.leaf 0x188461e926244d8c862e3cb5b2cd49021f587d2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x30acc29) (.leaf
      (words [0x1a29d0a6622e879d, 0x8b342cc8b292c70b, 0x184ea037c4b9e2e2, 0xc794d3e04f793c74,
      0x1f9]))) (.leaf 0x4e2925e44c8dae3208905)) (.fork (.leaf 0x1f992eb4b99)
      (.leaf 0x7e2cdec29ac107))) (.fork (.fork (.leaf 0xec523b48b5)
      (.leaf 0x79d13bf4a5129040f0df029a8a62)) (.fork (.leaf 0x162f45fd125) (.leaf 0x53f4df5))))
      (.fork (.fork (.fork (.fork (.leaf 0x7e8df9d) (.leaf 0x20c4))
      (.leaf 0x3ff8ed23698c7a2d387d61f2c7c21ee07ae1e9079a)) (.fork (.leaf 0x13c73c54eb9) (.leaf
      (words [0xba1e9c7a21e80797, 0xca6c28249f527a88, 0x364b992e3cb342ca, 0xc3aa8ea43a8cdfb3,
      0x3bd4a9923945f903, 0x4f41])))) (.fork (.fork (.leaf 0x5caca49) (.leaf
      (words [0xa637d8a611ea8107, 0xf213c3ceac3aa8e, 0xa9516e40f0f2e3ca, 0x479b1e644f192b54,
      0x1e7]))) (.fork (.leaf 0x1fa34f953c5) (.leaf 0x1e554f412ae4a94f0f37c0bb62e64b3229b09eb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4915243)
      (.leaf 0x62113904e392653b78eaf3218b5b2c84a6122fc7d6)) (.leaf 0x8329f9e79c8ce3256882e)) (.fork
      (.leaf 0x1237361cd7d) (.leaf 0x174e5888ede3b50eca3b00bad2e64a6327fc9f5))) (.fork (.fork
      (.leaf 0xf1b29ac9e1) (.leaf 0x13d04f1917845b916637c4de21ea87a6)) (.fork (.leaf 0x187f4aa525d)
      (.leaf 0x129529809ea)))) (.fork (.fork (.fork (.leaf 0x321c7d9) (.leaf 0x403100a4019004))
      (.fork (.leaf 0x13bd40e4fdf) (.leaf 0x4644dfa2e88b2b))) (.fork (.fork (.leaf 0x13912d6cb33)
      (.leaf 0x13d54f0d291379cb3522d07a6)) (.fork (.leaf 0x1e5d620586d)
      (.leaf 0x13cc379cbb629d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_139 : Bank ℕ :=
  .fork db6_8_137 db6_8_138

/-- A part of `db6_8`. -/
def db6_8_140 : Bank ℕ :=
  .fork db6_8_136 db6_8_139

/-- A part of `db6_8`. -/
def db6_8_141 : Bank ℕ :=
  .fork db6_8_133 db6_8_140

/-- A part of `db6_8`. -/
def db6_8_142 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d4c751)
      (.leaf 0x1f9d794cf1c3c68f142e60b962e248bf)) (.leaf 0x1f97623d87b)) (.fork
      (.leaf 0x13c72e4cb2f) (.leaf 0x13d44f0d29137e8df02ca4b1e2980a0927848bf))) (.fork (.fork
      (.leaf 0x3b2c7c5) (.leaf 0x540950053f94fc)) (.fork (.leaf 0x13e1416cfe3)
      (.leaf 0x119145a0de622fc7a7)))) (.fork (.fork (.fork (.fork (.leaf 0x12a04a7929c4a69298)
      (.leaf 0xb982cc8b2029d0a6c28249eb)) (.leaf 0x118e4610d7527c0798)) (.fork
      (.leaf 0x13cf37ecd89) (.leaf 0x20c36244a75))) (.fork (.fork (.leaf 0x3fc49e7)
      (.leaf 0x5da976023d87ca)) (.fork (.leaf 0x19c54aed267) (.leaf
      (words [0x5b29849ef22fc0b7, 0x4c8631f0bad2e3cb, 0xb78eca3b10ead3a9, 0x6498916744b8f0f3,
      0x2a84a7928a4a0127, 0x162658716124af1])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3248c903238c8c) (.leaf 0x1f9c794d3e04f793c737c4bac2ea8b342cc8a66))
      (.leaf 0x13cc4a8117437c093d)) (.fork (.leaf 0xd9b31bcc29) (.leaf 0x2ca09f41e9879c))) (.fork
      (.fork (.leaf 0xfeb238c8bb) (.leaf 0x161849391223b28df02eb4b47)) (.fork (.leaf 0x175345f512b)
      (.leaf 0x136e490911631988e7)))) (.fork (.fork (.fork (.fork (.leaf 0xee5)
      (.leaf 0x13d04f1917d45acf143c4cdea22d4798))
      (.leaf 0x4130f2037d0b9c206c7d61f307c21ee07ae1e9079a)) (.fork (.leaf 0x14e73c3cebb)
      (.leaf 0x110d440cd75))) (.fork (.fork (.leaf 0x5d74a7d) (.leaf
      (words [0x527b89e622b8107, 0x8b8c2cd0a682970a, 0x7ecdec3378b942e3, 0xe3b50eca3b00eb43,
      0x5e414cf2e3ca0ed, 0xcd3e14ef52a54191, 0x79]))) (.fork (.leaf 0x161d53c54a3)
      (.leaf 0x161d29b0a6a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2814a03) (.leaf
      (words [0xea20147a61d4c107, 0x8a6b297ca0828189, 0x7b0de03378bb52e9, 0x241850433f7cf383,
      0x16a4589126446911, 0xe52aa4a91252463d, 0x53b53eb4f212bc4a, 0x585d497485cf94f0,
      0xde7779d1e5561d17, 0x21f57e8dfa07e5]))) (.leaf 0x10043b607d7)) (.fork (.leaf 0x614cb5d)
      (.leaf 0x187a5d3962253d92ab3c90f102e8cb8f2c7ca6a27847a6))) (.fork (.fork
      (.leaf 0x1627206c7bf) (.leaf 0x118c27b8796)) (.fork (.leaf 0x1d45418502f)
      (.leaf 0xf253c38a75)))) (.fork (.fork (.fork (.fork (.leaf 0x17465d117425d0173e)
      (.leaf 0x29d0a08)) (.leaf 0x7071c086ff985c5cc16044eb128040a00eb)) (.fork
      (.leaf 0x116b3c44ea3) (.leaf
      (words [0xdb1ee07b11e90799, 0x4a6d297c9f527809, 0x34cbad2e8cb1e29d, 0x345acfde37c4de43,
      0xe5f54313c84aed29, 0x20c379ad])))) (.fork (.fork (.leaf 0x12a929d49fd) (.leaf 0x338ccd9))
      (.fork (.leaf 0x173f4f0d381)
      (.leaf 0x87de0cf79dd74858715124de9189459d0003fd8f2f3afcea52c7ca6122d47a4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3f64fd5) (.leaf 0x5da97684e052b44ac925a369ccd22ca48f623d07a2))
      (.leaf 0x2e88b982e38af3)) (.fork (.leaf 0x5d64c7f)
      (.leaf 0xede3b50eca3b00bad2e64b8f2c849ff))) (.fork (.fork (.leaf 0x1e712564931)
      (.leaf 0x12a745e0107)) (.fork (.leaf 0x14af495d243) (.leaf 0x13ca4a54b2927ac109)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d5c0c3) (.leaf 0x9f5)) (.leaf 0x7990de5)) (.fork
      (.leaf 0x11193fbcfcf) (.leaf 0x45e516f))) (.fork (.fork (.leaf 0x4514b1b)
      (.leaf 0x13c33ae0df72e38b3522d47a0)) (.fork (.leaf 0x1fa3590d625) (.leaf
      (words [0x6627f89fc27ac8b5, 0xcb2a2c80b1f29a8a, 0x7b0deb379cbb62e8, 0x64a9117c45d10483,
      0x20cf4f452a])))))))

/-- A part of `db6_8`. -/
def db6_8_143 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b1) (.leaf 0x104c2ed8b8f2c7ca61))
      (.leaf 0x8be22d0753)) (.fork (.leaf 0x161d2e64b43) (.leaf
      (words [0xee27a49da20b4109, 0x4a6d2970a0327e09, 0xf60ba32a1ca7a29d, 0x9411902f3f88fdf3,
      0x39c4a79061413504, 0x353ca4ed93b04e89, 0x7491ae66b81acc4f, 0x9d7e5dd4a7521d3e,
      0x21f57e81f])))) (.fork (.fork (.leaf 0x123f1ed47a7) (.leaf 0x4f413c64ef07aa)) (.fork
      (.leaf 0x1711401cffb) (.leaf 0x13de4f412a846451743c84df02ccc7aa1e9c7a0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f753db) (.leaf 0x462517f37eccd9)) (.leaf 0x7e71f9237c4a6624e880e))
      (.fork (.leaf 0x6bacdc9) (.leaf 0x174458614ec4f20df12ca4a7529b49f52780799))) (.fork (.fork
      (.leaf 0x114f29349f5) (.leaf
      (words [0xf537b4bad2c7ca6b, 0x8fec3c64f133adcd, 0x8f917d41650433fb, 0x554014e64a9d2954,
      0x20c379b5e5]))) (.fork (.leaf 0x20cf4af52a9) (.leaf 0xb282c809eb278479c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3aacea9)
      (.leaf 0x138b4e1137a496112f4030fee3f94c7c27a89e81f6079d)) (.leaf 0x61c974658694ee3798a5f))
      (.fork (.leaf 0x13dd3354c5d) (.leaf 0x4989258493924440290003fd8fec2edcb992cd4a77))) (.fork
      (.fork (.leaf 0x4dd48eb) (.leaf 0xc5d3124c2b)) (.fork (.leaf 0x1e6b461d16b)
      (.leaf 0x4f412a44a58ea23a70df03798de02e50b8e27ac8b022b8798)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a14099) (.leaf 0x3798b98)) (.leaf 0x4e2137e4dd0a07)) (.fork (.leaf 0x17553c84ed1)
      (.leaf 0x4f093be4a4918845a1166440ccd82e64b2029b0a0927f89f51eb4798))) (.fork (.fork
      (.leaf 0xc712d14af5) (.leaf
      (words [0x822f87a71e60109, 0x4b8e2e30b1f298ca, 0x798de13378cdc2eb, 0x13c64eb83ad8df83,
      0x18540f0f2e3ca0f2, 0xd52a64a9129e4a6d, 0x79b13eb4f792ba4a, 0x83320c27e81f9a]))) (.fork
      (.leaf 0x20c3542d501) (.leaf 0x7e49e534f412a83c84eb637c0bb62c7ca7529b49eb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cf8b3c2ce8b38)
      (.leaf 0x590964054490613fe0ff63fc0feb3f78fd43f28cdf31d0c7222fc0b7))
      (.leaf 0x3f80fd63f30d6a30f88b9)) (.fork (.leaf 0x7034ba7)
      (.leaf 0x58696185849167449112244700b7))) (.fork (.fork (.leaf 0xb392384891)
      (.leaf 0x463918427c0798)) (.fork (.leaf 0x14e7459d11b) (.leaf 0x87dde5f7954b89)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6bc5aef) (.leaf 0xb982e3c9ea)) (.leaf 0x7ce1ee879c02d8098))
      (.fork (.leaf 0x12a73c8ceab) (.leaf 0x13bf45d0eb637ecce22c80b1e29ac7ab))) (.fork (.fork
      (.leaf 0x53c4a69) (.leaf 0x7e2587e61f187a61e1053410d00a4010c292e64b592bfcaf5)) (.fork
      (.leaf 0x1ae54f753a1) (.leaf 0x7e5df8b624187b3c84f1b334ca75))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x44e5137) (.leaf
      (words [0x7427ac7ba1ee079a, 0xcded2d68b3c2ca4a, 0x14cfe53c84eb437e, 0xc4f593c74e451754,
      0x5d39748588961]))) (.leaf 0x621187a61c0c8324087d6)) (.fork (.leaf 0xebb3644d61)
      (.leaf 0x797d2aa45b916737e8dea3788b992e24a772980a091e5c109))) (.fork (.fork
      (.leaf 0xeb7281c9e1) (.leaf 0x79558755d4174e5850deb3780c7431a8b89297c9312014109)) (.fork
      (.leaf 0x17434a4d257) (.leaf 0x4a54ba327d09ea)))) (.fork (.fork (.fork (.leaf 0x9f91e8475b)
      (.leaf 0xdfb379cc29)) (.fork (.leaf 0x129340ecfd7) (.leaf 0x4a551913360b33))) (.fork (.fork
      (.leaf 0x4a04b2b) (.leaf 0x13c33798de0)) (.fork (.leaf 0x1f8b5d4d74f)
      (.leaf 0x4f293c84f18bb62e88b1f29ac9f527ac8b5))))))

/-- A part of `db6_8`. -/
def db6_8_144 : Bank ℕ :=
  .fork db6_8_142 db6_8_143

/-- A part of `db6_8`. -/
def db6_8_145 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f387cc1f287c8)
      (.leaf 0xbb62ca4b2029d4a6d)) (.leaf 0x1be76aedab1)) (.fork (.leaf 0x14ed2e3cb3d)
      (.leaf 0x4f253c24ae92a14a4519037c0b892c7c9e11ec409b))) (.fork (.fork (.leaf 0x40147d5)
      (.leaf 0x13c22e8cb992cd47b0)) (.fork (.leaf 0x160f40bcff1)
      (.leaf 0x7e8119145f91714114dec27d0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4ded377)
      (.leaf 0x14f14a7d246491123e)) (.leaf 0x189a6240db124107d8)) (.fork (.leaf 0x162737d4d9d)
      (.leaf 0x6fd1ac866718845d6162c4f513d04a50dfa2ca4a6127d49ea))) (.fork (.fork
      (.leaf 0x1043299c9e5) (.leaf 0x79d13c24a9d2944a4117845c0de62cd4a6c29a8a6222e87a0)) (.fork
      (.leaf 0x1f974ab529b) (.leaf 0x7e813cc4a8118737c0b21))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36ecdb9) (.leaf 0x1fa179d574e58894f64af929e3798b992cd4a7429b09ff27ac8b5))
      (.leaf 0xc8831f8c7431a89c7)) (.fork (.leaf 0x1007320cc3d)
      (.leaf 0xb2e2c90b1a2bf0af224088f823b88e422f08b2))) (.fork (.fork (.leaf 0x457c92d)
      (.leaf 0x12592d447a6)) (.fork (.leaf 0x19a545cd13b) (.leaf
      (words [0x9929a49f527847a7, 0x4ea037c0bad2e8cb, 0xf0916e459cf213c7, 0x858494f253b14e64,
      0xe5562418745d3d61, 0x830df9779b5]))))) (.fork (.fork (.fork (.fork (.leaf 0x113d)
      (.leaf 0x5d3962258494f653993d14f05384459d04d3c84b5a2cacb1f2820a0627d47b1))
      (.leaf 0x3c88df62e78819)) (.fork (.leaf 0x16233c5cec5)
      (.leaf 0x48dd10b440cfde3ac8c472cb87ad))) (.fork (.fork (.leaf 0x1ac3298ca43) (.leaf
      (words [0x828188bb1eb47a2, 0xa7229b0a6a2978a, 0x18503b3f40fce337, 0x4a7519246411674,
      0xe7679d13e44f1d2b, 0x1]))) (.fork (.leaf 0x1e5f53fd4eb)
      (.leaf 0x8331e554f412a54a592604598dfa37c0de02e8cb992c7ca6a29809eb2390797)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x29b4a6b) (.leaf
      (words [0x827bc9ea1e74107, 0x4b292c74a6a2984a, 0x7a8ce32ed4bad2e7, 0xc3f7cf1d37b8dec3,
      0x2aa4a9117a45b904, 0x4962c53c13d74ae5, 0x795588461f97585d, 0x1f99])))
      (.leaf 0x10623cd8cde2ec882d)) (.fork (.leaf 0x66c4ba3) (.leaf 0x4aa5295))) (.fork (.fork
      (.leaf 0x1ae520947e9) (.leaf 0x19ba669999c49b114028e49df)) (.fork (.leaf 0x1237442d101)
      (.leaf 0x12a44a54df437acde63780b982e3cb332ca08be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61f5879) (.leaf 0x18744f5138e4e1137a2ed8b8f22fc7a6)) (.leaf 0xc742d208f01f100b7))
      (.fork (.leaf 0x12413aeceaf) (.leaf 0x1d206fd1ac84f553c04a5103c3c40df73798b2b29d0a61)))
      (.fork (.fork (.leaf 0x13b7295ca09)
      (.leaf 0x4f392a04a4929045c1166414cf1d3c3cdfb3364bb72c7ca6d1e80798)) (.fork
      (.leaf 0x176f4fad387) (.leaf 0x4a54df02ed89eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40ed039) (.leaf
      (words [0xa61e9079c1e680b7, 0xa0823988bf1ee87, 0xa8cdfb3218b5a2cf, 0x43b28ec43afceb93,
      0x17245791544528ed, 0xad372496124e45f1, 0x5d1161c58495124f, 0x5d39748])))
      (.leaf 0x12a64a71292314c7a2)) (.fork (.leaf 0x7994cd3) (.leaf 0x12bb27e07a0))) (.fork (.fork
      (.leaf 0xc4927c49c9) (.leaf
      (words [0xe420147a71e60109, 0x9c724cc90223b88, 0xc7ca6729849fb27a, 0xf3364c522edcb992,
      0xf1a3aa8df035cccd, 0xf5171440d061411c, 0x4e1137e4dc129e45, 0xec4f453cd4efd38e,
      0x162c586150053d94, 0x97d8845d617525d1, 0x833e0be7e85f927]))) (.fork (.leaf 0x15e3497524f)
      (.leaf 0x4f30bad2e8cb8f2c80a6d28209f5278479c)))) (.fork (.fork (.fork (.leaf 0x1bfb041c0e9)
      (.leaf 0x1fa27058dda3718dbc2eb4a6b)) (.fork (.leaf 0x1179412cfd1)
      (.leaf 0xce329a8a0927fc9eb))) (.fork (.fork (.leaf 0x118f2eccb1d)
      (.leaf 0xb3227d49eb27847a3)) (.fork (.leaf 0x18955da570f) (.leaf 0x1721369cc7f23ec0c3))))))

/-- A part of `db6_8`. -/
def db6_8_146 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24c8930)
      (.leaf 0x1e5553d54e645c51694448f193c4c9e1)) (.leaf 0xfdc3ac07af)) (.fork
      (.leaf 0x173f2e3cb4f) (.leaf 0x29e8a662970a562904a3828d09f827b89da))) (.fork (.fork
      (.leaf 0x13911f647b1) (.leaf 0x7e25e7279a1e55379ca5e251481b)) (.fork (.leaf 0x186340bd007)
      (.leaf 0x119145b8dec)))) (.fork (.fork (.fork (.fork (.leaf 0x545d513)
      (.leaf 0x116f410cfee37b4b8f29d09ea)) (.leaf 0x6b99ad26b2172657e94ce49d914a3bc80e1)) (.fork
      (.leaf 0xfe93aece97) (.leaf 0x162d37e8b47))) (.fork (.fork (.leaf 0x49249ff) (.leaf
      (words [0x7727f88231e70796, 0xdea3350cd22ca0a, 0x615173414cea43a7, 0x4ad52a64a551924,
      0xcd83120c27e59f9, 0x2]))) (.fork (.leaf 0x16174efd379)
      (.leaf 0x87de0c379dd4f6539918f46251184448f0f3ae8ea53378a6123908e2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3c44f0f) (.leaf 0x29d079d)) (.leaf 0xa562930a4228e09bf)) (.fork
      (.leaf 0x5894c73) (.leaf 0x13e145c91682cd4b1f))) (.fork (.fork (.leaf 0x161724cc8ed)
      (.leaf 0x12a64a911683a88dec2e50b1f29ac7a21e80109)) (.fork (.leaf 0x20c3461d17d) (.leaf
      (words [0xeb22f08b21eb00df, 0x8b29298ca4327d49, 0xe8928449e9237371, 0xc6b59ad26b313aa4,
      0x1ad]))))) (.fork (.fork (.fork (.fork (.leaf 0x14e9) (.leaf 0x1371))
      (.leaf 0x4f213be31747ac)) (.fork (.leaf 0x1e553c64f0f) (.leaf
      (words [0xff1ec07a61e90099, 0xcd82ca8b1e28249, 0x5f917a45d516a37b, 0xc4ac12a04a491884,
      0xf9779a1e644fa12b, 0x1])))) (.fork (.fork (.leaf 0xecf2d44b09) (.leaf 0x4f0ceb822d4799))
      (.fork (.leaf 0x1e6b58e5619) (.leaf
      (words [0x6327e89eb22d4107, 0xb8e2cd4b3229d4a, 0xabcdea3798cd82e7, 0x945c4fda3c68f143,
      0x3c84aa129645f917, 0xadd347021adc4f81, 0x79]))))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2eb4ba9) (.leaf 0x7e8df95590d622587151254415084fad3db4f1ca09))
      (.leaf 0x4e0125444a0da431e08fb)) (.fork (.leaf 0x1e732eccb8b)
      (.leaf 0x4f0cf1c3c50f132e389eb22d47a3))) (.fork (.fork (.leaf 0x3a9c8b5)
      (.leaf 0x4f58b992e3cb2a2c809fe)) (.fork (.leaf 0x162545d5125) (.leaf 0x626989062307d3))))
      (.fork (.fork (.fork (.fork (.leaf 0x7e5df93) (.leaf 0x1005))
      (.leaf 0x3fb0ec031a0b3c1ed47ae1e9079a)) (.fork (.leaf 0x13c33c4ceb9) (.leaf
      (words [0xbc22d47b01ea8798, 0xa0428089fa27c08, 0xf28eb23aa0bb72c7, 0xe48dd1033f78fd43,
      0x4f6d2a])))) (.fork (.fork (.leaf 0x58bca75) (.leaf
      (words [0x527989dc22c07a6, 0x4b5a2cd0b2b2c7ca, 0xa8bb72eb0b9e2e6, 0xb3a5cd5f3388ce03,
      0xff63b50eb63ac8ea, 0xe52b248dd1854168, 0x53d94ec4f6d3d54a, 0x8a5d397445889618,
      0x20c27e59e6962398]))) (.fork (.leaf 0x1f994f753c5) (.leaf 0x2e64b3227ac8b4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x463d18d)
      (.leaf 0x5db97685d795134fad3914995118444900237c4b982d40b2a29dca7427a80b9))
      (.leaf 0x8331fa079d0cdd)) (.fork (.leaf 0x11453724d73) (.leaf 0x45ecb2127d479d))) (.fork
      (.fork (.leaf 0xf1129849df) (.leaf 0x163f4aed2504939248)) (.fork (.leaf 0x18754a7d261)
      (.leaf 0x17604e1d25844b10023ae4c7c2d48b4c1eb87a41e680b7)))) (.fork (.fork (.fork
      (.leaf 0x2d6c7d7) (.leaf 0x3b80ede3b70eda)) (.fork (.leaf 0x137d3fe4fe5)
      (.leaf 0x103d2e88a61))) (.fork (.fork (.leaf 0x13712cf4b35) (.leaf 0x13c337808b5)) (.fork
      (.leaf 0x20cd5db5759) (.leaf
      (words [0x5e27988b022b8107, 0xdea3784cde29d4a, 0xc70f1a3c50ea23a7, 0x9459d04d4108f2e3,
      0x1e68463d18])))))))

/-- A part of `db6_8`. -/
def db6_8_147 : Bank ℕ :=
  .fork db6_8_145 db6_8_146

/-- A part of `db6_8`. -/
def db6_8_148 : Bank ℕ :=
  .fork db6_8_144 db6_8_147

/-- A part of `db6_8`. -/
def db6_8_149 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e9c7a5) (.leaf
      (words [0xee27a49da1eb475b, 0xa4328d0a0327e09, 0x9d8bb329e8a6d297, 0x64fad3ac4e993a24,
      0x1d4a6b719c]))) (.leaf 0x20cd626d87f)) (.fork (.leaf 0x13e12eb4b35)
      (.leaf 0x12b84a4505c416905840ecfd52988a6022e87a0))) (.fork (.fork (.leaf 0x3f747ad)
      (.leaf 0x83120c283020be)) (.fork (.leaf 0x14e740ecfed) (.leaf 0x795517e45a9168459879c))))
      (.fork (.fork (.fork (.fork (.leaf 0x4acd2af)
      (.leaf 0x13bd4ac92a64a9118945d116e37c0a7427e87ac)) (.leaf 0x15165430d9123987ba)) (.fork
      (.leaf 0x14fd37d4d91) (.leaf 0x79a8dfa3798b2929dca6a27d47b1))) (.fork (.fork
      (.leaf 0x402c9eb) (.leaf 0x10033f94fd13b50c7e31f0b5023e08bf1f307a7)) (.fork
      (.leaf 0x1e6b4acd295) (.leaf 0x54014ee53b1370459d1123c3cec03ae8ea52edcb8f2cf47a6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3580d5e)
      (.leaf 0x188461f987a4e392623b78b992d6cb212984902)) (.leaf 0x13e44ae118c337095b)) (.fork
      (.leaf 0xecf31f4c35) (.leaf 0x4a5517845a900a4000ff63fb0ea22e8cb8e2ca8b2829d08ae1e98107)))
      (.fork (.fork (.leaf 0x105925448bb) (.leaf 0x1fec0df)) (.fork (.leaf 0x187545bd135)
      (.leaf 0x491111831a0c662cf4b35)))) (.fork (.fork (.fork (.fork (.leaf 0x1009)
      (.leaf 0x2e60b33)) (.leaf 0x7e81f9674a9bfe6b499a637aca6a)) (.fork (.leaf 0x14ff3c84ebb)
      (.leaf 0x3798de5))) (.fork (.fork (.leaf 0x61eca6b) (.leaf 0x12aa4a80b2a298c7a6)) (.fork
      (.leaf 0x188153f54b7)
      (.leaf 0x61f987a58f963858756144e393884618de02e8cb992d6cb2b2c7ca631f58797)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x293ca4d) (.leaf
      (words [0xe922bc7ae1e9079d, 0xccd33220c862ed49, 0x10fdf3c3cede3ad, 0x261c13eb41850394,
      0x626187]))) (.leaf 0x10443c60dec2e5080f)) (.fork (.leaf 0x187f2e8cb5b)
      (.leaf 0x30fcaf527949c9))) (.fork (.fork (.leaf 0x18611ff47d3) (.leaf 0x118835ccbb727d079c))
      (.fork (.leaf 0x1fa3417d045) (.leaf 0x4aad29e37e8bac2cccb2b29808bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5d9575f) (.leaf 0xded)) (.leaf 0x30a0afc)) (.fork (.leaf 0x117d3c9cea3)
      (.leaf
      (words [0x828189eb22f87ad, 0xb8a29a8a622978a, 0x13503c40e4de6379, 0x84f1d29445e90524,
      0xbf46b218705d1161, 0x1f897481])))) (.fork (.fork (.leaf 0x4e14a07)
      (.leaf 0x4a990533c74dfb37b4cd92edcb1f298493a2244798)) (.fork (.leaf 0x17534f55381) (.leaf
      (words [0x1f29849eb24cc7a7, 0x8bb42e70b982c90b, 0x62503c3c3cdf12ed, 0x37e51e554f952954,
      0x833e0c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fdcff5)
      (.leaf 0x544937a4938eca3b10ebf3a8cc721f387ba1e9879c)) (.leaf 0x104c410903830f48b8)) (.fork
      (.leaf 0x61fcc83) (.leaf 0x48dd10d440cb1c27c0798))) (.fork (.fork (.leaf 0xb13279c9bf)
      (.leaf 0x58b962c58993d14df137a4dd00b9)) (.fork (.leaf 0x14f74a7d247)
      (.leaf 0x79d12953f8cbad2ca49eb)))) (.fork (.fork (.fork (.leaf 0x6684109)
      (.leaf 0x2958a4c2908a38)) (.fork (.leaf 0x116940f4fd1) (.leaf 0x1e742984a0927fc9eb))) (.fork
      (.fork (.leaf 0x116f2e4cb1b) (.leaf 0x129145e07a1)) (.fork (.leaf 0x20cd590d62d)
      (.leaf 0x58d93e14e4118544910073f949f527ac7c41ec40b7))))))

/-- A part of `db6_8`. -/
def db6_8_150 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23dc8f5)
      (.leaf 0x4134bb62e3cb3329d0a6c)) (.leaf 0x3f58eaa35f8c522c987a1)) (.fork
      (.leaf 0x16412ed4b47) (.leaf
      (words [0x492e8cb1f280c945, 0x8dd6338ccd332b8c, 0xa55167442cddd376, 0x24fad3bd4ed93b04,
      0x833dd4b74a1d2])))) (.fork (.fork (.leaf 0x12a7206c7a3)
      (.leaf 0x7e81d2a4a992a44118b3429ac7b01e70107)) (.fork (.leaf 0x17514125003)
      (.leaf 0x464517c3798b8e28249ef)))) (.fork (.fork (.fork (.fork (.leaf 0x538d4e1)
      (.leaf 0xa7427d09ea)) (.leaf 0x105a411903c40a101e40510003fd8fec3f60fce)) (.fork
      (.leaf 0x1f8b37dcded) (.leaf 0x52e4daf))) (.fork (.fork (.leaf 0x117329ac9f5)
      (.leaf 0x461917d40eccd82c7ca08)) (.fork (.leaf 0x14f14f2d36f) (.leaf
      (words [0x68280893c1e9c7a0, 0xb982e58b262c7ca, 0x7c4c522ed8bb42e7, 0x5440cfd63cb4df43,
      0x3c74ad12b24ab92a, 0x1f947975e554f95])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b2cec7) (.leaf
      (words [0x7429889ea27a079d, 0x5166414cf132d18a, 0xa7d258464d17945a, 0xc58994e64f953cd4,
      0x62117585d4962]))) (.leaf 0x188c5d816345420a7b)) (.fork (.leaf 0x5404c69)
      (.leaf 0x13c04a50df02e60a6127d48b5))) (.fork (.fork (.leaf 0x4f1493d)
      (.leaf 0x13d6379ca7428207ad)) (.fork (.leaf 0x1f99461d173) (.leaf 0x7fb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4eac0eb) (.leaf 0x27f87a6)) (.leaf 0x409901c4048b13)) (.fork
      (.leaf 0x18753c5cedd) (.leaf 0x7e5d3c24ab129e4a711914588dea3788de03360b2029b09f5))) (.fork
      (.fork (.leaf 0xda72d3caff)
      (.leaf 0x13e44aed2b548dcf2e3ca0ce33358c352c98a0828189fe22d47aa1e887a0)) (.fork
      (.leaf 0x1881589d5e5)
      (.leaf 0x7e2d87e5cf92584948dea2e3cb462cf0b3529d4a6d27d49eb26fc902203c107)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e38b8c2e28b88) (.leaf 0x79d55125398a61))
      (.leaf 0x4db92424458d9231988e7)) (.fork (.leaf 0x74d4ba3)
      (.leaf 0x17585d3925844b10003698c7c31e8b512cd40c1))) (.fork (.fork (.leaf 0x31f48fb)
      (.leaf 0x13c84f04fe23c4cb8f)) (.fork (.leaf 0x150d462511b)
      (.leaf 0x11033f30ea0314cb2e2c70a021f587cc1f087b81eb87aa1e90797)))) (.fork (.fork (.fork
      (.fork (.leaf 0x752dd45) (.leaf 0x20c561f961c58493db4e393884018fe53218c681ec07a6))
      (.leaf 0x3670c702d108ec1f000b9)) (.fork (.leaf 0x137f3b54eb3)
      (.leaf 0x13eb4a992a037eccd92e64a6327fc7a6))) (.fork (.fork (.leaf 0x584ca5f)
      (.leaf 0x83013eb4af1297461517845b90533c70f0e37eccd92edcb8c2c7ca6b1e8c099)) (.fork
      (.leaf 0x1e554f153c3) (.leaf
      (words [0x8b2cf0b1122ec7ad, 0x90533fb0c492eb4b, 0xdc118945ed118444, 0x53b14e64f5d3c74,
      0x50d53f14f853d94f, 0x830de6d7955])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45d516f)
      (.leaf 0x13d64efd3bc45a8fe237c4b3329d07b0)) (.leaf 0x1c086ff9bf43284920)) (.fork
      (.leaf 0xfeb364cd6b) (.leaf 0x3c94dfa3780a75))) (.fork (.fork (.leaf 0x3b549df)
      (.leaf 0x7954df437b0b942e24a7029a09332014107)) (.fork (.leaf 0x175f4abd255) (.leaf
      (words [0x5b2cacb1f22fc7a3, 0x1136440cede3ae4b, 0xf1d3884a952a1497, 0xa61e187461c98704,
      0x20cf61f987]))))) (.fork (.fork (.fork (.leaf 0xa8720bc75d) (.leaf 0xb322ca0b1e)) (.fork
      (.leaf 0x12ab412cfd9) (.leaf 0x7e852954644eb72e88b3329849fe))) (.fork (.fork
      (.leaf 0x12a92e84b29) (.leaf 0x162c588924e3fd8bb72d1cb35)) (.fork (.leaf 0x1fa15db574f)
      (.leaf 0x187a4e3938844d8b8f2d6cb2b29d47d6))))))

/-- A part of `db6_8`. -/
def db6_8_151 : Bank ℕ :=
  .fork db6_8_149 db6_8_150

/-- A part of `db6_8`. -/
def db6_8_152 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ff07fa) (.leaf 0x13d54f34bb62ca4a75))
      (.leaf 0x21f5750dd41)) (.fork (.leaf 0x15152edcb3d) (.leaf
      (words [0x2729d4a5f29549f9, 0xdd835f8b522d40b, 0xed00c4028fdb378, 0x25ce12ab4a2504d4,
      0x797dd3761f975])))) (.fork (.fork (.leaf 0x11331f4c797)
      (.leaf 0x4f592aa4a58dfa29889ff27d47a6)) (.fork (.leaf 0x16254124ff9)
      (.leaf 0x464517f37b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f0d3bd)
      (.leaf 0x5848dfa2ca8a7427d09ea)) (.leaf 0x79c1e66378ca5c24c0804)) (.fork
      (.leaf 0x175337dcda5) (.leaf 0x53b1293490116b440cf0f3b78ed43b28bad2e3cb5a2d18b2929b49f5)))
      (.fork (.fork (.leaf 0x44649f5) (.leaf 0x2eb4b8f29ac9f527847a6)) (.fork (.leaf 0x1fa34af529f)
      (.leaf 0x116d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37bcded)
      (.leaf 0x29d09ff278479d)) (.leaf 0x113844b912444689ef)) (.fork (.leaf 0x12393174c53)
      (.leaf 0x37c0b9827fc9f527847a3))) (.fork (.fork (.leaf 0x498c905)
      (.leaf 0x162953fd4a5364ca75)) (.fork (.leaf 0x1d43463d15f) (.leaf
      (words [0x5f27d09f222fc797, 0x4b332c84a6b2988a, 0xc68ea33780cd92e6, 0x4a7929a4a54f263,
      0x12a]))))) (.fork (.fork (.fork (.fork (.leaf 0x124902dc09b) (.leaf
      (words [0xb81e987a41e7079a, 0xb1a22f88bc22b87, 0x1c0c6730a8b472c9, 0x53f58fcc3c84c753,
      0x3844df937b4134fe, 0x13db4f45]))) (.leaf 0x123e44488e5)) (.fork (.leaf 0x16393cbcecb)
      (.leaf 0x129d48e51033f58eb537acb982e587a7))) (.fork (.fork (.leaf 0x1e6929f4a5f)
      (.leaf 0x4a9d17b)) (.fork (.leaf 0x1e7754554ed)
      (.leaf 0x4f412a44598df62ed8ba32e64b1f29ac9eb22b87a0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c7cb1b) (.leaf 0x37e8bb629d0a61)) (.leaf 0x2cc8b282c78891)) (.fork
      (.leaf 0x6b84ba9) (.leaf
      (words [0x7526fc8191e8c75d, 0x8b322ca4b212c1ca, 0xa84cd92eacba82e9, 0x43b50eca3aecea23,
      0x17245a10003fd8f2, 0x3987e49791894619, 0x8315f9662])))) (.fork (.fork (.leaf 0x1f9d20b480f)
      (.leaf 0x4108f1637a8b92)) (.fork (.leaf 0x12bb463d103) (.leaf 0x129f4a48b2a29ac7a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x664198e) (.leaf 0xb982e3cb2a27a87a6))
      (.leaf 0xdd23298a4e24880eb)) (.fork (.leaf 0x12953c2ceaf) (.leaf 0x2ed4b292c80a7529b49eb)))
      (.fork (.fork (.leaf 0x13d729dca09) (.leaf 0x170f5294d93)) (.fork (.leaf 0x18874f5538f)
      (.leaf 0x4a549eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4165057) (.leaf
      (words [0x2129d0a6a28208b5, 0x4f0f37ecb5a2ca4b, 0xfe8ff63fc0fe53c8, 0x745d500a40110003,
      0x4f053993eb4f593c, 0xd574e5d216225871, 0x79]))) (.leaf 0x53f14f253a0c6b23807b4)) (.fork
      (.leaf 0x7e84ce3) (.leaf 0x128449e92662ca4a3f))) (.fork (.fork (.leaf 0x379ca61)
      (.leaf 0x1e5f7954933)) (.fork (.leaf 0x16294a9524b) (.leaf
      (words [0xc21ec07a01e700b7, 0xa6127d48bf221c7, 0xe8cb8f2d1cb2b29a, 0xd4a551743364bb72,
      0x3d74e393844de929, 0x20cd5889]))))) (.fork (.fork (.fork (.leaf 0x7e7c109)
      (.leaf 0x1be9661c7f3)) (.fork (.leaf 0x12373f74fd9) (.leaf 0x11913360ba22e3ca60))) (.fork
      (.fork (.leaf 0x12652d6cb29) (.leaf 0x13cc45ccdf02c7c9ff)) (.fork (.leaf 0x1e6d5d8573f)
      (.leaf 0x4f34bad2e78b982c7ca7427ac8ae))))))

/-- A part of `db6_8`. -/
def db6_8_153 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27849dd) (.leaf
      (words [0x1e2988a6027bc890, 0xb892cb8b242c80b, 0x7d4bb62ec0ba22e8, 0xb4010ffa3ac8ea83,
      0x3e84af118f45ed03, 0x18985db1]))) (.leaf 0xff03b107c3)) (.fork (.leaf 0x175f2e9cb4d)
      (.leaf 0x12ae337c9fa27c07b0))) (.fork (.fork (.leaf 0x14d31fc47b7) (.leaf 0x2ca49fe)) (.fork
      (.leaf 0x187f413500b) (.leaf 0x4644a09)))) (.fork (.fork (.fork (.fork (.leaf 0x58d5633)
      (.leaf 0x2e3ca7427a80c3)) (.leaf 0x12bc4aa129e4a2928049d9262496124e3f6009b)) (.fork
      (.leaf 0x11193b0cea3) (.leaf 0x150d4dd4c86))) (.fork (.fork (.leaf 0x127128fc9ff)
      (.leaf 0x12a6461517a414cdfa2e88b1f)) (.fork (.leaf 0x16274f5537d)
      (.leaf 0x13c24f012963ad8dfa37b0dea2ed8b3329a89eb1ec07a6))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c94f23) (.leaf
      (words [0xf023988bf1f587ba, 0xb2929d0a6a27d08, 0xa8cdec37a8b462cf, 0x43b28ec43afceb93,
      0x17c45c8fd63b78ed, 0x112b24a792924a41, 0x5d213c84ef138e4e, 0x6211752])))
      (.leaf 0x74a1bfc6b419a42e4c810)) (.fork (.leaf 0x170f320cc79)
      (.leaf 0x126244d8ede2eb4b992e3cb5b))) (.fork (.fork (.leaf 0x188125148ff)
      (.leaf 0x83092be4ae92ab48dd19245e90533f88fdc3f60fd63f48ba2)) (.fork (.leaf 0x1397499d237)
      (.leaf 0x4a992a14a54b29)))) (.fork (.fork (.fork (.fork (.leaf 0x58ac0b9) (.leaf 0xfd1))
      (.leaf 0x20c67e68ce1)) (.fork (.leaf 0x1f8b3c8cf19) (.leaf 0x464517537eccd82e64b1e))) (.fork
      (.fork (.leaf 0x11192cf4b21) (.leaf 0x4fa93c33ae0df7379cb3229808b51e987a0)) (.fork
      (.leaf 0x1f9758cd61d) (.leaf 0x11343208b5b2c7c8fe)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3174c5b) (.leaf
      (words [0xf127a07b81e74107, 0xcb2929d0a6829849, 0xb00ea037c4c782e8, 0xb3b78ed43b28ec43,
      0x60413503b3f94fd, 0x3962c58895014f5d, 0x82f9e75795587a5d])))
      (.leaf 0x4eb12804550dd0329091f)) (.fork (.leaf 0x20c32eacba3)
      (.leaf 0x1f897954b9f2e38b8c2514891))) (.fork (.fork (.leaf 0xf1924f48b1)
      (.leaf 0x12963798b8e28249f5)) (.fork (.leaf 0x170f44cd129) (.leaf 0x626989062308ff)))) (.fork
      (.fork (.fork (.fork (.leaf 0x83160c3) (.leaf 0x1f91))
      (.leaf 0x4e1912e4008ed631f8b521f247a4)) (.fork (.leaf 0x13d73c94eb7) (.leaf 0xdb0))) (.fork
      (.fork (.leaf 0x5cfca63) (.leaf
      (words [0x5e2820a0622b87aa, 0x8ba62e28b8829d8a, 0x1790533c84dfb337, 0x979553eb4f510644,
      0x87d5f8]))) (.fork (.leaf 0x20c54f7d3d5)
      (.leaf 0x61f97525d397485d1173e496112c4000b5a2cf0b3529d48f8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4965257) (.leaf 0x5db97685d7951654413eb4e4537c419105e3f94a0924107aa))
      (.leaf 0xce23360c29)) (.fork (.leaf 0x127b374cd7f) (.leaf 0x37e8df02cd4b2929b0a6027d49e1)))
      (.fork (.fork (.leaf 0xfcb27bc9e5) (.leaf 0x4f353c84f04f2637c0a6122d07b0)) (.fork
      (.leaf 0x18874aa5263) (.leaf 0x14f653b94ec45f503b3c3cec02eb4b8f2cf4b2b23907b8)))) (.fork
      (.fork (.fork (.leaf 0x3a9c7a1) (.leaf 0x450914044f913a)) (.fork (.leaf 0x13cb4124fe3)
      (.leaf 0x4644ba2))) (.fork (.fork (.leaf 0x4e8cb33)
      (.leaf 0x1d424f953b84ed93ae4eb128a4578f373adcde732b8bb5256490c224c7ab)) (.fork
      (.leaf 0x1f896215875) (.leaf 0x129c4a447a2))))))

/-- A part of `db6_8`. -/
def db6_8_154 : Bank ℕ :=
  .fork db6_8_152 db6_8_153

/-- A part of `db6_8`. -/
def db6_8_155 : Bank ℕ :=
  .fork db6_8_151 db6_8_154

/-- A part of `db6_8`. -/
def db6_8_156 : Bank ℕ :=
  .fork db6_8_148 db6_8_155

/-- A part of `db6_8`. -/
def db6_8_157 : Bank ℕ :=
  .fork db6_8_141 db6_8_156

/-- A part of `db6_8`. -/
def db6_8_158 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de)
      (.leaf 0x12a137c0bb62cccb2a2ca0a7527d079c)) (.leaf 0x1f99622d875)) (.fork
      (.leaf 0x13bd2e24b2f) (.leaf 0x13c345f8de02cccb28))) (.fork (.fork (.leaf 0x3b147bf)
      (.leaf 0x4f813de4f713da)) (.fork (.leaf 0x13d5412cfe5) (.leaf 0x1e75464516e45a0de629d48bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x4a5d291) (.leaf
      (words [0xba1ea87a71e887a0, 0xa6128088e622fc7, 0xd40b3c2cccb2129d, 0x43afceaf3a8cc862,
      0x5e3f94ede3b28ec, 0x1924345f11724191, 0x4e2d3844df937a49, 0x1654495104e4138e,
      0x20cf625188061e95]))) (.leaf 0x118c4608d7327b8796)) (.fork (.leaf 0x13bf378cd89) (.leaf
      (words [0x462cd4a7527fc9f5, 0x4cd231a0ba32e64b, 0x15d00a4010fec3f9, 0xc53993e04e211674,
      0xc379b575358e14e, 0x2])))) (.fork (.fork (.leaf 0x3fb49e9) (.leaf 0x461917d45d0b1f)) (.fork
      (.leaf 0x19ad4a95269) (.leaf 0x4f412953360b5a2d409ea1e980b7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3220c863210c82) (.leaf 0x174e5d10ed42eacb512c847a6))
      (.leaf 0x13c84a7117037b093b)) (.fork (.leaf 0xd7f314cc2b)
      (.leaf 0x12a14a54c5d3120b291e8c797))) (.fork (.fork (.leaf 0x3f748bb) (.leaf 0x3040b7))
      (.fork (.leaf 0x175145d512f) (.leaf 0x61e4ded)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b1c0b7) (.leaf 0x4f413cc4f0917d4598f213c74f0f37c07a7))
      (.leaf 0x499100c3b80c882d707d51eb879a)) (.fork (.leaf 0x14a53b24ebf)
      (.leaf 0x129f37e8df12e888b5))) (.fork (.fork (.leaf 0x5d4ca77)
      (.leaf 0x414cdf02eb4b992caca6c29849f5)) (.fork (.leaf 0x15e352dd4a3) (.leaf
      (words [0x3529d49eb1f307b1, 0x8df02e8cb992cf0b, 0x5d112c4499122411, 0x4e11258494924e4,
      0x61c584950c4f553d, 0x5df895d217445cf9, 0x830dfa07e]))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27f49f9) (.leaf 0x1e554a7cf1a3c58f143c48dfb2e64b332ca09fe22fc79d))
      (.leaf 0x100c3b80c882d707d3)) (.fork (.leaf 0x612cb5b) (.leaf 0x13c84640de02c7c9e1))) (.fork
      (.fork (.leaf 0x161d20447bf) (.leaf 0x188061f8a75)) (.fork (.leaf 0x1d2140ed02d)
      (.leaf 0x129545a8fe23f70f1c3c68f133ad8de62e388ae1eb07aa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x590d641) (.leaf 0xba329d0a09)) (.leaf 0x19c466c19a6612171c57c139849b1014)) (.fork
      (.leaf 0x11673c3cea1)
      (.leaf 0x1237440cfde3f30eb23a80b202c78b1c27187d61f307c21ee07b11e90799))) (.fork (.fork
      (.leaf 0x129f29ac9fd)
      (.leaf 0x4f412ab45ed17345a103c3f88fd83c98f103c28ea437b0b8f29dca611ea87a3)) (.fork
      (.leaf 0x170f4e2d381) (.leaf 0xfd43aa0d733140b242c709f01e9c798))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3f44fcd) (.leaf 0x4af116940f4df12ca4a6122fc79c))
      (.leaf 0x29d0a6a29809c9)) (.fork (.leaf 0x5d24c7f)
      (.leaf 0x83093d04a8129637c0de62eb4b992e3cb3429d0a6128249e1))) (.fork (.fork
      (.leaf 0x1e5524f4933)
      (.leaf 0x8309f967e413bc4a5918545f4dfa37dcdec3380cd22edcb282c7c9fe27f07a6)) (.fork
      (.leaf 0x13e14ab5237) (.leaf 0x12952cd0b29)))) (.fork (.fork (.fork (.fork
      (.leaf 0x174b041c0c1) (.leaf 0x13d0)) (.leaf 0x66d0dbd)) (.fork (.leaf 0x20c93cd4f21)
      (.leaf 0x8331e6d4f092b04ab92924a4117e45e917537c0bad2e8cb2928249ff1ec07a6))) (.fork (.fork
      (.leaf 0x4504b1f) (.leaf
      (words [0x7022d47a0042409b, 0x8b9c2e4cb8e2c7ca, 0x7a8de6338ccd62e7, 0x13ae0df837d0dec3,
      0x2a6414104a3f8cf2, 0xb13e04f593c84f0d, 0x7021adc621175858, 0x1fa07e69d34]))) (.fork
      (.leaf 0x1fa358fd61d) (.leaf 0x379cbb62cc8a7529b09eb))))))

/-- A part of `db6_8`. -/
def db6_8_159 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224c891)
      (.leaf 0x4f30de62e8cb8f2c80a6327d47b0)) (.leaf 0x22e88b02248751)) (.fork
      (.leaf 0x16132e3cb45) (.leaf 0x797d87f5d1150053d9295413503b3fe8de42ed4ba32d40b35297c9e9)))
      (.fork (.fork (.leaf 0x118f20bc799) (.leaf 0x4a9929c4a487a2)) (.fork (.leaf 0x16414184ff1)
      (.leaf 0x4aa519137b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x4f553d1)
      (.leaf 0x137049111183cb4ec23b007bb)) (.leaf 0x7e79f9437b4a6824f0810)) (.fork
      (.leaf 0x624cdb1) (.leaf 0x187158614ec4f20f0f3b28df131e8c782ca4a7529b49f52780799))) (.fork
      (.fork (.leaf 0x113b28e49f5)
      (.leaf 0x150a54114fe53cd4ea491111841650433fb8fec3adcc6a31a0bad1eec7b6)) (.fork
      (.leaf 0x20c54ad52ab) (.leaf 0x7e693c04a5903e3f64dfb37c0dea3360b3327ac8be1e98796))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a8cea1) (.leaf 0x4a58dfb2edcb3329b0a6227f87a6))
      (.leaf 0x619173858314e03760a55)) (.fork (.leaf 0x13b332acc5b)
      (.leaf 0x17585d392584000bb72d44b35))) (.fork (.fork (.leaf 0x4ab4951) (.leaf 0x12452cf47a6))
      (.fork (.leaf 0x1e6b461d169) (.leaf 0x4a54de03360ba32e64b33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x127b03ac099) (.leaf 0x16224de8df12e607a6)) (.leaf 0x4ae918e337895b)) (.fork
      (.leaf 0x174f3c6ced5) (.leaf 0x13bd4a4d19145a4ce3))) (.fork (.fork (.leaf 0xc512c94af3)
      (.leaf
      (words [0x6322d47a21e60107, 0x4b8e2ca8b282c7ca, 0x7b8de63378cdc2eb, 0xc3f8cf193ae0df83,
      0x2a64a7929b411103, 0xd13eb4ef12b04aa9, 0x83320c27e81f9a79]))) (.fork (.leaf 0x1fa154554f7)
      (.leaf 0x17494a7d258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc4b2f)
      (.leaf 0x20cd7975759418505140ecffa3f78fd43f28cdf29848bf)) (.leaf 0x3ac0ea63a708b3)) (.fork
      (.leaf 0x6fe4b99) (.leaf 0xfde3f50fca3ac8ea830a8af322f08b5))) (.fork (.fork
      (.leaf 0xa7b253c887) (.leaf 0x13cb3c6cf1822d47b1)) (.fork (.leaf 0x14eb459d117)
      (.leaf 0x129537a8de02ca0a6a1e88107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ae86b99ae46b89ae0) (.leaf 0x4fa0b982e3c9ea)) (.leaf 0x3360bac)) (.fork
      (.leaf 0x129f3c54eaf) (.leaf 0x58891223fd8eb92ed4bad2e8cb8f2d1cb2b))) (.fork (.fork
      (.leaf 0x53b4a61) (.leaf 0x15db52bcda7)) (.fork (.leaf 0x1abd4ecd39d)
      (.leaf 0x175f23d87ca))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x44b512b)
      (.leaf 0x188661f90063c84c892d6c7d6)) (.leaf 0x5d497485cf8c7d)) (.fork (.leaf 0xea935f4d5f)
      (.leaf 0xfd63f30eb73aa8ea83a80afd2bd48af))) (.fork (.fork (.leaf 0xeaf27fc9e1) (.leaf
      (words [0xba22e082f1ec07aa, 0xa0627a89e124c48, 0xca0a6b2988a60282, 0x62e88ba02e24b2a2,
      0xf383c64f133780bb, 0x95252449903b3f7c, 0x61d161953c92bb4a, 0x20c979dde55]))) (.fork
      (.leaf 0x16434afd251) (.leaf 0x12953218ba32d409f527a80b7)))) (.fork (.fork (.fork
      (.leaf 0x95920b4751) (.leaf 0x1fa40df)) (.fork (.leaf 0x1271407cfdb) (.leaf 0x11913360ba3)))
      (.fork (.fork (.leaf 0x49ecb25) (.leaf 0x4f0cdfb3798de0)) (.fork (.leaf 0x1f895d65749)
      (.leaf 0x13e14a0127649b0eac338ca6b27fc9ee))))))

/-- A part of `db6_8`. -/
def db6_8_160 : Bank ℕ :=
  .fork db6_8_158 db6_8_159

/-- A part of `db6_8`. -/
def db6_8_161 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f047bf) (.leaf 0xde72ed8a75))
      (.leaf 0x1be96645987)) (.fork (.leaf 0x14e72e3cb39) (.leaf
      (words [0x1f29d4a6d27a49e1, 0x8bb02e8cb892cacb, 0xc64df737d0cdc30a, 0x666e93c14134f233,
      0xe7479c9e557049ae, 0x1])))) (.fork (.fork (.leaf 0x3fec7cb) (.leaf 0x3624d75311cb31)) (.fork
      (.leaf 0x15094164feb) (.leaf 0x119145c116e4114dec27d4797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13724dc136e4db136a) (.leaf 0xb2a29d0a08)) (.leaf 0x176a5d80da723d87ca)) (.fork
      (.leaf 0x161d37acd9d) (.leaf 0x1d206fd1ac84a5103c3ab0dea2ed8b2929847ac))) (.fork (.fork
      (.leaf 0x103929749e5) (.leaf 0x4f0129445a103c3c40a61)) (.fork (.leaf 0x1e774afd297) (.leaf
      (words [0x611f387b01e980b7, 0x8ec43b00eba3a94a, 0xdf9193459cf0f3b2, 0xc5cf93e54e193844,
      0x176])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3698da4) (.leaf 0x2ca4a74282079d))
      (.leaf 0xb5a2d40b462cf09bd)) (.fork (.leaf 0xff331bcc3d) (.leaf 0x4a54b292c7c7a3))) (.fork
      (.fork (.leaf 0x450490f) (.leaf 0xba72218750)) (.fork (.leaf 0x18914625139)
      (.leaf 0x4a54de02e60b28298c7a2)))) (.fork (.fork (.fork (.fork (.leaf 0x447c0b7)
      (.leaf 0x187a4134f212d6cb2b)) (.leaf 0x3c10dd832b07fb)) (.fork (.leaf 0x15db3b44ec5)
      (.leaf 0x13c74aa116e414103e3ad8de62cd0b2829d49fa22c079d))) (.fork (.fork
      (.leaf 0x19a129b4a39) (.leaf 0x12a54a752973ab0ea63798bad2e88b8e2ca0a6022d47b0)) (.fork
      (.leaf 0x1e5553e54e7)
      (.leaf 0x1e5561e987461c12a54a85262498125c45c4ba32d6cb352c7ca751f58797)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x29aca67) (.leaf 0x1e5553dd4ee53b1173459d112))
      (.leaf 0x10583cb0cd42ea0823)) (.fork (.leaf 0x665cb8b) (.leaf 0x123f28249f5))) (.fork (.fork
      (.leaf 0x1ab11fc47e7) (.leaf 0x7e55f8979c9e68797de55378ca5e208c751)) (.fork
      (.leaf 0x20cd417d053) (.leaf 0x13c045e4eb63360b9f2e60b3329d8a7427f893b22447a1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x61bd86d) (.leaf 0xb9828209ea)) (.leaf 0xb3428207b0)) (.fork
      (.leaf 0x12393ad4eab) (.leaf
      (words [0xda22e88b41ec07a0, 0x8b282c68a7029789, 0xe54b8a2e20b2e2ca, 0x43348bb22ec0bac2,
      0xea83a80df73788cd, 0x94fd63cd0eb73aa8, 0x4ae12b44ac92ac4a, 0x20c87e253e5])))) (.fork (.fork
      (.leaf 0x13a3290ca09) (.leaf 0x4f3529f45ed04837d8b992e20b1f2998a0822d4890)) (.fork
      (.leaf 0x17694fad37f) (.leaf 0x12952e8c9eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x103440c903040b902c) (.leaf 0x4ac929e3f60f272edcb29)) (.leaf 0x12a44a6929031447a0))
      (.fork (.leaf 0x74accb1) (.leaf 0x2ccca08))) (.fork (.fork (.leaf 0xc33276c9c7) (.leaf
      (words [0x3320147c01e9079a, 0xcb992caca6729849, 0x11cede37c0c862ed, 0xd4efd38e4e1137e4,
      0x64258916124f453c, 0x698845d617525d0d, 0x833dfa17e25e5f62]))) (.fork (.leaf 0x15134aed243)
      (.leaf 0x1fa07e592953f88dec3370bad2e8cb8f2cccb2129d879c)))) (.fork (.fork (.fork
      (.leaf 0x6bac0df) (.leaf 0x10264071012)) (.fork (.leaf 0x117b412cfcf)
      (.leaf 0x1294464516f3360b8f29807a6))) (.fork (.fork (.leaf 0x11852ea4b1d)
      (.leaf 0x7e813ca4f0d19045f0de62cd4a7422fc79c)) (.fork (.leaf 0x187f5d4d70f)
      (.leaf 0xdc23258a3e24480e1))))))

/-- A part of `db6_8`. -/
def db6_8_162 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464917) (.leaf
      (words [0xb52d1c9ef23d88f4, 0xcfee3f30f382ed8b, 0xafd2bc4939123414, 0x454495104df937a4,
      0x88461f962c588951, 0x8325]))) (.leaf 0x3f90eb82cd07ab)) (.fork (.leaf 0x5cf4b51)
      (.leaf 0x4ef5291))) (.fork (.fork (.leaf 0x137d1f147b1) (.leaf 0x20ce8310dfa37e0a76)) (.fork
      (.leaf 0x176b4184ffb) (.leaf 0x4644df037b0de6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x544d511) (.leaf 0x2e3cb3d29d09ea)) (.leaf 0x188e61e98706171852612126244d8ede))
      (.fork (.leaf 0x831cdf5) (.leaf 0x12374404c2b))) (.fork (.fork (.leaf 0x48fc9ff)
      (.leaf 0x4f812a745f9178414cfe23f70dfa2edca7722e88b8)) (.fork (.leaf 0x15154fad371)
      (.leaf 0x79dd76b5398a61))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bf4efb)
      (.leaf 0xa7729d079d)) (.leaf 0x92c24889182438893)) (.fork (.leaf 0x584cc75)
      (.leaf 0x4f80fce3370b992ca0b2028207b0))) (.fork (.fork (.leaf 0x14fd25148e1)
      (.leaf 0x45f4ea22e64b1f29849f5)) (.fork (.leaf 0x1f9b4645175)
      (.leaf 0x6ff9bfa6fe129d4a0928049f1175454114e440ca4d27fc9f5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x532c0df) (.leaf 0xea3)) (.leaf 0x411103a30fc8ba)) (.fork (.leaf 0x18953cd4edb)
      (.leaf
      (words [0xb01e987a41e88099, 0xccd82c78a0927fc7, 0x62117e45d516a37a, 0x74af12b04a712924,
      0x1f9])))) (.fork (.fork (.leaf 0xebb2cecb07)
      (.leaf 0x13d64f1917e45e917045b8f1637d0de62cd0b3222d47a61e8809b)) (.fork (.leaf 0x1e5f589d619)
      (.leaf 0x4f40dfa37b0dea2ed8b1f29849eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e8cb9f) (.leaf 0x1e7561e976e5cf94f0539938e4988ede3364c863198c642d40b212984902))
      (.leaf 0x1386496912e31f88f5)) (.fork (.leaf 0x1e692ea4b8b)
      (.leaf 0x16224de924e3fd8bb72e8cb47))) (.fork (.fork (.leaf 0x3a8c8b5)
      (.leaf 0x1636588961858115fa57c124e4488eca)) (.fork (.leaf 0x161b45ad125)
      (.leaf 0x10063b68c822d587d51f307c21ee07ae1e9079a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x79dde75) (.leaf 0xfed)) (.leaf 0x3f40ea42c807d61f307c21ee0799)) (.fork
      (.leaf 0x13c13c4ceb7) (.leaf 0x1f965d3962253d93de4f593c04a8529e2e64b342ccca63))) (.fork
      (.fork (.leaf 0x589ca73) (.leaf
      (words [0xe622c08ae1e8009b, 0xc2a2c90a0227b89, 0xf30f383ad8ea9335, 0x548dd0484118fd63,
      0x13eb4ae52a]))) (.fork (.leaf 0x1f894f553c5) (.leaf
      (words [0xb01eb47a01e70798, 0xc9fe27d49eb22b87, 0xe64b202c70a6c29a, 0xa37c0de02ed8ba32,
      0xeac3aa8ea63a94df, 0x28fe33f58fcc3c3c, 0x4f092ae4a9516a41, 0x5d795573e53993e4,
      0x20c37e25e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x461d185)
      (.leaf 0x79d5e6d62114e64e4138e4994ede3abccd93218b5b2c84a6122fc7d6)) (.leaf 0x8311f9879b0cd5))
      (.fork (.leaf 0x11213674d75) (.leaf 0x11714598de73360ba32cc8b292c849f5))) (.fork (.fork
      (.leaf 0xefd29349e1) (.leaf 0x1e5553dd29f4a4d24048f8a61)) (.fork (.leaf 0x18714a55265) (.leaf
      (words [0x332cac7b01e700b7, 0x8bb72e64b8f2d1cb, 0x48911c37c0ce2321, 0xa58613d64f412954,
      0x5d4974858b161]))))) (.fork (.fork (.fork (.leaf 0x2d1c7c3)
      (.leaf 0x1d4874d1d2a4a28a5728249eb)) (.fork (.leaf 0x12bf419cfdb)
      (.leaf 0x4a5128049d926c4644a6b29849ff))) (.fork (.fork (.leaf 0x12bd2edcb29)
      (.leaf 0x1f974f8129645c116e459cdf03360bad2e8cb2b22d47a6)) (.fork (.leaf 0x20cd5da5753)
      (.leaf 0x61d161c5848c682d6ca751ec07a6))))))

/-- A part of `db6_8`. -/
def db6_8_163 : Bank ℕ :=
  .fork db6_8_161 db6_8_162

/-- A part of `db6_8`. -/
def db6_8_164 : Bank ℕ :=
  .fork db6_8_160 db6_8_163

/-- A part of `db6_8`. -/
def db6_8_165 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e947a1)
      (.leaf 0x7e70de72ed8b322c80a75)) (.leaf 0x20c5622d87f)) (.fork (.leaf 0x13d72e8cb35)
      (.leaf 0x12ba4644b1f))) (.fork (.fork (.leaf 0x3f4c7a7) (.leaf 0x7501d3e74f1d3a)) (.fork
      (.leaf 0x14b7401cfe9) (.leaf 0x464517337ac9f5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4aad2a7) (.leaf 0x12a62e64a7429849e1)) (.leaf 0x13e64f70d8928107ac)) (.fork
      (.leaf 0x14f137b4d91) (.leaf 0x129537e8de62ca49f5))) (.fork (.fork (.leaf 0x40149e7)
      (.leaf 0x173e53991672d68b502c7ca61)) (.fork (.leaf 0x1e5d4a95291) (.leaf
      (words [0x3329c0a5e22e88b4, 0xdea3788bb72e28b, 0xf94fe23c60f0f37b, 0xb4f5929a419105e3,
      0x20cd4fad3d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x337ccdd)
      (.leaf 0x12bc3f60df637d0b992e3cb352ca47b0)) (.leaf 0x13e04ad11883360951)) (.fork
      (.leaf 0xebb319cc33) (.leaf
      (words [0xe41f587cc1f08107, 0x49c924088f823b88, 0x34cc2829d4a69278, 0x34498f1d3c3cdee3,
      0x4ec539918545e517, 0xc175c5d1161853d9, 0x830df977e2de6d61])))) (.fork (.fork
      (.leaf 0x104324ec8b9) (.leaf 0xec51f107c2)) (.fork (.leaf 0x187145a5137) (.leaf 0x3b74c85))))
      (.fork (.fork (.fork (.fork (.leaf 0x3fc40b7) (.leaf 0xb982ccc9f4))
      (.leaf 0x79c1e6637e0dee379cdda3740dc636f0a5c24c0804)) (.fork (.leaf 0x14f93c6cec1)
      (.leaf 0x3f90fd03ab0a0922f88bc1e987a4))) (.fork (.fork (.leaf 0x61cca61)
      (.leaf 0x4f852a64a7d05337ecb1f)) (.fork (.leaf 0x174d53d54af)
      (.leaf 0x1e6d5d397485d1173e58e161753b14e64e1137e44b11264000ba32d44b2b)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x292ca49) (.leaf 0x4f5d17445b90533c60dec37a8b1d29dc109))
      (.leaf 0x10383c30de02e20807)) (.fork (.leaf 0x187b2e64b5b)
      (.leaf 0x83220be79c9e6837e0dee37b0de73768dd03718dbc2e70b9429c0a682978107))) (.fork (.fork
      (.leaf 0x174d20447cb) (.leaf 0x1f947e49f90461d173)) (.fork (.leaf 0x1f97416d049)
      (.leaf 0x18704988ede37c0bad2d6cb21)))) (.fork (.fork (.fork (.fork (.leaf 0x5d65757)
      (.leaf 0x1885)) (.leaf 0x2bf0af226f0890)) (.fork (.leaf 0x11753c74ea5)
      (.leaf 0x13d74efceb637e8ba227807aa))) (.fork (.fork (.leaf 0x4dd4a09)
      (.leaf 0x1d3e748128a4578a6d295c9df)) (.fork (.leaf 0x17494f2d387)
      (.leaf 0x87d5f947975e554f952a537d0df13144bb62ed0b9c2c98b1f29a0a0227987a2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3fbcfeb)
      (.leaf 0x79d57605d7973f58115fa57c14e649391223b28cd92d20a6123c07c4))
      (.leaf 0xf263c70f1230cc8b4)) (.fork (.leaf 0x61ecc87) (.leaf 0x1be740487fb))) (.fork (.fork
      (.leaf 0xaf527249bf) (.leaf 0x622d3db4e39388415d00a4010fe5)) (.fork (.leaf 0x14f14a7d243)
      (.leaf 0x12392ca47a2)))) (.fork (.fork (.fork (.leaf 0x1897) (.leaf 0x83320c237d4ba2)) (.fork
      (.leaf 0x116940fcfcf) (.leaf 0x20c27e253d64f293c84f111913f88cd82e64b8f2c80a7427d09e1)))
      (.fork (.fork (.leaf 0x11672e2cb1d) (.leaf 0x4f213c337d8de63784b8e2cd48b51e80798)) (.fork
      (.leaf 0x20cf58f5627) (.leaf 0x187f5d113e14f45258461504d3f94bad2d18b3c2c7ca7527ac7b1))))))

/-- A part of `db6_8`. -/
def db6_8_166 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b48eb) (.leaf 0x4f90bb627d079c))
      (.leaf 0x3f38ea22c78799)) (.fork (.leaf 0x16372eb4b47) (.leaf 0x1f9d7e25e5f3370bb024ec82c)))
      (.fork (.fork (.leaf 0x129120147a1) (.leaf 0x20ce8310dda3740dc636f0a75)) (.fork
      (.leaf 0x174f411d001) (.leaf 0x119145d116e37b0797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52e14b6) (.leaf 0x2ca8a74)) (.leaf 0x832a0c037eca72251881a)) (.fork
      (.leaf 0x7994de7) (.leaf 0x366c0b9))) (.fork (.fork (.leaf 0x117329ac9f3)
      (.leaf 0x20c98301f9e7e51f8b3c98f243c64df737acba22e80b8929a08b4)) (.fork (.leaf 0x14ed4f05373)
      (.leaf 0x79dd63f5398a61))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xec23b00ebe3af0eba)
      (.leaf 0x5cf94eb45a513944b9126445cf133b30ec23a949e11f3879d)) (.leaf 0x620975658a94fe37d8a73))
      (.fork (.leaf 0x53dcc69) (.leaf 0x61e974e58894f64f2929e45c90463c68ded29b0109))) (.fork (.fork
      (.leaf 0x4e9c923) (.leaf 0x13d737ecce228207b0)) (.fork (.leaf 0x1f99461516d)
      (.leaf 0x1fa074a9bfe6b493ca4a78a6b27ac107)))) (.fork (.fork (.fork (.fork (.leaf 0x4e0c0c3)
      (.leaf 0xdf1)) (.leaf 0x5da963e5448a87)) (.fork (.leaf 0x18713c44edf)
      (.leaf 0x7e5d19145d4deb336079c))) (.fork (.fork (.leaf 0xd892cc4aff) (.leaf 0x21f52224752))
      (.fork (.leaf 0x187558755e3) (.leaf 0x13d64f30de62c7ca0827ac7b0)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d70b5a2d60b56) (.leaf
      (words [0x7c31e0b9329b40c3, 0x4ffa3f94fd137a8c, 0xe213844df9258418, 0x24fad3d74f1d38e4,
      0x75258f161e54414f, 0x795589b5d61]))) (.leaf 0x4db12404450d9031908e3)) (.fork
      (.leaf 0x7494b99) (.leaf
      (words [0xe01ec47a3041c0b7, 0x4b2929d4a69280c9, 0xa94df02e8cb992cd, 0x24118f1c3c40f0a3,
      0x167448911c446111, 0x292b54a9529e4615, 0x53993eb4f753d54f, 0x39586161254314ec,
      0xdfa37e5df8b79b56, 0x830])))) (.fork (.fork (.leaf 0x31a48e7) (.leaf 0x4620bb727d079c))
      (.fork (.leaf 0x15094615117) (.leaf 0x37b0de72e888b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x74b5d2b) (.leaf 0x2e60b2a27d09ea)) (.leaf 0x7d81f107b01e980c2)) (.fork
      (.leaf 0x13733b0ceb9) (.leaf 0x1e754fad2a64a7917837eccd92ca0a6b298c7a6))) (.fork (.fork
      (.leaf 0x57eca43) (.leaf
      (words [0x911e987a41d4c099, 0x8aff2bd4a0527708, 0xd1cb2f2cacb1f2c4, 0x92edcbab2e64b8b2,
      0xdfb37b4cdf3364c2, 0x210463c4ced43ae8, 0x4a5d252416905341, 0x904e1937a4ad52b2,
      0x962458896124f553, 0x22987c61e97445cf, 0x830188e6]))) (.fork (.leaf 0x1d4b4fad3b9) (.leaf
      (words [0xa32e64b3c29ac109, 0x92a849390503fd8b, 0x8b161c53c13d44de, 0x37e5df89622d6345,
      0x21f78331fa])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x117445c917045b916c) (.leaf
      (words [0xfb22e88b81ea8797, 0xda42cccb1c28088, 0xf48fd03f38ece3a8, 0x6414cfe23f60fd63,
      0x25b48dd17144e113, 0x1d3804aa12a64a6d, 0x5d1170f4fa13bc4e, 0x1758])))
      (.leaf 0x1adc6b49ac8325c916)) (.fork (.leaf 0xfcb35ccd69)
      (.leaf 0x588924e4488ff63ae4bb52eb4ba32e3cb47))) (.fork (.fork (.leaf 0x3b149e1)
      (.leaf 0x44d100a3218b1f22d07d31e90797)) (.fork (.leaf 0x174f4a7d25b)
      (.leaf 0x3a90b2827a879d)))) (.fork (.fork (.fork (.leaf 0xa73206c75d) (.leaf 0xdf437a8de0))
      (.fork (.leaf 0x12a14124fdb) (.leaf 0x13d74a551912e88b29))) (.fork (.fork
      (.leaf 0x129f2e5cb29) (.leaf 0x20c24f0d2a64a5929245b8f24379cce22e8cb982cc89f522d479c)) (.fork
      (.leaf 0x1fa15dbd749) (.leaf 0x187461c18564e391362e64b5b2caca7524087d6))))))

/-- A part of `db6_8`. -/
def db6_8_167 : Bank ℕ :=
  .fork db6_8_165 db6_8_166

/-- A part of `db6_8`. -/
def db6_8_168 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f787dc)
      (.leaf 0x6fd12804550bb629b4a4d)) (.leaf 0x1f9d750dd2b)) (.fork (.leaf 0x150d2eb4b3f)
      (.leaf 0x1e5524f4811))) (.fork (.fork (.leaf 0x11291f24797)
      (.leaf 0x1ada6b41ac63268c9824507e8)) (.fork (.leaf 0x1623411cff7)
      (.leaf 0x4aa519145fcdec2caca0927d47a71e80109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13b84ed93b44ec93b0) (.leaf 0x5848ec337e8b2a29d09f427a80b7))
      (.leaf 0x79c1e663784a5c24c0804)) (.fork (.leaf 0x174937b4da5)
      (.leaf 0x3ab0df12ca4a7429a89f527ac7ac))) (.fork (.fork (.leaf 0x110d28149f1)
      (.leaf 0x173e459cffa2d68b1f29849e91f107b002dc09a)) (.fork (.leaf 0x1f9d4ae529b)
      (.leaf 0x4f3129537c09ea))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c0dee37b0dea)
      (.leaf
      (words [0x7429aca0927fc7b8, 0xeca2e3cb5a2c84a, 0x3b14e645a0f103b5, 0x25cf962c58995005,
      0x7e85e755d6175]))) (.leaf 0x100c4008ff83fb89e7)) (.fork (.leaf 0x11853354c49)
      (.leaf 0x4a851732e609ff))) (.fork (.fork (.leaf 0x494c8fb) (.leaf 0xa67206c750)) (.fork
      (.leaf 0x1d1f459d15d) (.leaf 0x117c45c916844d912c44891182e64b8f2ca0b1f1ec07a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x48e409b) (.leaf 0x174e4e1137a37c4b982d687a6))
      (.leaf 0xfdc3f488bd)) (.fork (.leaf 0x16333cb4ec5) (.leaf
      (words [0xb01ea87a21e80798, 0x8b1c28209f522d47, 0x7c0de22e60b962cb, 0x24118fe33f6ceb33,
      0x29045fd173459d05, 0x4f213c24a49])))) (.fork (.fork (.leaf 0x1d3d29f4a55) (.leaf
      (words [0x2829809eb1ec07a0, 0x8de62eb4b8e2ca8b, 0x5a91663c58eb63a8, 0x84a912924a4117a4,
      0x13c84aa92a]))) (.fork (.leaf 0x1e77544d4e7) (.leaf 0x79553d04a94df02ed8ba32cc89eb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bfcafd)
      (.leaf 0x187a5d3962253d8df637d0bb62e64b2929847b0)) (.leaf 0xa0427e89f02720889)) (.fork
      (.leaf 0x6b4cb99) (.leaf 0x1f99541150254014f746251124134fec3f3cf2d3c8cf173b08ec03a84e97)))
      (.fork (.fork (.leaf 0x1e7320bc807) (.leaf 0x4af12a84a7928a4a0127649892584938fd8)) (.fork
      (.leaf 0x12a145b5103) (.leaf 0x13844000dfa2edcb992d44b2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x626d895) (.leaf 0x622974e4f6d25844b10073fc0fe53b50b8f2d44a091f607b01e7409a))
      (.leaf 0x3708c9628f89121f980e1)) (.fork (.leaf 0x12953c44ead) (.leaf 0x4184bb322b8893)))
      (.fork (.fork (.leaf 0x13d129c4a03) (.leaf
      (words [0xbf3aace9735a4d61, 0xcfec3f94fd93c8ce, 0xefd297490123e414, 0x53b14e64f553c74,
      0xf8979554f853d94f, 0x1]))) (.fork (.leaf 0x18814f4538b)
      (.leaf 0x54014ee53b1370459d1123c3cec03a94bb72e3cb3d2c247a6))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1052414104e413104a) (.leaf 0x174e4e1d25a49610003f94eb92edcb511eb879a))
      (.leaf 0x53f94f453a8c6723887b6)) (.fork (.leaf 0x7e5ccd9)
      (.leaf 0x4e6126c4500dbc28e8a3628d090b))) (.fork (.fork (.leaf 0x376ca57)
      (.leaf 0x7e813d64f092a64a9129a4118a6b1e9c79c)) (.fork (.leaf 0x161d4a7d251)
      (.leaf 0x5899622587137a459ceca37e8b8f2d68b502cf0b2b2c7ca6127d48ee)))) (.fork (.fork (.fork
      (.leaf 0x7e2c109) (.leaf 0x3c70a77298c8b4)) (.fork (.leaf 0x1191417cfd1)
      (.leaf 0x83220c474d1c086b7119137b0cd82e78b9c2e3cb202c78a75))) (.fork (.fork
      (.leaf 0x125b2d44b29) (.leaf 0x13c33798de027d07a3)) (.fork (.leaf 0x1e5d5d6573f)
      (.leaf 0x2eb4b322ca4a7427d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_169 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27749db)
      (.leaf 0x20c97e25e553c98f242e50b8e2e30b8a22fc891)) (.leaf 0x3fc8ec63668c6e2d087c1)) (.fork
      (.leaf 0x17572e7cb4f) (.leaf 0x45d0df63798b8e2c7c9ea))) (.fork (.fork (.leaf 0x14a51f047b7)
      (.leaf 0x189a624188c36c48ff)) (.fork (.leaf 0x1875410d00d) (.leaf 0x119128249fa)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5895623) (.leaf 0xc862e3cb5b29d09ea))
      (.leaf 0xdfa37c0ddc3748dc8)) (.fork (.leaf 0x11033a9cea3) (.leaf 0x54353753fb0c87))) (.fork
      (.fork (.leaf 0x126728e49fb) (.leaf 0x12ae4644cde27e09ee)) (.fork (.leaf 0x16274f55379)
      (.leaf 0x12954598eb62e38b3327ac79c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf263c90f223c80f1e) (.leaf 0x62113c84f193bc4e2d13937b0dea2e3ca7427d07aa))
      (.leaf 0x4ed13aa4e813962cd47ac)) (.fork (.leaf 0x163f337cc71)
      (.leaf 0x83092b445f8df52e88a7428247a6))) (.fork (.fork (.leaf 0x176125448f7)
      (.leaf 0x1e6c3790bb72988a61)) (.fork (.leaf 0x21f7463d185) (.leaf 0x4a54b342ca4107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x161f041c0b7) (.leaf 0x117f)) (.leaf 0x20be7e48cd32538822))
      (.fork (.leaf 0x1e773cecf13) (.leaf 0x11913798cd82e64b352c7ca6b))) (.fork (.fork
      (.leaf 0x10612ec4b11) (.leaf 0x4fa93c34a5929445a0eb837e8df737c0ce22c7ca6022d47a61e8009b))
      (.fork (.leaf 0x1f8b589d61f) (.leaf 0x13d02ed8b3229d49eb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3120c46) (.leaf
      (words [0x462cf0b2127fc0b7, 0x10653b50c782edcb, 0xd1163c544138e4e1, 0xd626d87a5d397485,
      0x20c]))) (.leaf 0x4e4926644e890d)) (.fork (.leaf 0x1fa32edcb99) (.leaf
      (words [0xeb3364c4727908bb, 0x4f193b78edd3a84d, 0x10fde3f50fcf3cb, 0x8414d048411900a4,
      0x86e4f55262462513, 0x4987e61f187a61d1, 0x20cf7e2589862])))) (.fork (.fork
      (.leaf 0xee124148b5) (.leaf 0x174e44b0ed42eb4b8f2d44b2b)) (.fork (.leaf 0x16394625125)
      (.leaf 0x4904d7d)))) (.fork (.fork (.fork (.fork (.leaf 0x20c4830a0c082fa0bc) (.leaf 0xcd3))
      (.leaf 0x4e1112c4000ed431f0b501f2c7a4)) (.fork (.leaf 0x13cd3c74eb9)
      (.leaf 0x7e593bd4a9d03c3798b8829d09f527a87a0))) (.fork (.fork (.leaf 0x5cd4a59) (.leaf
      (words [0xb922d47a21e80107, 0xca6829849c925148, 0x7d8df4334cb942c7, 0x13c3ceb83ab0ea63,
      0x5940f0f2e3ca0f2, 0x793c64ad52a645b9, 0x79d1e6c79913e04f]))) (.fork (.leaf 0x1fa34fad3cd)
      (.leaf
      (words [0xf822d48051e5c753, 0x8b992cd4a7527ac8, 0xaa8ea0334cc682ed, 0x43c84f193c4ceb43,
      0x12c44891184118f2, 0x8925c496124e4911, 0x54313ca4a9529e49, 0x485d1173e5861612,
      0xde5d61e98705d397, 0x20c37e5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x494524d)
      (.leaf 0x151654495104e41246490cebf37c4c862cf0a7729d0a6128249ea23987ba))
      (.leaf 0xbb02e98aff26f0890)) (.fork (.leaf 0x124b366cd7d) (.leaf 0x9ff27d49e022f07ad)))
      (.fork (.fork (.leaf 0xf2529d49e1) (.leaf
      (words [0xea22d08b21e70107, 0xbb629dca6a29849, 0xc40f0a37e8de1336, 0xc45a10533c98f243,
      0x17e45e117445c916, 0x1f9979dd87e4621]))) (.fork (.leaf 0x18814a9525f)
      (.leaf 0x129545f4df03360b5a2d409ea1e980b7)))) (.fork (.fork (.fork (.leaf 0x3a7479d)
      (.leaf 0x417105a4161056)) (.fork (.leaf 0x13c340fcfe5) (.leaf 0x119145a0ba222fc7a7))) (.fork
      (.fork (.leaf 0x4e64b33) (.leaf 0x1d4270593e54ee13b64eb93ac3cdceb7379cbb525649202430893))
      (.fork (.leaf 0x1e6b623d871) (.leaf 0x20c43798bb629d0a60))))))

/-- A part of `db6_8`. -/
def db6_8_170 : Bank ℕ :=
  .fork db6_8_168 db6_8_169

/-- A part of `db6_8`. -/
def db6_8_171 : Bank ℕ :=
  .fork db6_8_167 db6_8_170

/-- A part of `db6_8`. -/
def db6_8_172 : Bank ℕ :=
  .fork db6_8_164 db6_8_171

/-- A part of `db6_8`. -/
def db6_8_173 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e64797)
      (.leaf 0x4f312a045d4de02ed8b992cccb2829d49f4)) (.leaf 0x1fa1626d875)) (.fork
      (.leaf 0x13cb2e5cb33) (.leaf 0x4f453c937d4de2))) (.fork (.fork (.leaf 0x3b7c7d9)
      (.leaf 0x61c987061b986c)) (.fork (.leaf 0x13e9419cfe3) (.leaf 0x1191379c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a7d29d) (.leaf 0x13de2e60b332c84a7429b0a0927d09eb))
      (.leaf 0x12be4ad0d7d27f87a6)) (.fork (.leaf 0x14af369cd93)
      (.leaf 0x129537d8de62e48b352ca49f5))) (.fork (.fork (.leaf 0x3fdc9eb)
      (.leaf 0x20c882f9f897954dfb29c0933)) (.fork (.leaf 0x1d214a5528b)
      (.leaf 0x13e54f74fe53360cd62d1cb3322bc7ab1e980b9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32c0cae32b0caa) (.leaf 0x79d57605d6174e5cf9384496112c31f0b4e2d30a6123e07cc))
      (.leaf 0x13d04a9117837d0947)) (.fork (.leaf 0xdb13214c2b) (.leaf 0x12954598de7))) (.fork
      (.fork (.leaf 0x100323ec8bf) (.leaf 0xa7229a0a5e222075c)) (.fork (.leaf 0x175b45fd12f)
      (.leaf 0x52fcdbb)))) (.fork (.fork (.fork (.fork (.leaf 0xf1f)
      (.leaf 0x7e2588161e18744a9529f498125c4135049))
      (.leaf 0x4e892764528dc6326891524088f823b88e422f08b2)) (.fork (.leaf 0x14ef3c4cec3)
      (.leaf 0x3ab8b2a2ca09ea1ec079c))) (.fork (.fork (.leaf 0x6124a3b) (.leaf
      (words [0x7327989c922d4798, 0xded316cc532c7ca, 0xc38eb63ad0eab37d, 0x24ab104c3cb8f283,
      0x13e14ad12b]))) (.fork (.leaf 0x162153d54a5) (.leaf
      (words [0xcc1f087b81ec47a3, 0x4a7527ac8ee23907, 0xed8ba32e64b8b2cd, 0x644891184118df02,
      0x2a54a5917444b112, 0xc14ec53993d04ae5, 0x587161858494f253, 0x5f79557485d1173e,
      0xe0c37e8df9779cde, 0x833]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e8a3828d8a34) (.leaf 0x58fd4eb463d1694470f373c4cea5379c9e1))
      (.leaf 0x10263be8dce32887f3)) (.fork (.leaf 0x619cb5b) (.leaf 0x4640de02c7c9e1))) (.fork
      (.fork (.leaf 0x163f20bc7c1) (.leaf 0x3c58dfa37d8b1f27d49eb)) (.fork (.leaf 0x1e5f412d03f)
      (.leaf 0x12a44a54fd83ab0df737acb28)))) (.fork (.fork (.fork (.fork (.leaf 0x5d1d743)
      (.leaf 0xa77)) (.leaf 0x1fa074a9bfe6b4987a5d396224f2929e4118109)) (.fork
      (.leaf 0x11713c64ea1) (.leaf 0x13d54a7d18937c49f51e64109))) (.fork (.fork
      (.leaf 0x12af29ec9f9) (.leaf 0x13ce4a8129045c105337ecdec3364bb72c7ca6d1e80798)) (.fork
      (.leaf 0x17454f05385) (.leaf 0x79553e44a551893cb4d733148bb62e8cb3227ac933))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3f6cfd9) (.leaf 0x79d5e6d625188c622961a586151353ac0b7))
      (.leaf 0x37d0dea3780c29)) (.fork (.leaf 0x176b337cc7b) (.leaf 0x45e5173459d0473f388bf)))
      (.fork (.fork (.leaf 0x1f95254493d) (.leaf 0x418105627908b8)) (.fork (.leaf 0x14eb4a4d243)
      (.leaf 0x48dd10b440cc2b)))) (.fork (.fork (.fork (.fork (.leaf 0x61340df) (.leaf 0x13bf))
      (.leaf 0x20c037eca72251881a)) (.fork (.leaf 0x112d4004fd1)
      (.leaf 0x1fa04f2929e3c98dea2e64a6b298c109))) (.fork (.fork (.leaf 0x453cb1b)
      (.leaf 0x7991e5f4f0d05337ecde23388b1f28207b0)) (.fork (.leaf 0x20c558cd627)
      (.leaf 0xde72ed8b3229d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_174 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9)
      (.leaf 0x187a5d3962253d8f1c3c60f162ed8ba32e3cb342ca0b20)) (.leaf 0x9e427689c626f075d)) (.fork
      (.leaf 0x16232e64b47) (.leaf
      (words [0x5f2958a0327ec82d, 0xcdf8379cce329b4a, 0xad52954a1102e3cd, 0xd4ef53b64ec12b94,
      0xd4874f9d2874913c, 0x21f57e75f977529])))) (.fork (.fork (.leaf 0x12511f147a7)
      (.leaf 0x7b01e9879c)) (.fork (.leaf 0x174140ecffb) (.leaf 0x11913c90dfa29d49ff)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4f853dd) (.leaf 0x17525898c8631a0a601ee879c041c098))
      (.leaf 0x83320c237d4a74)) (.fork (.leaf 0x1d23379cddd)
      (.leaf 0x58b162249391223fd8d9c31c8c702d1cb3523b80b7))) (.fork (.fork (.leaf 0x1163298c9ef)
      (.leaf
      (words [0xf537b4cd82c7ca6b, 0xcf133adcea33a5cd, 0x1650433fb8fec3f7, 0x74a5524648f90614,
      0x4f053a94e64fad2a, 0x1e6d5401]))) (.fork (.leaf 0x21f74aed2b1)
      (.leaf 0x4a551663ad8b1f27ac7aa1e987a0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3abceab) (.leaf 0xff127a89e8)) (.leaf 0x61e174c58814f437b0a67)) (.fork
      (.leaf 0x539cc65) (.leaf 0x129e4a51262496124e4910df02e64b8f29d09f527847a6))) (.fork (.fork
      (.leaf 0x4dec8f1) (.leaf 0x7e80df0337ca6a)) (.fork (.leaf 0x1e754645169)
      (.leaf 0xde63780b9e2e508ae)))) (.fork (.fork (.fork (.fork (.leaf 0x129d042409b)
      (.leaf 0x1fa3)) (.leaf 0x186c5d016143780a63)) (.fork (.leaf 0x17533c84ed7)
      (.leaf 0x20cc83092a845f0f1637dcba3))) (.fork (.fork (.leaf 0xd612c24aff) (.leaf
      (words [0x822d47a71e60109, 0xbad2e38b1f298ca, 0x7e0de63784cde337, 0xe4a6d03c3c64eb83,
      0x3de4ad52a64a9129, 0x81f9a79d9e744fad, 0x83320c27e]))) (.fork (.leaf 0x20cd5455501)
      (.leaf 0x13d037c0bb62cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d20b462d10b42) (.leaf 0x13c845a903f3f6ceb83798b34)) (.leaf 0x3f90fda3f408bb))
      (.fork (.leaf 0x705cbb3) (.leaf 0x830d8915898a75))) (.fork (.fork (.leaf 0xb8924c4891)
      (.leaf 0x12a14a547a7)) (.fork (.leaf 0x14f145c5119) (.leaf 0x584cde3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7005bfd) (.leaf 0x8308b8e2ca8b1f28249e1)) (.leaf 0x7ce1ee87a61e700b6)) (.fork
      (.leaf 0x12b13cb4eab) (.leaf 0x4f80cd82cacb21))) (.fork (.fork (.leaf 0x53e4a6b) (.leaf
      (words [0xba1e987a41d4c099, 0x89e027709bf22447, 0xc7cb122bfcaf529d, 0x92e2cb302cbcb262,
      0xcdf3364c292ec8b9, 0x50eca3ae8dfb37b4, 0x3fe8ff63fc0f133b, 0x48411900a4011000,
      0x52974949248414d0, 0x89162258616124ad, 0xa5d4174e5d1173e5, 0x20c061f187]))) (.fork
      (.leaf 0x1bf54f053ad) (.leaf 0x1e5d79553d04a94f0f37c0bb62e64b322ca0a6c27fc9eb22d47a6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x11564551152454114e) (.leaf
      (words [0x7429849e122e87a7, 0x4f0f3218b5a2ccca, 0xdf937a4918fe23c7, 0x53993d64e2d3844,
      0x7525d2162658714f, 0x1]))) (.leaf 0x620987861b8c8924007d4)) (.fork (.leaf 0xed3369cd61)
      (.leaf 0x45f516e414cea2))) (.fork (.fork (.leaf 0x3b049df) (.leaf 0xc5130a8b27)) (.fork
      (.leaf 0x17474a5d25b) (.leaf 0x12952e8c9ea)))) (.fork (.fork (.fork (.leaf 0xa351f7475b)
      (.leaf 0xf023be0eee)) (.fork (.leaf 0x129540f4fdb) (.leaf 0x12954644dfa3798ba22e3c79c)))
      (.fork (.fork (.leaf 0x4a2cb2b)
      (.leaf 0x833a0c27e59e6a4f0d291459cdf037accd43348bb72ccca6a29808b5)) (.fork
      (.leaf 0x1f975d95749) (.leaf 0x4f593cc2eb4b332c7c9eb))))))

/-- A part of `db6_8`. -/
def db6_8_175 : Bank ℕ :=
  .fork db6_8_173 db6_8_174

/-- A part of `db6_8`. -/
def db6_8_176 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7cb)
      (.leaf 0x4f312a04a791702ed8b2029d4a6d28209fe27d47a01e70798)) (.leaf 0x1e776bc5ac9)) (.fork
      (.leaf 0x14f52e54b3b) (.leaf 0x13c24ae92a14640df02e24b1f278409b))) (.fork (.fork
      (.leaf 0x40b47fd) (.leaf 0x4fa93e028207b0)) (.fork (.leaf 0x161940ecff1)
      (.leaf 0x79a51914185059411503c37b0de22e64a6829808bc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e1d381) (.leaf 0x15134910ec337e8b2a29d09f427a80b7))
      (.leaf 0x67099b836fca3624287de)) (.fork (.leaf 0x170f36bcda5)
      (.leaf 0x37ecb8f2cd4b2927d49e0))) (.fork (.fork (.leaf 0x104d29c49e5) (.leaf
      (words [0x61f387b002e409a, 0x8b472c7ca6a2820a, 0xfb8fdf3784cd8335, 0xd45d50534008ffa3,
      0x3e44f1d18d461517, 0x1176858696185441, 0x8325f9962]))) (.fork (.leaf 0x1f994ab529d)
      (.leaf 0x129545e116e3c9cdfb2ca89ea))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3764dd7)
      (.leaf 0x61e938e4988ede3218ba32d6cb212984902)) (.leaf 0x3b70ed23b20ebe35809db)) (.fork
      (.leaf 0x110b316cc47) (.leaf 0x12943ab0dfa2ca4b1f29849eb))) (.fork (.fork (.leaf 0x45b493d)
      (.leaf 0x83353e94f413ce)) (.fork (.leaf 0x19b9461513f)
      (.leaf 0x174e5d1161853b112c448911837c0bad2e64b5a2cac9e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45440e9) (.leaf 0x4de8b9829887a6)) (.leaf 0x3cd8cde2ec882d)) (.fork
      (.leaf 0x16233c6cecb) (.leaf 0x41350484118109))) (.fork (.fork (.leaf 0x1bef298ca4d) (.leaf
      (words [0x627f88be22b87b0, 0xca7229a8a5e2820a, 0x784cde3370bad2c7, 0x63ab8ea237b0dea3,
      0xfd03c70f1a3c38eb, 0xb912c448911840f8, 0x4a75292464917845, 0x9a79d1e684f552b5, 0x7e81f])))
      (.fork (.leaf 0x1e6b54354ed)
      (.leaf 0x1fa37955d2a6ff9ad24a9518945a503e2ed8ba22e50b1f27ac8b5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29d4a73) (.leaf 0x4f5cba329dc7b0)) (.leaf 0x1eb07a21e60751))
      (.fork (.leaf 0x66ecbad) (.leaf 0x79d9e744f95295463cde7))) (.fork (.fork
      (.leaf 0x1d4520b47fb) (.leaf 0x1f9c7e49e5540e4fcf3c60deb2e60b962e50891)) (.fork
      (.leaf 0x125744ad103) (.leaf 0xb1f1e68796)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1890623988c6229888) (.leaf 0xbb62e609ea)) (.leaf 0xc7e2d488fa1f380c1)) (.fork
      (.leaf 0x12513b34eaf) (.leaf 0x12444460d9231a0c662cf4b35))) (.fork (.fork
      (.leaf 0x13c12984a09) (.leaf 0x1e6a5d1161853b12943c3cde62c7c9eb)) (.fork
      (.leaf 0x18754f2d38b) (.leaf 0x4a54df02c7c9eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40fd03b) (.leaf 0x4a7cdf12e3c9f422d479c)) (.leaf 0x13d64f313c2316c7b0)) (.fork
      (.leaf 0x79accd9) (.leaf 0x27909da27189bc))) (.fork (.fork (.leaf 0xc5d28149c9)
      (.leaf 0x1fa279a96184aa91683c98f1037b4bb72e3ca6122d07a1)) (.fork (.leaf 0x16174a4d24d)
      (.leaf 0xbad2e8cb8f2c80a6d28249e11ec079c)))) (.fork (.fork (.fork (.leaf 0x7494107)
      (.leaf 0x6aed9871fc47e7)) (.fork (.leaf 0x117f414cfd1)
      (.leaf 0x1c086b7119137e8cd82e8cb8e29809ea))) (.fork (.fork (.leaf 0x11932edcb21)
      (.leaf 0x13c33798de0338c107)) (.fork (.leaf 0x1e555d2d73f)
      (.leaf 0x4f312a82ed8ba32cc8b2a2c7ca6327d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_177 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944) (.leaf
      (words [0x3c2caca62298079d, 0xc7c2ed8bb52d68b, 0xfb8fcc3ce0df0379, 0xf45a512d44690533,
      0x3844de92bf4af118, 0x39514544951053b1, 0x621187e5d617505d, 0x20c9])))
      (.leaf 0xfee3b08c6a2cf87b5)) (.fork (.leaf 0x17492e64b4d)
      (.leaf 0x6b4d05a412504640f10143f60fce29b4a5628e09e9))) (.fork (.fork (.leaf 0x13bd20147ab)
      (.leaf 0x18815898df53674a75)) (.fork (.leaf 0x1875410d005) (.leaf 0x464516e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5865615)
      (.leaf 0x20cf5da97565d3170f58c962b45bd0433ff8c8729d09ea1ed079a))
      (.leaf 0x79a9bf46b2199c5d1161853b129445a0f10)) (.fork (.leaf 0x10433c5ce95)
      (.leaf 0x4404c2b))) (.fork (.fork (.leaf 0x494c9ff)
      (.leaf 0x4f813d64a5103c3f38dfa37d0dee37a8cde3370b352c7ca7427847b0)) (.fork
      (.leaf 0x16134efd37d) (.leaf
      (words [0xde24cc8b51ea87a7, 0x8a612810a0227ac9, 0xe20b322c98a68299, 0x42e70b982e58b8a2,
      0xd733360c522ed8bb, 0xd0eb23aa0df13618, 0x3fa8fd63f50ebf3a, 0xa54a55189413503f,
      0xd3844df937a4dbd2, 0x8715124fa93e44f1, 0x20cf79dd7485])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c5cf15) (.leaf 0x17585d3938449610002edcb51)) (.leaf 0x1030409901c4048b11))
      (.fork (.leaf 0x58b4c73) (.leaf 0x13e02e64b8f2cacb1f2824798))) (.fork (.fork
      (.leaf 0x1721244c8fb) (.leaf 0x4f813d04a9d17e45e917837c0de02edcba2)) (.fork
      (.leaf 0x20c3461d17f) (.leaf 0x4a54de0)))) (.fork (.fork (.fork (.fork (.leaf 0x1507)
      (.leaf 0xfe5)) (.leaf 0x14fc53c8c6923807b4)) (.fork (.leaf 0x1e693cb4f0f)
      (.leaf 0x7e593c64ad119145d4ce32cac9ff))) (.fork (.fork (.leaf 0xfcd2c74b13)
      (.leaf 0x13cc4ef0ea5379cbad2ca48b5)) (.fork (.leaf 0x1e75590d613)
      (.leaf 0x1e6b4f40bb62cc8a7529b09eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2edcbb1) (.leaf
      (words [0xf1279c9c723b879d, 0xc662d40b3c2c709, 0xf94ec43a80cd9321, 0xe44350613ff8ffa3,
      0x61854493e54e1137, 0xb976c590962c5889, 0x5d]))) (.leaf 0x1390499113832208ff)) (.fork
      (.leaf 0x1f8b2e7cb95) (.leaf 0x187e61dd86d4f553c94e29053412104640f903c4029004))) (.fork
      (.fork (.leaf 0xebb23848b5) (.leaf 0x110335d4c49)) (.fork (.leaf 0x162b45ed121)
      (.leaf 0x138a49791323208905)))) (.fork (.fork (.fork (.fork (.leaf 0x7e65f97) (.leaf 0x1051))
      (.leaf 0x3fc8ec63668c6e2d087d61f307c11ee07ae1e9079a)) (.fork (.leaf 0x13cb3c74eb7)
      (.leaf 0x20cc4fa13ca4f0138e4e1137a4dc0fe23ad8cd92e88b33))) (.fork (.fork (.leaf 0x5c74a39)
      (.leaf 0x12a6414cdfb2edcb1f)) (.fork (.leaf 0x1f974f853cb)
      (.leaf 0x1e5f79552a53c3ceb63a88bb62e64b1f29b09eb22f88ae))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x464d18f) (.leaf 0x20c882f90613c60f0f37b0a7029848ba22d0109))
      (.leaf 0x8331fa079d0cdf)) (.fork (.leaf 0x116f37acd73)
      (.leaf 0x1d2a6ff9ad24f4129e45d0de72e889f522d07b1))) (.fork (.fork (.leaf 0xf17299c9db) (.leaf
      (words [0xea22d08b21e80107, 0x8a7029a8a6128209, 0x7a8de235accd82ed, 0x43c40f0a37d0dee3,
      0x16640e4fdf3c98f2, 0x9529a462117145a1, 0x621187e4f5d2a64a, 0x7e65e77]))) (.fork
      (.leaf 0x18754a6d265) (.leaf 0x4a549f527a87b1)))) (.fork (.fork (.fork (.leaf 0x31cc7c5)
      (.leaf 0x3ce8f383cd8f34)) (.fork (.leaf 0x138f4034fe3) (.leaf 0x3c44ba22e60a61))) (.fork
      (.fork (.leaf 0x13872d44b33) (.leaf 0x4f553c34a44dec379cce32cc8a6b22d07a6)) (.fork
      (.leaf 0x21f75dad761) (.leaf 0x7e79f947954deb3788b8929d4a622980a5e))))))

/-- A part of `db6_8`. -/
def db6_8_178 : Bank ℕ :=
  .fork db6_8_176 db6_8_177

/-- A part of `db6_8`. -/
def db6_8_179 : Bank ℕ :=
  .fork db6_8_175 db6_8_178

/-- A part of `db6_8`. -/
def db6_8_180 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec47ad)
      (.leaf 0x1ad34a1105a412503c2ca4a7a29b4a5c2958a3827b89ea27a475b)) (.leaf 0x20cf6265885))
      (.fork (.leaf 0x13eb2edcb35) (.leaf 0x1c1c7021bfe617173058113ac4a01028))) (.fork (.fork
      (.leaf 0x3fb47bb) (.leaf 0x13c84ef87ac)) (.fork (.leaf 0x14f1410cfef)
      (.leaf 0x1f9979b519145f11684114de129b09f5)))) (.fork (.fork (.fork (.fork (.leaf 0x4ad52b3)
      (.leaf 0x2e64a7428209ea)) (.leaf 0x164258e0d9b23c07c4)) (.fork (.leaf 0x15e336bcd9b)
      (.leaf 0x103f3c38b8f))) (.fork (.fork (.leaf 0x101f290c9e9) (.leaf 0x5cf916744b8a6127d40c1))
      (.fork (.leaf 0x1e6b4acd297) (.leaf 0x459d1383c3ceca3b10ec03ae8ea529849ef1f607b01e980b7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x35d4d73)
      (.leaf 0x7e65e7562117585d4962c58995002e64b2929d0a61278479d)) (.leaf 0x7d21f207be1ed075d))
      (.fork (.leaf 0xf37337cc35)
      (.leaf 0x4aa12a145c116e45b11673c58dfa37c0dee3780b8f2ca0b1f29807a3))) (.fork (.fork
      (.leaf 0x44b48f9) (.leaf 0x176a58f9512)) (.fork (.leaf 0x187b45cd139) (.leaf 0x4aed18f))))
      (.fork (.fork (.fork (.fork (.leaf 0x1037) (.leaf 0x4a7cde629889f422d479c))
      (.leaf 0x833a0c437dcdda3740dc636f0a76)) (.fork (.leaf 0x150d3cb4ebb)
      (.leaf 0x4a7d2921e887a0))) (.fork (.fork (.leaf 0x61fca73) (.leaf 0x11884619184)) (.fork
      (.leaf 0x1ae554254cd)
      (.leaf 0x830de555cf94f053992ae4a9516e3f8cdfa2ed8ba32e64b1f29ac9eb1ec0797)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c) (.leaf
      (words [0xee203c7b01e98107, 0x8a6929849e924ec8, 0x1150393ce0ec437a, 0xf58b16224af10614,
      0xe557071af0671174, 0x1fa37e81e7779d1]))) (.leaf 0x10483c70df02e60811)) (.fork
      (.leaf 0x188f2eb4b5b) (.leaf 0x12392c989fa1e88099))) (.fork (.fork (.leaf 0x188120647d3)
      (.leaf 0x37dcbb62e88ba1)) (.fork (.leaf 0x1fa14195049)
      (.leaf 0x4a54ead37e8deb2ccc8bf1e88796)))) (.fork (.fork (.fork (.fork
      (.leaf 0x176e5db176a5da1766) (.leaf 0x1add)) (.leaf 0xd743120b1c27c0798)) (.fork
      (.leaf 0x11873cbcea3)
      (.leaf 0x13d54f293c04e1137a4dc12a04a4cf103ad8df73798b8f29dca6127ac7a2))) (.fork (.fork
      (.leaf 0x4e24a03) (.leaf 0x12a645c105337eccd92edcb982c7ca612244798)) (.fork
      (.leaf 0x17594f55385) (.leaf 0x4aa929545a8dea1e9879c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4004ffd) (.leaf
      (words [0xe61ee87a61e700b7, 0xcc8631c8b5a23e88, 0xf38eca3b10ebf3a8, 0xc45c915e455114a3,
      0x7525d21512493917, 0x1]))) (.leaf 0x104e411103a30fc8ba)) (.fork (.leaf 0x61fcc89)
      (.leaf 0x3748ca62938922))) (.fork (.fork (.leaf 0xb2727ec9bf)
      (.leaf 0x1fa14ad517d45d105337ecbb72c7ca6127f88e4)) (.fork (.leaf 0x15014aa5245)
      (.leaf 0x12952ca49eb)))) (.fork (.fork (.fork (.leaf 0x19bf) (.leaf 0x1f89794c753)) (.fork
      (.leaf 0x116d4114fcf) (.leaf 0x45f91743798b8f2cd0b2a298c9ff))) (.fork (.fork
      (.leaf 0x11732e64b1f) (.leaf 0x3ae48b41e9c798)) (.fork (.leaf 0x18675cd570f)
      (.leaf 0x4f453cc3798bb62c7ca75298c9eb))))))

/-- A part of `db6_8`. -/
def db6_8_181 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24048ff) (.leaf 0xbb62e8cb282c84a74))
      (.leaf 0x3f58eaa35f8c522c987a3)) (.fork (.leaf 0x5c7cb51) (.leaf
      (words [0x327e09da2040109, 0xca7a2998a5c2934a, 0x7c0ddc35ccb932c7, 0xd4e8939c45ccdfa3,
      0x74b13c])))) (.fork (.fork (.leaf 0x12bb20bc7a3) (.leaf 0x12ba4638cde)) (.fork
      (.leaf 0x1753412d003) (.leaf 0x13de464517c45e917537b0b33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14f853d94f453c94f0) (.leaf 0xa7429849e1))
      (.leaf 0x4f793ca4f013ac4e893984e1137a4dc0eb6)) (.fork (.leaf 0x7e44df1)
      (.leaf 0x58f963423b07c0))) (.fork (.fork (.leaf 0x117d29d49f3)
      (.leaf 0x7e813c64a7517e414d04641150393f88fdc3f60fd237e8a7429ac7aa)) (.fork
      (.leaf 0x14f74f2d373) (.leaf 0x79553c74a7510340ecfd637b0c522e70b882c98b1f280893322c07a7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b54ed1)
      (.leaf 0x16224de91694494eca3b10ebf3a94dfa31c8b472cac8ee)) (.leaf 0x18905d916385430a7d))
      (.fork (.leaf 0x1513337cc67) (.leaf 0x13c74f089fe27d07ac))) (.fork (.fork (.leaf 0x4f8c95b)
      (.leaf 0x1fa0462517337c0dee29a89f5)) (.fork (.leaf 0x1fa3464516d) (.leaf
      (words [0x3427d49eb24307de, 0x8df736f0a6328e4a, 0xe6126c45d516744e, 0x2668150c53c94f04,
      0x7e5d9b066999a]))))) (.fork (.fork (.fork (.fork (.leaf 0x4f24109) (.leaf 0xead))
      (.leaf 0x13aa4e813962cc47ac)) (.fork (.leaf 0x187d3c74ee1)
      (.leaf 0x4a8117e2e64b2029b0a6228249ff1ec07a6))) (.fork (.fork (.leaf 0xdeb2e4cafd)
      (.leaf 0x1239440cd7f)) (.fork (.leaf 0x1e55588d613) (.leaf
      (words [0x7529b49eb23b8107, 0x8b8f2cf0b352c7ca, 0x9612524938df12ed, 0xb795573e4f5525c4,
      0x830df8]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e3cb8b) (.leaf
      (words [0xea27a07cc1ee079d, 0x4b1c29b4a6127c49, 0x7c4c652e8cb3c2ca, 0xb3f94fca3b10ea03,
      0x18d418504d410903, 0x5d3c74e393844df9, 0x545951053ad3e84f, 0x5561f97585d21613,
      0x20be7e8de757975e, 0x832]))) (.leaf 0x137a493912231c88ed)) (.fork (.leaf 0x750cbb7) (.leaf
      (words [0xf81e9879c041c0c1, 0xba32e64b3529f48, 0xf303ca0ed631f, 0x344b112644610464,
      0x29e4961244461517, 0x6174454354ec4f29, 0x830df8b61fd75e5d])))) (.fork (.fork
      (.leaf 0x3274917) (.leaf 0x13d64f30b8f28207b0)) (.fork (.leaf 0x161345ad121)
      (.leaf 0x61d4df1)))) (.fork (.fork (.fork (.fork (.leaf 0x1e6c79a9e687999e64)
      (.leaf 0xb982ccca6227d09ea)) (.leaf 0x27b89e427689c626f07ae1e9075b)) (.fork
      (.leaf 0x138b3b6ceb3) (.leaf 0x13d64f30b34298c7b0))) (.fork (.fork (.leaf 0x586ca61)
      (.leaf 0x12b948dcf213aaccd23144b9f29d8a7428149fe27f09e627809de)) (.fork (.leaf 0x1e694f753bf)
      (.leaf
      (words [0xeb27207ad1e60109, 0xb2b2c70a6b27c09, 0x5fcbb62e8cb992cf, 0x2414d0503f58fcc3,
      0x126448911c446111, 0x2118f462517b44b1, 0x4dc12ae4aa129f49, 0xc74e393884e1137a,
      0x14f053b14e64f5d3, 0xe25e5561f987853f, 0x87de0c37e8df977])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x117e45f117a45e1176) (.leaf 0x499125a494124627f89fc))
      (.leaf 0x74c9d287478cab24a07fc)) (.fork (.leaf 0x104337acd69)
      (.leaf 0x6fd1ac8667174458614ec4aa129e4a5d29445c91683388b292c849f5))) (.fork (.fork
      (.leaf 0x3b7c9df) (.leaf 0x118645f51742c7ca60)) (.fork (.leaf 0x176d4afd253)
      (.leaf 0x16344df524e4488ff83ae4c722d1c0b9)))) (.fork (.fork (.fork (.leaf 0x2ca47a5)
      (.leaf 0x13dc28107ac)) (.fork (.leaf 0x12ab414cfdb) (.leaf 0x4a551912e88b33))) (.fork (.fork
      (.leaf 0x12af2e9cb25) (.leaf 0x4f0cf2437dcde72edcba32e64b1f27d48b5)) (.fork
      (.leaf 0x20c35d7d753) (.leaf 0x2ed8a7527d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_182 : Bank ℕ :=
  .fork db6_8_180 db6_8_181

/-- A part of `db6_8`. -/
def db6_8_183 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x204080e) (.leaf 0xbb62ca4b2029d4a63))
      (.leaf 0x1f9179b5e55)) (.fork (.leaf 0x57ecb47) (.leaf 0x83220be7e25e5537d4a70297c933)))
      (.fork (.fork (.leaf 0x114f1fc4799) (.leaf 0x7aa1e80796)) (.fork (.leaf 0x16274144ff9)
      (.leaf 0x83312a94644dec27d4797)))) (.fork (.fork (.fork (.fork (.leaf 0x13cc4f293c84f193c4)
      (.leaf 0xb2a29d09ea)) (.leaf 0x1e6e7990de5)) (.fork (.leaf 0x18573734db1) (.leaf
      (words [0xfb203c7d21ed07a1, 0xb512cd4a75280c8, 0xdf431f0c7a31e, 0x54e41372496112c4,
      0x7e258715d393d])))) (.fork (.fork (.leaf 0x448c9f5) (.leaf 0x79dd3c6461917d414ccd82c7c7b1))
      (.fork (.leaf 0x20bf4abd2a5) (.leaf 0x12a04a5516637c0bad27d49eb22d479c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37dcdf5) (.leaf 0x29d0a6127fc79d))
      (.leaf 0x125c494924848f89fd)) (.fork (.leaf 0x127b329cc51) (.leaf 0x4f253bf))) (.fork (.fork
      (.leaf 0x49ec923) (.leaf 0x175558994a53674a75)) (.fork (.leaf 0x1e5f45e5163)
      (.leaf 0x4aa92a8459cde02e60b2829b4a5f27d079c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1253030409b) (.leaf 0x174e4e10df12e607a6)) (.leaf 0x13b04a1092b)) (.fork
      (.leaf 0x173f3c3cecf) (.leaf 0x13d04f047b1))) (.fork (.fork (.leaf 0x21f52a14a7b)
      (.leaf 0x4ef12a54a6ccde27b879c)) (.fork (.leaf 0x1f9954154f7)
      (.leaf 0x13d04a90df02ed8b992cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c84b1f) (.leaf 0xde62ca4b2029ac79c)) (.leaf 0x2cc8b282c78893)) (.fork
      (.leaf 0x6bacbb3) (.leaf 0x1637462518645c91684460ea22eacb5a2cf0b21))) (.fork (.fork
      (.leaf 0x9bd2244887) (.leaf 0x20c24afd2a937dc9ff)) (.fork (.leaf 0x13c745bd10b)
      (.leaf 0x4f092a44a54f1c37d4dea379cb992e24b282c789e122fc7aa1e88109)))) (.fork (.fork (.fork
      (.fork (.leaf 0x19bc66e99b866d99b4) (.leaf 0x188161f187a61d0109)) (.leaf 0xde62e38a62))
      (.fork (.leaf 0x129b3c5cea9) (.leaf 0x20cf79dd2bf4a807a6))) (.fork (.fork (.leaf 0x533ca43)
      (.leaf
      (words [0xbf23807a61d4c109, 0x8b2b2c7ca7629ac9, 0xb50eca3aecdfb378, 0x63fc0fec3f64ede3,
      0x4f052950484118ff, 0x20c07e65]))) (.fork (.leaf 0x18874f5d391)
      (.leaf 0x1e554f412953c3ca6c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4409100) (.leaf
      (words [0x6127ac9021ec40b7, 0x4cd93218c7c2d6ca, 0x99126245d51363f9, 0xf4ef13904df13724,
      0x61c4fad3d64f413b, 0x187a61e18745d39]))) (.leaf 0x58a161e5850c7123a87be)) (.fork
      (.leaf 0x831ccdd) (.leaf 0x1fc47e7))) (.fork (.fork (.leaf 0x37e4a75)
      (.leaf 0x13e4334ca082818a0227247aa)) (.fork (.leaf 0x16334abd24b) (.leaf 0x4ef5295)))) (.fork
      (.fork (.fork (.leaf 0x9312014751) (.leaf 0x94f221c75d)) (.fork (.leaf 0x124f3fe4fd9)
      (.leaf 0x11913360a60))) (.fork (.fork (.leaf 0x499cb27)
      (.leaf 0x18845d6162c5400bb72e64b2b28249eb)) (.fork (.leaf 0x1e755da573f)
      (.leaf 0x4f58ba22e38b3527fc9f527807a0))))))

/-- A part of `db6_8`. -/
def db6_8_184 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27a49e7) (.leaf
      (words [0x6229809ef1e98109, 0xb502cccb2029aca, 0xed8bb52ec0ba22e8, 0x23aa0de03218c682,
      0x5004a9900c4018eb, 0x18745db1]))) (.leaf 0x10003b50c7c2d407c9)) (.fork (.leaf 0x17632eacb53)
      (.leaf 0x1af06b713a249d8a6d290c9e9))) (.fork (.fork (.leaf 0x14f120447b5)
      (.leaf 0x13cb45ccdf1)) (.fork (.leaf 0x1887414d00d) (.leaf 0x12a54a54d7f30acb32)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58e5635) (.leaf 0xb9829d07b0))
      (.leaf 0x590162c588960e58115fa4de924e3fd80b7)) (.fork (.leaf 0x11233b34ea3)
      (.leaf 0x1375321cc68))) (.fork (.fork (.leaf 0x1285295c9ff) (.leaf 0x4fa8bad28207b0)) (.fork
      (.leaf 0x16374f75375) (.leaf 0x12954598ba327ac8be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf3a3ce0f363cd0f32) (.leaf 0x5d613844960ede3218c7431a8bb72d68b5127a47d8))
      (.leaf 0x1d4a7079af26718bb3)) (.fork (.leaf 0x5cfcc7b)
      (.leaf 0x83093d04644bad2e64b8f2cd0a7428249e1))) (.fork (.fork (.leaf 0x1c172564921)
      (.leaf 0x13db3f5ccd22cd0b3228149fb27b88b4)) (.fork (.leaf 0x13bf4a4d239)
      (.leaf 0x4a712952cd0b29)))) (.fork (.fork (.fork (.fork (.leaf 0x5c440c3) (.leaf 0x13ad))
      (.leaf 0x4160d6927988ba)) (.fork (.leaf 0x1f973ca4f1d) (.leaf 0x464517537eccd8))) (.fork
      (.fork (.leaf 0x11232d1cb21) (.leaf
      (words [0x8a28209fb22d47aa, 0x8c5d30a4ba62e78b, 0xc58eb837d0dea337, 0xe3f8cf2e3ca0f213,
      0x23745e1050412903, 0x4f913d54ad5]))) (.fork (.leaf 0x1f9558d5621) (.leaf
      (words [0x5e24088b01f587ad, 0x4b462cf0b1f29d4a, 0xb80eda379cce32e6, 0xe45c51664118f223,
      0x87a61c13d14f2929, 0x1e68624187e61f1]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31d0c7231c0c6e) (.leaf 0x61e98704e392623b68bb72e8cb5b24087d6))
      (.leaf 0x4ec1284456092b)) (.fork (.leaf 0x20cf2edcba3) (.leaf 0x174e5d10ed42eacb511e9879c)))
      (.fork (.fork (.leaf 0x3f3c8bd) (.leaf 0x3388cd8)) (.fork (.leaf 0x174745a512d)
      (.leaf 0x544950823887b6)))) (.fork (.fork (.fork (.fork (.leaf 0x833e0cd)
      (.leaf 0xa6d28247a6)) (.leaf 0x4e3900a3b78c862d687d31e9079a)) (.fork (.leaf 0x13df3cbceb9)
      (.leaf 0x117f37d8107))) (.fork (.fork (.leaf 0x5d24a67) (.leaf 0x13cd3c84f1d3c3ceb62cd0a6d))
      (.fork (.leaf 0x20c74f953d5) (.leaf 0x45bd1691e70798))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x499525f) (.leaf 0x13d04f193bc45a8dfb29d07b0)) (.leaf 0xf343ca8d5f27688ae)) (.fork
      (.leaf 0x129b37acd7d) (.leaf
      (words [0x35298c9ff27d48f8, 0xbad2e64b5a2d18b, 0xb78eca3b00c8631a, 0x8588961c4000f213,
      0x17585d3974])))) (.fork (.fork (.leaf 0xfd527e49e5)
      (.leaf 0x12373f30ea035f8b312c98b1c27e87a21e64099)) (.fork (.leaf 0x188b4ac525d)
      (.leaf 0x53d94ee53b117d459d11240ecf0f3b00eba3a94b8f2cf48e4)))) (.fork (.fork (.fork
      (.leaf 0x3ab47a7) (.leaf 0x46211864611180)) (.fork (.leaf 0x13cd4124fe5)
      (.leaf 0x4aa129e49892584938fd82edcb29))) (.fork (.fork (.leaf 0x4eb4b33)
      (.leaf 0x13cb4ef93bc4a9929245b8dfa37c0b332caca60)) (.fork (.leaf 0x1f8961fd87b)
      (.leaf 0x12a1379cbb62e8cb2928209f4))))))

/-- A part of `db6_8`. -/
def db6_8_185 : Bank ℕ :=
  .fork db6_8_183 db6_8_184

/-- A part of `db6_8`. -/
def db6_8_186 : Bank ℕ :=
  .fork db6_8_182 db6_8_185

/-- A part of `db6_8`. -/
def db6_8_187 : Bank ℕ :=
  .fork db6_8_179 db6_8_186

/-- A part of `db6_8`. -/
def db6_8_188 : Bank ℕ :=
  .fork db6_8_172 db6_8_187

/-- A part of `db6_8`. -/
def db6_8_189 : Bank ℕ :=
  .fork db6_8_157 db6_8_188

/-- A part of `db6_8`. -/
def db6_8_190 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e40b7)
      (.leaf 0x5d1161853b112c448911837c0bb62e64b5a2cf0b2b)) (.leaf 0x1f976235875)) (.fork
      (.leaf 0x4ec4b35) (.leaf 0x1179459cdf02c84a6d28249ff27848bf))) (.fork (.fork
      (.leaf 0x3b047b9) (.leaf 0x4f093c04ef93bc)) (.fork (.leaf 0x13d7412cfe3)
      (.leaf 0x4644df13798a7522fc7a6)))) (.fork (.fork (.fork (.fork (.leaf 0x4a4d291) (.leaf
      (words [0x7429847a71e887a0, 0xcdfb3218b332c84a, 0xb50eca3b00eba3ab, 0xa4afd1663c3cede3,
      0x38e4e213844df937, 0xc14e64f953d14f31, 0x61e974e5d2162253, 0x833de75])))
      (.leaf 0x10604158d6b27908b8)) (.fork (.leaf 0x138b36bcd87) (.leaf
      (words [0x3d2cd4b2923e07b1, 0x8c7c31a0b992e2cb, 0x4b10003fb0f21321, 0x45cf961c58495004,
      0x8905d6174e5d2174, 0x833e0c379b5])))) (.fork (.fork (.leaf 0xfe3281c9eb)
      (.leaf 0x16184488eca37c0bad2d1cb2b)) (.fork (.leaf 0x199f4a5526d) (.leaf
      (words [0x6127847ae1eb00b7, 0xcb5a2d40b332caca, 0x448f1d3c3cea52e3, 0xc53c13e5463d11c4,
      0x79dd62])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc7b)
      (.leaf 0x187a61c12623b78bab2d6cb21)) (.leaf 0x13c24a5916a3798933)) (.fork
      (.leaf 0xd753124c2b) (.leaf 0x12a14a54c5d2ca49df1e8c797))) (.fork (.fork (.leaf 0x3f4c8bf)
      (.leaf 0x46191683a88b992c7c9f5)) (.fork (.leaf 0x174945c512f)
      (.leaf 0x7e81e747071af0671176c59015144af0f38)))) (.fork (.fork (.fork (.fork (.leaf 0xebd)
      (.leaf 0x2e3cb3327d079c)) (.leaf 0x4e4100c3b80c882d707d51e9079a)) (.fork
      (.leaf 0x14a33b24ebb) (.leaf 0x7e65e6d4aa8bb727f87a6))) (.fork (.fork (.leaf 0x5d4ca71)
      (.leaf 0x4a9905337ecb1f29a87ac)) (.fork (.leaf 0x21f54f953db) (.leaf
      (words [0x3529d49eb1f307b1, 0x8df02e8cb992cf0b, 0x5d112c4499122411, 0x44de9258494924e4,
      0x61254313d54f4138, 0x257485d1173e5871, 0x20c37e81f977e]))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27f89fc27e89f8) (.leaf 0xdfa2ed8b2829d079d))
      (.leaf 0x4018eda36b8c822d587d3)) (.fork (.leaf 0x176f2edcb53)
      (.leaf 0x13d04aa52a04a58fd43a90dfa35f0ba32cb8b1f22bc798))) (.fork (.fork
      (.leaf 0x1617201c7c1) (.leaf 0x413104240e08b8)) (.fork (.leaf 0x1ad3412501f)
      (.leaf 0x13c33c4cb3522d479c)))) (.fork (.fork (.fork (.fork (.leaf 0x590563f)
      (.leaf 0x3c98dfa29d0a08)) (.leaf 0x1898621187a619985c614938e498900a)) (.fork
      (.leaf 0x11393b84ea5) (.leaf 0x4f4129c45d116a45a1162440cdf41e8879c))) (.fork (.fork
      (.leaf 0x129b299c9f9) (.leaf 0x12a645ed05337e8cd82e3cb1f29dc7b0)) (.fork
      (.leaf 0x16434fad37d) (.leaf 0x87de0c379dd4f6539918f462516744611123c3ceba3a94cde29848e4)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f44fcb)
      (.leaf 0x18844e3900c3b80ede3218b5b2ca4b2129849021f607ae)) (.leaf 0x29c0a6629709c9221875a))
      (.fork (.leaf 0x5d24c7b) (.leaf 0x40f4df62e208bf))) (.fork (.fork (.leaf 0x1d43256492d)
      (.leaf
      (words [0xaa1e887a11e64099, 0x8b1f28149fe27f07, 0x348c522cd0b322c9, 0xb4f4517d3aa8df73,
      0x13d]))) (.fork (.leaf 0x13d14a95237) (.leaf 0x18775d7d7484f6d3cb4df90574000ffa3f94109))))
      (.fork (.fork (.fork (.fork (.leaf 0x5cfc0c3) (.leaf 0x4f7d3d0)) (.leaf 0x5440d9123807b4))
      (.fork (.leaf 0x20c13cb4f23) (.leaf 0x13e84f2938e4e1137a4dc116a3798bad2e8cb3327fc7ad)))
      (.fork (.fork (.leaf 0x44ecb1b)
      (.leaf 0x8331e744f813c84f0d29b3c64df73798cde3370cd82e38b1f22d47a7)) (.fork
      (.leaf 0x1fa1590d61d) (.leaf 0x4f4529e4961046379cbb62c7ca7529b09eb))))))

/-- A part of `db6_8`. -/
def db6_8_191 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2224887)
      (.leaf 0x4134bb62e38b3229d47b0)) (.leaf 0x20c97e75f89)) (.fork (.leaf 0x16132e3cb43)
      (.leaf 0x104237a8b982e58b9222bc893))) (.fork (.fork (.leaf 0x11852094799)
      (.leaf 0x4f1929a45b8dea)) (.fork (.leaf 0x163d4194ff1)
      (.leaf 0x13cc4a81294464517e45d0fcf282479c)))) (.fork (.fork (.fork (.fork (.leaf 0x4f353cb)
      (.leaf 0x1f9637e8ba229aca0927d48b51e887a0)) (.leaf 0x7e89f9837aca6c)) (.fork
      (.leaf 0x188137d4daf) (.leaf 0x61c54ec4f2138f3c3ceca37c4c7a31e0b462ca4a7529b49f52780799)))
      (.fork (.fork (.leaf 0x113b28d49f5) (.leaf 0x7e71f927e25e5337b4a66)) (.fork
      (.leaf 0x20c34ab52ab) (.leaf 0x12a045c916837c0bb72e3cb282c7c9f51ec07a2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf 0x13d637e8a74298479d))
      (.leaf 0x13904e1937c4dc8a05)) (.fork (.leaf 0x137731bcc5b) (.leaf 0x4f1d3bf37d0de3))) (.fork
      (.fork (.leaf 0x4a8c947) (.leaf 0x187f3c90edf)) (.fork (.leaf 0x1e694615167)
      (.leaf 0x4a54de02ca09f5)))) (.fork (.fork (.fork (.fork (.leaf 0x12710384099)
      (.leaf 0x187e53d937a37c4b982d187a6)) (.leaf 0x4f692ae3348951)) (.fork (.leaf 0x174b3c5ced1)
      (.leaf 0x794d3c64a6918c45f916a37a8b89))) (.fork (.fork (.leaf 0xc472c6caf3)
      (.leaf 0x1fa07e7d3c84a7118f37b8de62eb4a60)) (.fork (.leaf 0x1fa3544d4f1)
      (.leaf 0x7e41f8961e13d04f212a545f116637c0bb62e64b2029a8a6027d49eb)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cacb29) (.leaf 0x1642590163e58e95124184ff83fd8ff0))
      (.leaf 0x3ad0eaa3a80d6030d08b1)) (.fork (.leaf 0x6fd4b8f) (.leaf 0x79c9e68797de55379ca5e)))
      (.fork (.fork (.leaf 0xa712514887) (.leaf 0x3ac8ea83578aff2bcc8b5)) (.fork
      (.leaf 0x14af44ad117) (.leaf 0x12a44a54de02ca07a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ad46b49ad06b39acc) (.leaf 0x1fa361e98745db9752588961c5458bb72d68b4604240b9))
      (.leaf 0xdf62e78a72251881a)) (.fork (.leaf 0x12a13c6cead)
      (.leaf 0x14f64dc0fec2ed4ba32cf4b2b))) (.fork (.fork (.leaf 0x539ca5f) (.leaf
      (words [0xdc22c07ca1f200c1, 0x4c7c31e8c292e2c9, 0xcd8ed33b1cd5f336, 0x54a5d25649512523,
      0x7685d1173e576d2b, 0x1]))) (.fork (.leaf 0x19a94f3539b) (.leaf 0x4f45295))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4495123) (.leaf
      (words [0x6a27ac7ba1e680b7, 0xceb437ecb2929d0a, 0xf94fcf3c84f1d3af, 0x74ef13904dc91753,
      0x4f653c13eb4f593c, 0x39748588961c53e1, 0x187a5d]))) (.leaf 0x5d6174e5d10c7923e07cc)) (.fork
      (.leaf 0xe9535a4d5f) (.leaf 0x2e9c8932224752))) (.fork (.fork (.leaf 0xeab27ec9dd) (.leaf
      (words [0xf822bc82f1ec0750, 0xca5f27a49e124c48, 0xe80b892ca8b2829a, 0x93c4cde02ed8ba22,
      0x190416503b3ce0f1, 0x6161953c92bb4a95, 0x8325e7779558745d]))) (.fork (.leaf 0x163f4aed24d)
      (.leaf 0x12952e8cb5a2d40b3c2c7c9f527a80b7)))) (.fork (.fork (.fork (.leaf 0x94f208c751)
      (.leaf 0x3c60b9929989312038807)) (.fork (.leaf 0x12674054fdb)
      (.leaf 0x1f9e4f793c74644de033609eb))) (.fork (.fork (.leaf 0x49c4b2b)
      (.leaf 0x13c337ecde63780b33)) (.fork (.leaf 0x1e755dbd745)
      (.leaf 0x4f453cc4624ea22ed8ba22cacb1f29ac9f5))))))

/-- A part of `db6_8`. -/
def db6_8_192 : Bank ℕ :=
  .fork db6_8_190 db6_8_191

/-- A part of `db6_8`. -/
def db6_8_193 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eec7b9)
      (.leaf 0x13e437c0bb62e8cb992cd0b20298ca09)) (.leaf 0x1abd664597d)) (.fork (.leaf 0x538cb3d)
      (.leaf 0x79ddc1270213c14a0115429b4a4d27a49e1))) (.fork (.fork (.leaf 0x3fe47c3)
      (.leaf 0x123735f4c51)) (.fork (.leaf 0x15014144fef) (.leaf 0x119145c116e416504537b0797))))
      (.fork (.fork (.fork (.fork (.leaf 0x4afd2bb) (.leaf 0xdfa2ca8a7729d0a08))
      (.leaf 0x176e5d90da523e87ce)) (.fork (.leaf 0x161d37b4d9b)
      (.leaf 0x10573798cde3348bad2ca4a7627d47b0))) (.fork (.fork (.leaf 0x1035295c9e9)
      (.leaf 0x461917d37c0b342c7ca61)) (.fork (.leaf 0x1e774af5295)
      (.leaf 0x129533609ea1e980b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3670d9a)
      (.leaf 0xba22ca4a74298479d)) (.leaf 0x90023d88ec2388889)) (.fork (.leaf 0xfeb319cc3f)
      (.leaf 0x4a58de62e38b3527d49eb22d47a0))) (.fork (.fork (.leaf 0x44ec909) (.leaf 0x831ccd9))
      (.fork (.leaf 0x188d4615135) (.leaf 0x4a54de02cc8b28298c7a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1115) (.leaf 0xde62e60a62)) (.leaf 0x4040db832307dd)) (.fork (.leaf 0x15173cd4ebb)
      (.leaf 0xeb82ccc9eb))) (.fork (.fork (.leaf 0x1997298ca39)
      (.leaf 0x12a54a752973f60fd23798b8e298c8b4)) (.fork (.leaf 0x1e5553cd4e7)
      (.leaf 0xf0e37e8ba227ac8b5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca61)
      (.leaf
      (words [0xef27a88af1e74107, 0x4a6c29a8a6128209, 0xed4bad2e74b292c7, 0x93f7cdee37a8ce32,
      0x17445b904540f103, 0xb13d74aa92a4463d, 0x621187e5d6175258, 0x1fa37e65e55])))
      (.leaf 0x10523c98dfa2e8881b)) (.fork (.leaf 0x189b2edcb5d) (.leaf 0x12a037c0b9828249f5)))
      (.fork (.fork (.leaf 0x198f1fec7dd) (.leaf 0x3c98dfa2e889eb)) (.fork (.leaf 0x20cd4195051)
      (.leaf 0x4f093c04a5916e3c88eb63a88e9c3798ba22e38b3327ac8b0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x186861998646189860) (.leaf 0x83392bc4a8129a462516e3ac8de62e38b292c709ea))
      (.leaf 0x2ca89fe1e9809b)) (.fork (.leaf 0x11913ce4ea5) (.leaf
      (words [0x6127848b41eb0798, 0x8dfa37b0de62e88a, 0xaa129a411103b3f3, 0x94f593d54f313c84,
      0x1f8])))) (.fork (.fork (.leaf 0x139928e4a09)
      (.leaf 0x4f2129c45d117245c116c3c38df42e48b8a2998a5e22ec797)) (.fork (.leaf 0x175f4f6d381)
      (.leaf 0x4a54ba327d49eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x404d011)
      (.leaf 0xfd837c4b8f2ca4a7629d09f4)) (.leaf 0x117a45c11663124798)) (.fork (.leaf 0x6674c93)
      (.leaf 0x3ae0eae3a908bf))) (.fork (.fork (.leaf 0xba729ec9bd) (.leaf
      (words [0x223b87a71e6075d, 0xca6727ec9e8271c9, 0x198c522e64b262c7, 0xa37c0d73337ccd93,
      0x61411d03b3c68ea, 0xb94ec4a7917d440d, 0x58b162258614f653, 0x5362118705d19744,
      0x20be7e85f9e7e49e]))) (.fork (.leaf 0x15134ae523f) (.leaf 0x833529545f4ba329d49ea)))) (.fork
      (.fork (.fork (.leaf 0x1acf041c0df) (.leaf 0x1f7c0df)) (.fork (.leaf 0x11754124fd1)
      (.leaf 0x20cc79d13c64140df83798b8829a8a0927fc9ea1e58099))) (.fork (.fork
      (.leaf 0x117d2e8cb1f) (.leaf 0x4f0cde63780ce31e88107)) (.fork (.leaf 0x18795d2570f)
      (.leaf 0x53d93704460ba32e3cb3d2cac8e4))))))

/-- A part of `db6_8`. -/
def db6_8_194 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90b) (.leaf 0x2ed8ba32ca0a74))
      (.leaf 0x3f78eb23618c5a2cb87ab)) (.fork (.leaf 0x5cc4b53)
      (.leaf 0x66999a266813cd4e6129d49ad13f29b4a38280c9fb))) (.fork (.fork (.leaf 0x13751f0c7b1)
      (.leaf 0x3f58fcc2c4caff2bd48bb)) (.fork (.leaf 0x1763416d001)
      (.leaf 0x13c24a791912e64b3228249f0)))) (.fork (.fork (.fork (.fork (.leaf 0x5435509)
      (.leaf 0x188461f987c61e987858b162a5899612578d053410d00431cc7b0030809a))
      (.leaf 0x5d8974e5d117305c9971c496112c3b500c3)) (.fork (.leaf 0x7e84df1)
      (.leaf 0x23f88f423a88e0))) (.fork (.fork (.leaf 0x48fc9fb) (.leaf 0x118645f4b1f)) (.fork
      (.leaf 0x150d4f85373)
      (.leaf 0x5dad7644f952ae440cfd63cbced63b48cd23148b2627ec9f827809de1e9c7a0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b84edf) (.leaf 0x37e8a7729d079d))
      (.leaf 0x189a5db96425458a87)) (.fork (.leaf 0x5864c73) (.leaf 0x1e744f0129440f0a61))) (.fork
      (.fork (.leaf 0x14e724cc8e7) (.leaf 0x4ac519133789f5)) (.fork (.leaf 0x1fa1464d173) (.leaf
      (words [0xbc22c875b041c09b, 0x4a6329309f527ac8, 0x7dcdf036f0d7f2ca, 0x845d516744e8dfa3,
      0x9a054314f04e8939, 0x59ad26b319b06699, 0x1f976b81adc6b]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c1) (.leaf 0x8b4)) (.leaf 0x3c80f1630d48ae)) (.fork (.leaf 0x187f3c84ee1)
      (.leaf 0x12ad))) (.fork (.fork (.leaf 0xea92c94b07) (.leaf 0x13bc45e8df43798de0)) (.fork
      (.leaf 0x1e5f589d615) (.leaf 0x1e7279a1e555cf92a537c4bb62e3cb3c2c7ca7529b49eb)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e7cb9d) (.leaf
      (words [0xea27a07cc1ee079d, 0x4a612810a0227c89, 0xe8cb292c84a7429b, 0x43b78ec43a80df12,
      0x4d411903b3f94fd, 0x1137e4de91794185, 0x54053d74f1d38e4e, 0x5d5d6174858b161c,
      0x20be79d5e]))) (.leaf 0x4e0925644a8da631e88f5)) (.fork (.leaf 0x1e5d2e74b89)
      (.leaf 0x174e58894f6496124e49110003fd8fec2edcba32d68b35))) (.fork (.fork (.leaf 0x3a8c8b3)
      (.leaf 0x14f649111183b00bad2e3cb3d)) (.fork (.leaf 0x161345a5125)
      (.leaf 0x10063b68c822d587d5)))) (.fork (.fork (.fork (.fork (.leaf 0x79d5e73) (.leaf 0x9ea))
      (.leaf 0x44d912c44891183f38ea22c78799)) (.fork (.leaf 0x13b13c0ceb7)
      (.leaf 0x620575f5d493db4f5537e415d0003fe8fe5))) (.fork (.fork (.leaf 0x5894a6b) (.leaf
      (words [0xfe27f09e627807a3, 0x8b342c7ca7629989, 0xeb0b9d2e50b922d6, 0x23380cd230a8bb22,
      0xeab37ecdee3790ce, 0x50f233c5ced53ac8, 0x410d0003fe8fe53f, 0xa548dd185416904c,
      0x94ec4f6d2b94ac92, 0x9a5875588961853d, 0x7e65f967]))) (.fork (.leaf 0x1e754fa53c3) (.leaf
      (words [0x6b27ac8f823b8109, 0xba32e64b3c2caca, 0x140ce33290c9a324, 0xf493924844b11224,
      0x3d44e1137a4aa129, 0x99618584950c53c1, 0x62417525d1173e58, 0x20c37e55f89])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x45fd17d) (.leaf 0x4ef918945a8a7428107ab))
      (.leaf 0x8311f9879b0cd3)) (.fork (.leaf 0x110b361cd73)
      (.leaf 0x12964a5118845c4dfa37c0de03360ba32ca4a6027d48b5))) (.fork (.fork (.leaf 0xef3290c9e1)
      (.leaf 0x13d74f1d2a64a9529545c4bb62984a08)) (.fork (.leaf 0x186f4a4d261) (.leaf
      (words [0x2b1f087b01e700b7, 0xcb992e3cb472cccb, 0x7c0ce23218c7c2ed, 0x64f41295448911c3,
      0x58b161a58613d]))))) (.fork (.fork (.fork (.leaf 0x2cf47b9) (.leaf 0x13bc4a40de0)) (.fork
      (.leaf 0x12b9417cfdb) (.leaf 0x4644ba22cc8a60))) (.fork (.fork (.leaf 0x12b92ec4b25)
      (.leaf 0x20cc4f0d2a64a4916737c0ba32cd0b2a29d48b5)) (.fork (.leaf 0x20c35d95759)
      (.leaf 0x4a8516e37a8bb629d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_195 : Bank ℕ :=
  .fork db6_8_193 db6_8_194

/-- A part of `db6_8`. -/
def db6_8_196 : Bank ℕ :=
  .fork db6_8_192 db6_8_195

/-- A part of `db6_8`. -/
def db6_8_197 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e987a41e887a0)
      (.leaf 0x13ac4e893984a0127649b0bb52e8ca6d29589e9)) (.leaf 0x20c3623587f)) (.fork
      (.leaf 0x13d52e8cb33) (.leaf 0x13c33780b1e))) (.fork (.fork (.leaf 0x3f4c7a1)
      (.leaf 0x66f19ba66e19b4)) (.fork (.leaf 0x13eb419cfe5)
      (.leaf 0x4a7d19145f11704598f2437c0dec3788a6227d47a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4aad2a5) (.leaf 0x5448f353b30eca3afc0b7)) (.leaf 0x13ea4f80d8728207b0)) (.fork
      (.leaf 0x14e7378cd91) (.leaf 0x11753798b992ca49f5))) (.fork (.fork (.leaf 0x40049eb)
      (.leaf 0x118545f51753f94df02d68b512cacb1f2984a09)) (.fork (.leaf 0x1d4b4afd28d) (.leaf
      (words [0x8f2d6ca6127bc8bf, 0x4ea53218c722eb4b, 0xb78ed43b40ece3ab, 0x2459d1284490f0f3,
      0x29e4a2928049d926, 0x173e58492bc4aa1, 0x5d497485d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3364cd5) (.leaf 0xdfa2ca4a74298479d)) (.leaf 0x13da4ab91823348951)) (.fork
      (.leaf 0xeb3316cc33) (.leaf 0x20c37e5df8b61ed74f5430a75))) (.fork (.fork
      (.leaf 0x103924c48b9) (.leaf 0x1642366ccd92d208f01f100b7)) (.fork (.leaf 0x176f464d12f)
      (.leaf 0x15163364b3e23987ba)))) (.fork (.fork (.fork (.fork (.leaf 0xfe1)
      (.leaf 0xdf12cccb2a29a8a6327d07a7)) (.leaf 0x7521d3e37e0dee3790dd9295892a)) (.fork
      (.leaf 0x14f13c74ebf) (.leaf 0xea537ecb2a2c7c7a3))) (.fork (.fork (.leaf 0x61c4a61) (.leaf
      (words [0xae22447a31e8009b, 0x8a7428149e627208, 0x378c5030a4b2429d, 0xe3ab0ea637d0d753,
      0x2374130fd43ad4ea, 0x4a95]))) (.fork (.leaf 0x174353ad4af) (.leaf 0x58ad17b44909f5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x290ca41) (.leaf 0x37e8bb62e88a7429ac79d))
      (.leaf 0x103a3c38de22e28805)) (.fork (.leaf 0x18752e64b59) (.leaf 0x13d737a8de02c7c9e1)))
      (.fork (.fork (.leaf 0x174920447c9) (.leaf 0xb302c98b1c2bf8af4)) (.fork (.leaf 0x1f93415d043)
      (.leaf 0x13d44a5517c3ab4dfa37e0df02cd0a7629d48b4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x175a5d617565d51752) (.leaf 0x1759)) (.leaf 0x8902218750)) (.fork
      (.leaf 0x11733c54ea5) (.leaf 0x129f37c49f41e64109))) (.fork (.fork (.leaf 0x4dd4a05)
      (.leaf 0x2e7cb982e5894524ec891)) (.fork (.leaf 0x174f4f2d385)
      (.leaf 0x4f912954624f0f2ed8ba32cc89eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfee3fb0fea3fa0fe6) (.leaf 0x163858d93774ad12b24940cd22ca47a2))
      (.leaf 0xf203c58f0c30cc8ae)) (.fork (.leaf 0x61d4c83) (.leaf 0x7b01ea87a5))) (.fork (.fork
      (.leaf 0x21f7256c951) (.leaf 0x17584e110002edcb992d44b2b)) (.fork (.leaf 0x14ef4a5d247)
      (.leaf 0x117a45acf193c4cea23a70798)))) (.fork (.fork (.fork (.leaf 0x1883)
      (.leaf 0x7e81f9637d8df430aca6a)) (.fork (.leaf 0x116740ecfcd) (.leaf 0x4644de733607a6)))
      (.fork (.fork (.leaf 0x457cb21) (.leaf 0x7e253c84f0cdf63798de1338cb8e2cd48b51e80798)) (.fork
      (.leaf 0x20cd58f5627) (.leaf 0x401cff827ac0b9))))))

/-- A part of `db6_8`. -/
def db6_8_198 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e3) (.leaf 0xbb62e3cb2829d0a6d))
      (.leaf 0x3f40ea42c80797)) (.fork (.leaf 0x162d2e8cb47)
      (.leaf 0x7e81d2a4f2929e4191050412504640c8a6d29349e922fc109))) (.fork (.fork
      (.leaf 0x12851ff47a1) (.leaf 0x833a0c64f953d64af52a937e8df4)) (.fork (.leaf 0x174f4114ffb)
      (.leaf 0x464517045b8dec2ca4797)))) (.fork (.fork (.fork (.fork (.leaf 0x52914a2)
      (.leaf 0xb992e3cb2a29dca0927d479c)) (.leaf 0x20c682f0df9)) (.fork (.leaf 0x7994de1)
      (.leaf 0x17585d3974431f8c7c23e07cc))) (.fork (.fork (.leaf 0x116f299c9ef)
      (.leaf 0x8325f9c7e49e7137acb892998a62298082f)) (.fork (.leaf 0x14ef4f05371) (.leaf
      (words [0x3322e08b520147a7, 0x49fb27ac9de271c9, 0xcc8b2629a0a66298, 0x53148b9c2e54b8a2,
      0xeb437c4dbc3378cd, 0x3103c40e8fd63cb4, 0x4a95295462506141, 0x6c7031ae05d21384,
      0x21f77e51f9279dde])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ae4eb5) (.leaf
      (words [0x4e2d308f81f307ad, 0x116944bced431f0b, 0xf953864e1137e496, 0x85d397305c9971c4,
      0x175]))) (.leaf 0x61d974a58794f237a8a6d)) (.fork (.leaf 0x53c4c65) (.leaf 0x104537a8b92)))
      (.fork (.fork (.leaf 0x4e44903) (.leaf 0x20c97e8d3eb4f5d03e3f8ca77)) (.fork
      (.leaf 0x1f8b45ed171) (.leaf 0x12953780b98)))) (.fork (.fork (.fork (.fork (.leaf 0x4de40b9)
      (.leaf 0xde1)) (.leaf 0x622975e58c8a7d)) (.fork (.leaf 0x176b3cdced3)
      (.leaf 0x7e5d29a464517537accd82c8079c))) (.fork (.fork (.leaf 0xd7f2c9caff)
      (.leaf 0x79c52ae40eccde2eccafc2bc8a0828189bc22c07ad)) (.fork (.leaf 0x176958f55d9)
      (.leaf 0x13d64f413cc3798b2a2c7ca6328209eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d44b4f) (.leaf 0x20c882f9e5d7954dec2e70b9429c0a682984107))
      (.leaf 0x1370491111831a08e1)) (.fork (.leaf 0x7494b93)
      (.leaf 0x1639586150949391223cc0f283b08df02eb4b5a2d407bb))) (.fork (.fork (.leaf 0xba7253c891)
      (.leaf 0x7e5929e461917045b916c45a0b1f29ac79c)) (.fork (.leaf 0x150145f5119)
      (.leaf 0x4a54de02ca0a7528207a2)))) (.fork (.fork (.fork (.fork (.leaf 0x1d227481d1e7471d1a)
      (.leaf 0x2e60b292c789ea)) (.leaf 0x7d81ec07a603080b8)) (.fork (.leaf 0x12bf3ce4ead)
      (.leaf 0xdfb3364b342caca6127fc7a6))) (.fork (.fork (.leaf 0x57c4a39) (.leaf
      (words [0x911e987a41d4c099, 0x4a7627809dc26fc8, 0xcacb1f2c48aff2bd, 0x92e2cb5a2cc0b2f2,
      0xcd930a4bb22eacb9, 0x28eba37ecded337c, 0x3fd8ff03c4ced43b, 0x4640290044000ffa,
      0xd252492105341210, 0x88961858492b54a5, 0x5d397445cf96245, 0x830187c61e975]))) (.fork
      (.leaf 0x1d434f953b1) (.leaf 0x587529f4939248))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45ad167) (.leaf 0x4fa0fe237c4ba32e3cb3327d079c)) (.leaf 0x66b99a46668c9324287de))
      (.fork (.leaf 0xf2137d4d5f) (.leaf 0xde62eb4a7629889ff27d49df))) (.fork (.fork
      (.leaf 0x3b2c9df) (.leaf 0x79b5e5561e550453d54e641650073fb8fec3c64f1335acbad2cf0b132bf49e1))
      (.fork (.leaf 0x17494a6d25b) (.leaf 0x117e2e64b8f2c8479c)))) (.fork (.fork (.fork
      (.leaf 0xa69204475d) (.leaf 0x4148f2637e8ba2)) (.fork (.leaf 0x12a1411cfd9)
      (.leaf 0x20cd4f593c24ef92954644dfa2e64a77))) (.fork (.fork (.leaf 0x129b2e4cb25)
      (.leaf 0x13c34a44deb379cbb727d08b5)) (.fork (.leaf 0x1f995d95751)
      (.leaf 0x13cc4a80df02c849f5))))))

/-- A part of `db6_8`. -/
def db6_8_199 : Bank ℕ :=
  .fork db6_8_197 db6_8_198

/-- A part of `db6_8`. -/
def db6_8_200 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d5)
      (.leaf 0x3ac8ea82c4caff2bcc8af)) (.leaf 0x1f977505d2b)) (.fork (.leaf 0x150d2eacb3d)
      (.leaf 0x4f593d04aa4dfa))) (.fork (.fork (.leaf 0x111f1efc797)
      (.leaf 0x7e71f9279550393f3cf1837acb94299893a)) (.fork (.leaf 0x16234114ff1)
      (.leaf 0x119145b904537b0797)))) (.fork (.fork (.fork (.fork (.leaf 0x13a44e893a04e7939c)
      (.leaf
      (words [0x1a2e64a7429a0798, 0xd0484118fd83f48f, 0xa792934625174414, 0x253d93cd4f292a84,
      0x7e5187a5d3962]))) (.leaf 0x1d4274e0ddb)) (.fork (.leaf 0x17353774da7)
      (.leaf 0xede3b50eca3b00bad2e3ca6d27fc9f5))) (.fork (.fork (.leaf 0x110327ec9f1)
      (.leaf 0x1e775cf94f0459d0613218c7c2c7ca6127a47c51ec009a)) (.fork (.leaf 0x1f974acd2a1)
      (.leaf 0x1f983cb4f1c3c68f143364107))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde3)
      (.leaf 0x188461f987a4e392623b78b992e3cb5b2c84902)) (.leaf 0x100c4008ff83fb89e5)) (.fork
      (.leaf 0x45b4c47) (.leaf 0x3b78ed43b28ec03798bad29d8a6227fc9f5))) (.fork (.fork
      (.leaf 0x493c8ef) (.leaf 0x95b2224750)) (.fork (.leaf 0x1c0145d5157)
      (.leaf 0x12a04a54de72ccca6227d47a41e887a0)))) (.fork (.fork (.fork (.fork (.leaf 0x1183)
      (.leaf 0x4de8df131d0b982d1c7a6)) (.leaf 0xfd63f30d6a30f88b9)) (.fork (.leaf 0x16273c84ecb)
      (.leaf
      (words [0xee22d47aa1e88107, 0x4a7029a0a0828189, 0x38cbb62e98b9c2e2, 0xf3accdf437acde23,
      0x185459d064417903, 0x51e744f912b0463d, 0x7e])))) (.fork (.fork (.leaf 0x1d2d29b4a59) (.leaf
      (words [0x2a2ca0a6027ac7b0, 0x8de63788bad2e38b, 0x5e91663c58eb63a8, 0x84a912a04a792924,
      0x4aa92a]))) (.fork (.leaf 0x1e75545d4e7)
      (.leaf 0x1e554f553d04f0918645f10483f40eb63a88df037b0b2a2c80b1f29b48be)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2bd4af3) (.leaf
      (words [0xfb37a8de21e98796, 0x504940ecfd83f38d, 0x9d9262496124e413, 0xc4af12a04a292804,
      0x13d04ef93b]))) (.leaf 0xa0427e89f02720887)) (.fork (.leaf 0x6b34b95)
      (.leaf 0x4aa92a14a58f2137e8dea2e389eb22d47a3))) (.fork (.fork (.leaf 0x1e692094807)
      (.leaf 0x53e14f653c1119410cfec3f3cf193b08ec03a84e97)) (.fork (.leaf 0x1297458d103)
      (.leaf 0x16224de8ff62edcba32d1cb2b)))) (.fork (.fork (.fork (.fork (.leaf 0x624588f) (.leaf
      (words [0x2128247a61e7409a, 0xc682e3cb5a2cccb, 0x4b11223b50ea231f, 0x2496124e45f51724,
      0x831574e587161]))) (.leaf 0x3710c9829009141fa00df)) (.fork (.leaf 0x12653b84eaf)
      (.leaf 0x61e974e58894f640290003fd8fec2ed4b3529d49ff))) (.fork (.fork (.leaf 0x13cb29aca09)
      (.leaf 0x41210463c64e9737c0dee35a4d61)) (.fork (.leaf 0x187d4f35391)
      (.leaf 0x8315622586137a4488ff63b28bb72d1cb2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4125045) (.leaf
      (words [0x512984a081f300c3, 0x4eb33690c7c2edcb, 0x290044000fe53c8, 0xa496125245d512c4,
      0x3c74e2137c4dc925, 0xd1632544d3eb4f59, 0x5d31748590963c58, 0x79d574e])))
      (.leaf 0x54014f653b0c6523907b8)) (.fork (.leaf 0x7e44cd9) (.leaf 0x1fec7e9))) (.fork (.fork
      (.leaf 0x3744a4d) (.leaf 0x4f452bf4aacce3)) (.fork (.leaf 0x161d4a7d24d)
      (.leaf 0x1622586137a4488eca37e8c722d1cb2b23b80b9)))) (.fork (.fork (.fork (.leaf 0x1e67)
      (.leaf 0xb892974931)) (.fork (.leaf 0x118d417cfd1) (.leaf 0x119137e8cd82e3ca6b))) (.fork
      (.fork (.leaf 0x124f2d1cb2b) (.leaf 0x79553c94f0ceb63798b8e27807aa)) (.fork
      (.leaf 0x1e555d25747) (.leaf 0x13cc2ed8ba32cc8b2a2c7ca6227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_201 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27249c7)
      (.leaf 0x13de4f413cd4f293ac4e893984e1137a4dc0eb6)) (.leaf 0xff63b28c722d187bf)) (.fork
      (.leaf 0x17532e8cb4d) (.leaf 0x4640df03780b1f27e09e1))) (.fork (.fork (.leaf 0x13dd20947ad)
      (.leaf 0x7e2de5f)) (.fork (.leaf 0x187b411d00b) (.leaf 0x4644a0927fc7a6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x588d621) (.leaf 0x5874dec2e3ca7427a80c3)) (.leaf 0x7d81f387c41ec07a6))
      (.fork (.leaf 0x11033abce9d) (.leaf 0x150d4dd5184321c9f4))) (.fork (.fork (.leaf 0x49749ff)
      (.leaf 0x4f812b54a9917a411903c3f38dfa37b8cd82e88b1f27847b0)) (.fork (.leaf 0x16274f55377)
      (.leaf 0x4a551662cc89eb22f879c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c74f19)
      (.leaf
      (words [0xe622e88b81f087ba, 0x9f227a49dc23c08, 0xcc8b2929d0a6a27d, 0xa3aa8c722d18b3c2,
      0x3724af8fdb3b50ec, 0x2161253c13844df1, 0x17525d]))) (.leaf 0x4ed13aa4e813962cbc7ac)) (.fork
      (.leaf 0x16373364c73) (.leaf 0x4644bad2e64b8f2cd0b2029d0a09278479c))) (.fork (.fork
      (.leaf 0x174d24f48f7) (.leaf 0x117d45cc79c)) (.fork (.leaf 0x20cd464517f)
      (.leaf 0x12a64a54b342ca4107)))) (.fork (.fork (.fork (.fork (.leaf 0x584c0b9) (.leaf 0x114b))
      (.leaf 0x1d287478cab24a07fc)) (.fork (.leaf 0x1e733cdcf0f) (.leaf 0x7e81f9637c0b98))) (.fork
      (.fork (.leaf 0x10392e24b11) (.leaf
      (words [0x6022d47a61e80798, 0x8ba32e78b282c7ca, 0xad4df037b0ce230a, 0xa4f0d2a14a591683,
      0x13e]))) (.fork (.leaf 0x1f8958b561d) (.leaf
      (words [0x7527d49eb24088f8, 0xcb8f2d18b3c2cd4a, 0x9892584948df72e8, 0xa61d174e5d2173e4,
      0x20c8830d87]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30f8c3c)
      (.leaf 0x14fc53c8fef3f94fdb3b00c6a31a0b3c1ee07ae1e9079d)) (.leaf 0x4e6126c4500dbc3240909))
      (.fork (.leaf 0x1f9f2eccb95) (.leaf 0x1290378cc2a2e38b8c2c90b1a27209bc))) (.fork (.fork
      (.leaf 0xecf23d48b5) (.leaf 0x1622586124e4488eca2eb4b47)) (.fork (.leaf 0x16374625123)
      (.leaf 0x2ce4afd)))) (.fork (.fork (.fork (.fork (.leaf 0x7e8df9f) (.leaf 0xbad))
      (.leaf 0x44b10003b50c7c2d407c91eb87a4)) (.fork (.leaf 0x13cb3c54eb9)
      (.leaf 0x833d3d04ef523945eceaa3364b992cd0a6c28249f527a88b41e9c7a21e80797))) (.fork (.fork
      (.leaf 0x5cd4a53) (.leaf 0x13e04f792b54164f2e3ca0eb53ac8eaf334cc292bfc8b5)) (.fork
      (.leaf 0x1fa14fad3cb) (.leaf
      (words [0x4524cc8f823b0805, 0x4b462cd4a7527ac9, 0x4b11183c4cc682eb, 0x45cf962649612444,
      0xe6d5d9574e5d2174, 0x830d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x494524b) (.leaf
      (words [0xaa1e9c7a21e800b7, 0x4a0223988bf1ee87, 0xcf0b332c84a74298, 0x43afceaf3a8cc862,
      0x5e3f94ede3b28ec, 0x1924345f11724191, 0x4e3938b4e1137e49, 0x8454595125441390, 0x18])))
      (.leaf 0xbb22ea0afd26f8892)) (.fork (.leaf 0x12413644d7d)
      (.leaf 0x61c174458614ec37c0bad2e649ff27d49e1))) (.fork (.fork (.leaf 0xf2129c49db) (.leaf
      (words [0xb21ec07a21e80107, 0xca6a29849ea22d08, 0x7e8de13360bb629d, 0x33c98f243c40f0a3,
      0x17e45c5168459905, 0xf93c74a992a54621, 0x7e65e7761]))) (.fork (.leaf 0x18874aa525d)
      (.leaf 0x7e89fa07e6929c4a692924108df637a8b9f2e20b1e28109fe22d07b01eb07a6)))) (.fork (.fork
      (.fork (.leaf 0x3a74797) (.leaf 0x40f903c40e9038)) (.fork (.leaf 0x13c140fcfe3)
      (.leaf 0x13d64f092bf4a992a44a7d04629ac7a7))) (.fork (.fork (.leaf 0x138f2d6cb35)
      (.leaf 0x13d54f312ba4a9929245a8f263c68dfa37c0b3429ac8bf1e9c107)) (.fork (.leaf 0x1e5f61fd871)
      (.leaf 0xbb629d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_202 : Bank ℕ :=
  .fork db6_8_200 db6_8_201

/-- A part of `db6_8`. -/
def db6_8_203 : Bank ℕ :=
  .fork db6_8_199 db6_8_202

/-- A part of `db6_8`. -/
def db6_8_204 : Bank ℕ :=
  .fork db6_8_196 db6_8_203

/-- A part of `db6_8`. -/
def db6_8_205 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d7475b) (.leaf 0x13cc4a84de72ed8a75))
      (.leaf 0x1f99623d87b)) (.fork (.leaf 0x13c52e54b33)
      (.leaf 0x4f513c34a4516a37e8df02e8cb292c78a6d29808b4))) (.fork (.fork (.leaf 0x3b547cd)
      (.leaf 0x54595145449510)) (.fork (.leaf 0x13e54184fdf) (.leaf 0x11912e648bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a7d29b) (.leaf 0xb982cc8b2a2c7ca74)) (.leaf 0x12b84ab8d7d27e07a0))
      (.fork (.leaf 0x14a53674d93) (.leaf 0xde72ca4a6a28089f5))) (.fork (.fork (.leaf 0x3fe49e9)
      (.leaf
      (words [0x4c27d48fb20447cb, 0xcde131e8c782d38b, 0x1110424004ffe3c5, 0xe4e0916744b90484,
      0x7445cf97325ca171, 0x17645d397485d19]))) (.fork (.leaf 0x1be74a1d27d)
      (.leaf 0x45fd05322fc79d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3270c9a3260c96)
      (.leaf
      (words [0xf227687cc1ee079d, 0xcb2929d0a6d29849, 0xb10ec03a80df12e8, 0xb3c70ede3b50eca3,
      0x17c40f903c3f94fd, 0x20c579d53d74619]))) (.leaf 0x13d24a9917a37d8945)) (.fork
      (.leaf 0xda531e4c29) (.leaf 0x4a40dfa37d89eb22b87ac))) (.fork (.fork (.leaf 0xff923c48bf)
      (.leaf 0x187f29d0a70)) (.fork (.leaf 0x175b45f512d) (.leaf 0x615cdcd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3c54109) (.leaf 0x1f984f413bc4a4918445e0f1c3c68eb93ab8eac3a988ae1ea87a2))
      (.leaf 0x14e253614ce531137049111183fb0ec031a08e3)) (.fork (.leaf 0x14e73c3cec1)
      (.leaf 0xeae3ab0b2a2ca07a3))) (.fork (.fork (.leaf 0x5d9ca87)
      (.leaf 0x21f5419105e414cf2137eccde30ccba627208ae)) (.fork (.leaf 0x161d53c54a5) (.leaf
      (words [0x992cf0b3527ac7b1, 0xdf0338cbb52e8cb, 0x98925845d10463ce, 0xa54513d04e112bc4,
      0x1fa3621187]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x281ca05) (.leaf
      (words [0x827a89e620147a6, 0x8bb52e98b3c2cd4a, 0xadcea537b0de0337, 0xf458911c3f7cf133,
      0x3c84aa9262493918, 0x8961254494eb4f91, 0x621187a5db562c58, 0x1e55])))
      (.leaf 0x10103b90db832307df)) (.fork (.leaf 0x617cb5b)
      (.leaf 0x4f513ca4e393844de8fe22edcb33))) (.fork (.fork (.leaf 0x162720647c1)
      (.leaf 0x48dd10b316cc49)) (.fork (.leaf 0x1e5d4135039) (.leaf 0x5db976423e87ce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d0d741) (.leaf 0xa74))
      (.leaf 0x79d1d206fd1ac861c174458613c04a5103c)) (.fork (.leaf 0x11693c44ea5)
      (.leaf 0xde62eb4a7629889ff27d49e1))) (.fork (.fork (.leaf 0x12a929d49ff)
      (.leaf 0x11904130df02c7c9ea)) (.fork (.leaf 0x17434efd383)
      (.leaf 0x4f1929545ccdec37a8cde27b87a21e8079c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f64fd7) (.leaf 0x4ad12b2495c8f61e8c0c3)) (.leaf 0xb9e2e50b8a2bd4892)) (.fork
      (.leaf 0x17633364c7d) (.leaf 0x61e974e58894f645f8ede3b50eca3b00bad2e64b8f2cd079c))) (.fork
      (.fork (.leaf 0x1f89251493b) (.leaf 0x20c882f9f897974dfb29c0805)) (.fork
      (.leaf 0x14e74a4d23f) (.leaf 0x1e7448dd167440cde12eb4b8e2cb8a082818a021ea8798)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5dac0c3) (.leaf 0x13c0)) (.leaf 0x20c037dca72251881a)) (.fork
      (.leaf 0x11233fdcfd1) (.leaf 0x83313d44aa0f1c2e8ca75298c9ff))) (.fork (.fork
      (.leaf 0x452cb1f) (.leaf 0x13c34a4d1693c50de63784ce32e38b8b2c7c9f522d4798)) (.fork
      (.leaf 0x20c358d5627) (.leaf
      (words [0x6027f89fc27ac8b5, 0xb1f29c8a6a29a0a, 0x7c0dee2ed8b2b2ca, 0x41290483c84ea23,
      0x3c24aa517c45d105, 0x13d64f31])))))))

/-- A part of `db6_8`. -/
def db6_8_206 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8)
      (.leaf 0x4f311744134b982e3cb3527a87a7)) (.leaf 0x9e627709c826f875b)) (.fork
      (.leaf 0x161d2e64b45) (.leaf
      (words [0x5f2958a0327ec82d, 0xcdf8379cce329b4a, 0xad52954a1102e3cd, 0xd4ef53b64ec12b94,
      0xd3e74a9d2874913c, 0x21f57e75d4a7521])))) (.fork (.fork (.leaf 0x12491f147a1)
      (.leaf 0x40f8f123798b8e)) (.fork (.leaf 0x173b40bcffb)
      (.leaf 0x4f7d19145a1154452914037acb2a)))) (.fork (.fork (.fork (.fork (.leaf 0x4f853db)
      (.leaf 0x53e14f653c937049111893cb4f193b08ec033647bb)) (.leaf 0x83220be37d4a702510818)) (.fork
      (.leaf 0x705cdd3) (.leaf 0x5d116184f20df12ca4a7529b49f52780799))) (.fork (.fork
      (.leaf 0x115f295c9f5)
      (.leaf 0x54593eb491124044610613fb8fec3f7cebf3a5ccde31a0c6631908e41ed87b4)) (.fork
      (.leaf 0x20cf4afd2ab) (.leaf 0x4a5516637c09eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3abcea9) (.leaf 0x16132988a60)) (.leaf 0x61b174058514e83780a63)) (.fork
      (.leaf 0x14af31ecc67) (.leaf 0x4a50b992cd4b2929dc9f527ac7a3))) (.fork (.fork
      (.leaf 0x4dd48f1) (.leaf 0x48dcc5b30acb1c27c0798)) (.fork (.leaf 0x1e774645163)
      (.leaf 0x1f964a54de73780bb72e88b99)))) (.fork (.fork (.fork (.fork (.leaf 0x4a44099)
      (.leaf 0xb95)) (.leaf 0x186c5d016143780a5f)) (.fork (.leaf 0x17533c84ed5)
      (.leaf 0x1e744f092b04ab92ac45a8de32eb4b992ca0b201ec07ad))) (.fork (.fork (.leaf 0xc852d64af5)
      (.leaf 0x7e812a64a9129e3c64dee37b4de63788bad2c7ca66298ca0828188b51eb4109)) (.fork
      (.leaf 0x20c3542d503) (.leaf 0x4f412a537c0bb62cc89eb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cfcb3b)
      (.leaf 0x1e755909640539d06140ecff83fd8fde3f50fca337cc7431c89ea27a09c7))
      (.leaf 0x3f78fd43f28d6830f08bb)) (.fork (.leaf 0x704cbab) (.leaf 0x624176458e150c))) (.fork
      (.fork (.leaf 0xb4d23d4891) (.leaf 0x4f2d173)) (.fork (.leaf 0x14ef45ad11b)
      (.leaf 0x12a04a54de02e60a7527ac8b51e9c109)))) (.fork (.fork (.fork (.fork (.leaf 0x6fa1be6)
      (.leaf 0x13cb4f0929645b8fca3798b8e298c9ea)) (.leaf 0x7ce1f107ba1e70098)) (.fork
      (.leaf 0x12ab3c94ead) (.leaf 0x3c6cdfa37d8a6b))) (.fork (.fork (.leaf 0x53dca6b) (.leaf
      (words [0xa61e9075302d8099, 0x9dc26fc8911ee87, 0xc48aff2bd4a76278, 0xb2cc0b2f2c98b1f2,
      0xcd930a4bb22e64b8, 0x50eba37ecded337c, 0x4010ff63fc0f133b, 0x52414d048411900a,
      0x162258492b54a5d2, 0x1f187a5d1173e589, 0x20c06]))) (.fork (.leaf 0x1af34fad3a5) (.leaf
      (words [0xe4206c7b11e60750, 0xc9ff27c09e024cc8, 0x34cb9e2cb8b1c280, 0x33f78f1b3c3cce33,
      0x4e64a952a14a4d10, 0x950053c94f053b1, 0x7e49e6d795550d54, 0x82f9f97])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x114c45291484519144) (.leaf 0x2e60b2a29d0a08))
      (.leaf 0x621187a61c0c8524087d6)) (.fork (.leaf 0xec7366cd5f)
      (.leaf 0x4f453c64a6d29245b903b37e8dea379cb33))) (.fork (.fork (.leaf 0x3aec9db) (.leaf
      (words [0xba22e082f1ec07aa, 0xa0828189ea27848, 0xca8b2829aca62298, 0x72ed8ba22e80b892,
      0xfdf3ce0f1337d0de, 0xed2a54949126410c, 0x7e49e7279a16194a, 0x20c9]))) (.fork
      (.leaf 0x173f4a4d25b) (.leaf 0x4a54ba32d409ea)))) (.fork (.fork (.fork (.leaf 0xa031eac75b)
      (.leaf 0x197d1fc40df)) (.fork (.leaf 0x129540fcfd9) (.leaf 0x4644cd8))) (.fork (.fork
      (.leaf 0x4a34b29) (.leaf 0x7e852b84a852912edca6d)) (.fork (.leaf 0x1f975d7d749)
      (.leaf 0xdeb3784bb6))))))

/-- A part of `db6_8`. -/
def db6_8_207 : Bank ℕ :=
  .fork db6_8_205 db6_8_206

/-- A part of `db6_8`. -/
def db6_8_208 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7c9)
      (.leaf 0x13d54a992a04a7917f459cf272ed8b8e29d4a0827f89ee1e70798)) (.leaf 0x1d3b6b8dabb))
      (.fork (.leaf 0x14f32e4cb39) (.leaf 0x13c24ae92a14a4519037c0b892c7c9e11ec409b))) (.fork
      (.fork (.leaf 0x402c7d9) (.leaf 0x4f712b04610cd4)) (.fork (.leaf 0x161340ecff1)
      (.leaf 0x37d0dec3788b942e24a7029a0a5e2014107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4df537b) (.leaf
      (words [0xa71e887a00300098, 0xc6829d0a681ee87, 0xa8129e4a4d24645c, 0x25cf93c84ae12a84,
      0x88461f187a61d175, 0x1f9e7e51]))) (.leaf 0x67099b836eca3624287de)) (.fork
      (.leaf 0x162b37dcd9d) (.leaf 0x37ecdf1))) (.fork (.fork (.leaf 0x104729ac9eb)
      (.leaf 0x3fc4b47)) (.fork (.leaf 0x1f954ac529d) (.leaf 0x129533609ea))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x373cdcd) (.leaf 0xdfa2e88a0927fc9e122fc79d))
      (.leaf 0xc8631f0c7231a09c9)) (.fork (.leaf 0x11013144c47) (.leaf 0x13d637e8a7727fc9f5)))
      (.fork (.fork (.leaf 0x458c933) (.leaf 0xc7323b08ea)) (.fork (.leaf 0x19a145cd13f) (.leaf
      (words [0x7529a89f527847a7, 0xdf02eb4ba32e64a, 0x5b91673c84f1d3a8, 0x253c94ec53993c24,
      0xe5561d174f586161, 0x830df9779b5]))))) (.fork (.fork (.fork (.fork (.leaf 0x451c0df)
      (.leaf 0x4e152b948dcfd43b70eb53ab8c2a2c90a0527807a31e8009b)) (.leaf 0x4158cd22e98823)) (.fork
      (.leaf 0x16213c64ec9) (.leaf 0x3f88eb62cd47b0))) (.fork (.fork (.leaf 0x1ad329b4a43)
      (.leaf 0x7e89fa07e692bb4ab929d4110f1c3c68f143ab8dec3378b2a29b0a6a27f88ae)) (.fork
      (.leaf 0x1e6d54254e7) (.leaf 0x79b5e5562417445d0173e58e14f153b14e652bcbad2e64b3c)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a71) (.leaf
      (words [0x6a2984a0827bc79d, 0x4b292c80b1a29dca, 0x14cdee37b0bb62e7, 0x74ae52a445e916e4,
      0x7e6587e53c13d]))) (.leaf 0x10623cd8cde2ec882f)) (.fork (.leaf 0x66d4bad) (.leaf
      (words [0x76298c9ff27a87a3, 0x8de13360bad2e38a, 0xaa92963c88f1237b, 0xc7e81f9079d13ea4,
      0x20c])))) (.fork (.fork (.leaf 0x1be91ff47f3) (.leaf 0x1c126fd12804550df029349df)) (.fork
      (.leaf 0x1243445d103) (.leaf 0x12a44a54df437acde63780b332ca07a2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18866211882620187e) (.leaf 0x2ed8b982e3c9ea)) (.leaf 0xc742d208f01f100b9))
      (.fork (.leaf 0x124d3b24eab) (.leaf 0x4f58dfa2e8cb322caca77))) (.fork (.fork
      (.leaf 0x13bf297ca05) (.leaf 0x1f9679a974e5d1162258614f653b12a145c916a3798b992c7c9eb)) (.fork
      (.leaf 0x18734f0d391) (.leaf 0x12952e389eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40fd039) (.leaf
      (words [0xe622fc7ba1ec40b7, 0xcb212984a0824088, 0xafceb93a8cc862d6, 0xc45c8ede3b28ec43,
      0x3724991262493917, 0x5951254415084fad, 0x187a587161254]))) (.leaf 0x13d04f193bc316c7aa))
      (.fork (.leaf 0x7994cd9) (.leaf 0xd8735d4b291e8009b))) (.fork (.fork (.leaf 0xc5327ec9c9)
      (.leaf 0x1f964a78a6b27d49e1)) (.fork (.leaf 0x16134a4d249)
      (.leaf 0x45ccde62e8cb8f2c80a6c2988a08)))) (.fork (.fork (.fork (.leaf 0x706c0eb)
      (.leaf 0x20ce7e89e763388ce0)) (.fork (.leaf 0x117d412cfd1)
      (.leaf 0x4fa13d44aa529045d0b8e28249f527a87a7))) (.fork (.fork (.leaf 0x11912edcb1f)
      (.leaf 0x13c337ecde63780ce327d4107)) (.fork (.leaf 0x1d375d4d73b)
      (.leaf 0x53b12444460ba32e64b3d2cd48e4))))))

/-- A part of `db6_8`. -/
def db6_8_209 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a)
      (.leaf 0x14ec45a512d448d11a3790a6229809ef)) (.leaf 0x3fa8ebe3648c662ce87b5)) (.fork
      (.leaf 0x173f2e3cb51) (.leaf 0x4a74deb3144b982e58b27))) (.fork (.fork (.leaf 0x13ab1fcc7ad)
      (.leaf 0x620562629d40b9)) (.fork (.leaf 0x187140ed005) (.leaf 0x4f2929e4644ded)))) (.fork
      (.fork (.fork (.fork (.leaf 0x57915e2) (.leaf 0xfd03a90b201e7079a))
      (.leaf 0x7049bfe6fd173058114d84a011543bf00eb)) (.fork (.leaf 0xfef3aece97)
      (.leaf 0x31d0b4823c07c4))) (.fork (.fork (.leaf 0x494c9f9)
      (.leaf 0x12a645e905337e8cd92e88b1f)) (.fork (.leaf 0x16194f0537b)
      (.leaf 0x53992954625166419905e40e8fe33f6cf0f3360c512c7c9eb22d479c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3c4cf11) (.leaf 0x4af91922e9cb322ca4a7427989dc1e68796))
      (.leaf 0xf023be0eee3b90b07)) (.fork (.leaf 0x589cc6f) (.leaf 0xb992e3cb352ca07ad))) (.fork
      (.fork (.leaf 0x162b251c8ed) (.leaf 0x13d64a9918745f4ea22e64b1f)) (.fork
      (.leaf 0x20c5460517d) (.leaf 0x4aad2953780b35)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53cc107) (.leaf 0x1385)) (.leaf 0x14fc53c8c6723807b4)) (.fork (.leaf 0x1e553c54f13)
      (.leaf 0x1f974f1919145d4cd8))) (.fork (.fork (.leaf 0xf152e64b07)
      (.leaf 0x13c3379cb3522d47a7)) (.fork (.leaf 0x1e7558f5613) (.leaf
      (words [0xf827d09eb22d4109, 0xa5e2820a0627e89, 0x7c4bb62e38a7029b, 0xf4a591793c50df43,
      0x79ad3e04f5929]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eccbb1)
      (.leaf 0x61e9870590d51254413e54e390614010fe53b78c862e8cb502cf0b2127fc79d))
      (.leaf 0x1386496912e31f88fb)) (.fork (.leaf 0x1e772edcb8f) (.leaf 0x62153d54e29388))) (.fork
      (.fork (.leaf 0x3adc8b3) (.leaf 0x1e84797)) (.fork (.leaf 0x162745f511f)
      (.leaf 0x117c45c915e455114a44d912c4488fce)))) (.fork (.fork (.fork (.fork (.leaf 0x7e5df95)
      (.leaf 0xbb6)) (.leaf 0x4460fec3b00c682cf07b71eb87a4)) (.fork (.leaf 0x13c93c64eb5)
      (.leaf 0x7e591752edcb992ca8a7729ac9ff))) (.fork (.fork (.leaf 0x58c4a7d)
      (.leaf 0x4a9905337eccd92edcb1f)) (.fork (.leaf 0x1f914f853c9)
      (.leaf 0x1e68797de553c3cde73378a5e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464d18d)
      (.leaf
      (words [0xba22e07aa1e5c0b9, 0xca7428249f424148, 0xf38ea037b0b8f2cc, 0x33f88fd83f58fd23,
      0x29b4995237448905, 0xf13914df12a84a99, 0x621187058b16264e, 0x1fa0])))
      (.leaf 0x8321f9c79c0cdf256082c)) (.fork (.leaf 0x1163379cd73)
      (.leaf 0x379cb292c84a0227d479d))) (.fork (.fork (.leaf 0xf1129849e1) (.leaf
      (words [0xba22e08af1ea8107, 0xa0627e49ea27848, 0xe98b3529a8a69282, 0x737b8dea35accde2,
      0x393f7cf1d3c3ceb, 0x212bb4a9529f4a4d, 0x53b94ec4f913d74e, 0x8461f987261c14f6, 0x79dd8])))
      (.fork (.leaf 0x18754a6d263) (.leaf 0x5cf962658713bf4e413863218c7c2984a051ec40c0)))) (.fork
      (.fork (.fork (.leaf 0x31a47bb) (.leaf 0x3c98f243c88f20)) (.fork (.leaf 0x138b401cfdf)
      (.leaf 0x79d129e4a5103c3364bac2ca4a61))) (.fork (.fork (.leaf 0x137b2d1cb35)
      (.leaf 0x7e813d04f0d2913f88dec379cb3229ac9ff27847a61e907a2)) (.fork (.leaf 0x20cf5dbd75b)
      (.leaf 0x13cc2ed8a75298c9eb))))))

/-- A part of `db6_8`. -/
def db6_8_210 : Bank ℕ :=
  .fork db6_8_208 db6_8_209

/-- A part of `db6_8`. -/
def db6_8_211 : Bank ℕ :=
  .fork db6_8_207 db6_8_210

/-- A part of `db6_8`. -/
def db6_8_212 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eb47ab)
      (.leaf 0x1e7779b59b066999964e612b14a4d26e49b12682eb4a3927fc9e9)) (.leaf 0x20cd6265885))
      (.fork (.leaf 0x13e92ed4b33) (.leaf 0x87d5f9d7e5dd3e74ad061412502c2ed495924a88bf))) (.fork
      (.fork (.leaf 0x3f8c7b1) (.leaf 0x2e78b942e28892)) (.fork (.leaf 0x14f3410cfe9)
      (.leaf 0x6fd1ac8667119145f11683c90f1029b0a61)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4acd2b1) (.leaf 0x1fa15cf961253993c149392443c70f133a8cde029d0a6b27847a6041c0b7))
      (.leaf 0x163c58c8d9b23a87be)) (.fork (.leaf 0x15d93694d9b)
      (.leaf 0xdfa3798cd92ca4a7629d49f5))) (.fork (.fork (.leaf 0x101528ec9e9) (.leaf
      (words [0x992d40b3c2caca09, 0x8ff93f94ede2edcb, 0xf453c84f1138844d, 0x861c174f58b13db4,
      0xfa17e2588461f987, 0x833d]))) (.fork (.leaf 0x1e6d4acd295) (.leaf
      (words [0x5a2d40b3329847a6, 0x8ead3a94bb72e3cb, 0xb38eca3b10ec03ae, 0x5464d1673c3ced43,
      0x162c54013e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35a8d68)
      (.leaf 0x1e7558b16264de8eca3364b992d1cb2129849ff)) (.leaf 0x13ea4af9192338895b)) (.fork
      (.leaf 0xedd3214c35) (.leaf 0x4a852952e38a7427ac7a3))) (.fork (.fork (.leaf 0x44648e7)
      (.leaf 0x188a5d79632)) (.fork (.leaf 0x187b45cd137)
      (.leaf 0x48dd19244351033a84cd22eb0a0527d09f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x409c0eb) (.leaf 0x13c23798a6327fc79d)) (.leaf 0x83320c274d1c086b719b037d4a74))
      (.fork (.leaf 0x14ff3c8cebf) (.leaf 0x12963798a6328249f5))) (.fork (.fork (.leaf 0x61f4a6b)
      (.leaf 0x41210464111042)) (.fork (.leaf 0x19b954254c3) (.leaf
      (words [0xb62e64a7427d47b0, 0x916e4490fe33780b, 0x3992b44ab92a54a6, 0xc61d563858b14ec5,
      0xe6d7955d347021ad, 0x83220c37e25]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x295ca53) (.leaf 0xc6e2d088ea1ef80b9)) (.leaf 0x10423c58dea2e48811)) (.fork
      (.leaf 0x188b2e9cb57) (.leaf 0x4f5cde02c7c9e1))) (.fork (.fork (.leaf 0x187520447d3)
      (.leaf 0x1e6a4ef12bf4a549ff)) (.fork (.leaf 0x1fa1419d047)
      (.leaf 0x4a8116737c0b342ca8a6d28248bf1ec07a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d95761) (.leaf 0xb9d)) (.leaf 0x27808b4)) (.fork (.leaf 0x117f3c9cea5)
      (.leaf 0x13d74a7cdf12e88109))) (.fork (.fork (.leaf 0x4dfca09)
      (.leaf 0x4a992924a41170414cdfb3364bb72e60b1f29b49fe27f093b2244798)) (.fork
      (.leaf 0x17534f55383) (.leaf 0x129d4a550483c48f0e3ab0ea83a98df42e70b8f22f88b0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3fe4ff7) (.leaf 0x4e10fdb37c4a7729d0a6a28209ea))
      (.leaf 0x1052412103e30f48be)) (.fork (.leaf 0x6214c87) (.leaf 0x48dd10d35d4b1d))) (.fork
      (.fork (.leaf 0xb1d27c49bf) (.leaf 0x1e5f540105340ecfef298493323908bf)) (.fork
      (.leaf 0x14fd4a95241) (.leaf 0x4a54bad2ca49eb)))) (.fork (.fork (.fork (.leaf 0x19ab)
      (.leaf 0x2e70b922e20890)) (.fork (.leaf 0x116f410cfcb) (.leaf 0x13ca4644cd82e647a6))) (.fork
      (.fork (.leaf 0x116d2e64b1f) (.leaf 0x4f0ceb837988b51eb47a0)) (.fork (.leaf 0x21f558f5633)
      (.leaf 0x13d14f311883798bb62c7ca75298c9eb))))))

/-- A part of `db6_8`. -/
def db6_8_213 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f7) (.leaf 0x2ed8b8f2ca0a74))
      (.leaf 0x3f68eae2ca87a1)) (.fork (.leaf 0x16432edcb49) (.leaf
      (words [0x4327d49e924a8893, 0x4dfa37c0ddc29b4a, 0x5cd05a412503c3f4, 0x74a939c4a792704,
      0x1fa])))) (.fork (.fork (.leaf 0x12b120947a3) (.leaf 0x4f40de13174c2b2e38b8c2cd0b321eb07aa))
      (.fork (.leaf 0x17534134fff) (.leaf 0x4f7d19128249f4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53b54eb) (.leaf 0x29d09f4)) (.leaf 0x12b24a792944a0127649b125849392443ab0099))
      (.fork (.leaf 0x7e44ded) (.leaf 0x24108fa23c08e6))) (.fork (.fork (.leaf 0x117929c49ef)
      (.leaf 0x1fa074a9bfe6b4987a5d396224f1d1704118dec)) (.fork (.leaf 0x14f34f15371) (.leaf
      (words [0xa52cac8051e700b7, 0x8fdb3cbcebe3ae8e, 0x8f918f4625118444, 0xa58614eb4db92954,
      0x1e6c58f961])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b34ecb)
      (.leaf 0x1626587138b4e1137e45a51254030fee3f94b4627a89e81f6079d))
      (.leaf 0x188a5d796325418a7d)) (.fork (.leaf 0x1505334cc6b) (.leaf 0x4638cd827f87a6))) (.fork
      (.fork (.leaf 0x4f3c947) (.leaf 0x20c882f8df729c094424f480f)) (.fork (.leaf 0x1f994625175)
      (.leaf 0x49e926637e8df035fcb29295c0ea)))) (.fork (.fork (.fork (.fork (.leaf 0x13bb)
      (.leaf 0x7a1)) (.leaf 0x453914444e8b1f)) (.fork (.leaf 0x187b3c6cedf)
      (.leaf 0x4f213c64f1129e4644df037b4de63360b992c8079c))) (.fork (.fork (.leaf 0xde12e24afd)
      (.leaf
      (words [0x1f28208b51e88798, 0xde1338ccd62e2cb, 0xf903c3cb8f283ae, 0x64ad529348dd1854,
      0x1e7]))) (.fork (.leaf 0x1d37589d60f) (.leaf
      (words [0xbf23b880f1f08107, 0x4a7529b49f527ac9, 0x938dea2e3cb3c2cd, 0xe4f5525c49612524,
      0x1f8b61f973]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e34b89)
      (.leaf 0x7e8d76f5d3974c5d213eb4f1d3844e0937e)) (.leaf 0x137c494112431d08eb)) (.fork
      (.leaf 0x74fcbad) (.leaf
      (words [0x327807b11e8c107, 0x4b352ca4a7529a4a, 0xc28ea537c0ba32e6, 0x844490463c70f103,
      0x12c4499122447111, 0xd52a54a79185459d, 0x4fad3dd4f553ca4a, 0x18584950c53b14e6,
      0xdf8b79b57445cf96, 0x830dfa37e5])))) (.fork (.fork (.leaf 0x3224903) (.leaf 0x8ba22c0892))
      (.fork (.leaf 0x1517464d11b) (.leaf 0x539929545a8de02ca0a7729aca5d27d07a2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7951e52) (.leaf 0x61fd753)) (.leaf 0x27909da27189bc1eb87a41e6875b))
      (.fork (.leaf 0x13853b54eb9) (.leaf
      (words [0xff1e987a41e7079a, 0x8b2a2c78a74298c9, 0x9b117e45d0cd92e3, 0x64a8528a4a012764,
      0xbfe6b499a64af12a, 0x1])))) (.fork (.fork (.leaf 0x5864a61)
      (.leaf 0x187e61f187a61d13d04e21053412104640290043f947ac1ea8109)) (.fork (.leaf 0x1e5f4f3d3bd)
      (.leaf 0x20cc7e2574958b13d44aa10502e8cb992d18b3c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45d5171) (.leaf 0x151649192422cf4a741f100c0)) (.leaf 0x7009bf86fb8ca5)) (.fork
      (.leaf 0xffd3694d69) (.leaf 0xb2129dca6d27d479c))) (.fork (.fork (.leaf 0x3b3c9e1) (.leaf
      (words [0x627e47aa1e90797, 0xb1f29c0a6b2820a, 0x79cbb62e24b2a2ca, 0xd45c50433ce0f133,
      0x5004f912bb4a9517, 0x5575258b16265861, 0x8325f947e49e7279]))) (.fork (.leaf 0x17634ad5259)
      (.leaf 0x833d63858690493fe4b4822fc7c4)))) (.fork (.fork (.fork (.leaf 0x2c7c79d)
      (.leaf 0x6b84baa)) (.fork (.leaf 0x12a5412cfdb) (.leaf 0x4a551912e88b3329849fe))) (.fork
      (.fork (.leaf 0x12a32e7cb2b) (.leaf 0x16224938ff62edcba32d1cb35)) (.fork
      (.leaf 0x1fa35db574f) (.leaf 0x13cc2ed8a7527d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_214 : Bank ℕ :=
  .fork db6_8_212 db6_8_213

/-- A part of `db6_8`. -/
def db6_8_215 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2018804)
      (.leaf 0x4f40de62ca4b20298c79c)) (.leaf 0x1f8b797de55)) (.fork (.leaf 0x57c4b47) (.leaf
      (words [0xf927a89c9256481b, 0xca7529b4a5f280c9, 0xed4ba32c9cb1f2a1, 0xb3f58df5379cde02,
      0x18d461504d412503, 0xd93b04aed2b54aad, 0x74f9d2874913cd4e, 0xf57e75f9779dde5f, 0x21]))))
      (.fork (.fork (.leaf 0x113b1f74799) (.leaf 0x83092a845f0f242e8ca77)) (.fork
      (.leaf 0x162d4144ff7) (.leaf 0x20cc4aa519137b0b2027d4797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f0d3bf) (.leaf 0x2ca8a7427d09ea)) (.leaf 0x79d1e6a378ca60)) (.fork
      (.leaf 0x5d74da5) (.leaf 0xf263c90f203c3cdf429d48ae))) (.fork (.fork (.leaf 0x44749f1)
      (.leaf 0x1fa04f8529e461917045b916c45a10462c7ca6b)) (.fork (.leaf 0x1fa14af52a1)
      (.leaf 0x12954598df027ac8be1e9879c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4def)
      (.leaf 0xa7429b0a6127fc79d)) (.leaf 0x1264496925049189f9)) (.fork (.leaf 0x125f320cc51)
      (.leaf 0x13cc37c0a6d27fc9f5))) (.fork (.fork (.leaf 0x49b490d) (.leaf 0xb511f287c8)) (.fork
      (.leaf 0x1e5545d5163) (.leaf 0x12a04a7929a4a54de02e64b3329aca62297c9f41e8079c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1253030c099) (.leaf 0x5d396224e10df12e607a6))
      (.leaf 0x13884970903)) (.fork (.leaf 0x163f3cdcec9) (.leaf
      (words [0xf022d47a01e70798, 0x8b352ca8b282c709, 0x378cdc2ed8b982e5, 0x3ad4eb237b0deb3,
      0x3cd4ac12ae461517, 0x4f41])))) (.fork (.fork (.leaf 0x1f9329eca67)
      (.leaf 0x8331fa07e652a84a9129e4a7116a3c64dee3378bad2e38b1f29808b5)) (.fork
      (.leaf 0x1f97542d4f7) (.leaf 0x7e8d87a5d396224f413c24a5904640f8eb62ed8b992ca8b2029dc7aa))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c7cb1d)
      (.leaf 0xdfa2ed8ba229ac9ff1e9879c)) (.leaf 0x2cb8b242c68afc2bc8893)) (.fork (.leaf 0x6b9cbab)
      (.leaf
      (words [0xab2e54b2f24f48e4, 0x8ca43268c9031a0b, 0xa5cce03364cd632b, 0xd3c8cec23b00eba3,
      0x2a541350493fb0f2, 0x950053d94f053b1, 0x7e2550454])))) (.fork (.fork (.leaf 0x21f520b4823)
      (.leaf 0x4fa92be4648ce2)) (.fork (.leaf 0x139744fd10d) (.leaf 0x4a912953780b2827ac7a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x19a866999a466899a0) (.leaf 0x2e60b8f2ca89ea))
      (.leaf 0x3770cb0296092c)) (.fork (.leaf 0x12973c4ceaf) (.leaf 0x11742e8cb8f27d079c))) (.fork
      (.fork (.leaf 0x5314a39) (.leaf 0x7e658705d1161c53c0ede3b50b3c2cacb1f29ac7ba1e980b7)) (.fork
      (.leaf 0x187f4f55391) (.leaf 0x1e554abd2a54a54932))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10664191062418105e) (.leaf
      (words [0xf41f587cc1ea80b7, 0x4cd22d6c90223d88, 0x99126245d51363ff, 0x4ef13904e213874,
      0x8705d397444f593d, 0x61e987861d1]))) (.leaf 0x58a161e5850c6f23a87be)) (.fork
      (.leaf 0x830ccd7) (.leaf 0x127b3144a4d))) (.fork (.fork (.leaf 0x37bca6d)
      (.leaf 0x1e5f7954807)) (.fork (.leaf 0x16274a95251)
      (.leaf 0x7e78df13788bac2ea8b9e2e28a6829789332218750)))) (.fork (.fork (.fork (.leaf 0x20cb)
      (.leaf 0x3a54d612c1caf5)) (.fork (.leaf 0x12473fbcfdb) (.leaf 0x119137e8cd82e88a60))) (.fork
      (.fork (.leaf 0x12632d6cb2b)
      (.leaf 0x4f453cc4a4517b40f903a3f50fd237ecdec3364bb72cc8b2b27d47a6)) (.fork
      (.leaf 0x1e6b5d95745) (.leaf 0xbb62e8cb3227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_216 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27a49e5)
      (.leaf 0x176c54014f64fa13704af10614031006338cbb52d68b5027a47a6))
      (.leaf 0x3ff0ed03690c782d307c9)) (.fork (.leaf 0x17632eacb51)
      (.leaf 0x4fa13d44f2938e4e1137a3f88b33))) (.fork (.fork (.leaf 0x14e720147b7)
      (.leaf 0x3f8ca07)) (.fork (.leaf 0x187f413500d) (.leaf 0x4a9529548dcc2b2cc87b1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58e5633) (.leaf 0xb8f29d09ea))
      (.leaf 0x151454014f653894d853393704910fec)) (.fork (.leaf 0x111b3b0cea5)
      (.leaf 0x1375321c7ba))) (.fork (.fork (.leaf 0x127b29349ff)
      (.leaf 0x20cc8319fa079d1190462517a40f0fce37d0dec3378bad2e88b1f29dc9e1)) (.fork
      (.leaf 0x162f4f5d37d) (.leaf 0x4f5129545f0df12e389eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf303cb8f2c3ca8f28) (.leaf
      (words [0x6a28209ea23987ba, 0x8c722d18b3c29d0a, 0x5c8fdb3afcdec37a, 0xb4dc929e4a492904,
      0x7525d214f04e1137, 0x6211]))) (.leaf 0x1d2c7001ad466a0b93)) (.fork (.leaf 0x172b3284c7f)
      (.leaf 0x12443b00bad2e64b8f2cf4b21))) (.fork (.fork (.leaf 0x188b253c8ff)
      (.leaf 0x83092be4aad19245e90533f88fdc3f60fd22e8809b)) (.fork (.leaf 0x13b34a1d237) (.leaf
      (words [0xf822248111e9879c, 0x9f427ac9df24f48, 0xe54b3229d4a67282, 0x830d4bab2ea0ba62,
      0xf243c5cdec3364c6, 0x792b249891863cb4, 0x5d1161853d94ec4f, 0x997e5987a61c174e, 0x8315f])))))
      (.fork (.fork (.fork (.fork (.leaf 0x58ec0b7) (.leaf 0x1399)) (.leaf 0x3cd0d5f27688ae))
      (.fork (.leaf 0x1f973cbcf1b) (.leaf 0x119145d4dfb3360b98))) (.fork (.fork
      (.leaf 0x11252d1cb1f) (.leaf 0x13c94f0ceb82e38b3522d47a0)) (.fork (.leaf 0x1f9758e561d)
      (.leaf
      (words [0x5e24088b01f587ad, 0x4b462cf0b1f29d4a, 0xb80eda379cce32e6, 0xe45c51664118f223,
      0x87a61c13d14f2929, 0xa1e55624187e61f1, 0x79]))))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31acc67) (.leaf
      (words [0x2129d0a6127fc79d, 0xdf131e0c652cf0b, 0x1350043f94f353b5, 0x74e393844df90604,
      0x51653993eb4f5d3c, 0xe98785d397485909, 0x79d5e5561]))) (.leaf 0x4ed928a4578dda32b8927))
      (.fork (.leaf 0x20c92ec4b9d) (.leaf 0x316cc472820a0627c49c7))) (.fork (.fork
      (.leaf 0xf23251c8b1) (.leaf 0x361cc5b)) (.fork (.leaf 0x1743459d12b) (.leaf 0x189a6261894))))
      (.fork (.fork (.fork (.fork (.leaf 0x83360c9) (.leaf 0xce3))
      (.leaf 0x4028ede3218b5a1f4c7ae1e9079a)) (.fork (.leaf 0x13d73c9ceb9)
      (.leaf 0x5848de33674a61))) (.fork (.fork (.leaf 0x5d14a63)
      (.leaf 0x12a6414cdfb2ca8b1f29a89fe)) (.fork (.leaf 0x20c54f853d7) (.leaf 0x18752e64b5c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x496d259) (.leaf 0xdf12e60b2a29d09ea))
      (.leaf 0x3378cd430ac9c8)) (.fork (.leaf 0x12913784d7d) (.leaf 0x27fc9f527807ad))) (.fork
      (.fork (.leaf 0xfcf27cc9eb) (.leaf 0x79d13c84a4103c37c0cde2eb4b1f29a8a6229847a1)) (.fork
      (.leaf 0x187f4aa5265) (.leaf 0x129537c0ce327a87a6)))) (.fork (.fork (.fork (.leaf 0x3a9c7a7)
      (.leaf 0x45a91684599162)) (.fork (.leaf 0x13cb4104fe5)
      (.leaf 0x4af12a84a79262496124e3f60b29))) (.fork (.fork (.leaf 0x4e74b35) (.leaf
      (words [0xb41e9879a1e58108, 0x8a742988a0424308, 0x79cce32e88b892c7, 0x73c64ead37dcdeb3,
      0x3844de93704ae916, 0x553cc4f293c04ef1, 0x4f]))) (.fork (.leaf 0x1f896205877)
      (.leaf 0x2ed89eb))))))

/-- A part of `db6_8`. -/
def db6_8_217 : Bank ℕ :=
  .fork db6_8_215 db6_8_216

/-- A part of `db6_8`. -/
def db6_8_218 : Bank ℕ :=
  .fork db6_8_214 db6_8_217

/-- A part of `db6_8`. -/
def db6_8_219 : Bank ℕ :=
  .fork db6_8_211 db6_8_218

/-- A part of `db6_8`. -/
def db6_8_220 : Bank ℕ :=
  .fork db6_8_204 db6_8_219

/-- A part of `db6_8`. -/
def db6_8_221 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x4a992a44a847a7))
      (.leaf 0x1f99623d875)) (.fork (.leaf 0x13c12e3cb33) (.leaf 0x117e37e8a7728249ff))) (.fork
      (.fork (.leaf 0x3b147c5) (.leaf 0x53194c453094be)) (.fork (.leaf 0x13d7414cfe5)
      (.leaf 0x1e75464516837988bf)))) (.fork (.fork (.fork (.fork (.leaf 0x4a5d293) (.leaf
      (words [0xba1ea87a71e887a0, 0xa6128248e622fc7, 0x218b3c2cccb2129d, 0xa3b10ebf3abcea33,
      0xfe53b78ed43b38ec, 0xd17c45c90644178, 0x4f953d14e4124649, 0xcf61e95165449510, 0x20])))
      (.leaf 0x11924620d7327d079c)) (.fork (.leaf 0x13c937b4d89) (.leaf
      (words [0x527d48911ec4107, 0xba32ca4a75298ca, 0xf94f2137c0cd231a, 0xa40110003fd8fec3,
      0x175459d057411900, 0x2161c54313e04f29, 0x830df9779b574e5d, 0x20cf])))) (.fork (.fork
      (.leaf 0x3fb49eb) (.leaf 0x20c882f8dfb3788b8a29c0a5e24c8818)) (.fork (.leaf 0x19bd4ad526f)
      (.leaf 0x8324f1627688ae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c83)
      (.leaf 0x53d94ec4dc0ba32cf4b2127fc7b8)) (.leaf 0x13c64a6916e37a893d)) (.fork
      (.leaf 0xd893174c2b) (.leaf 0x12a14a54c482ca47a3))) (.fork (.fork (.leaf 0x3f748bf)
      (.leaf 0xa71221c753)) (.fork (.leaf 0x175345f5129) (.leaf 0x61d4deb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b440c1) (.leaf 0x2e60b3329889f4))
      (.leaf 0x40b8f023758caa1ff47d61f307c21ee07ae1e9079a)) (.fork (.leaf 0x14af3b3cec1)
      (.leaf 0x1f987e40de12ed8ba3))) (.fork (.fork (.leaf 0x5d64a77)
      (.leaf 0x7e812a6414cde62eb4b342caca6b27d47ad)) (.fork (.leaf 0x1613539d4a5)
      (.leaf 0x830df977e2574f588961c584950c49391223fd8ba32e64b3c2cd4a75)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27fc9fb)
      (.leaf 0x7e79f94621187e61d17525cf94e64a9905337a8de029ac8bf1e9879d))
      (.leaf 0x100a3b78c862d687d5)) (.fork (.leaf 0x614cb5b) (.leaf
      (words [0x7729847aa1e987a3, 0xf0a3a90dec2e3ca, 0xf0fe23f60f263c4, 0x64a8117b45cd1684,
      0x4f413c])))) (.fork (.fork (.leaf 0x162120447c1) (.leaf 0x20cc4a9918945f4a74)) (.fork
      (.leaf 0x1d2d4125035) (.leaf 0x7e2587b4f453cb4e20a75)))) (.fork (.fork (.fork (.fork
      (.leaf 0x173c5ce97385cd9734) (.leaf 0x37e8a7428207b0))
      (.leaf 0x6bc1adc6b498525c995fa4e8927640780e1)) (.fork (.leaf 0x11693c4cea3)
      (.leaf 0xc4730a4b1d))) (.fork (.fork (.leaf 0x12a129b49ff)
      (.leaf 0x12aa4a992a045f917b45b9168414cdfa3364a7729847aa)) (.fork (.leaf 0x17374ecd381) (.leaf
      (words [0x1f29849eb24cc7a7, 0x8bb42e70b982c90b, 0xf103a3c3cdf12ed, 0x74a95295462504d4,
      0xf9479554e74f953c, 0x21f7833d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfda3f60fd63f50fd2) (.leaf 0x4e413864df13722820a06)) (.leaf 0xb9c2e48b882bcc890))
      (.fork (.leaf 0x5d64c7d) (.leaf 0x4a852953b78ed43b28ec02eb4b992e3cb34))) (.fork (.fork
      (.leaf 0x1e5f251c933) (.leaf 0x118645f516b37e8de62edcb1f)) (.fork (.leaf 0x13e54ae5237)
      (.leaf 0x1f9e4f352952ca49eb)))) (.fork (.fork (.fork (.fork (.leaf 0x174d04240c3)
      (.leaf 0x12aa)) (.leaf 0x1e703784a5c24c0804)) (.fork (.leaf 0x11013f54fcb)
      (.leaf 0x119145d4cd8))) (.fork (.fork (.leaf 0x44ecb21)
      (.leaf 0x4f0cf213ae0df72e38b3522d47a0)) (.fork (.leaf 0x1fa1590d623)
      (.leaf 0x7e893e44a6d18f45c4ce3))))))

/-- A part of `db6_8`. -/
def db6_8_222 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c48af) (.leaf 0xbb62cc8a75))
      (.leaf 0x22e08ae2240753)) (.fork (.leaf 0x16132e3cb47) (.leaf 0x12a44640df03780b1f27f89e1)))
      (.fork (.fork (.leaf 0x12411ed47a1) (.leaf 0x833a0c27e89f9679d9e6a3350cd2)) (.fork
      (.leaf 0x163d4184ff3) (.leaf 0x13de4f312a84a8519145d0f2137c0b331e9c7a0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f5d3d5) (.leaf 0x58996123cd4f2137d8ded30d4c292e7ca74277c9471ee8098))
      (.leaf 0x7e89f9837b4a6c)) (.fork (.leaf 0x6714dbf)
      (.leaf 0x58614ec3fc0c8231e0c3329d4a6d276c9c923b88e4))) (.fork (.fork (.leaf 0x1145290c9f5)
      (.leaf 0x12b04ab923f1e887a0)) (.fork (.leaf 0x20cd4af52a9)
      (.leaf 0x4a551783364a741e8c79d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a94ea3)
      (.leaf 0x1163)) (.leaf 0x61b174058514e83780a5f)) (.fork (.leaf 0x4f3cc5d)
      (.leaf 0x15004910fec2edcb992cf4b35))) (.fork (.fork (.leaf 0x4adc95b)
      (.leaf 0x30a89c826f0890)) (.fork (.leaf 0x1e6d461d169) (.leaf 0x12953780b992ccc9f4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x127b03a409b) (.leaf 0xdf12e607a6)) (.leaf 0x4010ffa3fc09e9))
      (.fork (.leaf 0x17513c74ed7) (.leaf 0x13c24ef52ac46451693360b992c809f5))) (.fork (.fork
      (.leaf 0xc5b2cbcaf3) (.leaf 0x1fa079d13c84a711894618ea23784b1f)) (.fork (.leaf 0x1fa354554f7)
      (.leaf 0x4f40df02ed8b992cc89eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b2f) (.leaf 0x7e71e53410cdf13348a66)) (.leaf 0x3ad0eaa3a80d6030d08b5)) (.fork
      (.leaf 0x700cba3) (.leaf 0x12393f58eaa2c987a3))) (.fork (.fork (.leaf 0xa852564887)
      (.leaf 0x13c24a58de62e389f5)) (.fork (.leaf 0x14ed45a5119)
      (.leaf 0x12953780b982ca09e01e88107)))) (.fork (.fork (.fork (.fork (.leaf 0x6bc5aed)
      (.leaf 0x61f8b982e3c9ea)) (.leaf 0x3388bb6)) (.fork (.leaf 0x12a13c74eaf)
      (.leaf 0xbb72eb4a74))) (.fork (.fork (.leaf 0x53bca61)
      (.leaf 0x20c04130dfb2e7ca76276c9bf1f587cc1f087b81eb87a41e68753)) (.fork (.leaf 0x1ac94f053a3)
      (.leaf 0x7e5de6d795550d53c94f053b14e64a8529349009ff))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x113844d913444c9130) (.leaf
      (words [0xeb1ee87b81e680b7, 0x4b5a2cf0b2929d09, 0xf94f213ad0dfb37b, 0x64f1d39145d50533,
      0x174e5d213d]))) (.leaf 0x5d5974c5d08c7f23d87ca)) (.fork (.leaf 0xeb3361cd5f)
      (.leaf 0xc3530acaf5))) (.fork (.fork (.leaf 0xeb528149dd) (.leaf 0x1f897974df42e24a70))
      (.fork (.leaf 0x170f4975259) (.leaf 0x4a54cd82e8cb3327a879c)))) (.fork (.fork (.fork
      (.leaf 0x9ef1e5c75b) (.leaf 0xf203c588ae)) (.fork (.leaf 0x128b40ccfdb)
      (.leaf 0x79d1e644ac12ae46151742eb4ba22984a0927d49eb1e9c797))) (.fork (.fork (.leaf 0x4a0cb29)
      (.leaf 0x13c33798de027d48b4)) (.fork (.leaf 0x1f8b5d4d74b)
      (.leaf 0x4f30bb62cc8a6b27d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_223 : Bank ℕ :=
  .fork db6_8_221 db6_8_222

/-- A part of `db6_8`. -/
def db6_8_224 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147c1)
      (.leaf 0x4f34bb62ca4b2029d4a6d)) (.leaf 0x1e77671599d)) (.fork (.leaf 0x14eb2e2cb3b)
      (.leaf 0x7954a5f24cc819))) (.fork (.fork (.leaf 0x40047cf) (.leaf 0x20ce7e89e75)) (.fork
      (.leaf 0x15e3402cff1) (.leaf 0x79a574e58894f64f7919145c516b416104537c0dec2e64a68)))) (.fork
      (.fork (.fork (.fork (.leaf 0x137c4de93784dd9374) (.leaf 0x13d04f353c1))
      (.leaf 0x18946228db123f87d2)) (.fork (.leaf 0x162137b4d9d)
      (.leaf 0x7481bf46b2129437a8ba32cd4b2929b4a6127d49eb))) (.fork (.fork (.leaf 0x103d29849eb)
      (.leaf 0x4ef92a045f516e414cfe23f70fd83f48dfa37dcdea2e88b2b29dca7429847a3)) (.fork
      (.leaf 0x1f894a9529b) (.leaf 0x79b12ae4a55185459d103))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36c0dae) (.leaf 0x7e59bfe6b499a65d3962253d929e37e8ba228249ff22d4796))
      (.leaf 0x3210c7a31c0c6630a89c7)) (.fork (.leaf 0xffd31e4c3d)
      (.leaf 0x4a5117c3ab0dfa37c0b2929d49f527ac7b1))) (.fork (.fork (.leaf 0x4554921)
      (.leaf 0x83160c27e5988e5d896364f7905a3c90bab2cc8a75)) (.fork (.leaf 0x189b464d139)
      (.leaf 0x7e813ca4a78f1d2e64a6b)))) (.fork (.fork (.fork (.fork (.leaf 0x44a40c1)
      (.leaf 0x589961a5861612459d04d3c84c6e2d1cb1f27d47c2)) (.leaf 0x40e0de02e20805)) (.fork
      (.leaf 0x16173c3cec9) (.leaf 0xfd92caca75298c9ff))) (.fork (.fork (.leaf 0x19a929b4a3b)
      (.leaf 0x118645e917845d512c44891183a88b1f)) (.fork (.leaf 0x1e5553c54ed)
      (.leaf 0x54014ec49111182e64b3d2cd48e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29aca69) (.leaf 0x588961c53d4f1d3afc9e1041c0b7)) (.leaf 0x10583cb0cd42ea0825))
      (.fork (.leaf 0x6684b99) (.leaf 0x103a379cb8f29d88bf))) (.fork (.fork (.leaf 0x1abb1fec7e7)
      (.leaf 0xa71251c753)) (.fork (.leaf 0x20cf419d053) (.leaf
      (words [0x7627f88be22ec107, 0xb9f2e60b332ca0a, 0x120f1837ecdec379, 0x74a5917945990534,
      0xf9a7e413c04aa92a, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x187c61e987861d9874)
      (.leaf 0x18744f50bb62e3cb2a22fc7a6)) (.leaf 0x31a8b3e23987ba)) (.fork (.leaf 0x12453aeceab)
      (.leaf 0x129f3a8cdf12e88109))) (.fork (.fork (.leaf 0x13ad2934a09)
      (.leaf 0x7e5917b3c38df637c0b882c7ca6d27ac890)) (.fork (.leaf 0x17694f95381)
      (.leaf 0x116a2eb4ba22e3cb342ca0b1f27d49eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40cd02f) (.leaf
      (words [0x822fc7a61e9079c, 0xcc862d68b212984a, 0x124ed43b28eb937e, 0x8493924849111184,
      0x4e64fad3bf4dc925, 0x39748588961c53c1, 0x20cf79d5e6d5d]))) (.leaf 0x12aa4a8129631447a6))
      (.fork (.leaf 0x1d43338ccab) (.leaf 0x11883cc4eb93abccd8))) (.fork (.fork
      (.leaf 0xc3f279c9c9)
      (.leaf 0x833dfa1794d76f5d617525d217465d117424f453cd4e1137e2edc9332014109)) (.fork
      (.leaf 0x15e34995249) (.leaf 0x12952e8cb3329d49ea)))) (.fork (.fork (.fork (.leaf 0x6fa40eb)
      (.leaf 0x20c47e61e6c3360cd6)) (.fork (.leaf 0x117f412cfcf) (.leaf 0x20c379ad2b34a807a6)))
      (.fork (.fork (.leaf 0x11892eb4b21) (.leaf 0x1e554f253c33c4ceb622d47aa)) (.fork
      (.leaf 0x187f5d4d711) (.leaf 0xdcc3280a4824700eb))))))

/-- A part of `db6_8`. -/
def db6_8_225 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926)
      (.leaf 0x174e54515124af1258463d16944b11263ce0bb62ed4b51)) (.leaf 0x3f88eb62cc87ad)) (.fork
      (.leaf 0x173f2e3cb4d) (.leaf 0x7501d3e334ccb032b8a7d29549c9))) (.fork (.fork
      (.leaf 0x13871f3c7b1) (.leaf 0xfd43aa0d733140c492c907a7)) (.fork (.leaf 0x17694184ffd)
      (.leaf 0x4644dec3798b342ca4a081e58109)))) (.fork (.fork (.fork (.fork (.leaf 0x545d511)
      (.leaf 0x410cfee31a0b8f29d09ea04240b7)) (.leaf 0x19ba669999c5c715f0531126c4500ee8)) (.fork
      (.leaf 0x831cdfb) (.leaf 0xda736740b7))) (.fork (.fork (.leaf 0x49249f9)
      (.leaf 0x1bf46b2199c4a9918445f917a45a0cd92e88a61)) (.fork (.leaf 0x15e34e2d377) (.leaf
      (words [0x227b893322d47aa, 0xa682998a5e2970a, 0xe70b982e58b8a2e2, 0xc2ed8bb42ea0ba62,
      0xde13618d733378cd, 0x78fe33f50eb237c4, 0x4f1d2a5463106641, 0x87d5f944fa93e4])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c1cf05) (.leaf 0x1f964f2929e464d0463c68a6b))
      (.leaf 0xa562930a4228e09bd)) (.fork (.leaf 0x5874c71)
      (.leaf 0x4f0916b45a0fcf37ecb992cd4b1f28247b0))) (.fork (.fork (.leaf 0x1513256c8e3)
      (.leaf 0x117d45a479c)) (.fork (.leaf 0x1fa3464d175)
      (.leaf 0x66c19a64e8128449c123736f0b352ca4a3927d49eb1f787ac)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53540e9) (.leaf 0x8bf)) (.leaf 0x45e116e3124796)) (.fork (.leaf 0x1c173cdcef9)
      (.leaf 0x83312a04a592924a4117e45e917537c0b2a28249ff1ec07a6))) (.fork (.fork
      (.leaf 0xebb2cf4b09) (.leaf 0x3ae0b3427ac7ab)) (.fork (.leaf 0x1e6d58cd613)
      (.leaf 0x4f20de6298c9ff27d49e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea4ba7) (.leaf
      (words [0x6d27a89e8041c0b7, 0x8c702d40b3c29d0a, 0x9890493fb8fe537a, 0x54f1d38e4e1137e4,
      0x88461d961c54494f, 0x1]))) (.leaf 0x1386496912e31f88f7)) (.fork (.leaf 0x1e6d2eb4b8f)
      (.leaf 0x12a14a54dfa2ca47a3))) (.fork (.fork (.leaf 0x3ab48b3)
      (.leaf 0x174e496112c3b50bad2e3cb51)) (.fork (.leaf 0x162345cd123) (.leaf 0x1192463918c))))
      (.fork (.fork (.fork (.fork (.leaf 0x1f987e59f947e49f90) (.leaf 0xffb))
      (.leaf 0x3f78eb23618c5a2cb87d61f307c21ee07b11e9079a)) (.fork (.leaf 0x13bd3c2ceb9)
      (.leaf 0x13eb4ad0dfb3364b99298c7a6))) (.fork (.fork (.leaf 0x58b4a75)
      (.leaf 0x4a94f233aaca7629d09fe27f09dd)) (.fork (.leaf 0x1f974f853c5)
      (.leaf 0x7975e554f913d04ab92a53c3cdf02ed8b992cc8a6c27ac8b5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4625187) (.leaf
      (words [0xba22e07aa1e5c0b9, 0xca7428249f423c48, 0xa80dec37a8b8f2cc, 0x83f58fd23f38ec43,
      0x23744d90533f88fd, 0x2d2a84a9929b4945, 0x621162c58613bc4e, 0x1fa0])))
      (.leaf 0x82f9f927998cd92538822)) (.fork (.leaf 0x113536c4d75)
      (.leaf 0x4598de73360ba32cc8b292c849f5))) (.fork (.fork (.leaf 0xf07295c9e1)
      (.leaf 0x176b4aed25a4961252)) (.fork (.leaf 0x18754a7d25d)
      (.leaf 0x833d7645d19049400cb5122fc0c3)))) (.fork (.fork (.fork (.leaf 0x2d447cd)
      (.leaf 0x3ae0eb63ad0eb2)) (.fork (.leaf 0x13733fbcfe5) (.leaf 0x1e744a5116a3780a61))) (.fork
      (.fork (.leaf 0x136d2ce4b2f) (.leaf 0x4f413c34a9929c4a4917037b0de72eb4b3222d47a6)) (.fork
      (.leaf 0x20cf5dad753) (.leaf 0x7e7518f45e916b4180f143c4cce322d4798))))))

/-- A part of `db6_8`. -/
def db6_8_226 : Bank ℕ :=
  .fork db6_8_224 db6_8_225

/-- A part of `db6_8`. -/
def db6_8_227 : Bank ℕ :=
  .fork db6_8_223 db6_8_226

/-- A part of `db6_8`. -/
def db6_8_228 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e947a3)
      (.leaf 0x1d4a75119c667013ac4e8928049d8bb32e8ca6d2958a3827a482c)) (.leaf 0x20c5623d87f))
      (.fork (.leaf 0x13dd2ea4b31) (.leaf
      (words [0xda22e08b422c88ae, 0x4b2b29b4a6a29889, 0xc58df437c0b9c2e2, 0xd4124fe53f54f193,
      0xe554a8529145cd04, 0x1])))) (.fork (.fork (.leaf 0x3f647a7) (.leaf 0x79b1e6a79a1e64)) (.fork
      (.leaf 0x14e740fcfeb) (.leaf 0x464517c45ad0453784ba729b09f5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12b44ac92b04ab92ac) (.leaf
      (words [0xe029d09e11e980c0, 0xf1c3c68f143c4cd, 0x3c14e64f05244446, 0x25cf951053e14f65,
      0x175]))) (.leaf 0x15105418d9123807b4)) (.fork (.leaf 0x14f337acd91)
      (.leaf 0x20cc621175858b13d44134dfa2ca49e1))) (.fork (.fork (.leaf 0x40349e9) (.leaf
      (words [0xfa3fdcfe529dc109, 0x938841350483ff8f, 0x4593d14f213c44e3, 0xe5d3d632588961c5,
      0x833dfa17e6587]))) (.fork (.leaf 0x1e694ac5293)
      (.leaf 0x58b16124de91674470f0f3b28ec43ab4ea52edcb8f2d68b5029840b7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x338ccdf) (.leaf 0x621187a4e392623b78c862d6cb212984902))
      (.leaf 0x13e64ae918e3378959)) (.fork (.leaf 0xec531c4c33)
      (.leaf 0x13d44a5517c37e8df82e38a7527ac7ac))) (.fork (.fork (.leaf 0x104d25148b9)
      (.leaf 0x8335899620187e)) (.fork (.leaf 0x187145a5139) (.leaf 0x15103198b3a23888e0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3fec0c1) (.leaf 0xde72e60b33))
      (.leaf 0x79c9e6837e0dee379cdda3740dc636f0a5e24c8806)) (.fork (.leaf 0x14f93c74ec3)
      (.leaf 0x4e74b32))) (.fork (.fork (.leaf 0x61d4a69) (.leaf 0x79d118945a4de637909f5)) (.fork
      (.leaf 0x186f53ad4b9) (.leaf
      (words [0x3c2caca6b298c7d6, 0x4ba32e64b502d18b, 0xe3938844d8de02eb, 0xe5cf961c53c14e64,
      0x1e6d795587]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf
      (words [0xef24ec8ee1e9879d, 0x8d742ed4a6929849, 0x1150053ce0ec437a, 0x845c516b44590594,
      0x4f253993eb4af125, 0x4974858b16225451, 0x79ade5561e98745d, 0x1fa079dde74])))
      (.leaf 0x103e3c48de62e38807)) (.fork (.leaf 0x18812e74b57)
      (.leaf 0x3f78fd63f50fcc3f28eb43aa8ea03580b302c98b1c27949c922fc8b1))) (.fork (.fork
      (.leaf 0x175320647cb) (.leaf 0x129f45c116e37b0dea)) (.fork (.leaf 0x1f9d4185043)
      (.leaf 0x4aad2a0459cdf02eb4b502cd0b2a28248bf1ec07a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d8575f) (.leaf 0xdf5)) (.leaf 0xc282bc89c6)) (.fork (.leaf 0x117b3c8cea1)
      (.leaf 0x13d74f1d0534110a77))) (.fork (.fork (.leaf 0x4dfca03) (.leaf
      (words [0xfc27989e02514750, 0x4b1f29c4a6d27f89, 0x7c0cd22ec8bac2e5, 0x649b10433c84eab3,
      0x99c4a9528a4a0127, 0x59f907481bf46b21, 0x1f987e]))) (.fork (.leaf 0x17514f35387) (.leaf
      (words [0x1f29849eb24cc7a7, 0x4bb62ed0b9c2e60b, 0xf0f2d3c3cdf1314, 0x5539d3e54a551894,
      0x1e5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xff83fd8ff43fc8ff0) (.leaf
      (words [0xca3ae4a6123c40b9, 0x925049391244488e, 0x7f15fa57c95f0539, 0x58f163a58196045,
      0xe755d8175e5cfd64, 0x7e8d]))) (.leaf 0xf223c60f0e30d48b0)) (.fork (.leaf 0x61d4c89)
      (.leaf 0x48dd10b440cb2e28087aa))) (.fork (.fork (.leaf 0xb0927749bf)
      (.leaf 0x621187e4f4538e4e210534034fe5)) (.fork (.leaf 0x14f14a75245) (.leaf
      (words [0x7029789e627708b0, 0xde13378b9c2e4ca, 0xcb8ea23a70e9737d, 0x8795518f46251673,
      0x1e6]))))) (.fork (.fork (.fork (.leaf 0x66140e9) (.leaf 0x1fa07e58df637d0a6a)) (.fork
      (.leaf 0x116340e4fd1) (.leaf 0x20cc79d12bc4ac12ae2eb4ba22e64b2929a8a0927fc8bf))) (.fork
      (.fork (.leaf 0x11692e3cb1f) (.leaf 0x4ef117a3798de0)) (.fork (.leaf 0x20c958f5629)
      (.leaf 0x18745d113e14f4518541350493f94bad2d18b3c2cacb1f29d49eb22b87b1))))))

/-- A part of `db6_8`. -/
def db6_8_229 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ed)
      (.leaf 0x104d2ed8b8f2cccb2129d0a6c)) (.leaf 0xfc83a7079b)) (.fork (.leaf 0x163f2eccb45)
      (.leaf
      (words [0xe922fc8af20b0109, 0xa6d2958a0327ec9, 0xec0b932e24b1f29c, 0xb3790ce3334cbb52,
      0xf263c90df837dcde, 0x410494118fd43cdc, 0x4a55284459d06141, 0xb64ec13984ae52b5,
      0xdd3e66c13cd4f293, 0x7d60c882f9f9d7e5, 0x8])))) (.fork (.fork (.leaf 0x129b203c7a1)
      (.leaf 0x83320c279d0bad2e8ca7429808ae)) (.fork (.leaf 0x1749410d003)
      (.leaf 0x13c1464517c45e8dec3798b33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14d053394cc53294c8) (.leaf 0xdfa2e3ca7427d09ea))
      (.leaf 0xa7a2998a5c2920a3e28d09f827b89da)) (.fork (.leaf 0x79d4de7) (.leaf 0x364c0b9)))
      (.fork (.fork (.leaf 0x116d29a49f5) (.leaf
      (words [0xe42a1ca6b297c9e1, 0x91903ce0f193c4cd, 0x3c94ec4aed295494, 0xc6bc19c461c16185,
      0xfa079dde747955c1, 0x7e8d]))) (.fork (.leaf 0x14f14f3536d)
      (.leaf 0x87de0cf79dd63f587137a4624ff63cbcebf3a94b1f22d47a4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3b0cec1) (.leaf
      (words [0xa029ac8bf1ea879d, 0xede3ab4de72e88b, 0x5e1166414cf263c9, 0x4f192a64a8129f4,
      0x88461f97525cf93d, 0x21f77e51]))) (.leaf 0x620975658a94fe37d8a77)) (.fork (.leaf 0x53c4c6b)
      (.leaf 0x129c4a692972e3c9fe))) (.fork (.fork (.leaf 0x4ec492d)
      (.leaf 0x1e744f0d291459cdf7338ca7428207b0)) (.fork (.leaf 0x1f97461d173)
      (.leaf 0x128c4a292824a0127a37e8dd235fc10803ac09b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1393) (.leaf 0x1ec07a6)) (.leaf 0x3c08ef83bb8b09)) (.fork (.leaf 0x18733c4cee1)
      (.leaf 0x7e813ca4a78f263c48dea2e64a6b))) (.fork (.fork (.leaf 0xd9d2d14aff)
      (.leaf 0x87d4889)) (.fork (.leaf 0x187958755e3)
      (.leaf 0x7e2d87e37a8b8f2d18b3c29d4a6d26fc902203c7d6041c0b7)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d74b57) (.leaf
      (words [0x6d29849ff1e74107, 0x8c682e8cb932cf0a, 0x7c4cdf31e0c6e31a, 0x43fe8ff03f94fd13,
      0x3844df937a418500, 0x993eb4f5d3c74e39, 0x589961c545951353, 0x585d49748590962c,
      0x1fa379d5e5561f97]))) (.leaf 0x4da923e44488e5)) (.fork (.leaf 0x74bcb9d)
      (.leaf 0x53b126449691183b80ed63b08eaf2eb4b992cf4b2927809dc))) (.fork (.fork (.leaf 0x31cc8f1)
      (.leaf 0x110b35ccc47)) (.fork (.leaf 0x150b4625119)
      (.leaf 0x79554f253992b84a752953c64f1329ac9e11e80109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d4074f9d3c74e9d38) (.leaf 0x13cb45f4b9827d09ea)) (.leaf 0xdfa37c0ddc37480e0))
      (.fork (.leaf 0x137b3b2ceb9) (.leaf 0x4facdfb3364b2b27fc7a6))) (.fork (.fork
      (.leaf 0x583ca57) (.leaf 0x53d94ec4614f2d2eacb3d2c7c7a6)) (.fork (.leaf 0x1e534f153bf)
      (.leaf 0x53d94ec4dc11182e8cb3d2cac8e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45c516f) (.leaf
      (words [0xf423ec8ba22e079c, 0xda42e3cb3328089, 0xf58fd23f38ece3a8, 0xe44d90533f88fd83,
      0x25b48dd17445c916, 0x1d3804aa12a64a6d, 0x5d1170f4fa13bc4e, 0x621d758])))
      (.leaf 0x6b59acc6b08c9b)) (.fork (.leaf 0xfd735fcd6b) (.leaf 0x4ae8bad27d079c))) (.fork
      (.fork (.leaf 0x3b3c9db) (.leaf
      (words [0xb420447a41e5c75b, 0x4b1f2c4cafd27a48, 0xc4cd6b3218bb62ed, 0x9410d0043ce0f193,
      0x2bc4641171418505, 0x114f853d94f25399, 0x5d4973e589961254, 0x6d795587c61e9874, 0x7e8de])))
      (.fork (.leaf 0x175b4aa5259) (.leaf 0xc8631f0b3d1ec40c0)))) (.fork (.fork (.fork
      (.leaf 0xa7d209475d) (.leaf 0xdbe28e890d)) (.fork (.leaf 0x12a3414cfd9)
      (.leaf 0x4f5d2954644ba2))) (.fork (.fork (.leaf 0x12a12e64b2b)
      (.leaf 0x4a44b9e2e50b892cb8b1a2bf0af2)) (.fork (.leaf 0x1fa35dad749)
      (.leaf 0x61d18704e391362e64b5b2caca7524087d6))))))

/-- A part of `db6_8`. -/
def db6_8_230 : Bank ℕ :=
  .fork db6_8_228 db6_8_229

/-- A part of `db6_8`. -/
def db6_8_231 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fa07e6)
      (.leaf 0x128a4a0127649b115e455114a4500bb62e3ca6d)) (.leaf 0x21f57515d3b)) (.fork
      (.leaf 0x15132eccb3b) (.leaf 0x74dd60f413502f37d4a7527a481b1ec009a))) (.fork (.fork
      (.leaf 0x112d1f3479d) (.leaf 0x459916240f4fcf)) (.fork (.leaf 0x161d410cff9)
      (.leaf 0x833119137b0a74)))) (.fork (.fork (.fork (.fork (.leaf 0x4efd3bd)
      (.leaf 0x17425d0173e45a512d)) (.leaf 0x79d1e6a3784a60)) (.fork (.leaf 0x174937acda7)
      (.leaf 0xdf02e60b2927d49e0))) (.fork (.fork (.leaf 0x444c9f1)
      (.leaf 0x7e65e774f812a64a49290461517d45d4cd83358b1f2984a0828187b0)) (.fork
      (.leaf 0x1fa14af529f) (.leaf 0x20cd83120c24f913d64a4918445b8fe237a8cd42edcb331ea87a2)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x37bcdeb) (.leaf
      (words [0x992e3cb472c849ff, 0x95164de8eca31a0b, 0xd4973e58b1626588, 0xf7e8588461f97585,
      0x20c]))) (.leaf 0x4020ffe3fd0fea35a89eb)) (.fork (.leaf 0x118f337cc49)
      (.leaf 0x7e592bc45c116e3f60df12ca4a76))) (.fork (.fork (.leaf 0x49648fb)
      (.leaf 0x5458d913364b3e23987ba)) (.fork (.leaf 0x1d43463d15b)
      (.leaf 0x4a54de02e64b2827d47a2)))) (.fork (.fork (.fork (.fork (.leaf 0x48fc09b)
      (.leaf 0x61f93d14ded04d3f947c41e9879c)) (.leaf 0x136c4900d9031908e1)) (.fork
      (.leaf 0x16353cb4ec9) (.leaf 0x13cd45fd1673f6ceb437c0de22e60b1f22d47aa1e80798))) (.fork
      (.fork (.leaf 0x1d432a1ca57) (.leaf 0x79b12a84a7916a3c58de62eb4b8e2ccca6327ac7b0)) (.fork
      (.leaf 0x1e73544d4eb) (.leaf 0x46191794599154452914044b11224460ea21e70798)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c48b10) (.leaf 0xbb629d079d))
      (.leaf 0x2cb8b242c68afc2bc8891)) (.fork (.leaf 0x6b74ba3) (.leaf
      (words [0xeb277c93d23e0811, 0x8b952cc8a75299c9, 0x1a0c352eacba82e9, 0xd3c90f1737b0cd93,
      0x6234f792b24618f2, 0x15f997e5974e5d11, 0x83])))) (.fork (.fork (.leaf 0x1f8b206c811)
      (.leaf 0x37e8de62e38a74)) (.fork (.leaf 0x12a745ed103)
      (.leaf 0x187a58894f637e8bb72e64b2b28249eb)))) (.fork (.fork (.fork (.fork (.leaf 0x65f197a)
      (.leaf
      (words [0x2128247a61e7409a, 0x8c682e3cb3c2cccb, 0x1350493f94ed43a8, 0x8493917d45c912c4,
      0x7485cf961c584925, 0x2587a61e18745d39, 0x20c57e]))) (.leaf 0xdd23298a4e24880e9)) (.fork
      (.leaf 0x12973c44ead) (.leaf 0x1f9e7e51e5d7954df437c4b9c29c0a68))) (.fork (.fork
      (.leaf 0x13d529d4a07) (.leaf
      (words [0xc724087d61ea8109, 0x1388337cc6630a89, 0x28d3eb4f413ce4ef, 0x4588951654494f35,
      0xfa161f187a61c162, 0x1]))) (.fork (.leaf 0x18854f5538f) (.leaf 0x4a54df027ac7a6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x414d04d)
      (.leaf 0x59016224e413864dc924e4488ff63f94c722d1ca0828188ee22d40b9)) (.leaf 0x53e94f05398c69))
      (.fork (.leaf 0x7e6cce3) (.leaf 0x4a8129e4a7129a))) (.fork (.fork (.leaf 0x3794a61)
      (.leaf 0x13d04f347b1)) (.fork (.leaf 0x16254a85251) (.leaf 0x5d80c782d308f623d00b7)))) (.fork
      (.fork (.fork (.leaf 0x7e44109) (.leaf 0x105827988ba)) (.fork (.leaf 0x1193419cfd1)
      (.leaf 0x20cc74d1c086b713d437b0bad2e3cb1f29d49eb1e80099))) (.fork (.fork
      (.leaf 0x12592d44b2b) (.leaf 0x20c24f592a645f917c3c58dfa3798b8f2cd0b3227d479c)) (.fork
      (.leaf 0x1e5f5d4d745) (.leaf 0x4f30bb62e8cb3227d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_232 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27849db)
      (.leaf 0x621187e61d1748414d04331f0c6829ac7b01e98109)) (.leaf 0xff63b28c722d187c1)) (.fork
      (.leaf 0x17532e8cb51) (.leaf 0x440cd7f2cb8b1f2808798))) (.fork (.fork (.leaf 0x14bf1f747b7)
      (.leaf 0x2d68b502d18b3c)) (.fork (.leaf 0x187f4135005) (.leaf 0x49611912d44a09)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58bd629) (.leaf 0x37b0b8f29d09ea))
      (.leaf 0x464117c45c915e455114a44d912c4488fce)) (.fork (.leaf 0x11193aecea1)
      (.leaf 0x54353753218bad))) (.fork (.fork (.leaf 0x126728d49ff)
      (.leaf 0x20c47e5d3e14a990463f38dfa3360cd62e88b1f)) (.fork (.leaf 0x162d4f5537b)
      (.leaf 0x7e493c64a952954634df13378b9c2e28a6629789f927b879c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c94f21) (.leaf
      (words [0x7429a89f422fc7d6, 0x4dec37a8b5b2ca4a, 0xa492903f58ede3ae, 0x84ef138e4ac929e4,
      0x62113c]))) (.leaf 0x17345ca97205c58b51)) (.fork (.leaf 0x163b337cc75)
      (.leaf 0x117e37e8ba228249ff))) (.fork (.fork (.leaf 0x18572474905) (.leaf 0x1181)) (.fork
      (.leaf 0x13814955237) (.leaf 0x4f292a14a54dfb2ca4109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x162104240b9) (.leaf 0xb32)) (.leaf 0x20be7e48cd92538822)) (.fork
      (.leaf 0x1f8b3c9cf15) (.leaf 0x119145d4dfb3360b992cd4b1e))) (.fork (.fork
      (.leaf 0x111b2cf4b1f) (.leaf 0x4f311673c74eaf37c08b5)) (.fork (.leaf 0x1f8b589d623)
      (.leaf 0x4f08ba32e64b2a2c809fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x314cc51) (.leaf
      (words [0xf127a89e81e74107, 0xcb9c2c70a6829849, 0x134ea037b0cd930a, 0xe79553e54f1d18d4,
      0x83220b]))) (.leaf 0x4e712704510917)) (.fork (.leaf 0x20c12ea4b9f)
      (.leaf 0x2e7ca7126fc893))) (.fork (.fork (.leaf 0xf0f24cc8b1)
      (.leaf 0x187a44d8ede2eb4b8f2d6cb2b)) (.fork (.leaf 0x163f463d121) (.leaf 0x53c4ded)))) (.fork
      (.fork (.fork (.fork (.leaf 0x83160bf) (.leaf 0x1e65))
      (.leaf 0x4008ed631f8b521f2c7ae1e9079a)) (.fork (.leaf 0x13d53c94eb7) (.leaf 0xd90))) (.fork
      (.fork (.leaf 0x5cfca5d) (.leaf 0x1f9d7e250644179053410cdfb)) (.fork (.leaf 0x20c34f7d3d5)
      (.leaf
      (words [0xe027707b11e60107, 0xa75280c9ff27c09, 0xeb4b992d68b2e2c7, 0x244611033f78df02,
      0x61253b12a14a4d12, 0xf9639588961c5861, 0x20c379b5e5561])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x125a49612564951252) (.leaf 0x189558c93eb4e05064417900c3f94a0224107aa))
      (.leaf 0x3370cd230a49c6)) (.fork (.leaf 0x126136c4d7f) (.leaf 0x37c0b2929d4a6c27d49e1)))
      (.fork (.fork (.leaf 0xf2d29f49dd) (.leaf
      (words [0xfa3788bad29dca61, 0xd04340f0fe23f70d, 0x5f917a45e1166414, 0x44f212a546211854,
      0x830df8979d1e6]))) (.fork (.leaf 0x187f4aa5261)
      (.leaf 0x61f987a4f4517d3b78bad2e3cb5b2cccb2b)))) (.fork (.fork (.fork (.leaf 0x3a8c79d)
      (.leaf 0x44691184459112)) (.fork (.leaf 0x13c54124fe3) (.leaf 0x46451682e888bf))) (.fork
      (.fork (.leaf 0x4e74b2f) (.leaf 0x750d3e54ee13b649e918f452cdfa2c7495924308931e58108)) (.fork
      (.leaf 0x1e75624d873) (.leaf 0x1e6b4ad129c4a5d18945b8f133ab0ea63a88e9c37d87b0))))))

/-- A part of `db6_8`. -/
def db6_8_233 : Bank ℕ :=
  .fork db6_8_231 db6_8_232

/-- A part of `db6_8`. -/
def db6_8_234 : Bank ℕ :=
  .fork db6_8_230 db6_8_233

/-- A part of `db6_8`. -/
def db6_8_235 : Bank ℕ :=
  .fork db6_8_227 db6_8_234

/-- A part of `db6_8`. -/
def db6_8_236 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e74797) (.leaf 0xde72ed8b3229d49f5))
      (.leaf 0x1fa1626d87b)) (.fork (.leaf 0x13cb2e5cb35) (.leaf 0x14ec49111183b00bad2e64b3d)))
      (.fork (.fork (.leaf 0x3c2c807) (.leaf 0x624188e623188a)) (.fork (.leaf 0x13eb4194fe3)
      (.leaf 0x117e45c516a41350453f40fce)))) (.fork (.fork (.fork (.fork (.leaf 0x4a8529f)
      (.leaf 0x1e755398f353c3cec23b00a61)) (.leaf 0x12ba4ac0d7f27e87a2)) (.fork
      (.leaf 0x14b936c4d93) (.leaf 0x3798b992cd4b2929ac9f5))) (.fork (.fork (.leaf 0x3fec9e7)
      (.leaf 0x1e6d5d8175e5cf962c58993db4f45185414d03b3fe4fe53f44a6128249f5)) (.fork
      (.leaf 0x1d414ad528d) (.leaf 0x1e7758f96125401370459d1123c3cec03ae8ea52e3cb3d29847a6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3360cd63350cd2) (.leaf 0x37e8b2929d0a61278479d))
      (.leaf 0x13d64aa917e37e8947)) (.fork (.leaf 0xe9730fcc35)
      (.leaf 0x12aa4a8529645ed16b3798b8e2ca07a3))) (.fork (.fork (.leaf 0x101524348bf)
      (.leaf 0x58f0d9c31c0b4423c40b7)) (.fork (.leaf 0x1763462512d) (.leaf 0x17525898a7523f87d2))))
      (.fork (.fork (.fork (.fork (.leaf 0xf33)
      (.leaf 0x188161d13d04a8129c498125c48dd17d45ad04d4124f1337a88b5))
      (.leaf 0x54014f653b0ce03358cae3290c9a3240c6723907b8)) (.fork (.leaf 0x14f53c5cebb)
      (.leaf 0x2c7c799))) (.fork (.fork (.leaf 0x614ca43)
      (.leaf 0x4a9504c41210463aa4df4357cc5b314cb342cc8a7327e49e627709c922c08ae)) (.fork
      (.leaf 0x163f544d4a5) (.leaf 0x1fa074a9bfe6b4987a5d396224f412aa4a590461ec47aa)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e4a37) (.leaf
      (words [0x7029aca62282079d, 0xcbb62e88b2029d0a, 0xf410533f7cf13379, 0x45d6175258b15004,
      0x20c9621187]))) (.leaf 0x10303c10dd832b07fb)) (.fork (.leaf 0x619cb5d)
      (.leaf 0x12a537a8de02c7c9e1))) (.fork (.fork (.leaf 0x17351ff47c9) (.leaf 0xd87316cc2b))
      (.fork (.leaf 0x1e714185039) (.leaf 0x17444960ed42eb4b992d44b21)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5d3d74b) (.leaf 0xdfb)) (.leaf 0x20c27e59d3e7049ae6623976258d93de4ac905a))
      (.fork (.leaf 0x11733c74ea3)
      (.leaf 0x1f9e4f553c74aad2a84a4d18845f117145acdf137849ff27d49e02060799))) (.fork (.fork
      (.leaf 0x4dc4a07) (.leaf 0x4a992924a41170414d0464108dfb3364bb72e60b1f29b49fe27f08911e80798))
      (.fork (.leaf 0x17474f0d387) (.leaf 0x1e554f912954624f0f35ccc522ed8ba32cc89eb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3f8cfdd) (.leaf 0x12b44ac926124007a3))
      (.leaf 0x37e8df03798c29)) (.fork (.leaf 0x184d325cc89) (.leaf 0x20c882f9f897975e5537eca70)))
      (.fork (.fork (.leaf 0x20bf253c945) (.leaf 0x164058b1622583960457e937a4938ff6)) (.fork
      (.leaf 0x14ed4a55245) (.leaf 0x48dd10b440cfde3ae0eb62cb8a03276c7ad)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1865) (.leaf 0x1292)) (.leaf 0xba22e60b8e)) (.fork (.leaf 0x1137402cfcf)
      (.leaf 0x37d4a75))) (.fork (.fork (.leaf 0x4554b1f) (.leaf
      (words [0x4722d48051ec0798, 0x8b352c7ca0327d49, 0x7b4de63784ce32e3, 0xd4f0cfe33c80f143,
      0x7e25e5]))) (.fork (.leaf 0x20c558dd627) (.leaf 0x10063b68c822d6c7d6))))))

/-- A part of `db6_8`. -/
def db6_8_237 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb)
      (.leaf 0x53d92442ed8b8f2cf4b21)) (.leaf 0x9ea278075d)) (.fork (.leaf 0x16272e8cb45) (.leaf
      (words [0xee27a49da20b4109, 0x4a5f280c9fb27e09, 0xe54a8729e8a7529b, 0x83cdcde7338cba32,
      0x494118fe23f7cfd, 0xd52954a110614135, 0x4ec13a24e712b94a, 0xe04f353ca4ef53b6,
      0xdd4a7521d3e6b99a, 0x87d5f9d7e5])))) (.fork (.fork (.leaf 0x12571f2c7a3)
      (.leaf 0x4f593cc4f087b0)) (.fork (.leaf 0x174340ecfff) (.leaf 0x12a84644f2137e8a75)))) (.fork
      (.fork (.fork (.fork (.leaf 0x13ea4fa13e64f913e2) (.leaf 0x4a78b2a29d09f4))
      (.leaf 0x83220be37dca702510818)) (.fork (.leaf 0x7524ddd) (.leaf 0xf29))) (.fork (.fork
      (.leaf 0x116929849f3) (.leaf 0x12a7461917d3360b1f)) (.fork (.leaf 0x14e74efd36d)
      (.leaf 0x187a5d3962253d8bad2e3cb2b27d49df))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xeb83ad8eb43ac8eb0) (.leaf
      (words [0x4e2d308f81f307ad, 0x925844b0ed431f0b, 0xc713e54e193844df, 0x85d397445cc17265,
      0x175]))) (.leaf 0x61f175058914f837c0a67)) (.fork (.leaf 0x53b4c69)
      (.leaf 0x13cc4f08dfb37c0b2927d47ac))) (.fork (.fork (.leaf 0x4dfc8fb)
      (.leaf 0x83092a83c90ba329d49f5)) (.fork (.leaf 0x1e774645169) (.leaf 0x12953780b9927d08b5))))
      (.fork (.fork (.fork (.fork (.leaf 0x4abc099) (.leaf 0xa61)) (.leaf 0x175658a94fe37d8a73))
      (.fork (.leaf 0x17633cb4ecf) (.leaf
      (words [0xfe27d47b01eb4798, 0xcd82c80a6c28249, 0x40cf1c3abcdec378, 0xe4a4929046151684,
      0x2ae4ab12aa4aa129, 0x1f9779913e84ac1])))) (.fork (.fork (.leaf 0xd6b2c4caff) (.leaf 0x1299))
      (.fork (.leaf 0x20cf545d503) (.leaf 0x4f40de62ca8a6327d47b1)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d1cb45) (.leaf 0xfe43ae0b341ec07ae)) (.leaf 0x3f78fd43f28d6830f08bf))
      (.fork (.leaf 0x7074bb5) (.leaf 0x20c37e5df8b79b57445cf96235431189459d12c4498a75))) (.fork
      (.fork (.leaf 0xb9324ec891) (.leaf 0x13cc4f2d29537c0b3528247b0)) (.fork (.leaf 0x14f145c511b)
      (.leaf 0x5cfca60)))) (.fork (.fork (.fork (.fork (.leaf 0x7075c19)
      (.leaf 0x2e60b332ca8a6227a87a6)) (.leaf 0x7d81ec00c202e009a)) (.fork (.leaf 0x12b53cbcead)
      (.leaf 0x12a037e8ba22e60b2b27fc7a6))) (.fork (.fork (.leaf 0x5404a77)
      (.leaf 0x162258611223b28bab2d1cb2b)) (.fork (.leaf 0x1c194f953a9)
      (.leaf 0x20cc4f092a82e64a7527ac7b0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1160457915c4569158) (.leaf 0x4ac529b415cf2e3cb0f1d37a8cd92e60b962ca8b28))
      (.leaf 0x19b0669999c323490c)) (.fork (.leaf 0xedd36c4d61) (.leaf 0x4aa52923f60b2822d4099)))
      (.fork (.fork (.leaf 0x3aec9e1)
      (.leaf 0x79558755d4174e410d03b37acde031a8c3d2e24a5f27a493120448051ed0109)) (.fork
      (.leaf 0x174f4a6d253) (.leaf 0x4a5517337e8b1f27a87a6)))) (.fork (.fork (.fork
      (.leaf 0xa491fc475b) (.leaf 0x2960a4e2910a3a)) (.fork (.leaf 0x129b410cfd5)
      (.leaf 0x20cc7e81e743388ce0))) (.fork (.fork (.leaf 0x12932e2cb27)
      (.leaf 0x4f58dfa2e8cb322c84a77)) (.fork (.leaf 0x1f995d85749) (.leaf 0x2ed8b1f29d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_238 : Bank ℕ :=
  .fork db6_8_236 db6_8_237

/-- A part of `db6_8`. -/
def db6_8_239 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f607d61f507d2)
      (.leaf 0x13cd4620bb62ca4a75)) (.leaf 0x1e777075bf5)) (.fork (.leaf 0x14f72e64b3d)
      (.leaf 0x12a845cd0503c90df037b8ba32cacb1f29d4a6a))) (.fork (.fork (.leaf 0x4104811)
      (.leaf 0x4a9129a4a407a0)) (.fork (.leaf 0x161340fcff5) (.leaf 0x119145f916e4114dec27d0797))))
      (.fork (.fork (.fork (.fork (.leaf 0x13904e3938c4e29388)
      (.leaf 0x83220c48309f8979a5e554ad12b24a9529337dca70)) (.leaf 0x1aea6b80dc7)) (.fork
      (.leaf 0x1721370cda7) (.leaf 0x2ca4a0227d49eb))) (.fork (.fork (.leaf 0x104b29d49eb)
      (.leaf 0x4f90fdf3378ba62820a0628087aa)) (.fork (.leaf 0x1f974ad529f)
      (.leaf 0x175658a94fe37d8a74))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x378cde1)
      (.leaf 0x79d5622587137a3b28dfa3364ba32d1cb2129849ff)) (.leaf 0xee03b58ecc3b089db)) (.fork
      (.leaf 0x1117319cc49) (.leaf 0x4a50dfa2ca4b1f27ac8b51ec47a0))) (.fork (.fork
      (.leaf 0x4604951) (.leaf 0x2ec0ba626f0890)) (.fork (.leaf 0x1ac7459d149) (.leaf
      (words [0xf527848bf1e9c7a2, 0x8df03780b992ccc9, 0xa551673c74f1237e, 0x858494ec539929e4,
      0x18705d1161]))))) (.fork (.fork (.fork (.fork (.leaf 0x1165) (.leaf 0x2e60a62))
      (.leaf 0xeb23aa0d5e30c88af)) (.fork (.leaf 0x16233c6cecd)
      (.leaf 0x464118645f117240fcea22c7c9f5))) (.fork (.fork (.leaf 0x1bff29b4a4d)
      (.leaf 0x10443798b8e298c9ea)) (.fork (.leaf 0x1e6d542d4ed)
      (.leaf 0x1fa074a9bfe6b4987a5d396224f590494118eac3798b342ca0a6327d47b0)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x29dca75) (.leaf 0x37e8bb62e8cb29298479d))
      (.leaf 0x1ea87a01e58753)) (.fork (.leaf 0x6714bb7) (.leaf 0x10423c58dfb3788a60))) (.fork
      (.fork (.leaf 0x1e53203c805) (.leaf 0x4efd2b04a7916b3ab0de135d4b292c84a6027d079c)) (.fork
      (.leaf 0x126b44fd103) (.leaf 0x4a9129537acde02ca07a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x623d88b) (.leaf 0x117d414904c22fc79d)) (.leaf 0xc7e2d488fa1f380c3)) (.fork
      (.leaf 0x12593b5cead) (.leaf 0x188461e92624028bb52d6cb35))) (.fork (.fork
      (.leaf 0x13c7299ca03) (.leaf 0x12a54a81296414ceb637ecce23348bb72820798)) (.fork
      (.leaf 0x187b4f2d38f) (.leaf 0x12a037c0bb72e3ca6228249f527ac79c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4115043) (.leaf 0x174e4f5538749610002edcb51))
      (.leaf 0x13d24f213be31747ac)) (.fork (.leaf 0x79d4ce3) (.leaf 0x110b3618c4930a4b2e28087aa)))
      (.fork (.fork (.leaf 0xcad29549c9) (.leaf 0x16184ac117d45d0dfb2edcb1f)) (.fork
      (.leaf 0x161b4a5d251) (.leaf 0x4aad2951e887a0)))) (.fork (.fork (.fork (.leaf 0x1d33)
      (.leaf 0xa702998a5c221875a)) (.fork (.leaf 0x1189416cfcf)
      (.leaf 0x7021adc4644dfa3360ba32e38a60))) (.fork (.fork (.leaf 0x12452cf4b2b)
      (.leaf 0x40e8df02e608bf)) (.fork (.leaf 0x1e535d2d741)
      (.leaf 0x13d62e8cb462cf0b2a2c7ca7429889ff27d49eb))))))

/-- A part of `db6_8`. -/
def db6_8_240 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2568958) (.leaf
      (words [0xef27988f623d0890, 0x8b3c2cacb202c789, 0xfb8f382ed8bb52d6, 0xf45a512c448d0533,
      0x37a4afd2bc496118, 0x8951454495104df9, 0x621187e5d3962c58, 0x20c9]))) (.leaf 0xfe63ae87b9))
      (.fork (.leaf 0x17492e64b4f) (.leaf 0xdf437b0b942e24a7029a0a5f1d74107))) (.fork (.fork
      (.leaf 0x13c7203c7ab) (.leaf 0xdfa37c0de6)) (.fork (.leaf 0x187b4115005) (.leaf 0x4644ded))))
      (.fork (.fork (.fork (.fork (.leaf 0x16245889620587961c)
      (.leaf 0x18785d2d053410cc7c31ccb8f29d09ea23e00c1))
      (.leaf 0x1f966ff9ad2669974e58894f64a791723c68109)) (.fork (.leaf 0x104d3c84e95)
      (.leaf 0x5daccd92d448fa))) (.fork (.fork (.leaf 0x49749f9)
      (.leaf 0x1f964a9918845e905337e8cd22e88b1f)) (.fork (.leaf 0x161f4f1d377)
      (.leaf 0x12954598cd82cc89eb22f879c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c64f17)
      (.leaf 0x13eb4e393884981237418500c4028bb72d6cb29)) (.leaf 0x4569150451913c2c74796)) (.fork
      (.leaf 0x589cc75) (.leaf 0x2e64b8f2cd0b1f2824798))) (.fork (.fork (.leaf 0x174124c48f5)
      (.leaf 0x3c44dfa2e88a61)) (.fork (.leaf 0x20c94635179)
      (.leaf 0x7021adc66c12a44a54fd937e8b8e2cd0b211eb0107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15d903040b7) (.leaf 0x1175)) (.leaf 0x187e61d0c87)) (.fork (.leaf 0x1e6b3cc4f11)
      (.leaf 0x119145c8dfa37c0cd82c7ca6c))) (.fork (.fork (.leaf 0xfe92ce4b11)
      (.leaf 0x20c24a8529645a103e3f64f243c74df02e8cb1f29808b51e987a3)) (.fork (.leaf 0x1e775905613)
      (.leaf 0x7e79f947e2de5537c4a68)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2edcbb3) (.leaf
      (words [0x3c2c849ff1e74109, 0x4ede3218ba32d40b, 0xe3937a41850043f9, 0xc54495104fa13c74,
      0x87a61c1643588961, 0x7e8d]))) (.leaf 0x139049911383220901)) (.fork (.leaf 0x1f952ea4b95)
      (.leaf
      (words [0x193b80ede2edc7b1, 0x100a4010f353c84f, 0x14d048411903e40f, 0xd4f553c94ef53884,
      0xe7561f987c61e986, 0x833d])))) (.fork (.fork (.leaf 0xec723ac8af)
      (.leaf 0x79d1d206fd1ac84f0129440f0a61)) (.fork (.leaf 0x162f45f5123) (.leaf 0x124844708ef))))
      (.fork (.fork (.fork (.fork (.leaf 0x7e7df9d) (.leaf 0xbb3))
      (.leaf 0x4de91223fd8eca31c8b461efc7a4)) (.fork (.leaf 0x13cd3c6ceb7)
      (.leaf 0x83313e04f552be4abccd92e88b3327d47aa))) (.fork (.fork (.leaf 0x5c84a3f)
      (.leaf 0x104c4124a6d)) (.fork (.leaf 0x1f994f853cd)
      (.leaf 0x1e554f412a53c3cdf02ed8b992cc8a7529b09eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x48e1236) (.leaf 0x14e637c4b982ca8a7429b09ea)) (.leaf 0x8319f9a79b8ce1)) (.fork
      (.leaf 0x117937d4d73) (.leaf 0x45d0de72ca4b2128089f5))) (.fork (.fork (.leaf 0xf1b29ac9df)
      (.leaf 0x13d04f192a045e116637d0de21ea87a6)) (.fork (.leaf 0x187b4a7d265)
      (.leaf 0x12953360a6b27a87a6)))) (.fork (.fork (.fork (.leaf 0x31f47cf)
      (.leaf 0x3f90fe23f78fdc)) (.fork (.leaf 0x13914034fe5) (.leaf 0x11912e88a61))) (.fork (.fork
      (.leaf 0x13852d44b35) (.leaf 0x13d04f0c7b1)) (.fork (.leaf 0x1e5561d586d) (.leaf
      (words [0x752988a6027ac8b0, 0xcde23378b892caca, 0xa88e9c3a5cdf037a, 0xf462504d3f64f0f3,
      0x7e5d3c84a8518])))))))

/-- A part of `db6_8`. -/
def db6_8_241 : Bank ℕ :=
  .fork db6_8_239 db6_8_240

/-- A part of `db6_8`. -/
def db6_8_242 : Bank ℕ :=
  .fork db6_8_238 db6_8_241

/-- A part of `db6_8`. -/
def db6_8_243 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ee87b81ed87b4)
      (.leaf 0x379cbb62e4cb322c80a75)) (.leaf 0x20cf626d887)) (.fork (.leaf 0x533cb3d)
      (.leaf 0x1af06b71ad2614972657e93a249d901e))) (.fork (.fork (.leaf 0x3fc47bf)
      (.leaf 0x8b822b8890)) (.fork (.leaf 0x14f7411cfef)
      (.leaf 0x7e81d2a4aa52a6464517e4118a6b1e70107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4aed2b9) (.leaf 0xdfb3388b992e3cb2a2c80a6d28209f5)) (.leaf 0x163e58d0d9d23b07c0))
      (.fork (.leaf 0x1613378cd9b)
      (.leaf 0x13c74efcdfa37b0dea2e70b952ca4b1c29c0a6629789f027ac8ae1ec4109))) (.fork (.fork
      (.leaf 0x102929349e9) (.leaf
      (words [0xf522fc7cc1e9c109, 0xb2b29dca6128249, 0xb50eca2edcb992d4, 0x83f94fd13c68ede3,
      0x172459d050412904, 0x9d3db4f453c84a6d, 0x7e65f9661f973e53, 0x833dfa1]))) (.fork
      (.leaf 0x1e714ae5291) (.leaf 0x1d444f753b33764dd63360cd62948926))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35fcd7d) (.leaf 0x17584e112584000bb72e64b51))
      (.leaf 0x8fe23d08ea2380887)) (.fork (.leaf 0xfcd3124c3f) (.leaf 0x4f1ceb62ccc7ac))) (.fork
      (.fork (.leaf 0x44bc8f9) (.leaf 0xf3422d0892)) (.fork (.leaf 0x188145e5133)
      (.leaf 0x19c466c19a64e6126c28e49eb)))) (.fork (.fork (.fork (.fork (.leaf 0x104f)
      (.leaf 0x12a84a9129f3c68f1437989f422d479c)) (.leaf 0x3a7079b)) (.fork (.leaf 0x15053cb4ec1)
      (.leaf 0x4ad4dfb2eb4b8e2c7c9eb))) (.fork (.fork (.leaf 0x6214a75) (.leaf 0x5db976c5da9768))
      (.fork (.leaf 0x1c1154254d7) (.leaf 0x61e9870544950c4e393884618c862e8cb5b2cacb1f1f58797))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2984a5d) (.leaf
      (words [0xef27a89e91e74107, 0xa6a29a4a6128209, 0xeb4b9d2ca4b1d29b, 0xf37b8dea338cbb52,
      0x16e411503c40e4fd, 0x5d2aa4a9118f45d1, 0x61e975258b16224f, 0xa37e65e55621187e, 0x1f])))
      (.leaf 0x104e3c88df62e78819)) (.fork (.leaf 0x18932edcb5b)
      (.leaf 0x4a4103e37ecdf02c7ca6d28249eb22f87a0))) (.fork (.fork (.leaf 0x197b1f9c7dd)
      (.leaf 0x58e163658d1632)) (.fork (.leaf 0x20c5416504b) (.leaf 0x12953ab4deb3780b3322fc7a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x5db5769) (.leaf 0x1d35))
      (.leaf 0x35f8c522c989fa1e88099)) (.fork (.leaf 0x11893cbcea3)
      (.leaf 0x13c74f08fe43a889f427ac8be22f07ac1e7079a))) (.fork (.fork (.leaf 0x4e3ca07)
      (.leaf 0x12a6414cdfb3364bb72e60b1f2984891)) (.fork (.leaf 0x17534f45387)
      (.leaf 0x37c0de62e78b9827ac8ae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x400d001)
      (.leaf 0x545951254413864dc8ebf37c4b5a2cf0a7729d0a6a2820a0627a88fa23987ba))
      (.leaf 0x117845b9164311c796)) (.fork (.leaf 0x188b334cc83) (.leaf 0x93d24cc753))) (.fork
      (.fork (.leaf 0xb8929749bd) (.leaf 0x1767)) (.fork (.leaf 0x15094ad523f)
      (.leaf 0x4f552952e8cb8e29d49ea)))) (.fork (.fork (.fork (.leaf 0x1ab303ac0e1)
      (.leaf 0x6aed98f1fec7df)) (.fork (.leaf 0x11734124fcf) (.leaf 0x4f2919133607a6))) (.fork
      (.fork (.leaf 0x11752e64b21) (.leaf 0x4f0d29e37d0de63780ce31eb479c)) (.fork
      (.leaf 0x186d5d0570f) (.leaf 0x621187a61c938e4e291673b80c862e3cb5b2cacb1f24087d6))))))

/-- A part of `db6_8`. -/
def db6_8_244 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2414901)
      (.leaf 0x79ad3ca4a7cf122ed8b332ca0b2127f879d)) (.leaf 0x3f68eae2ca87a3)) (.fork
      (.leaf 0x5ca4b51) (.leaf
      (words [0x1f280c9f82784109, 0xccd32ed8b892ca8b, 0xc98df737c0deb338, 0x46151673f50f383,
      0x39c4e612b54a5919, 0xd93b04eb13a64e89, 0x6b819ba4fad3cd4e, 0xcf82f9f9d74f9ae6, 0x20]))))
      (.fork (.fork (.leaf 0x136f1edc7ad) (.leaf 0x4f212bb4ad116a298c7b1)) (.fork
      (.leaf 0x17534145003) (.leaf 0x12a02e8cb8f2cac7a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53e54f7) (.leaf 0x162c588961831d0c7223b87c2))
      (.leaf 0x58d9622586160457e95f049391223b280b7)) (.fork (.leaf 0x7e6cdeb)
      (.leaf 0x3ab8ea11e9c099))) (.fork (.fork (.leaf 0x117f29dc9f5) (.leaf 0x461917d3360b1f))
      (.fork (.leaf 0x14fd4f4536d) (.leaf
      (words [0xe31ee87a71e8079c, 0xa6128089eb24cc8, 0xe60b962c98b1f29a, 0x83144bb62ed0b9c2,
      0xfd63cb4f0f37c4cd, 0x95295462503c40e8, 0x54493e54f1d2b44a, 0x79dde6c7975e55])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b5ced3) (.leaf
      (words [0xef27a89e81f1079d, 0xfee31f0a7429889, 0x49111a445d0533fe, 0x54ef526249611694,
      0xe55621187453b13e, 0x7e25]))) (.leaf 0x18965da963e5448a85)) (.fork (.leaf 0x15e3320cc6f)
      (.leaf 0x12bc3f60b2b29d8a6b27fc7a6))) (.fork (.fork (.leaf 0x14af23dc8e3)
      (.leaf 0x13c645e8dea3780107)) (.fork (.leaf 0x1f9d463516f) (.leaf 0x67159b836f0a3624287de))))
      (.fork (.fork (.fork (.fork (.leaf 0x13d9) (.leaf 0x79d)) (.leaf 0x53494c852f8b3d)) (.fork
      (.leaf 0x187f3c84edd)
      (.leaf 0x1f974f213c64a6d297462117945d51033360b2e2c84a0927fc9f01ea8798))) (.fork (.fork
      (.leaf 0xdf52e74afd) (.leaf 0x13c94ef0f1c3c68f143ae0eb622b87aa)) (.fork (.leaf 0x1e555885617)
      (.leaf 0x1890623188461e92622e3cb5b2cd49eb24088fe)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e54b93) (.leaf 0x1fa3590d622588161c4fad3c74de9378))
      (.leaf 0x4dd124844708ef)) (.fork (.leaf 0x7524bb7) (.leaf
      (words [0x8531c8b5a27809dc, 0x8eaf3644c883218c, 0xb58ece3b30ec23ae, 0xc57954a54e411383,
      0x188])))) (.fork (.fork (.leaf 0x3724917) (.leaf 0xfde3f50fca357cc3c30d48bf)) (.fork
      (.leaf 0x1613459d123) (.leaf 0x44d4d75)))) (.fork (.fork (.fork (.fork (.leaf 0x79b5e69)
      (.leaf 0x2e60b3327d09ea)) (.leaf 0x3f30ea035d0c482c707d61f307c21ee07ae1e90797)) (.fork
      (.leaf 0x138f3b7ceb9) (.leaf 0x7e25e5545e4df43788b9f29789f427c8799))) (.fork (.fork
      (.leaf 0x5874a69) (.leaf 0x4130f2037d0b9c)) (.fork (.leaf 0x1e6b4f7d3c3) (.leaf
      (words [0x3c29ac8f123b8109, 0xc9a3240ba32e64b, 0x9390503fd8ce3329, 0x853c13d44de92a84,
      0xf957e25639587161, 0x830d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45f5179) (.leaf
      (words [0xf41f387aa030c0b8, 0xca7729d0a0927f89, 0x1f0ba22e3cb522cc, 0x23b50eaf37b0da73,
      0x533f88fdc3f60fd, 0xf9250492124644b1, 0x58c95134e453864a, 0x265c7164258f1634,
      0x20cd7e817445cc17]))) (.leaf 0x1d3474a9d2032b492a)) (.fork (.leaf 0x104d37d4d69)
      (.leaf 0x4a5d1663788de0))) (.fork (.fork (.leaf 0x3b7c9e1)
      (.leaf 0x7e81f9a79d13d64a9929b45c516840f0f103378cdc29847b01e88107)) (.fork
      (.leaf 0x176b4aed257) (.leaf 0x17525d2173e4efd3904df0c8631c8a6128147b11e700b6)))) (.fork
      (.fork (.fork (.leaf 0x2cac7a5) (.leaf 0x4ea93a04e58b342cc87ac)) (.fork (.leaf 0x12b5416cfd9)
      (.leaf 0x10493c6cb99))) (.fork (.fork (.leaf 0x12ad2eb4b29) (.leaf 0x4f0d29137acde72edc8b5))
      (.fork (.leaf 0x20c35d95753) (.leaf 0x12a94a8503e3ab0df02cacb2827ac8be))))))

/-- A part of `db6_8`. -/
def db6_8_245 : Bank ℕ :=
  .fork db6_8_243 db6_8_244

/-- A part of `db6_8`. -/
def db6_8_246 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2090822)
      (.leaf 0x4f40bb62ca4a75298c7b1)) (.leaf 0x1f9d79c5e53)) (.fork (.leaf 0x5814b47) (.leaf
      (words [0xf927a89c922bc82c, 0xcb1f29b4a5f280c9, 0x34cbb62e60b962c9, 0x5379cde03378cdc3,
      0xfd63c70f1a3c50df, 0x35185413504940ec, 0x4ec12bb4ad52ab46, 0x5574f9d284f353b6,
      0x1f9d7e69f8979c9e, 0x20c882f9fa27e8])))) (.fork (.fork (.leaf 0x116f203c797)
      (.leaf 0xfd83ab0b281e987a4)) (.fork (.leaf 0x162f414cff9)
      (.leaf 0x13c24a5919145f916a27d079c)))) (.fork (.fork (.fork (.fork (.leaf 0x4f2d3c7)
      (.leaf 0x4f793ca37e8de02e88b1e28249eb1e7079a)) (.leaf 0x79d9e6c379ca62)) (.fork
      (.leaf 0x187737acdaf) (.leaf 0x14e72988a60))) (.fork (.fork (.leaf 0x449c9f1)
      (.leaf 0x79dd3c6461917d2c7c7b1)) (.fork (.leaf 0x20c54ab52a7)
      (.leaf 0x4a9d2a045a116637c0bac2e3cb282c7c9f51ec07a2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf5) (.leaf 0x2caca7427fc79d)) (.leaf 0x1264496925049189ff)) (.fork
      (.leaf 0x12af334cc51) (.leaf 0x20c283013db4acd2aa4a992a445e0df4))) (.fork (.fork
      (.leaf 0x4a3c933) (.leaf 0x21f52224750)) (.fork (.leaf 0x1e5f45ed167)
      (.leaf 0x4a54de02ca07a2)))) (.fork (.fork (.fork (.fork (.leaf 0x4974099)
      (.leaf 0x187e4f453854dc904d3f94a06)) (.leaf 0x4ef12903780933)) (.fork (.leaf 0x17433c3ced3)
      (.leaf 0xe9530acaf5))) (.fork (.fork (.leaf 0xc332c1caf3) (.leaf
      (words [0x6327ec93b22d4798, 0x4b8e2ca8b282c7ca, 0x7e0de63378c2a2eb, 0xa459904440f0fe33,
      0x3c64f112a6463d17, 0x69e7479553eb4f21, 0x83320c27e81f9c7e]))) (.fork (.leaf 0x1f97542d4f9)
      (.leaf 0x4f412a43c58ea22eb4b1f29b49eb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca4b25) (.leaf 0x3f6cdfa2e88a7429849ff278479d)) (.leaf 0x3ac8ea83a78d5e30c88af))
      (.fork (.leaf 0x6bc4bb5) (.leaf 0x4a8529537e8dea2ca47a3))) (.fork (.fork (.leaf 0xa5d24c4887)
      (.leaf 0x7e59bfe6b499a65d3962253d929e45c8f1a)) (.fork (.leaf 0x13d145e510b)
      (.leaf 0x12a44a54de02e64b281e88109)))) (.fork (.fork (.fork (.fork (.leaf 0x6ac9ab0)
      (.leaf 0x61f18745d40a6d04240c3)) (.leaf 0x37c0b9829b0107)) (.fork (.leaf 0x129f3c54eab)
      (.leaf 0x1f9c7e49e5337c4a66))) (.fork (.fork (.leaf 0x5364a4d)
      (.leaf 0x53c0a6b203c7ba1e9879c041c0b6)) (.fork (.leaf 0x18954f9538b)
      (.leaf 0x79752a54a54b95))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x111a44611164451112)
      (.leaf 0x4e4126444e0c882d707d8)) (.leaf 0x589961c5848c73)) (.fork (.leaf 0x831cce3)
      (.leaf 0xfd73798b2b298ca0927d49ea1e887a0))) (.fork (.fork (.leaf 0xea127c49dd)
      (.leaf 0x5d253cb4e1137e)) (.fork (.leaf 0x16374ad524f) (.leaf 0x3784ba329ac9ea)))) (.fork
      (.fork (.fork (.leaf 0x93b203c751) (.leaf 0x4120f1c37c0b98)) (.fork (.leaf 0x12553fecfdb)
      (.leaf 0x11913360ba32cd49ea))) (.fork (.fork (.leaf 0x49bcb29)
      (.leaf 0x7e593c04a7929445f903c37ecbb72e3cb3429b0a62282479c)) (.fork (.leaf 0x1e755dbd73f)
      (.leaf 0x13d63a94ba22ca8b1f27d47b1))))))

/-- A part of `db6_8`. -/
def db6_8_247 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d09f227c09ee) (.leaf
      (words [0x6027bc8901e98109, 0xb332c80a6b2988a, 0xed8bb02e88ba02d4, 0x23aa0de03218c682,
      0x5004a9900c4018eb, 0x18745db1]))) (.leaf 0x3ff0ed03690c782d307cb)) (.fork
      (.leaf 0x176b2eccb4f) (.leaf 0x19c466c126c29b4a3928249e9))) (.fork (.fork
      (.leaf 0x151320bc7b7) (.leaf 0x3adca07)) (.fork (.leaf 0x188b415d007) (.leaf 0x36740b7))))
      (.fork (.fork (.fork (.fork (.leaf 0x1642590163e58f163a) (.leaf 0xb8f29d0a61))
      (.leaf 0x590162c588960e58115fa4de924e3fd80b9)) (.fork (.leaf 0x11253b34ea5)
      (.leaf 0x4dd4c69))) (.fork (.fork (.leaf 0x1293297c9fb) (.leaf 0x4f3517337b0dea)) (.fork
      (.leaf 0x16334f6d377) (.leaf 0x129545989eb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ce4f35) (.leaf 0x544951053d53904e3937b4dc917f3afcc6a2d6ca7729d0a6a28209ea1ee8107))
      (.leaf 0x29c0a6629709c7221875a)) (.fork (.leaf 0x5d1cc7d) (.leaf 0x1fa27e60df037b8a6c)))
      (.fork (.fork (.leaf 0x1d312514927) (.leaf 0x1239440cc53)) (.fork (.leaf 0x13c54a85237)
      (.leaf 0x8309f9674f9c126b9988e62293de4ac905a3cb4ecf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1721037c0c3) (.leaf 0x13e9)) (.leaf 0x4630d7327b8796)) (.fork (.leaf 0x1f993cc4f1d)
      (.leaf 0x83313e84f313ca45c0dfa37c4b3329b0a6028247b01e80099))) (.fork (.fork
      (.leaf 0x11272d44b21) (.leaf
      (words [0xfb27c08b51ea8798, 0x8b8e2e28b1c28209, 0x7d0dea3378bad2e7, 0xe3ca0f213c58eb83,
      0x50412903e3f8cf2, 0x552b54615178440d, 0x79d13e44f]))) (.fork (.leaf 0x1f9958dd623)
      (.leaf 0x188c4e391363218c822d6cb2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31d4c71) (.leaf
      (words [0x21298490223907b8, 0xccd93218ba32d40b, 0x39938e4988ede337, 0xe5cf964253d94f05,
      0x1e7561e976]))) (.leaf 0x13be4a491663788931)) (.fork (.leaf 0xd6130d4c2b)
      (.leaf 0x14f653b0ec02eacb3d28209f4222479c))) (.fork (.fork (.leaf 0x3f3c8bf)
      (.leaf 0x12a037c0a6d28249f5)) (.fork (.leaf 0x174545a512f)
      (.leaf 0x15165430df837b8de43768dd03718dbc23987ba)))) (.fork (.fork (.fork (.fork
      (.leaf 0xe9f) (.leaf 0x2e60b8f2ccc7a6)) (.leaf 0x4e391364028ede3218b5a1f547a4)) (.fork
      (.leaf 0x13e53cd4eb3) (.leaf
      (words [0xbc1ec07a21e60099, 0xb292c709fa27c08, 0x96124e3f78bb72cd, 0xb4af12a84a792624,
      0x13d])))) (.fork (.fork (.leaf 0x5d24a6d) (.leaf
      (words [0xe622b87ac1e80798, 0x8b342c7ca7629849, 0xab0ea637ecb982e5, 0x83c84f0f3ad8eae3,
      0x4640f0fd63cb8f2, 0x7129a46151704121, 0x4f112b44ac92ac4a, 0x554f853cc4f293c8, 0x87d5e])))
      (.fork (.leaf 0x20cd4fad3d5) (.leaf
      (words [0x992cf0b3529d47cc, 0x912c44990002e8cb, 0x88d50c4e11258494, 0x95d397485d1173e5,
      0x20c37e5df8])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x126e49b126a49a1266) (.leaf
      (words [0x332c84a741ec00b7, 0xdfb3218c682e3cb, 0xdf92464598ede3b5, 0x14f3138e4e213844,
      0x618544d4eb4f953d, 0xc174e5d217445869, 0x833de7579b587a61]))) (.leaf 0xf343ca8d6127688ae))
      (.fork (.leaf 0x12a737dcd7f) (.leaf
      (words [0x2923e07ba1ec47ae, 0xc8631f0c682e2cb, 0x44951044b10003b5, 0xe5d1173e58716125,
      0xc379b58905d6174, 0x833e])))) (.fork (.fork (.leaf 0xfdb27fc9eb) (.leaf
      (words [0xf024cc7aa1e88099, 0xa5c2810a0227e49, 0x124b922e20b2629c, 0x14a6cdf435ccc513,
      0x7e253d]))) (.fork (.leaf 0x188d4ac5261) (.leaf
      (words [0x8f2d1cb332cac7a6, 0xea53348bb72e7cb, 0xecfe53c3ceca3b1, 0xb4f4517d459d11c4,
      0x61c58696184f953d, 0x20cf5889]))))) (.fork (.fork (.fork (.leaf 0x3adc7b1)
      (.leaf 0x4dc93704db936c)) (.fork (.leaf 0x13d14134fdf) (.leaf 0x45e91784130fd022fc79d)))
      (.fork (.fork (.leaf 0x4e9cb35) (.leaf 0x4f912b44a9929245fd16e37c0cd82eb4a6228247b0)) (.fork
      (.leaf 0x1f8961fd87d) (.leaf 0x13cc379cbb62e8cb2928209f4))))))

/-- A part of `db6_8`. -/
def db6_8_248 : Bank ℕ :=
  .fork db6_8_246 db6_8_247

/-- A part of `db6_8`. -/
def db6_8_249 : Bank ℕ :=
  .fork db6_8_245 db6_8_248

/-- A part of `db6_8`. -/
def db6_8_250 : Bank ℕ :=
  .fork db6_8_242 db6_8_249

/-- A part of `db6_8`. -/
def db6_8_251 : Bank ℕ :=
  .fork db6_8_235 db6_8_250

/-- A part of `db6_8`. -/
def db6_8_252 : Bank ℕ :=
  .fork db6_8_220 db6_8_251

/-- A part of `db6_8`. -/
def db6_8_253 : Bank ℕ :=
  .fork db6_8_189 db6_8_252

/-- A part of `db6_8`. -/
def db6_8_254 : Bank ℕ :=
  .fork db6_8_126 db6_8_253

/-- The clauses of the refutation of the board 6_8. -/
def db6_8 : Bank ℕ :=
  db6_8_254

end RACatalog.S4N0.RA2997
