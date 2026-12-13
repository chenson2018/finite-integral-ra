/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NineLimits

/-!
# Unit propagation certificate for three successive returns

The leaves are read in bit-reversed order by `Bank.read`. Each input
specifies the exact rule and indices. Each learned clause is followed
by a list of backwards distances in eleven-bit fields, lowest first.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Nine
open Cslib.RelationAlgebra.Bounded Proof

private def bank : Bank Line :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.leaf (.tri 0 8 5 1 1 1))
    (.leaf (.learn 0x164 0xb4001)))
    (.leaf (.tri 5 0 7 2 1 1)))
    (.fork (.leaf (.cover 1 3))
    (.leaf (.learn 0x238900e4ed 0x2500500f0e125a06c650c516e05c2d988))))
    (.fork (.fork (.leaf (.tri 1 5 2 2 1 2))
    (.leaf (.learn 0x1aa6a1a6 0x2a8a0)))
    (.fork (.leaf (.tri 8 4 8 4 4 3))
    (.leaf (.learn 0x38c1c53 0x3369c1740f7)))))
    (.fork (.fork (.fork (.leaf (.tri 2 4 8 1 2 1))
    (.leaf (.learn 0x2bf 0x1da)))
    (.fork (.leaf (.tri 1 8 5 1 1 1))
    (.leaf (.learn 0xc143786693 (words [0xc29350023545c0dd,
      0x92568eb090238288,
      0x702a1de0ac7c8025,
      0x27040502c0b2aa46,
      0x322350098b481d26,
      0xe])))))
    (.fork (.fork (.leaf (.tri 0 5 2 1 1 1))
    (.leaf (.learn 0x76619429fb2483543305 0x1148050080280c2bf03206892047)))
    (.fork (.leaf (.tri 1 1 1 1 1 1))
    (.leaf (.learn 0x3b619762ed (words [0x611302540a47f2d0,
      0x6a8145a329314145,
      0xa41114540912f63,
      0xed9c948390bc27c1,
      0x2400aba56e8f103,
      0x19e06b00c0f40f])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 8 2 5 2 2 2))
    (.leaf (.tri 8 4 5 1 2 2)))
    (.fork (.leaf (.cover 2 1))
    (.leaf (.learn 0xe4386900ded586692 0x90c03b0f1940351eac700222848230))))
    (.fork (.fork (.leaf (.single 0 1 1 2))
    (.leaf (.learn 0x56162d5 0x3e0ce9e1)))
    (.fork (.leaf (.tri 7 5 2 2 1 1))
    (.leaf (.learn 0x1f27b1ee 0xee1a4)))))
    (.fork (.fork (.fork (.leaf (.cover 6 6))
    (.leaf (.learn 0x1d 0x11f001)))
    (.fork (.leaf (.tri 8 5 0 1 1 1))
    (.leaf (.learn 0x307865d02c091 0x4123884fa63))))
    (.fork (.fork (.leaf (.single 2 8 2 2))
    (.leaf (.learn 0x19f5e891 0x2b27513b101)))
    (.fork (.leaf (.upper 4 2))
    (.leaf (.learn 0x1d9 (words [0x100573c12403009,
      0x2a00495170284894,
      0x78de064acccc8d70,
      0x4c59941772c26b09,
      0x12e066851751cb26,
      0x1419a12278c0e41d,
      0x279d04f6]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.single 1 7 2 2))
    (.leaf (.learn 0x0 0x26801c05400802)))
    (.leaf (.tri 1 6 2 2 2 2)))
    (.fork (.leaf (.tri 0 8 5 1 2 1))
    (.leaf (.learn 0x1e6445c5 0x59288475a55))))
    (.fork (.fork (.leaf (.cover 1 7))
    (.leaf (.learn 0x842ad 0x503b1ed)))
    (.fork (.leaf (.upper 7 1))
    (.leaf (.learn 0x761c072 0x183922)))))
    (.fork (.fork (.fork (.leaf (.tri 0 6 2 2 2 2))
    (.leaf (.learn 0x131 0x139)))
    (.fork (.leaf (.single 4 4 2 2))
    (.leaf (.learn 0x2a6384ff 0x3e89b9f7))))
    (.fork (.fork (.leaf (.single 0 4 2 1))
    (.leaf (.learn 0x222b5b12bc2f4 0x981782b005)))
    (.fork (.leaf (.tri 1 5 2 1 1 1))
    (.leaf (.learn 0x3b5d91c81b 0x7f4d8a0074cdbc770401a67e16d0e42442a58c19a))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 0 7 5 1 2 1))
    (.leaf (.tri 5 7 2 2 1 2)))
    (.fork (.leaf (.upper 8 0))
    (.leaf (.learn 0x305bac373b418 (words [0xb20fa21c2dc63191,
      0xb85d0e409c004134,
      0x10094f00046993e0,
      0xc0ccac27e4741104,
      0xb2f0a057488acf09,
      0xd81230a6a0977])))))
    (.fork (.fork (.leaf (.lower 1 1))
    (.leaf (.learn 0x8e0f6 0x2b8f62d820c06022)))
    (.fork (.leaf (.cover 5 5))
    (.leaf (.learn 0x240ed76c76 0x1601d0b3)))))
    (.fork (.fork (.fork (.leaf (.tri 5 1 2 2 1 1))
    (.leaf (.learn 0xe623 0x508d1)))
    (.fork (.leaf (.cover 8 8))
    (.leaf (.learn 0x21a86307 0x6c567b11))))
    (.fork (.fork (.leaf (.late 2 true 5 3 4))
    (.leaf (.learn 0x1d9c2a19bb10c392b0701a22517aa48fd (words [0x302001381d4b1886,
      0xb2a580a20d52e168,
      0x98be06224d0c8210,
      0x42685d9b9006af90,
      0xa8d55c76800a7b00,
      0x8a95694d022bb46d,
      0x512]))))
    (.fork (.leaf (.single 0 2 2 1))
    (.leaf (.learn 0xa4b07 (words [0x3588000601003007,
      0x987f88c11c44e154,
      0xf286632298a00543,
      0x45759c1210980fc1,
      0x7a1e63ad7d04228,
      0x320302896d01e020,
      0x177c409bdbd6688,
      0xdc59a44212d64720,
      0x6261])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.late 1 false 3 3 4))
    (.leaf (.learn 0x217 0x6c06c03802)))
    (.leaf (.cover 5 7)))
    (.fork (.leaf (.late 2 true 3 3 4))
    (.leaf (.learn 0x39866ec769de 0x4cb80035081190c0c100a0186a09f2d80b83009d))))
    (.fork (.fork (.leaf (.tri 1 8 5 1 2 2))
    (.leaf (.learn 0x24 0x4aa29c01001)))
    (.fork (.leaf (.tri 2 8 1 1 1 1))
    (.leaf (.learn 0x58d0a430d5 0x9b95db31)))))
    (.fork (.fork (.fork (.leaf (.tri 5 2 4 2 1 1))
    (.leaf (.learn 0x2228821e 0xc61fe)))
    (.fork (.leaf (.tri 5 8 2 1 1 1))
    (.leaf (.learn 0xc1437 (words [0x710ba264374d48c0,
      0x482a8c6809172344,
      0x580a27ab44ef0982,
      0x2d0019c90240d17,
      0xa790566c00117f3c,
      0x940c88f910646ca6,
      0x45c9ed789cb002])))))
    (.fork (.fork (.leaf (.tri 4 8 5 2 1 1))
    (.leaf (.learn 0x165a3ce1a85c0 0x50a495309514366b800aa106a470688962269b8331763e41d06227f)))
    (.fork (.leaf (.tri 5 2 7 1 2 1))
    (.leaf (.learn 0xed865f2 (words [0x6c02c5e23e498801,
      0xc000d72b6f2704c9,
      0x503120c450c91091,
      0x6874508282260456,
      0x17b20836d5602e0f,
      0x17585f73ad7413])))))))
    (.fork (.fork (.fork (.fork (.leaf (.upper 6 1))
    (.leaf (.single 0 8 1 1)))
    (.fork (.leaf (.tri 2 8 1 2 1 1))
    (.leaf (.learn 0x9c1c633 0x50265d3ba56))))
    (.fork (.fork (.leaf (.cover 0 6))
    (.leaf (.learn 0x68c39 0x24a2c8ec05f28800c980cb)))
    (.fork (.leaf (.cover 0 8))
    (.leaf (.learn 0xbacb18d5de7668f 0x60ec06d00677008b4022058d99b3f)))))
    (.fork (.fork (.fork (.leaf (.late 1 false 8 3 4))
    (.leaf (.learn 0x25e 0x41077813001)))
    (.fork (.leaf (.tri 6 5 8 4 4 3))
    (.leaf (.learn 0x573910c702a6a8e90 0x4621542b0cc2b2115791db))))
    (.fork (.fork (.leaf (.tri 7 7 7 2 2 2))
    (.leaf (.learn 0x1d9840ff 0x1b090234)))
    (.fork (.leaf (.cover 0 7))
    (.leaf (.learn 0x865c7 (words [0x889192a239401008,
      0x649a4719a1046131,
      0x68cd4e08b4a51781,
      0x4f54398dc6a21a8d,
      0x30571e560a92f86e,
      0x3b0a005124ce3886,
      0x213243dd22b6421c,
      0x29371750025d979a,
      0x966d5f08501fc1]))))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 4 7 1 2))
    (.leaf (.upper 0 2)))
    (.fork (.leaf (.single 4 8 1 2))
    (.leaf (.learn 0x28f841db 0x270d50f1))))
    (.fork (.fork (.leaf (.tri 0 8 5 1 2 2))
    (.leaf (.learn 0x592f4 0x23603407009)))
    (.fork (.leaf (.cover 5 2))
    (.leaf (.learn 0x44910 0xa3935)))))
    (.fork (.fork (.fork (.leaf (.single 6 8 2 1))
    (.leaf (.learn 0x195 0x108)))
    (.fork (.leaf (.cover 2 6))
    (.leaf (.learn 0x2408e3b4c7 0xd8600188760164e51e185216bdd76922))))
    (.fork (.fork (.leaf (.lower 8 2))
    (.leaf (.learn 0x88a72 0x835332852b60044380211200c1e0450128043d8e60084741d0570921d43906e)))
    (.fork (.leaf (.late 0 true 4 3 4))
    (.leaf (.learn 0x76617 (words [0x1eb7008281d9b801,
      0x8651424ad0326501,
      0xfba43ecd04058ff3,
      0xabedb123861e331b,
      0x1c916])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 0 1 5 4 4 3))
    (.leaf (.late 2 false 6 3 4)))
    (.fork (.leaf (.tri 3 0 8 2 1 2))
    (.leaf (.learn 0x3053b835 (words [0x1211619c2fccc8cd,
      0xa01081033372008,
      0xcb2b3400042a96c0,
      0xc9082608a022a005,
      0x80b5ae1581d96050,
      0x160be1d02ca2908c,
      0x5b514bdca33370c8,
      0x3704ac6d8])))))
    (.fork (.fork (.leaf (.late 0 true 0 3 4))
    (.leaf (.learn 0x1d9a4902a420b 0x430c13b63c0c70b4)))
    (.fork (.leaf (.single 8 8 2 2))
    (.leaf (.learn 0xedc1e19745f2 (words [0x852c217618134b79,
      0x700e51c882170c00,
      0x8495743d96436d0,
      0x605c318314140640,
      0x9ad4200818e1e414,
      0x518ab8a20be43c14,
      0xd1b213d8]))))))
    (.fork (.fork (.fork (.leaf (.lower 3 2))
    (.leaf (.learn 0x198 0x1149a810023)))
    (.fork (.leaf (.late 1 true 0 3 4))
    (.leaf (.learn 0x1de31ddb23873 0x10f2f4510d28764964c4398fa040cd151a9c))))
    (.fork (.fork (.leaf (.cover 2 3))
    (.leaf (.learn 0x550e305 0x2264389d86f)))
    (.fork (.leaf (.tri 5 8 2 3 3 4))
    (.leaf (.learn 0x1b 0x37002)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.single 1 7 1 1))
    (.leaf (.learn 0x2d6 0x3e004802)))
    (.leaf (.lower 2 2)))
    (.fork (.leaf (.single 2 4 1 2))
    (.leaf (.learn 0xee3b1db 0x844fba23))))
    (.fork (.fork (.leaf (.tri 5 4 8 4 4 3))
    (.leaf (.learn 0xbced5 0x66298d1021)))
    (.fork (.leaf (.tri 7 3 8 3 3 4))
    (.leaf (.learn 0x1460d513 0x382d80c190e)))))
    (.fork (.fork (.fork (.leaf (.tri 5 1 2 2 2 2))
    (.leaf (.learn 0x2c4b0ac0 0xd5004)))
    (.fork (.leaf (.single 2 6 1 2))
    (.leaf (.learn 0xc1437865db (words [0x2a0041ac4ec5e0e1,
      0x2848053189272015,
      0x78fd00cb34af1da1,
      0x175568d205c3cc1,
      0x8db220108488612f,
      0x3dd6c803058c990b,
      0x4e12ca306281e450,
      0x9d8905659e004012,
      0xb41ead04d0c82289,
      0xa317118c9bd342b])))))
    (.fork (.fork (.leaf (.tri 8 5 1 2 1 1))
    (.leaf (.learn 0x2a6a3cdf 0x1b8971d7)))
    (.fork (.leaf (.cover 5 4))
    (.leaf (.learn 0x3b61976038 (words [0x100105a4096a2c6,
      0xaa6e44384b43046c,
      0x80254389142208e0,
      0xe4581d30c07a08cf,
      0x3851ac051c92ce5c,
      0xd3c32])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 3 0 5 2 1 2))
    (.leaf (.late 0 false 6 3 4)))
    (.fork (.leaf (.tri 6 3 0 1 2 1))
    (.leaf (.learn 0x305865dbbad4606293 (words [0x8a8101be08c38958,
      0xd22941294d55c004,
      0x410014e2189ba222,
      0x609d5c9ba1ae1d10,
      0xb0a372c386182657,
      0x6a50a8d21d4298e6,
      0x414])))))
    (.fork (.fork (.leaf (.tri 1 2 3 1 2 1))
    (.leaf (.learn 0x3da33 0x12d14a88)))
    (.fork (.leaf (.single 2 8 1 2))
    (.leaf (.learn 0x2388d232 0xbb916)))))
    (.fork (.fork (.fork (.leaf (.lower 7 1))
    (.leaf (.learn 0x120380c 0x6b13d)))
    (.fork (.leaf (.tri 4 0 5 3 3 4))
    (.leaf (.learn 0x30715ced76c39 (words [0x643055863ace28fa,
      0xf8240b910751a254,
      0x131019c3513a1a53,
      0x84b985088502c2c0,
      0x1290d0228248bc3d,
      0xd8cc61470f070570,
      0xc94320030e4])))))
    (.fork (.fork (.leaf (.tri 5 2 4 1 1 1))
    (.leaf (.learn 0x1d8c3 0x4b63207c876)))
    (.fork (.leaf (.tri 8 6 3 2 1 1))
    (.leaf (.learn 0x865de166eb (words [0x1b05570e37c0f804,
      0x8c8a4282b609c504,
      0x2ab73b29e89a1c02,
      0xc0dd0c04d244bd02,
      0x82351af287883d07,
      0xbb82a00347e1a908,
      0x7932eb204bb2c26c,
      0xcc932035459800b,
      0x17e6]))))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.lower 2 0))
    (.leaf (.tri 5 6 2 2 1 1)))
    (.fork (.leaf (.tri 0 5 8 2 1 2))
    (.leaf (.learn 0xc1439 (words [0x522bf350440c3975,
      0x585641d03c0ec1b0,
      0x2904482acaa9783,
      0xa044668120fc2107,
      0x8095740e118abb0f,
      0x1743ca9e0104c93e,
      0x1601e65402905122,
      0xc5f0013ba0086f2,
      0x51c45c51b9bb046c,
      0x5a08e83])))))
    (.fork (.fork (.leaf (.tri 1 8 2 2 1 1))
    (.leaf (.learn 0x21a86305 0x3549423f)))
    (.fork (.leaf (.single 3 5 2 1))
    (.leaf (.learn 0xd4360d6 0x14e11d)))))
    (.fork (.fork (.fork (.leaf (.tri 8 0 8 3 3 4))
    (.leaf (.learn 0x2cd 0xad801)))
    (.fork (.leaf (.tri 1 7 2 1 2 2))
    (.leaf (.learn 0x76f07864ed0610ab89cf 0xa87991a4c6a408f061))))
    (.fork (.fork (.leaf (.tri 8 4 5 2 2 2))
    (.leaf (.learn 0x9cb12 0x3294a4f882400853)))
    (.fork (.leaf (.tri 0 8 5 2 2 2))
    (.leaf (.learn 0x5705885ead51835 0x5497db122c2d781e22c0a0e917ab56))))))
    (.fork (.fork (.fork (.fork (.leaf (.late 1 false 7 3 4))
    (.leaf (.late 1 false 5 3 4)))
    (.fork (.leaf (.tri 6 3 8 1 2 2))
    (.leaf (.learn 0xc14ee065de 0x19c62cacca7801004080648ab))))
    (.fork (.fork (.leaf (.tri 5 2 7 1 2 2))
    (.leaf (.learn 0x1d9391ed 0x2fa614e8127)))
    (.fork (.leaf (.single 3 8 2 1))
    (.leaf (.learn 0x3910cb3aa6a49c0a8e90 0x68508a2)))))
    (.fork (.fork (.fork (.leaf (.tri 2 7 4 1 2 1))
    (.leaf (.learn 0x12f 0x88)))
    (.fork (.leaf (.single 1 2 2 1))
    (.leaf (.learn 0x2d6b9c17 0x4093e9ce))))
    (.fork (.fork (.leaf (.cover 8 7))
    (.leaf (.learn 0x1be701a22517ab8b07 0xa88d736cbcc011210023540907b)))
    (.fork (.leaf (.tri 7 1 8 1 1 1))
    (.leaf (.learn 0xa4902 0x3170f62dd09001))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.single 0 6 2 2))
    (.leaf (.learn 0x21b 0x38801)))
    (.leaf (.tri 1 7 2 2 2 2)))
    (.fork (.leaf (.tri 4 1 5 1 2 2))
    (.leaf (.learn 0x58b5856 0x2683686c))))
    (.fork (.fork (.leaf (.upper 2 2))
    (.leaf (.learn 0x5423f 0x9c75926)))
    (.fork (.leaf (.late 0 false 3 3 4))
    (.leaf (.learn 0x5950d 0x1b2b43)))))
    (.fork (.fork (.fork (.leaf (.tri 4 1 5 1 1 1))
    (.leaf (.learn 0x6c1a866 0xb080e)))
    (.fork (.leaf (.cover 7 4))
    (.leaf (.learn 0x305 (words [0xf02f71bc50c708c3,
      0x3e414071cd02c0e0,
      0x99101a38c8c04a4,
      0xe010f109c2502b8a,
      0x8010d2264c00192c,
      0x8b59f9b4118970c6,
      0x5613ca50140cd068,
      0xbd8d05e5ae024052,
      0x342eaf0510d02389,
      0xa717919c9dd382c])))))
    (.fork (.fork (.leaf (.tri 5 6 2 1 2 1))
    (.leaf (.learn 0x312bc63d 0x17474239)))
    (.fork (.leaf (.late 0 true 8 3 4))
    (.leaf (.learn 0x1e680e3d 0xfd481f7))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 1 1 1 2 2 2))
    (.leaf (.tri 7 2 8 1 2 2)))
    (.fork (.leaf (.lower 7 2))
    (.leaf (.learn 0x3053921976ee2428183b4b0 0x43c9178ae3aac48e0b161960b83c849))))
    (.fork (.fork (.leaf (.late 2 false 1 3 4))
    (.leaf (.learn 0x2197edd924aeb2b08e2b9d5 0x223458a09218d95242b8aa83e)))
    (.fork (.leaf (.late 2 true 2 3 4))
    (.leaf (.learn 0xbaddf 0x6a01127845c3b1b445ad108a167)))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 1 1 1 1))
    (.leaf (.learn 0x67 0xac)))
    (.fork (.leaf (.single 5 8 2 1))
    (.leaf (.learn 0x3293b50cc1dda701bebb1a3 0x55d84b2a3a87b4398365743109b101))))
    (.fork (.fork (.leaf (.single 3 8 1 1))
    (.leaf (.learn 0xe461182 0xb09e840a6d40095f)))
    (.fork (.leaf (.tri 3 3 3 1 1 1))
    (.leaf (.learn 0x1df 0x136801)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 2 6 2 1))
    (.leaf (.single 1 2 2 2)))
    (.fork (.leaf (.late 0 false 2 3 4))
    (.leaf (.learn 0x1aa7b601 0x270c11d6))))
    (.fork (.fork (.leaf (.tri 8 0 5 1 2 2))
    (.leaf (.learn 0xb3c57 0xa47fa9a03200461226)))
    (.fork (.leaf (.late 1 true 5 3 4))
    (.leaf (.learn 0xca326 0x9f932)))))
    (.fork (.fork (.fork (.leaf (.tri 0 4 2 4 4 3))
    (.leaf (.learn 0x1c8719c4 0x7d90e)))
    (.fork (.leaf (.cover 1 4))
    (.leaf (.learn 0xc1c573b6a6745d9 (words [0x7eabb41ac44de8f2,
      0x105a87fa8511a301,
      0x68395cc9b0ce9f41,
      0x26c0009b25f2c68a,
      0x5e8a38a36b])))))
    (.fork (.fork (.leaf (.tri 5 1 2 1 2 2))
    (.leaf (.learn 0xa99b6 0x7a3148184304b)))
    (.fork (.leaf (.tri 6 2 3 1 2 1))
    (.leaf (.learn 0x76457 0xca8da1a66a03697343a900209022084d0b6057008df422802))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 5 1 7 1 1 1))
    (.leaf (.tri 8 0 5 2 1 1)))
    (.fork (.leaf (.tri 5 6 3 2 1 1))
    (.leaf (.learn 0x380ded286eed 0x3280f2a5))))
    (.fork (.fork (.leaf (.cover 6 0))
    (.leaf (.learn 0x305b5835 0x1284014d)))
    (.fork (.leaf (.early 1 true 8 3 4))
    (.leaf (.learn 0x3b7078650a76c18742eb 0x26527ce883401502c03c051f0)))))
    (.fork (.fork (.fork (.leaf (.tri 8 1 5 2 1 1))
    (.leaf (.learn 0x2108320a 0x3a1a9)))
    (.fork (.leaf (.cover 8 1))
    (.leaf (.learn 0x1843b147b9f0a (words [0x3b935206404181dd,
      0xa88505210c08c7f4,
      0xe74cc1e4d70a21,
      0xc3b144af85186244,
      0x9d96442814cb231c,
      0x1509f16f6958af])))))
    (.fork (.fork (.leaf (.single 1 7 1 2))
    (.leaf (.learn 0x1bb68b07 0x5f6498df083)))
    (.fork (.leaf (.lower 5 1))
    (.leaf (.learn 0x36 0x16c09002))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.single 0 7 2 1))
    (.leaf (.learn 0x59 0x39802)))
    (.leaf (.tri 5 6 3 1 2 2)))
    (.fork (.leaf (.single 0 2 1 2))
    (.leaf (.learn 0x79946 0x4fceba6957609c46247))))
    (.fork (.fork (.leaf (.tri 1 8 2 2 2 2))
    (.leaf (.learn 0x15c56156 0x24a0a)))
    (.fork (.leaf (.tri 8 3 5 1 1 1))
    (.leaf (.learn 0x2e6582e81490b 0x16d6fe68092aa55565cc5985f1ccc300080908a5dceb118)))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 2 2 1 1))
    (.leaf (.learn 0x25d 0x1d3)))
    (.fork (.leaf (.single 4 4 1 1))
    (.leaf (.learn 0xc16e2865db1d8b3 (words [0x2f9e51963705a0d4,
      0x84785218700623c,
      0x28c43d6a5972a150,
      0xa068ceab92de9992,
      0xa9e4948507989f22,
      0x908cc])))))
    (.fork (.fork (.leaf (.tri 3 0 7 1 2 1))
    (.leaf (.learn 0x8430b 0x2021750a8241828e3749a4151274b40c816132)))
    (.fork (.leaf (.tri 8 5 0 1 2 2))
    (.leaf (.learn 0xed865d8b9ae8 (words [0xd685305640169002,
      0x4633c0d81c02c7d8,
      0x53a8228d65660120,
      0x46dc020030029ad8,
      0x3dc0850d03b08])))))))
    (.fork (.fork (.fork (.fork (.leaf (.late 0 false 0 3 4))
    (.leaf (.lower 8 1)))
    (.fork (.leaf (.single 3 7 1 2))
    (.leaf (.learn 0xc14e4386ed (words [0x669b601c4785b899,
      0xa06349e866280a2d,
      0x18043462c06313c2,
      0xeb240188c1248c8b,
      0x8e706c9ac0104647,
      0x28d8218a010b1803,
      0xf71aa81852935440,
      0x661093924ac00a])))))
    (.fork (.fork (.leaf (.tri 8 3 0 1 1 1))
    (.leaf (.learn 0xc15fb7389024adf 0xa404833cbfa26)))
    (.fork (.leaf (.tri 6 6 6 1 1 1))
    (.leaf (.learn 0x1023f8fc 0xd599e)))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 2 1 2 2))
    (.leaf (.learn 0x1b66c9b0 0x6ea4b)))
    (.fork (.leaf (.tri 5 2 4 2 1 2))
    (.leaf (.learn 0x307b58ed76eb1 0x3c021ac62fad547183b0ec051580ba1107187c92e0c017c960d9))))
    (.fork (.fork (.leaf (.tri 8 3 0 2 1 2))
    (.leaf (.learn 0x5e88a 0x4413156656c00903)))
    (.fork (.leaf (.early 2 true 2 3 4))
    (.leaf (.learn 0xc1ddbb88c6425d1 0x2ba3206051a397)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 5 7 2 1))
    (.leaf (.cover 2 0)))
    (.fork (.leaf (.cover 6 3))
    (.leaf (.learn 0x1c0b3aa6a4292430df 0xaac731743f0004b311b5ca8d41284e5700d85f10e))))
    (.fork (.fork (.leaf (.tri 0 5 2 2 1 1))
    (.leaf (.learn 0x57299 0x4092970)))
    (.fork (.leaf (.tri 8 4 2 4 4 3))
    (.leaf (.learn 0x421003e 0x17517a)))))
    (.fork (.fork (.fork (.leaf (.tri 5 2 7 2 1 2))
    (.leaf (.learn 0xc6308c0 0x9923e)))
    (.fork (.leaf (.single 4 7 2 1))
    (.leaf (.learn 0x28ea98e1a4a90 0x1f8d041fa75))))
    (.fork (.fork (.leaf (.upper 1 2))
    (.leaf (.learn 0x2228f513 0x228ce1ae)))
    (.fork (.leaf (.single 0 5 2 2))
    (.leaf (.learn 0xbb2ea85ddb 0x6f57433d))))))
    (.fork (.fork (.fork (.fork (.leaf (.late 0 true 7 3 4))
    (.leaf (.single 2 7 1 2)))
    (.fork (.leaf (.upper 8 2))
    (.leaf (.learn 0x3053b81977aeb (words [0x5a9423ea290638a9,
      0x8c0781aac71ca858,
      0x687f592004b32dd3,
      0x866893977426024a,
      0x691044148708112,
      0xc70688342e65a4e4,
      0x173b63818c00d38e,
      0x5a1])))))
    (.fork (.fork (.leaf (.tri 4 2 5 3 3 4))
    (.leaf (.learn 0x1d91d9cf 0x4522bca0044)))
    (.fork (.leaf (.single 4 5 2 2))
    (.leaf (.learn 0x2eb8d1db (words [0x8d1e615a010b6806,
      0x98030058bf036d28,
      0xd398208d255e0020,
      0x6b046d0b22840057,
      0x4b61089a0174c]))))))
    (.fork (.fork (.fork (.leaf (.tri 6 3 8 2 1 1))
    (.leaf (.learn 0x2d6b52d2 0x45942)))
    (.fork (.leaf (.tri 5 1 2 1 2 1))
    (.leaf (.learn 0x15f0b855d9 0x2953a4aa58c801320574c0a2a2c613d7e1d76964b59f0994d436985329))))
    (.fork (.fork (.leaf (.cover 1 0))
    (.leaf (.learn 0x17a6748f 0x2d667153113)))
    (.fork (.leaf (.late 2 false 8 3 4))
    (.leaf (.learn 0xa4ad7 (words [0xc505b00402002809,
      0x1598d9232be569,
      0xd86635a18c2b91e4,
      0xa9191990b040e79a,
      0x3c062a7743c8b55b,
      0xce8a22fc002df482,
      0x4947856f0510d6])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 3 0 5 1 2 1))
    (.leaf (.learn 0x313 0x10c001)))
    (.leaf (.tri 3 8 5 1 2 1)))
    (.fork (.leaf (.tri 5 0 7 2 1 2))
    (.leaf (.learn 0xc16eabb0e9 0x3d4e39e9))))
    (.fork (.fork (.leaf (.upper 6 2))
    (.leaf (.learn 0xbd161 0x409b99e)))
    (.fork (.leaf (.single 6 8 2 2))
    (.leaf (.learn 0x6e93 0x19cd997b)))))
    (.fork (.fork (.fork (.leaf (.upper 6 0))
    (.leaf (.learn 0x1f9 0x179)))
    (.fork (.leaf (.late 1 false 6 3 4))
    (.leaf (.learn 0x8e2048d5db 0x4f653c16934))))
    (.fork (.fork (.leaf (.tri 0 8 2 4 4 3))
    (.leaf (.learn 0x312bce3f 0x16c84970)))
    (.fork (.leaf (.cover 8 6))
    (.leaf (.learn 0xe41590cba2e6a30feb3aa670185
      0x365139741d6654180dd050e7c009bf17c5f4f433355c6d43ea3814633db80ee))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 1 5 2 2 1 1))
    (.leaf (.single 0 1 1 1)))
    (.fork (.leaf (.tri 5 7 2 1 1 1))
    (.leaf (.learn 0xe48650a23890302df060ed 0xf8019521561200210b41c55c6eac957e36002a2c))))
    (.fork (.fork (.leaf (.tri 3 2 5 4 4 3))
    (.leaf (.learn 0xc160b7ec92b88a3 0xac05835d3229109202137a6e)))
    (.fork (.leaf (.tri 5 2 1 1 2 2))
    (.leaf (.learn 0x307c019f 0x1cc52d6)))))
    (.fork (.fork (.fork (.leaf (.tri 4 1 5 2 2 2))
    (.leaf (.learn 0x325 0xb2)))
    (.fork (.leaf (.late 2 false 2 3 4))
    (.leaf (.learn 0x30715ced0e1f3 (words [0x21dd1fe384e5900,
      0x9c074019d23d60d0,
      0x5ac930a1417f91d4,
      0xc5e086a931363398,
      0x131509e8d5a0212,
      0x56c23af41b43509a,
      0x670d04d880ae639c,
      0x58808e50ec44068,
      0x44666f8010581620,
      0x38e1e44591])))))
    (.fork (.fork (.leaf (.tri 5 8 2 2 1 2))
    (.leaf (.learn 0x1134f82b 0x1e48ea9b)))
    (.fork (.leaf (.tri 0 8 5 2 1 2))
    (.leaf (.learn 0x39 0x2aa1b427a2f224530bd001)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.cover 1 8))
    (.leaf (.single 5 7 1 2)))
    (.fork (.leaf (.cover 2 8))
    (.leaf (.learn 0xe037069d9 0x26d4c864))))
    (.fork (.fork (.leaf (.cover 7 7))
    (.leaf (.learn 0x2a285 0x41467945091)))
    (.fork (.leaf (.tri 5 4 6 1 1 1))
    (.leaf (.learn 0xde390e0 0x131a0d)))))
    (.fork (.fork (.fork (.leaf (.late 2 true 4 3 4))
    (.leaf (.learn 0x8a21884 0x7f1aa)))
    (.fork (.leaf (.tri 8 6 3 1 2 2))
    (.leaf (.learn 0x1616314856 0x3042126c8418f7))))
    (.fork (.fork (.leaf (.single 7 8 2 2))
    (.leaf (.learn 0x689f2 0x5b20cc1a061)))
    (.fork (.leaf (.tri 7 0 8 3 3 4))
    (.leaf (.learn 0x7670b 0x34338a339490684360fc831e807cc0c8594709665575142230dc801802))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 0 6 1 1))
    (.leaf (.tri 5 2 1 2 1 1)))
    (.fork (.leaf (.tri 7 2 4 1 2 2))
    (.leaf (.learn 0x764ae2b18375473ac219 0x15512e3cc97541b080bc1312bac55c2c803d8a415478d25131))))
    (.fork (.fork (.leaf (.single 1 4 2 1))
    (.leaf (.learn 0x2a283 0x4548ad5b0b1)))
    (.fork (.leaf (.single 2 6 2 2))
    (.leaf (.learn 0xe44310a702cea98ff 0x2c32ea71500a90401a9b00de)))))
    (.fork (.fork (.fork (.leaf (.tri 1 8 2 1 1 1))
    (.leaf (.learn 0x2f4bcaf0 0x458cb)))
    (.fork (.leaf (.tri 0 7 4 2 2 2))
    (.leaf (.learn 0x733b090239db 0x444be14634e1e1269331f81d99b29e))))
    (.fork (.fork (.leaf (.tri 3 7 5 4 4 3))
    (.leaf (.learn 0xc01bd 0x1da5d1360d8)))
    (.fork (.leaf (.tri 8 1 5 1 2 2))
    (.leaf (.learn 0x35 0xe604006802)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 5 6 2 1 1 1))
    (.leaf (.learn 0x2ed 0x1b7802)))
    (.leaf (.single 4 7 2 2)))
    (.fork (.leaf (.tri 8 2 5 2 1 2))
    (.leaf (.learn 0x3050e6eb (words [0x5899a05817846967,
      0x2ca08a399e05c259,
      0x20d213a5a8380764,
      0x2ab01522355a00c0,
      0x81d0c26385fb0505,
      0x41190e27432c5e,
      0x25c0980d0061a0])))))
    (.fork (.fork (.leaf (.single 2 2 1 1))
    (.leaf (.learn 0x21 0x6a21c69823)))
    (.fork (.leaf (.single 4 8 2 1))
    (.leaf (.learn 0xe035c1eecb3965 (words [0x3a070a04608db3d,
      0x888344f971282d7c,
      0xc83801a7b8099da6,
      0x225480d859c41db,
      0x31101ebf4071bb02,
      0x18cd7977552d504c]))))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 1 1 2 1))
    (.leaf (.learn 0x3 0x1a1)))
    (.fork (.leaf (.tri 5 4 6 1 2 1))
    (.leaf (.learn 0x3050ddd9 (words [0xc593b00e3605f0e3,
      0x9e580ee0962442a0,
      0xa0301ea0c47f8085,
      0x824c3197a0beabc6,
      0x2c0648646e91208,
      0x320440944a026147,
      0x5cd6314857a])))))
    (.fork (.fork (.leaf (.tri 7 4 8 1 2 2))
    (.leaf (.learn 0x2f4b4d11 0x130bda24)))
    (.fork (.leaf (.tri 3 0 8 1 1 1))
    (.leaf (.learn 0xed86439 0x618c41a26499795d174d091520b1d84a08f1560ae4116b001))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 3 8 5 1 2 2))
    (.leaf (.tri 6 2 3 2 2 2)))
    (.fork (.leaf (.tri 4 8 2 2 1 1))
    (.leaf (.learn 0x2e817 0x2a49ca24))))
    (.fork (.fork (.leaf (.single 4 5 2 1))
    (.leaf (.learn 0x7c99f 0x1c43d1000aa)))
    (.fork (.leaf (.tri 8 0 2 2 1 1))
    (.leaf (.learn 0xb88ad 0x514bbb90)))))
    (.fork (.fork (.fork (.leaf (.single 7 7 1 1))
    (.leaf (.learn 0x241 0x8e0c7)))
    (.fork (.leaf (.single 3 6 1 2))
    (.leaf (.learn 0xc1c573b5db (words [0x6530758a3b4e38fc,
      0xfc248ba10951e25c,
      0x813001e2913b1a73,
      0x855c21af06243586,
      0x30c00e22941b0d00,
      0x60012f10f06119a,
      0x7a1700fd570e7002,
      0xa84606931cad1380,
      0xa2921c0e1ae260a1,
      0x40719b0e81fdb299,
      0x29])))))
    (.fork (.fork (.leaf (.tri 2 7 4 1 1 1))
    (.leaf (.learn 0x430e4ca5bb60aeb 0x2b6788ff9af00e551718d93ba738ac8c4)))
    (.fork (.leaf (.tri 8 0 5 1 2 1))
    (.leaf (.learn 0x86546 0x300452a6d3d090491b48f8460010c21989f10c4945f4d914d1c813c922f6)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 1 8 1 2))
    (.leaf (.upper 5 2)))
    (.fork (.leaf (.cover 8 5))
    (.leaf (.learn 0x2d559113 0x332660e7887))))
    (.fork (.fork (.leaf (.tri 2 4 8 2 1 1))
    (.leaf (.learn 0x842ab 0x68c5a84)))
    (.fork (.leaf (.tri 7 2 4 2 1 2))
    (.leaf (.learn 0x8fa3c 0xa3930)))))
    (.fork (.fork (.fork (.leaf (.tri 3 0 8 1 2 2))
    (.leaf (.learn 0x2a6a8aa0 0x851f2)))
    (.fork (.leaf (.tri 4 1 5 2 1 1))
    (.leaf (.learn 0x10c76f073b7296f9c042ade752eb 0x23c39c8b8821a81b0bd5490601ea174c5120))))
    (.fork (.fork (.leaf (.single 4 7 1 1))
    (.leaf (.learn 0x2228fd11 0x23948a2d)))
    (.fork (.leaf (.tri 4 8 5 1 2 1))
    (.leaf (.learn 0x1d9ba41a (words [0x7eace27cdb81fb73,
      0xcab988a143476e88,
      0xd9023c80e97f9073,
      0x16423b7d01285c1,
      0xb5806a7845e15724,
      0x58dc136045ce997b,
      0x545fac501f0c82c8,
      0x1])))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 0 7 2 2))
    (.leaf (.late 1 true 2 3 4)))
    (.fork (.leaf (.tri 6 3 0 1 2 2))
    (.leaf (.learn 0xe1c8 0x6d13962e544008ad))))
    (.fork (.fork (.leaf (.tri 5 2 8 2 1 1))
    (.leaf (.learn 0x1d90e017 0x1a2890fb02d)))
    (.fork (.leaf (.tri 4 2 5 2 2 2))
    (.leaf (.learn 0x30784038b98fe37d0b 0x1aead31663248e8140688289312006c0dd1b880)))))
    (.fork (.fork (.fork (.leaf (.late 2 true 0 3 4))
    (.leaf (.learn 0x149 0x137001)))
    (.fork (.leaf (.cover 0 0))
    (.leaf (.learn 0x7676c8f 0x5dac25aa908))))
    (.fork (.fork (.leaf (.late 0 false 1 3 4))
    (.leaf (.learn 0xed6f9c025307b8983 0x88f244)))
    (.fork (.leaf (.single 0 4 1 1))
    (.leaf (.learn 0x292 (words [0x2db8e0be01806809,
      0x4e474b1aee0d4579,
      0xd9224081698fbc22,
      0x20d8c80142800c2,
      0xbeb0521a11ba1b68,
      0x1ce])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.lower 4 1))
    (.leaf (.learn 0x55 0xbe809001)))
    (.leaf (.tri 7 5 8 1 2 1)))
    (.fork (.leaf (.late 1 false 0 3 4))
    (.leaf (.learn 0x329b5513 0x5f66444a19038e9404507f))))
    (.fork (.fork (.leaf (.single 4 8 2 2))
    (.leaf (.learn 0x237 0xa2522801)))
    (.fork (.leaf (.cover 0 1))
    (.leaf (.learn 0x2ceb2ac8 0x19393a)))))
    (.fork (.fork (.fork (.leaf (.single 0 4 1 2))
    (.leaf (.learn 0x31ec6b18 0xad176)))
    (.fork (.leaf (.upper 5 0))
    (.leaf (.learn 0x1db0e019 0x2d28bd980c5))))
    (.fork (.fork (.leaf (.tri 3 0 8 2 1 1))
    (.leaf (.learn 0xc7ac9 0x200b59b5)))
    (.fork (.leaf (.early 1 true 2 3 4))
    (.leaf (.learn 0x288b24ad 0xd4ed319))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 4 8 5 1 1 1))
    (.leaf (.tri 7 5 8 3 3 4)))
    (.fork (.leaf (.tri 6 2 3 2 1 1))
    (.leaf (.learn 0xc16eb0dced06219 0x50cb27600420162a380620041681a096588d78d22b86647c0c3))))
    (.fork (.fork (.leaf (.tri 8 4 5 1 1 1))
    (.leaf (.learn 0x18012 0x250844466f000907)))
    (.fork (.leaf (.tri 5 2 1 2 2 2))
    (.leaf (.learn 0x1648d0ef (words [0x561676a205da3116,
      0xa8848a28112f4454,
      0x19f30a80a4171061,
      0xa910050fe314440d,
      0xd02604]))))))
    (.fork (.fork (.fork (.leaf (.single 2 2 2 2))
    (.leaf (.learn 0x75 0x76801)))
    (.fork (.leaf (.tri 5 7 2 2 2 2))
    (.leaf (.learn 0x2d63b70776ab1 (words [0x9c0f8216394818df,
      0xcc354360950d6ce8,
      0x30943a4414f893a4,
      0xc11cf7882070af06,
      0xb671f87ecc48543a,
      0x1ab6945b48e])))))
    (.fork (.fork (.leaf (.cover 2 2))
    (.leaf (.learn 0xa20a8 0x37a0d02a179)))
    (.fork (.leaf (.cover 4 4))
    (.leaf (.learn 0x19 0x28002001)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 0 5 2 2 2 2))
    (.leaf (.single 4 5 1 2)))
    (.fork (.leaf (.tri 2 7 8 2 2 2))
    (.leaf (.learn 0x38bb437b561b (words [0x830902102cc5a17f,
      0xaa6d8cf8c2298624,
      0x38c11f44b02304a2,
      0x858d2a07e10413d2,
      0xa4f00227d8018600,
      0x13b0ed4fe3c491])))))
    (.fork (.fork (.leaf (.tri 6 3 8 1 2 1))
    (.leaf (.learn 0x88842 0xfb0bb52415800886)))
    (.fork (.leaf (.tri 7 2 8 1 2 1))
    (.leaf (.learn 0x300a82c 0x10d9c1)))))
    (.fork (.fork (.fork (.leaf (.tri 3 2 3 4 4 3))
    (.leaf (.learn 0x1f7 0xed)))
    (.fork (.leaf (.single 8 8 1 1))
    (.leaf (.learn 0xc1c573b5d0a388ea981b (words [0x612ff57a744df8f4,
      0xec228b610150e23c,
      0x412800e2713719f3,
      0x42c01baa629e0ed7,
      0x6108185562680e,
      0x81c701f75ac9856d,
      0x4c018cb0382e9688,
      0x1138])))))
    (.fork (.fork (.leaf (.upper 3 0))
    (.leaf (.learn 0x10c392cea99c06eea142a8f 0xe216702e69c0d151)))
    (.fork (.leaf (.tri 8 3 0 2 2 2))
    (.leaf (.learn 0x76458 (words [0x6900773811c02002,
      0xba17800832392d1c,
      0x5013350364cb9450,
      0xe4190aa220865249,
      0xb12074120dd11512,
      0x4a52117535404825,
      0x5e1c6b756fa4c07c,
      0xde9])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 7 5 8 1 1 1))
    (.leaf (.learn 0x69 0x212)))
    (.fork (.leaf (.tri 4 8 5 1 2 2))
    (.leaf (.learn 0xc14ee (words [0x360b033e340698b5,
      0x100281c9bf0100a9,
      0x300501a560ac8062,
      0xe9340ba8600e090d,
      0x8521205b8ff2153d,
      0x3555a9a249030044,
      0xd61540101d83c214,
      0x388891a0ea198ba9,
      0x4524a5cea12e3b22,
      0xc0100361814164b2,
      0x2ce4bd3080132415,
      0x1b])))))
    (.fork (.fork (.leaf (.tri 8 3 0 1 2 2))
    (.leaf (.learn 0x1d97ec9273871 0x600eb0803b94a24e)))
    (.fork (.leaf (.tri 5 6 2 2 2 2))
    (.leaf (.learn 0xedc1c5623ae8b9839 0x3273522c8f92031964805f14e)))))
    (.fork (.fork (.fork (.leaf (.tri 0 5 8 1 2 2))
    (.leaf (.learn 0x1d4741ce 0x3596b)))
    (.fork (.leaf (.tri 3 8 0 1 2 2))
    (.leaf (.learn 0x58bb1843b147 0xa2d3c35e2d2618010e94d00050b0a621c120ff87926e40c191df))))
    (.fork (.fork (.leaf (.tri 2 5 8 3 3 4))
    (.leaf (.learn 0x219c15d02c2dd 0xd38805c8a48679f7)))
    (.fork (.leaf (.tri 5 1 5 4 4 3))
    (.leaf (.learn 0x30a 0x33801)))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.cover 4 5))
    (.leaf (.learn 0x2eb 0xde001)))
    (.leaf (.tri 3 0 5 2 1 1)))
    (.fork (.leaf (.tri 5 4 6 2 2 2))
    (.leaf (.learn 0xc16eb8650b (words [0x7b2fe17822d23097,
      0x9a1a832832454290,
      0x3859004099038285,
      0xc9a15d0cd1305941,
      0x13e3a])))))
    (.fork (.fork (.leaf (.tri 0 5 2 2 1 2))
    (.leaf (.learn 0x275 0x24819)))
    (.fork (.leaf (.late 0 true 1 3 4))
    (.leaf (.learn 0xb9960ba05216056 0x4f0b62045d409c3a8f2)))))
    (.fork (.fork (.fork (.leaf (.tri 8 4 5 2 1 1))
    (.leaf (.learn 0xcd 0x1d3)))
    (.fork (.leaf (.single 4 5 1 1))
    (.leaf (.learn 0x305bae1976cc6 0xc320e7a877b27038759958e0086b60221363ae2448e8a330c00847175))))
    (.fork (.fork (.leaf (.upper 0 0))
    (.leaf (.learn 0x2c8912c307 0xa9cad239)))
    (.fork (.leaf (.tri 8 6 3 2 2 2))
    (.leaf (.learn 0x7508f 0x50d392d0))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 1 5 2 1 2 1))
    (.leaf (.late 2 false 4 3 4)))
    (.fork (.leaf (.tri 8 2 5 2 1 1))
    (.leaf (.learn 0x21076cfd 0x295132cf))))
    (.fork (.fork (.leaf (.single 5 8 2 2))
    (.leaf (.learn 0x58453 0xa036ce983e)))
    (.fork (.leaf (.single 3 6 2 2))
    (.leaf (.learn 0x380d036 0xde118)))))
    (.fork (.fork (.fork (.leaf (.tri 2 1 5 4 4 3))
    (.leaf (.learn 0x2e2b7adc 0x729dc)))
    (.fork (.leaf (.cover 5 0))
    (.leaf (.learn 0x30715ced741db23aa6 (words [0x62b02580360e10f7,
      0xf2234b7904514248,
      0x509f368125389a23,
      0x400ca903e5d6c340,
      0x8015d81ccbfb2f00,
      0xb14be3541c404c30,
      0xd6bc654a61bb1de,
      0x41438c070])))))
    (.fork (.fork (.leaf (.single 2 5 2 2))
    (.leaf (.learn 0x22975 0x21d13aaa)))
    (.fork (.leaf (.upper 0 1))
    (.leaf (.learn 0xd71f871 0x1311c33d)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 7 2 4 1 2 1))
    (.leaf (.tri 0 5 8 2 1 1)))
    (.fork (.leaf (.tri 5 7 2 2 1 1))
    (.leaf (.learn 0x701be37d07 0x5b968b02))))
    (.fork (.fork (.leaf (.single 6 8 1 1))
    (.leaf (.learn 0x6daa3 0xbc45a79)))
    (.fork (.leaf (.tri 1 6 2 2 1 1))
    (.leaf (.learn 0x9c2609a 0x1752bf)))))
    (.fork (.fork (.fork (.leaf (.upper 2 0))
    (.leaf (.learn 0x11444910 0x9b173)))
    (.fork (.leaf (.lower 0 2))
    (.leaf (.learn 0x10c428b2b7a91 0x19b9224943c0c2adc0d418cb7b1f))))
    (.fork (.fork (.leaf (.single 5 5 2 2))
    (.leaf (.learn 0x2728f563 0x40c67519850)))
    (.fork (.leaf (.tri 5 8 2 2 1 1))
    (.leaf (.learn 0x329bb0afc2ead85cedbc5d9 (words [0x152c90a81089cb69,
      0x4d3cde200236814,
      0xda29742bc9a98300,
      0xe770a90012bcdf5a,
      0x14f5f0c3c1cb132b])))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 0 3 2 2))
    (.leaf (.tri 0 6 2 1 1 1)))
    (.fork (.leaf (.cover 7 1))
    (.leaf (.learn 0xc16eb3b837 0xccb13560004161b21aa57cce0c6))))
    (.fork (.fork (.leaf (.tri 1 6 2 1 1 1))
    (.leaf (.learn 0x428d419 0x41246930899)))
    (.fork (.leaf (.single 1 4 2 2))
    (.leaf (.learn 0xc1e3476c5606838 0xfb113412634ee80d02000815031)))))
    (.fork (.fork (.fork (.leaf (.tri 4 2 5 1 2 2))
    (.leaf (.learn 0x13e4e938 0x4c238)))
    (.fork (.leaf (.single 5 5 1 1))
    (.leaf (.learn 0x15d0c855d9a42ab 0x1c52f495c9f9bc62cb114a30a6b8ccc6a96209cbecb691d))))
    (.fork (.fork (.leaf (.single 1 5 1 1))
    (.leaf (.learn 0x2ce6f6a1 0x5148ad5709d)))
    (.fork (.leaf (.tri 5 8 2 1 2 1))
    (.leaf (.learn 0x42ee72c076 0xf4185130790f63d002005))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.single 2 7 1 1))
    (.leaf (.learn 0x328 0x36802)))
    (.leaf (.lower 1 2)))
    (.fork (.leaf (.single 4 8 1 1))
    (.leaf (.learn 0xee3b1d9 0x8593e2ee))))
    (.fork (.fork (.leaf (.cover 1 2))
    (.leaf (.learn 0x3b 0xbd801)))
    (.fork (.leaf (.single 0 1 2 2))
    (.leaf (.learn 0xd835e33 0x27474862123)))))
    (.fork (.fork (.fork (.leaf (.first))
    (.leaf (.learn 0x16e5b16a 0xc61ae)))
    (.fork (.leaf (.single 1 2 1 1))
    (.leaf (.learn 0x3059ca3f 0x8bd3e2f24a2648e611c0042997600b27cb48ef89924a2acc700a1a42e85d8c1))))
    (.fork (.fork (.leaf (.tri 7 5 2 2 1 2))
    (.leaf (.learn 0x1d981233 0x3f42d5618b3)))
    (.fork (.leaf (.late 2 false 5 3 4))
    (.leaf (.learn 0xe44328cb3aa67029042a92 0x44c3ac6c17302abb1b78ed))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 8 5 0 2 1 1))
    (.leaf (.tri 3 0 5 2 2 2)))
    (.fork (.leaf (.tri 1 8 5 2 1 1))
    (.leaf (.learn 0x30516035 0x4a43302d2d511a290368bf))))
    (.fork (.fork (.leaf (.tri 6 3 0 2 1 1))
    (.leaf (.learn 0x10a432e7 0x63c98140)))
    (.fork (.leaf (.tri 1 2 3 1 2 2))
    (.leaf (.learn 0x16461235779d99c946 0xd30521061e804d068d8280030ba91014e049a0911)))))
    (.fork (.fork (.fork (.leaf (.tri 1 8 2 3 3 4))
    (.leaf (.learn 0x7f1fa 0x2e40f80b)))
    (.fork (.leaf (.single 2 8 2 1))
    (.leaf (.learn 0x307ca50c764c674291
      0x4422e420a72a51d68480b36633a550c39aa402254bbb0a590c9d831ca))))
    (.fork (.fork (.leaf (.single 0 6 2 1))
    (.leaf (.learn 0xc16b 0x2cc3cd0c90c)))
    (.fork (.leaf (.tri 8 0 5 3 3 4))
    (.leaf (.learn 0x219 (words [0x185224e0917c809,
      0x349a8a90e41cc688,
      0x69412f29c5890b32,
      0xa8b8d710f2963382,
      0xdd36ad48c006b49,
      0x365e018d002f583a,
      0x698512ee]))))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 8 1 5 1 1 1))
    (.leaf (.tri 2 7 4 2 2 2)))
    (.fork (.leaf (.single 7 8 1 2))
    (.leaf (.learn 0x390e10ded5a9aa1a3e19 0xaa96e0ca60400a950048a4cd0bd28e6108e8ae))))
    (.fork (.fork (.leaf (.single 3 5 2 2))
    (.leaf (.learn 0x14658707 0x1ac23d39823)))
    (.fork (.leaf (.single 0 7 1 2))
    (.leaf (.learn 0x288a1282 0x134224)))))
    (.fork (.fork (.fork (.leaf (.cover 7 5))
    (.leaf (.learn 0xf63d0f2 0x809cd)))
    (.fork (.leaf (.tri 2 7 4 2 1 2))
    (.leaf (.learn 0x42addc288e308ed 0x11f9d146241c008022be90c068de))))
    (.fork (.fork (.leaf (.tri 3 0 7 1 2 2))
    (.leaf (.learn 0xa695c 0x44005823949)))
    (.fork (.leaf (.cover 3 4))
    (.leaf (.learn 0x861d906859 0x1a910250840ad144246dc4da9692824ec2521e))))))
    (.fork (.fork (.fork (.fork (.leaf (.lower 3 1))
    (.leaf (.cover 3 7)))
    (.fork (.leaf (.tri 8 1 5 2 2 2))
    (.leaf (.learn 0x3053b9db (words [0x128e526a4f4d60b0,
      0x7400ca98082a8004,
      0x92e439a014818343,
      0x6808638172aea881,
      0x8a22f475d7881a03,
      0x28c54ab5476924ba,
      0xdf04e1752b2e0030,
      0xb4b12c302c0a0952,
      0xc43a87c0992e1740,
      0x169116436509870e])))))
    (.fork (.fork (.leaf (.cover 7 3))
    (.leaf (.learn 0x1d98429240a90 0x10e308ee2053500f4008b5)))
    (.fork (.leaf (.early 1 false 2 3 4))
    (.leaf (.learn 0xedc1e1942adc76dd1 (words [0x918fc220aec4c2c9,
      0x12005b737a3064a4,
      0x210b3dab0d9a9580,
      0xa15c361d7644c04d,
      0xdd5ac5b1b012253,
      0x7c3481771cd7c2d,
      0x566594da9f150]))))))
    (.fork (.fork (.fork (.leaf (.single 7 8 2 1))
    (.leaf (.learn 0x1a1 0xda001)))
    (.fork (.leaf (.single 2 8 1 1))
    (.leaf (.learn 0x40a8f 0x30451ce2175))))
    (.fork (.fork (.leaf (.late 2 true 7 3 4))
    (.leaf (.learn 0x1c0430e4baf296f982 0x1d85cd359672ac034098d7)))
    (.fork (.leaf (.single 3 5 1 1))
    (.leaf (.learn 0x4e 0x6b002)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 3 6 2 3 3 4))
    (.leaf (.learn 0x31e 0x9b002)))
    (.leaf (.tri 8 5 2 1 2 1)))
    (.fork (.leaf (.cover 3 3))
    (.leaf (.learn 0xee778ec 0x1092785d45b40089a))))
    (.fork (.fork (.leaf (.lower 8 0))
    (.leaf (.learn 0xc145616035 0x37464285)))
    (.fork (.leaf (.cover 4 7))
    (.leaf (.learn 0x3070e057 (words [0x278f62443f0f311b,
      0x264a1570b61d2818,
      0x1602a87458b313,
      0x6848d00021d84f84,
      0x20817edf89a00122,
      0x1b9]))))))
    (.fork (.fork (.fork (.leaf (.tri 6 3 0 2 1 2))
    (.leaf (.learn 0xbad65 0xd41fc)))
    (.fork (.leaf (.single 3 6 2 1))
    (.leaf (.learn 0x3050de19 (words [0x670062be3685e8e2,
      0xa60bc7a0301fc01d,
      0xd89524229cc52ae1,
      0x28606e1110864e8e,
      0x8f35a004e300f06,
      0x45])))))
    (.fork (.fork (.leaf (.late 1 true 4 3 4))
    (.leaf (.learn 0xd88ce3d 0x39a3a4c904e)))
    (.fork (.leaf (.tri 5 2 4 2 2 2))
    (.leaf (.learn 0xed865d8 (words [0x9a92f0040b881ad5,
      0x108648e00331eb1c,
      0x58aa23a9340084c1,
      0x8365a0a293143247,
      0x36c18430cc89ed2b,
      0xba11130e6d63a571,
      0x501a635c1d393350,
      0xcae1862b])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 8 5 0 1 2 1))
    (.leaf (.tri 5 3 0 2 1 1)))
    (.fork (.leaf (.tri 3 0 8 2 2 2))
    (.leaf (.learn 0x42adf430c3 0x82cd5216))))
    (.fork (.fork (.leaf (.single 0 0 1 1))
    (.leaf (.learn 0xc16d 0x2445192b8c8)))
    (.fork (.leaf (.late 1 false 1 3 4))
    (.leaf (.learn 0x778768d5d9c1ee2a3c8e (words [0xaf0a009a2a0798b2,
      0x5439c9e1711469e0,
      0xd1954801a8938150,
      0xca797c944028cc1a,
      0x38b2e]))))))
    (.fork (.fork (.fork (.leaf (.tri 8 3 5 2 1 1))
    (.leaf (.learn 0x1505394c 0x69180)))
    (.fork (.leaf (.tri 1 6 2 1 2 2))
    (.leaf (.learn 0x30715ced76c17 0xc00026b005c008dc))))
    (.fork (.fork (.leaf (.upper 3 2))
    (.leaf (.learn 0xed0e495 0x12e17133824c009ef06ea1156877)))
    (.fork (.leaf (.cover 0 5))
    (.leaf (.learn 0x21951859 (words [0x85a492f86c471805,
      0x46bd42326615e4f4,
      0x38563b48a83304e2,
      0x49e27b26a704a,
      0x3490881798db4e3a,
      0xcf09a5cc68]))))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 7 5 2 1 1 1))
    (.leaf (.cover 8 2)))
    (.fork (.leaf (.tri 5 8 2 1 2 2))
    (.leaf (.learn 0x3751911 0x2a47e18589f))))
    (.fork (.fork (.leaf (.tri 5 8 2 2 2 2))
    (.leaf (.learn 0x21ac2a18 0x6b1f446c5fc0081a)))
    (.fork (.leaf (.single 0 5 2 1))
    (.leaf (.learn 0x7e1f07a 0x14aa38)))))
    (.fork (.fork (.fork (.leaf (.single 5 8 1 1))
    (.leaf (.learn 0x193 0x113)))
    (.fork (.leaf (.single 6 8 1 2))
    (.leaf (.learn 0x431dbc1e1951df2 (words [0x290bf18a994a89c8,
      0x6847c2890e4e4bf0,
      0x70695462b43d83d0,
      0xc01d751084720201,
      0xb2a35257802a1e00,
      0x7f8011890dc5cc01,
      0x31e869d850d7002,
      0x476735169])))))
    (.fork (.fork (.leaf (.tri 1 5 2 2 2 2))
    (.leaf (.learn 0x2229ca3d 0x4b544034108560018042340dc2103900c7f83c0e30021c82306b)))
    (.fork (.leaf (.tri 5 6 3 2 1 2))
    (.leaf (.learn 0x766e9bb0af (words [0x7e2cd27adb41f372,
      0xc8b9489942474e84,
      0xd1013c60e57f1063,
      0xe1602337c0108581,
      0x18e1a0009a9a5613,
      0xd00096c34234d54,
      0x45246b7c93b1d176,
      0x8b8])))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 2 4 2 1))
    (.leaf (.tri 2 7 4 1 2 2)))
    (.fork (.leaf (.tri 1 7 2 2 1 1))
    (.leaf (.learn 0x72037 0x364b19a0))))
    (.fork (.fork (.leaf (.tri 7 1 8 2 1 1))
    (.leaf (.learn 0x7c9d9610ed 0x4a8d89ce2fc428788014061fd5a00e01e4a05c83c)))
    (.fork (.leaf (.single 2 7 2 2))
    (.leaf (.learn 0xedc1dd9866ceb8aa642984 (words [0x5b8195bc399ad8d9,
      0xfcc0cee9001925fd,
      0x23544242fc5cb315,
      0x80046182a2be6606,
      0x169b520b09]))))))
    (.fork (.fork (.fork (.leaf (.late 2 true 1 3 4))
    (.leaf (.learn 0x132 0x2e039812801)))
    (.fork (.leaf (.lower 7 0))
    (.leaf (.learn 0x57bd222 0x9f248498338a9206294551836424614f0a61b24488790b))))
    (.fork (.fork (.leaf (.tri 8 5 0 2 2 2))
    (.leaf (.learn 0x7670a866ec3b6b070039 (words [0x2f86540a1f03d0f1,
      0xee2fd4d819424a70,
      0x60100a0134be80d3,
      0x68f88e8091742b00,
      0x80e2923f8028d602,
      0xbd0090183be00494,
      0x15244]))))
    (.fork (.leaf (.tri 8 0 2 1 2 2))
    (.leaf (.learn 0xa4a8f (words [0x2f0054920040400c,
      0xb2c78931622bae34,
      0x91c5da16890a030,
      0xc0a1ce29a4b41a5e,
      0x3480ceb6ddbb3f46])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 0 5 2 1 2 1))
    (.leaf (.learn 0x214 0x49c09002801)))
    (.leaf (.cover 8 4)))
    (.fork (.leaf (.single 2 5 1 2))
    (.leaf (.learn 0x305722d3 0x2c4d6ae8))))
    (.fork (.fork (.leaf (.single 2 5 1 1))
    (.leaf (.learn 0x150 0x1414841c0f800827)))
    (.fork (.leaf (.lower 2 1))
    (.leaf (.learn 0x1e6789e4 0x1a32d2)))))
    (.fork (.fork (.fork (.leaf (.tri 3 0 8 1 2 1))
    (.leaf (.learn 0x340ce 0x57c0600a)))
    (.fork (.leaf (.single 0 0 2 2))
    (.leaf (.learn 0x68ba 0xd02ba84067027))))
    (.fork (.fork (.leaf (.tri 2 3 8 1 2 2))
    (.leaf (.learn 0x20179a3f 0x50c32d28212)))
    (.fork (.leaf (.tri 3 0 4 2 1 2))
    (.leaf (.learn 0x2ce85eab 0xfcdfbb0))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 2 7 2 1))
    (.leaf (.cover 6 2)))
    (.fork (.leaf (.early 0 true 5 3 4))
    (.leaf (.learn 0xc148e3b418864c7 (words [0x610f713a25d1e8b4,
      0xc2b803a111c0b31,
      0x884b0a65553d8410,
      0xa3e4ad0c421caa4c,
      0xad40a00a99602b09,
      0xa292969])))))
    (.fork (.fork (.leaf (.tri 7 2 8 2 2 2))
    (.leaf (.learn 0x485f 0x1249220d)))
    (.fork (.leaf (.tri 8 5 2 2 2 2))
    (.leaf (.learn 0x2eb2c635 (words [0x8a9683c200458344,
      0x6a0dc010ba02cd14,
      0x52806a02a00e8550,
      0x20653fa0802e7688,
      0xc20461]))))))
    (.fork (.fork (.fork (.leaf (.tri 1 5 2 1 2 2))
    (.leaf (.learn 0x6c 0x8499001)))
    (.fork (.leaf (.single 3 7 2 2))
    (.leaf (.learn 0x573b619702a6 (words [0x2b8ab4fa08479103,
      0x2c278689374de01d,
      0x98b004c4c489105,
      0xe148329f500624c0,
      0x4093233])))))
    (.fork (.fork (.leaf (.tri 7 2 4 2 1 1))
    (.leaf (.learn 0x2a63f4df 0x25d3ca07)))
    (.fork (.leaf (.single 0 2 1 1))
    (.leaf (.learn 0x1da 0x13806801)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 7 5 8 1 2 2))
    (.leaf (.tri 4 8 5 2 2 2)))
    (.fork (.leaf (.tri 3 0 5 1 2 2))
    (.leaf (.learn 0x23876e03 0x1e0398af88f))))
    (.fork (.fork (.leaf (.tri 3 8 2 3 3 4))
    (.leaf (.learn 0x10a1f 0x3ea6d131885)))
    (.fork (.leaf (.single 0 7 1 1))
    (.leaf (.learn 0x16058964 0x11010e)))))
    (.fork (.fork (.fork (.leaf (.late 1 false 2 3 4))
    (.leaf (.learn 0x328c9b24 0x76802)))
    (.fork (.leaf (.upper 1 1))
    (.leaf (.learn 0x3070d45751dd1 (words [0x60afe5783c8df0f3,
      0xea224b590050c238,
      0x205a18e3353699e3,
      0xc7788096067c9e98,
      0x86000a8398f05822,
      0xd40e280154a2bd33,
      0xde47c])))))
    (.fork (.fork (.leaf (.cover 7 2))
    (.leaf (.learn 0x6f9c0c159d 0x4e90aaaf)))
    (.fork (.leaf (.lower 0 1))
    (.leaf (.learn 0x1d916039 0x6d85f35205cba21e482108d110320a3089a96d4ca015bf046006d1868801))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 3 7 2 1))
    (.leaf (.cover 7 0)))
    (.fork (.leaf (.single 0 2 2 2))
    (.leaf (.learn 0x40a8d 0x28cc419a139))))
    (.fork (.fork (.leaf (.cover 4 0))
    (.leaf (.learn 0x10a432e9 0x68c8c9dd)))
    (.fork (.leaf (.tri 0 8 5 2 1 1))
    (.leaf (.learn 0xedc1e197610ab7038 (words [0x9692759a4008a2bf,
      0x380791f08730e138,
      0x8b263500040206f1,
      0xc0d9b21265e616c5,
      0x821004b980e2da1d,
      0x19c8680060e80d]))))))
    (.fork (.fork (.fork (.leaf (.tri 5 6 3 1 2 1))
    (.leaf (.learn 0xba2e0b6 0x35a2c)))
    (.fork (.leaf (.cover 3 8))
    (.leaf (.learn 0x580e70b 0x710106518a90d))))
    (.fork (.fork (.leaf (.single 1 5 2 1))
    (.leaf (.learn 0x31876 0x13a1893682ac0c88f)))
    (.fork (.leaf (.single 0 5 1 2))
    (.leaf (.learn 0x307 0x9551480e0fa00800813))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 8 2 8 3 3 4))
    (.leaf (.learn 0x2cf 0xb8003)))
    (.leaf (.tri 5 1 2 1 1 1)))
    (.fork (.leaf (.single 0 8 2 2))
    (.leaf (.learn 0x51eb1 0xa904acf))))
    (.fork (.fork (.leaf (.single 3 8 2 2))
    (.leaf (.learn 0x27c9ea78 0x23260)))
    (.fork (.leaf (.cover 0 4))
    (.leaf (.learn 0x307ca6d651837 0x3a9322221b973920)))))
    (.fork (.fork (.fork (.leaf (.tri 7 4 8 1 2 1))
    (.leaf (.learn 0xcb 0x1bd)))
    (.fork (.leaf (.tri 8 2 5 1 1 1))
    (.leaf (.learn 0x305b8a192c8b0 0x1949d865a38822890))))
    (.fork (.fork (.leaf (.single 2 4 2 2))
    (.leaf (.learn 0x57297 0x1050c286)))
    (.fork (.leaf (.cover 3 5))
    (.leaf (.learn 0xedc1ee9 0x8d48804022216))))))
    (.fork (.fork (.fork (.fork (.leaf (.upper 7 0))
    (.leaf (.tri 2 7 8 2 1 2)))
    (.fork (.leaf (.tri 8 5 1 1 2 2))
    (.leaf (.learn 0x9f04e 0x28036088))))
    (.fork (.fork (.leaf (.single 5 7 2 2))
    (.leaf (.learn 0x23f36235 0x3561f4ee02c)))
    (.fork (.leaf (.cover 4 8))
    (.leaf (.learn 0x300bf2fa 0xcb181)))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 2 2 1 2))
    (.leaf (.learn 0x115 0x6ba1a)))
    (.fork (.leaf (.single 7 8 1 1))
    (.leaf (.learn 0x30715ced76c1805c37 (words [0x202ed18e400e20f9,
      0xca304a304584550,
      0x9a733487ec479712,
      0x8a018500161e3346,
      0xa136cc244398100,
      0x5382a9bd1e2b1c06,
      0x1001e139b0197224,
      0x607280d5be830070,
      0xc])))))
    (.fork (.fork (.leaf (.late 1 true 7 3 4))
    (.leaf (.learn 0x305b888f 0x20933aca)))
    (.fork (.leaf (.single 0 6 1 2))
    (.leaf (.learn 0xc1ddb166e2319d1 0x25b592644c100146ae60ec2792666fca2a28)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 8 3 8 3 3 4))
    (.leaf (.cover 5 1)))
    (.fork (.leaf (.lower 5 0))
    (.leaf (.learn 0xa4292386a3 0x8d8eca60))))
    (.fork (.fork (.leaf (.tri 8 6 3 1 1 1))
    (.leaf (.learn 0xb3d65 0x227a12b1da00243cc5903)))
    (.fork (.leaf (.cover 3 6))
    (.leaf (.learn 0x20281200 0x16217d)))))
    (.fork (.fork (.fork (.leaf (.tri 6 3 8 2 1 2))
    (.leaf (.learn 0x2c4 0x3c04127)))
    (.fork (.leaf (.single 3 8 1 2))
    (.leaf (.learn 0x4310aa44b2 0xce4f433d004b7832b21))))
    (.fork (.fork (.leaf (.lower 5 2))
    (.leaf (.learn 0xc4a6f 0x190bf242)))
    (.fork (.leaf (.cover 1 5))
    (.leaf (.learn 0x329bb0afc2ead85ced (words [0x2b044276dad0382c,
      0x7c8081a0014a8274,
      0x214f2b20088eb513,
      0xcbd1aa95406400c0,
      0xdfcb0a2b3b])))))))
    (.fork (.fork (.fork (.fork (.leaf (.cover 0 3))
    (.leaf (.tri 3 8 0 1 1 1)))
    (.fork (.leaf (.tri 6 2 3 1 1 1))
    (.leaf (.learn 0x305ba835 0x419c921e1304a9282f0a7005077))))
    (.fork (.fork (.leaf (.tri 7 2 4 2 2 2))
    (.leaf (.learn 0x305b89d1 0x148c826d)))
    (.fork (.leaf (.single 0 3 1 1))
    (.leaf (.learn 0x3b70776839 0x63829c558443ca10c638183f05e06d91513050d1d97d)))))
    (.fork (.fork (.fork (.leaf (.single 0 8 2 1))
    (.leaf (.learn 0x4e12848 0x45922)))
    (.fork (.leaf (.tri 8 0 5 2 1 2))
    (.leaf (.learn 0xb390c41a8d 0xc30a39d54b271c1b11f))))
    (.fork (.fork (.leaf (.cover 2 5))
    (.leaf (.learn 0x2e2c1c91 0x2487c9ba)))
    (.fork (.leaf (.tri 8 2 5 1 2 2))
    (.leaf (.learn 0xa4aec (words [0x2e0030020140300a,
      0xaec70921602b6e2c,
      0x86735c1608fa010,
      0x42d96f2474684301,
      0x9747821fd8b1de0f,
      0xbf4011456fccec82])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 7 5 8 2 2 2))
    (.leaf (.learn 0x272 0x9b801)))
    (.leaf (.early 0 false 8 3 4)))
    (.fork (.leaf (.single 5 7 1 1))
    (.leaf (.learn 0x3050e6ec (words [0xcf8310c60144916c,
      0xe530d1833136ad8,
      0xb8a22de1d43da1b5,
      0x20bd142b20100246,
      0x663263118502e56,
      0x4f4018041a030811,
      0x55534860008d503e,
      0xc01])))))
    (.fork (.fork (.leaf (.single 0 1 2 1))
    (.leaf (.learn 0xbd163 0x446ba08)))
    (.fork (.leaf (.cover 4 2))
    (.leaf (.learn 0x1a26719e 0x1c5112)))))
    (.fork (.fork (.fork (.leaf (.tri 8 5 1 2 2 2))
    (.leaf (.learn 0x2c1 0x163)))
    (.fork (.leaf (.tri 8 3 0 2 1 1))
    (.leaf (.learn 0xc161b (words [0x6e8e017a394d60c2,
      0xd05fc0c1660060dc,
      0x692715a640060980,
      0xc878711170924100,
      0x230478ce60155d,
      0x6cc0089a23c2187e,
      0x994aa275498cc12a,
      0xe16594d584334468,
      0x5])))))
    (.fork (.fork (.leaf (.cover 6 8))
    (.leaf (.learn 0x88b12bd2d3 0x20cca9a70f80042898c0f401432868)))
    (.fork (.leaf (.tri 2 1 8 4 4 3))
    (.leaf (.learn 0x3b619 (words [0x9a93b59a1716d995,
      0x18e2403008068424,
      0x40fc6e44d0020e32,
      0xe00db882f1debd17,
      0xcf628c646f80168,
      0x6d8f48172ea36914,
      0xb3c83fe])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 2 7 2 4 4 3))
    (.leaf (.cover 4 6)))
    (.fork (.leaf (.single 3 5 1 2))
    (.leaf (.learn 0xc156416146 0x2d719c2e52a0150b836847816058514a300202e304640a2))))
    (.fork (.fork (.leaf (.single 3 7 1 1))
    (.leaf (.learn 0x219c15fb76492baedd 0x88915a81484361488ad2a80b51fa650f86914903d)))
    (.fork (.leaf (.tri 5 2 4 1 2 2))
    (.leaf (.learn 0x2eb2c635769de (words [0x2f28f2bcd0057342,
      0xbede45eb36108084,
      0x60b8028d0c899663,
      0x4595d8ec59c00c0,
      0x201e6e46b9ef02,
      0x74c5fb4a2ea298b2,
      0xb90a6005158b55f2,
      0x100]))))))
    (.fork (.fork (.fork (.leaf (.late 0 true 2 3 4))
    (.leaf (.learn 0x1dd 0x59222)))
    (.fork (.leaf (.single 1 8 2 2))
    (.leaf (.learn 0x15ce4431c0a9a90 0x37e230ba1c82721e80c81b22a8d00185919e570242f562223cb39de))))
    (.fork (.fork (.leaf (.cover 1 1))
    (.leaf (.learn 0x184608e1 0x581142b6)))
    (.fork (.leaf (.single 1 2 1 2))
    (.leaf (.learn 0x1c8 0x5a801)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 2 5 2 1))
    (.leaf (.tri 5 2 1 1 1 1)))
    (.fork (.leaf (.cover 3 0))
    (.leaf (.learn 0x5b830 0x34819076))))
    (.fork (.fork (.leaf (.upper 4 0))
    (.leaf (.learn 0x13a7b 0xa081265)))
    (.fork (.leaf (.early 2 true 5 3 4))
    (.leaf (.learn 0x9ce1b 0x1199fc)))))
    (.fork (.fork (.fork (.leaf (.tri 7 2 8 2 1 2))
    (.leaf (.learn 0x323 0xfd)))
    (.fork (.leaf (.tri 7 5 2 2 2 2))
    (.leaf (.learn 0xb3a92864eda988eb79d93090a (words [0x4e26b14e494af9ce,
      0xf4008020996021fc,
      0x20974fc5e43a18f1,
      0xe414cb87c5506c11,
      0xdc06a5a])))))
    (.fork (.fork (.leaf (.tri 4 2 5 2 1 1))
    (.leaf (.learn 0x519e3 0x230388a3865)))
    (.fork (.leaf (.tri 7 2 8 1 1 1))
    (.leaf (.learn 0x76565 0x662d6f202b03f19ec11a210c38c52026196008e6422001))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 1 5 7 2 1 1))
    (.leaf (.late 0 false 4 3 4)))
    (.fork (.leaf (.lower 1 0))
    (.leaf (.learn 0x732a28f 0x5564bcf3932))))
    (.fork (.fork (.leaf (.upper 5 1))
    (.leaf (.learn 0x3057eeec059d9864924310a 0x34245ced80c)))
    (.fork (.leaf (.late 2 false 0 3 4))
    (.leaf (.learn 0xed865dbb3aa640eed 0x14f96e0dce417885c15e7659204c)))))
    (.fork (.fork (.fork (.leaf (.single 2 6 1 1))
    (.leaf (.learn 0x309 0x3a0dc)))
    (.fork (.leaf (.tri 2 8 1 1 2 2))
    (.leaf (.learn 0xec2408e755fb 0x1fc0ec115270d3350284be9df))))
    (.fork (.fork (.leaf (.tri 5 2 7 2 1 1))
    (.leaf (.learn 0x1c06fb00 0x771e33e4560008d9)))
    (.fork (.leaf (.tri 5 6 2 1 2 2))
    (.leaf (.learn 0x57 0x1c2802)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 3 8 0 2 1 1))
    (.leaf (.learn 0x327 0x198002)))
    (.leaf (.early 2 false 5 3 4)))
    (.fork (.leaf (.single 1 8 2 1))
    (.leaf (.learn 0xc16eabb1db 0x3c8812a5))))
    (.fork (.fork (.leaf (.single 0 3 2 1))
    (.leaf (.learn 0x23 0x6c8012b024)))
    (.fork (.leaf (.cover 4 1))
    (.leaf (.learn 0xe035069db 0x421bd039)))))
    (.fork (.fork (.fork (.leaf (.cover 5 3))
    (.leaf (.learn 0x51cef 0xce9fe)))
    (.fork (.leaf (.tri 3 8 0 2 2 2))
    (.leaf (.learn 0x2728fd61 0x4f8b557a0c6))))
    (.fork (.fork (.leaf (.tri 6 2 3 2 1 2))
    (.leaf (.learn 0xb3a8f386a170107 0x1421244c08c53626d0ca5d4f8873)))
    (.fork (.leaf (.late 1 true 3 3 4))
    (.leaf (.learn 0xed866b1 (words [0x181055ae44400802,
      0x8a3116480470a11c,
      0x822b2bc114c992e1,
      0x2aaca407a1404480,
      0xca660d702c97a0f,
      0xeb4100216bc7ecd9,
      0x662eac0cd61494e0,
      0x511])))))))
    (.fork (.fork (.fork (.fork (.leaf (.tri 3 2 8 4 4 3))
    (.leaf (.tri 5 7 2 1 2 2)))
    (.fork (.leaf (.lower 0 0))
    (.leaf (.learn 0x6d85 0x31658ec))))
    (.fork (.fork (.leaf (.cover 1 6))
    (.leaf (.learn 0x7c99d 0x1c6224b30ab)))
    (.fork (.leaf (.upper 1 0))
    (.leaf (.learn 0xb88af 0x5191e2a0)))))
    (.fork (.fork (.fork (.leaf (.cover 7 8))
    (.leaf (.learn 0x25b 0xc5)))
    (.fork (.leaf (.tri 1 8 5 2 2 2))
    (.leaf (.learn 0x30715ced7641b (words [0x65b0858c768e40fd,
      0xfe24cba90a520260,
      0x881014a2a13b9a83,
      0xe560222f11ae3449,
      0xa711641ec5c84055,
      0x3f83586a5c672d5a,
      0x8461c1903293360c,
      0xd8c29c40e0c3445a,
      0x5688c0888555141])))))
    (.fork (.fork (.leaf (.single 2 4 1 1))
    (.leaf (.learn 0xbb10cba90a 0x3481503e)))
    (.fork (.leaf (.cover 8 0))
    (.leaf (.learn 0x21071c49 0x5acf3add)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.lower 4 2))
    (.leaf (.cover 0 2)))
    (.fork (.leaf (.single 3 3 2 2))
    (.leaf (.learn 0xe438437b56a6a868f865c0
      0x2e80e4132191000480a0d00043180084f3302eca298257a0ecb59201ca6f85a113))))
    (.fork (.fork (.leaf (.late 0 false 8 3 4))
    (.leaf (.learn 0x2cfac219 0x23e0d2004039a7)))
    (.fork (.leaf (.tri 0 6 2 1 2 2))
    (.leaf (.learn 0xc2b06 0xa042591c)))))
    (.fork (.fork (.fork (.leaf (.tri 2 3 8 1 2 1))
    (.leaf (.learn 0x5 0x10a)))
    (.fork (.leaf (.tri 5 1 8 4 4 3))
    (.leaf (.learn 0x30a3b50d 0xfe7bc998c214e964f69b8))))
    (.fork (.fork (.leaf (.late 2 true 8 3 4))
    (.leaf (.learn 0x1605644d63 0x4bccf9b2)))
    (.fork (.leaf (.tri 0 7 2 4 4 3))
    (.leaf (.learn 0x766e9 (words [0x1e36f080dd0f3233,
      0x88b3c25ae727e455,
      0x1a2b0c84207f11a2,
      0x840cf283b0bcc01d,
      0x849798df80521807,
      0xb857d12909ac7c00,
      0x20123a46d1f574a,
      0x77ad89060])))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 1 4 1 1))
    (.leaf (.tri 5 6 2 2 1 2)))
    (.fork (.leaf (.cover 2 4))
    (.leaf (.learn 0x383b418239d9 0x1572b761a5908c2d60aa0e8afa410962240827f170204808c9))))
    (.fork (.fork (.leaf (.tri 4 7 2 4 4 3))
    (.leaf (.learn 0x13a79 0x1108d2b5)))
    (.fork (.leaf (.tri 6 2 3 1 2 2))
    (.leaf (.learn 0x3b707865d17c9d9 (words [0x84ac117417d34378,
      0x22dcb529b0d4bfc,
      0x8f558edb01c2381,
      0xa33c81b7530249c9,
      0x81d4181a40b88041,
      0xc80d11eb2ac17800,
      0xca0b8b51af120092,
      0x55c60]))))))
    (.fork (.fork (.fork (.leaf (.tri 0 3 8 3 3 4))
    (.leaf (.learn 0xdb 0x1c002)))
    (.fork (.leaf (.tri 2 4 8 2 1 2))
    (.leaf (.learn 0xb9cb22c071 0xd7571afd))))
    (.fork (.fork (.leaf (.tri 8 0 2 1 1 1))
    (.leaf (.learn 0x1d9bb0ed433296f9c025307 0x751714d2594aa00b022004958e2528ad4608d5)))
    (.fork (.leaf (.cover 2 7))
    (.leaf (.learn 0x27d 0xf4001))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.tri 2 4 8 1 1 1))
    (.leaf (.learn 0x53 0x7f809802)))
    (.leaf (.late 0 false 7 3 4)))
    (.fork (.leaf (.tri 2 8 1 2 2 2))
    (.leaf (.learn 0x3050e5c8 (words [0x3c0044a82b052970,
      0xa069c1b89f57468d,
      0x68db14c5cc1a8672,
      0x42c91c0400f00300,
      0xbe0022cca689d00,
      0x59088075])))))
    (.fork (.fork (.leaf (.single 1 7 2 1))
    (.leaf (.learn 0x167 0xf0002)))
    (.fork (.leaf (.upper 3 1))
    (.leaf (.learn 0x16565 0x18c107)))))
    (.fork (.fork (.fork (.leaf (.tri 3 0 4 2 1 1))
    (.leaf (.learn 0x2408fa3c 0x9ea27)))
    (.fork (.leaf (.single 1 5 1 2))
    (.leaf (.learn 0x1db7c8df 0x3167b583953))))
    (.fork (.fork (.leaf (.cover 5 6))
    (.leaf (.learn 0xb3b1e 0x409f54ac9a00087b)))
    (.fork (.leaf (.tri 6 0 5 3 3 4))
    (.leaf (.learn 0x383b5d91c837 0x7eb64ff921130c5da70b5))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 1 4 1 2))
    (.leaf (.single 1 8 1 1)))
    (.fork (.leaf (.tri 5 2 4 1 2 1))
    (.leaf (.learn 0xc16eb0dced0601a (words [0x8b8a123231062990,
      0x36004d1133192280,
      0x2581a44f42d9c71,
      0x25ccb310b0ae24c3,
      0x8ea36034cae99a1f,
      0x48cb8b002a0dc0d,
      0x871fca40811344c0,
      0x802f1b211c61cba2,
      0xd0aa64c630fb0c43,
      0xc0990e06867421a7,
      0xfc1cd2d45a])))))
    (.fork (.fork (.leaf (.late 2 false 3 3 4))
    (.leaf (.learn 0x867057eeecba1d90590a2490c (words [0x270041c626803041,
      0x6200cc6144466a64,
      0x9b944c2505613d0,
      0x60c85f9720607dc0,
      0x9343401752206232,
      0xca]))))
    (.fork (.leaf (.upper 8 1))
    (.leaf (.learn 0xc1ddb158388cc1a 0x7d10381d3b65f98800e2600a017861)))))
    (.fork (.fork (.fork (.leaf (.single 6 6 2 2))
    (.leaf (.learn 0x312c430e 0x5293d)))
    (.fork (.leaf (.tri 8 0 5 1 1 1))
    (.leaf (.learn 0x573b619 (words [0xf11732083d011905,
      0x364494c0a01a64e4,
      0xfa714fe580262f96,
      0xc00404a5915a3646,
      0x8c712abac0128c62,
      0x75c241f01060e55e,
      0xab4a604c5d8b0044,
      0xac03238608710911,
      0x5242])))))
    (.fork (.fork (.leaf (.tri 5 3 0 1 1 1))
    (.leaf (.learn 0x865be701a22517a2c305 0xcc2d50e26bce31a03fc47007aee02434006876)))
    (.fork (.leaf (.cover 8 3))
    (.leaf (.learn 0xc1c59 0x10864a7914293f07a0f8529cb22e1511307f0d400802806)))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf (.single 0 5 1 1))
    (.leaf (.late 1 true 1 3 4)))
    (.fork (.leaf (.tri 0 5 2 1 2 2))
    (.leaf (.learn 0x37b56b1 0x123390b80a08c071758bc))))
    (.fork (.fork (.leaf (.tri 0 6 2 2 1 1))
    (.leaf (.learn 0x56162d3 0x3dc3ba2c)))
    (.fork (.leaf (.second))
    (.leaf (.learn 0x1de769d8 0x103934)))))
    (.fork (.fork (.fork (.leaf (.single 5 8 1 2))
    (.leaf (.learn 0x6 0x1d267804019)))
    (.fork (.leaf (.single 0 4 2 2))
    (.leaf (.learn 0x2cea4a193b5dba9a90 0xb6c0804d4500349480813a11d379d2))))
    (.fork (.fork (.leaf (.tri 0 5 8 1 2 1))
    (.leaf (.learn 0x431bb428e1 0x714b4249)))
    (.fork (.leaf (.lower 4 0))
    (.leaf (.learn 0x76618 (words [0x300a92de50512001,
      0x10e74240050086ed,
      0xa8b842c1100314a0,
      0xc0c90983b3944598,
      0x333330f141c03906,
      0x271cf4f403c6d])))))))
    (.fork (.fork (.fork (.fork (.leaf (.single 1 5 2 2))
    (.leaf (.learn 0x4ccdb 0xf09f6)))
    (.fork (.leaf (.tri 8 3 0 1 2 1))
    (.leaf (.learn 0xc1458 0x629bd5b4cb0be0e222c9a0770700542b0ad01402c0ac7c0011923546e0b6))))
    (.fork (.fork (.leaf (.single 0 8 1 2))
    (.leaf (.learn 0x1d98428d 0x10cca9ae)))
    (.fork (.leaf (.cover 5 8))
    (.leaf (.learn 0x3b707865d82390a (words [0x282c125e4a47eacf,
      0x422400916204624,
      0xf00f040198e2a400,
      0x444401ac90e28444,
      0x1e0ba0e19430735,
      0x11742dc1e0d9894,
      0x3b0d40141e01d046,
      0x3]))))))
    (.fork (.fork (.fork (.leaf (.single 3 6 1 1))
    (.leaf (.learn 0x1a06016 0x3401f)))
    (.fork (.leaf (.late 0 false 5 3 4))
    (.leaf (.learn 0x1dec1ee9 0x3ce7498e114))))
    (.fork (.fork (.leaf (.tri 5 4 6 2 1 2))
    (.leaf (.learn 0xc15641605651838 0x4f0f12f515c0a0c105e2ae4680387a11227038076)))
    (.fork (.leaf (.single 0 3 1 2))
    (.leaf (.learn 0x2f5 0x1cb801))))))))))))

set_option maxHeartbeats 4000000 in
-- Replay the complete unit propagation certificate in the kernel.
private theorem checked : allN 1041 (check bank) = true := by
  decide +kernel

theorem reciprocal (p : Matrix) : ∃ i j, Red (p.m i j) ∧ Red (p.m j i) :=
  result p bank 1040 checked (by decide +kernel)

end RACatalog.S0N2.RA79.Nine
