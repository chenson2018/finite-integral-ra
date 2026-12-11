/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_116 of $2997_{3013}$

The board of the chart 116 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_116.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_116. -/
def board8_116 : Board :=
  ⟨30,
    (words [0x842108410842101, 0x82208822088220a1, 0xad6110820a082208, 0x7bdef7bdeb5ad6b5,
        0x10448f7bdef7bdef, 0xef7ad6b5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdeb5, 0xb584111088f7bdef, 0xef7bdef7ad6b5ad6, 0x84123def7bdef7bd,
        0xbdeb5ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x42106306d6b5ad0f, 0x6318c6f7bde420c6,
        0x26b5ad6b43def78c, 0xbde423de32108318, 0x5ad0f78c6318c6f7, 0xf7908418c131ad6b,
        0x6318c6f7bde423de, 0xc6098c8b5ad6b40c, 0xbde423def78c6420, 0x22d6b5ad0318c6f7,
        0xf78c631906304c64, 0x6b40c6f7bde423de, 0xc63182632108b5ad, 0xbde423def78c6318,
        0x190841ad6b5ad0f7, 0xf78c6318c6f78c13, 0x6b5ad6b43de423de, 0xc6f7bde098c8420c,
        0xbc2423def78c6318, 0x7de318def23def7, 0xfffffffffffffff3, 0x637bc8f7bdef13ff,
        0xfffffffffc26f78c, 0xbdef7bc2ffffffff, 0xfcc1fffc631bde47, 0xf13fffffffffffff,
        0xff18c6f791ef7bde, 0xffffffffffff09bf, 0xbc8f7bdef7bc2fff, 0xffff307ffffcc637,
        0xf7bdef13ffffffff, 0x6fffff318def23de, 0xc2ffffffffffffc2, 0xcc6f791ef1bdef7b,
        0xffffffcc1fffffff, 0x47bc6f7bdef13fff, 0xf09bfffffff31bde, 0xdef7bc2fffffffff,
        0xfffffcdef23de31b, 0x13fffffff307ffff, 0x37bc8f78c6f7bdef, 0xfffc26ffffffffff,
        0xc631bdef7bc2ffff, 0xfffffffffffde47b, 0x7bdef13ffffcc1ff, 0xffffff791ef18c6f,
        0x2fffff09bfffffff, 0xc8f78c637bdef7bc, 0x7fffffffffffffff, 0x18def7bdef13ff30,
        0xfffffffffff23de3, 0xef7bc2ffc26fffff, 0xffffd1ef18c6f7bd, 0xc1fffffffffffff,
        0x7bc631bdef7bdef1, 0xfffffffffffffff4, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x338000000000, 0x0, 0xc000000000000000, 0x31, 0x0, 0x30e00000, 0x0, 0x30304000000000, 0x0,
        0x3000000000000000, 0x3008, 0x0, 0x30001c0000, 0x0, 0x30000e0000000000, 0x0, 0x0,
        0x300007])⟩

/-- A part of `db8_116`. -/
def db8_116_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17005b016a) (.leaf
      (words [0xfb06fc18905d016a, 0x821a086020e08181, 0x91095f209075b08d, 0x631f0b772da8a4a2,
      0xef53a88df03330c8, 0x1103c40c8fe23cec, 0x6bc19a4464517141, 0x20c87001be8])))
      (.leaf 0x21f7751dd3d)) (.fork (.leaf 0x127929149ff) (.leaf 0x5dbd28c44b4cb02e108c9))) (.fork
      (.fork (.leaf 0x79dde75) (.leaf 0x3838dfa3748dbe)) (.fork (.leaf 0x188f4625137)
      (.leaf 0x6664a5d28a8805)))) (.fork (.fork (.fork (.fork (.leaf 0x3abcea9) (.leaf 0x40f8f13))
      (.leaf 0x15fe57d0c73)) (.fork (.leaf 0x110335fcd75) (.leaf 0x1ac06ae115d3724b71))) (.fork
      (.fork (.leaf 0xf2b208c783) (.leaf 0x409501b1fa478d)) (.fork (.leaf 0x20cf543d4fd)
      (.leaf 0x52e938e3fb0fe22e08b7828ec90f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x256c959) (.leaf
      (words [0xca07181b1062017e, 0x25408d823408541, 0xbe0dd32ddca4a292, 0x461612a54a7cefb3,
      0x830dc046fa198]))) (.leaf 0xc7a31c0c3430a89c7)) (.fork (.leaf 0x6224ba7)
      (.leaf 0x284495c254890c24088d02318887))) (.fork (.fork (.leaf 0xea907141a7)
      (.leaf 0x4548dce2dd87f1)) (.fork (.leaf 0x1ac54a45273)
      (.leaf 0x12684978fd43aa0b8c2e08b782d18b3c2cc8b27)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53454cf) (.leaf 0xa30)) (.leaf 0x12aa4a80eab27f88d2)) (.fork (.leaf 0x1e673cacf0d)
      (.leaf 0x61e517245b10493f44ea5))) (.fork (.fork (.leaf 0x112f23ec8c9)
      (.leaf 0x4ac11843800cd42ea082920708121f307c21ee07ae)) (.fork (.leaf 0x1e6b623d871) (.leaf
      (words [0xf5272095520a0824, 0xb822d48a7c28d89, 0x354cbe31e8b932e1, 0x63bf0ef23ab0e043,
      0x5e63ce0f313c40f0, 0xf173a588960e57e9, 0x74f5ae666e18795c, 0x8315d3e]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1d4c751) (.leaf
      (words [0xc006f81b30654176, 0x823f08101fc07e81, 0xbfca3428a890f206, 0x836b8ccc324cb1b2,
      0xfd03ab8e0237c0db, 0x612a5457510340fc, 0x66]))) (.leaf 0x4ac11843800cd42ea0829)) (.fork
      (.leaf 0xcd32e9caf3) (.leaf 0x11483724b71))) (.fork (.fork (.leaf 0x75b05fc16b)
      (.leaf 0xdc836f8db42de0aff)) (.fork (.leaf 0x20c3462517d) (.leaf
      (words [0x5a2560947243c824, 0x8a4428e89f426fc9, 0x314c932e3cb7a2d1, 0xe3830e0236c8ccc3,
      0x423cecef53a88e0, 0xcd5e64a6919145c5, 0x662d85e5d5571257, 0x8321c006bc1ac9]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x455d151) (.leaf 0x6b2914932488c3))
      (.leaf 0x16145828d9b23a87be)) (.fork (.leaf 0x20c13804df7) (.leaf 0x124448e8eac23488d0)))
      (.fork (.fork (.leaf 0x199920147dd) (.leaf 0x444110e4431108)) (.fork (.leaf 0x1beb5ced731)
      (.leaf 0x103f3cc0ef23a90dfb3724cb1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e7cb9d)
      (.leaf 0x1e57)) (.leaf 0x14be52d0b3d)) (.fork (.leaf 0x17153224c7f) (.leaf 0x2848a08)))
      (.fork (.fork (.leaf 0x199d08bc205) (.leaf 0x199036e4a3624287de)) (.fork
      (.leaf 0x1ac94f0d3a3) (.leaf 0x4f40fed)))) (.fork (.fork (.fork (.leaf 0x65fd97b)
      (.leaf 0x4af92b43f549fe)) (.fork (.leaf 0x79d503f) (.leaf 0x7e81d486bb58985901516532d190)))
      (.fork (.fork (.leaf 0x199724c490f) (.leaf 0x4a792624938fdb27e88d3)) (.fork
      (.leaf 0x1e596b55acb) (.leaf 0x1fa17e652bf4640dee27c895f20b882c2050812))))))

/-- A part of `db8_116`. -/
def db8_116_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e41f7)
      (.leaf 0x1e716b1129140e0dcc32ecb7e2dd0b1b24cc8c2222475b)) (.leaf 0x124844707c3)) (.fork
      (.leaf 0x18552914a31) (.leaf 0x752527c49d927440d10323f50f0935a8cb02e3ca5c27bc9312224822)))
      (.fork (.fork (.leaf 0x14eb) (.leaf 0x3330cc232e0cae3240c8631f0c72085020a06c019905d016a))
      (.fork (.leaf 0x1c114615153) (.leaf 0x8315c146b2518840f8dfb234c81f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3f94fe3) (.leaf 0x20cd)) (.leaf 0x1c106b90cd32540824)) (.fork
      (.leaf 0x6ae4dc9) (.leaf 0x5d0161440e0f0c297ca4c2908a2e2840a0627f09f2))) (.fork (.fork
      (.leaf 0x4ad4827) (.leaf 0x20c47e60f303cb8954)) (.fork (.leaf 0x1d3558b560f)
      (.leaf 0x20cc7e810483c24e0f3330cc232ecb8e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2954a53) (.leaf 0x6fd1bea3748a4c)) (.leaf 0x175458a104c37d0a73)) (.fork
      (.leaf 0xea93144c33) (.leaf 0x4fa93e0414104640f10323f84fd82cd0a08))) (.fork (.fork
      (.leaf 0x1273082c1c5) (.leaf 0x4980fd63aa8b27)) (.fork (.leaf 0x1e614aa5295)
      (.leaf 0x283c9c6)))) (.fork (.fork (.fork (.fork (.leaf 0x5c9d723) (.leaf 0x1188))
      (.leaf 0x7981e563c3cb8c)) (.fork (.leaf 0x13cd4124fe5) (.leaf 0x12873cc4e05))) (.fork (.fork
      (.leaf 0x4f64951) (.leaf 0x20c87e70f372ec0af5271c958)) (.fork (.leaf 0x1d3d66e5991)
      (.leaf 0x7079c146600ef42938a31)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2248890) (.leaf 0x3cd0df02cf0b3220bc256095020107dc1b206a018f))
      (.leaf 0x14b44e20903)) (.fork (.leaf 0x13dd2ea4b31)
      (.leaf 0x7961e566b75ad16b1d4f345c91674530f0f3bd0ef23a7ccb427c8783))) (.fork (.fork
      (.leaf 0xa6708cc17f) (.leaf 0x1e6a74f8e0137e0dee3740dc636f0db22548826)) (.fork
      (.leaf 0x174f4a7d25b) (.leaf 0x12914a2924e48e8eaf38348ce)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12964a512924a4128e) (.leaf 0x1878)) (.leaf 0x79a1d3c3804a7c2540824)) (.fork
      (.leaf 0x186d3c34edb) (.leaf 0x65fd17240fcfd13c4ccce))) (.fork (.fork (.leaf 0xb7f249c891)
      (.leaf 0x617985c6169858)) (.fork (.leaf 0x1abd6185855)
      (.leaf 0x1e5c37eccce3330cab2ecc9c92564947224c818))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3378cdc) (.leaf
      (words [0x4528ec9f5230c7ce, 0x8cb13240c7f2daca, 0xf8fca3bd0ef2374, 0xb5cc114b41390484,
      0xbf66fd5aef6b4dac, 0x1d2d6ff1]))) (.leaf 0x19c66268f3a2ec4832)) (.fork (.leaf 0x6b4ccc5)
      (.leaf 0x8335e6c74d1d2c6b7519040f903c3ce0e0f3748b6a297893224a482e203c751))) (.fork (.fork
      (.leaf 0x9011f54753) (.leaf 0x62510073208a2a)) (.fork (.leaf 0x186553854b9)
      (.leaf 0x1d2b46250353cc4dee331495524a48c220a0814)))) (.fork (.fork (.fork (.leaf 0x6fb5beb)
      (.leaf 0x1e7679b103b32e8b8e)) (.fork (.leaf 0x14f945cd119)
      (.leaf 0x1ac93bf0ef52e10b712914a31))) (.fork (.fork (.leaf 0xc8f28dc9c9)
      (.leaf 0x116632d8b8a)) (.fork (.leaf 0x1e5d7015bf1) (.leaf
      (words [0x2907ec1be06cc16b, 0x89fa255095223248, 0x7f8df032ecb852de, 0xd4108fd03cecefc3,
      0x2bf4a7d29145c515, 0x51c127001bed6bc1, 0x830dd3d70])))))))

/-- A part of `db8_116`. -/
def db8_116_2 : Bank ℕ :=
  .fork db8_116_0 db8_116_1

/-- A part of `db8_116`. -/
def db8_116_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7041bb) (.leaf
      (words [0xfa06ec19505dc16b, 0x822c089022207f01, 0x5075c095825408b, 0x424088c2224481a2,
      0x95a2560954254090, 0x88e0237c0cbb2910, 0x45c504940fcefc3a, 0xed61e587261c129a,
      0xdf9479c5c0f6fc1a, 0x833]))) (.leaf 0x23308c22240753)) (.fork (.leaf 0x14e92974a0d)
      (.leaf 0x1e6a590cf083838cb02e1095f))) (.fork (.fork (.leaf 0x1183) (.leaf 0x27209be222075c))
      (.fork (.leaf 0x1ac945a514b) (.leaf 0x8331c0866c17583f44f3b3c4cea23838e0c3330832207881c))))
      (.fork (.fork (.fork (.fork (.leaf 0x3c3cf0d) (.leaf 0xdb3)) (.leaf 0x6f99aba40b8cb124987fa))
      (.fork (.leaf 0x61c4db5) (.leaf 0x14f43bd4df13724cc5))) (.fork (.fork (.leaf 0x45cc815)
      (.leaf 0x1bf46fa8f133bf8ef53748dd032b0caa)) (.fork (.leaf 0x19b958c55f3)
      (.leaf 0x830de586b41191412503c40d4f133720ccc2540832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x284ca0d) (.leaf
      (words [0xad06a019405f816d, 0x1fa06f81b206c41, 0x9082360888210081, 0x41f307c21d6c2540,
      0xa4f2910a31243c82, 0xd4df0324cc832da8, 0x61e529f45c4f3b3b, 0xf06b2d9a3667598b, 0x1a])))
      (.leaf 0x5c715f036f0a37)) (.fork (.leaf 0x1bed2e14b7b) (.leaf 0x12bf464cf3b))) (.fork (.fork
      (.leaf 0x113907ec1bf) (.leaf 0x4f48df63328945)) (.fork (.leaf 0x1c0f4abd27d)
      (.leaf 0x20708121f307c207181bc06781940628171)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57f55fb) (.leaf 0x9fd)) (.leaf 0x6b61ace3bbcb6a28f8912)) (.fork
      (.leaf 0x116740ecfcd) (.leaf 0x74d562f584160c))) (.fork (.fork (.leaf 0x126124048cf)
      (.leaf 0xf363cb0c34)) (.fork (.leaf 0x1ae966ed97f) (.leaf 0x105240f0ef537ecdc9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ff47fb)
      (.leaf 0x19a34a451713ab8e0837f8dfb36b8d6b230823808d820107001be067417f)) (.leaf 0xb3e2cd0893))
      (.fork (.leaf 0x40f4b8f) (.leaf 0x103440c87fd1e3c753))) (.fork (.fork (.leaf 0x8f107a417b)
      (.leaf 0x17325ca0ccc3308cb832b8c903218c7b23e87ce)) (.fork (.leaf 0x15034aa5245)
      (.leaf 0x5c6504237a880e)))) (.fork (.fork (.fork (.fork (.leaf 0x464d191) (.leaf 0x1e53))
      (.leaf 0x6fd9bec3734a4e)) (.fork (.leaf 0x11853cb4ea1)
      (.leaf 0x6fd999c665997f40f0dd332b0caa))) (.fork (.fork (.leaf 0x1f9d20b480f)
      (.leaf 0x4f313ca4f213c4)) (.fork (.leaf 0x1e575d45745)
      (.leaf 0x1bf5414903e3cc0dfb3724b84))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x323cc8d)
      (.leaf 0x40f8f3b3814cba)) (.leaf 0x664186440c0f042dfc7fc)) (.fork (.leaf 0x1887333cc89)
      (.leaf 0x79ac93122e4751))) (.fork (.fork (.leaf 0x1c09090c219) (.leaf 0x5d30ed32d388f6))
      (.fork (.leaf 0x1fa14fa53cb) (.leaf 0x1e62414904940d4cbb)))) (.fork (.fork (.fork
      (.leaf 0x6ac9ab0) (.leaf 0x19c266e10133238a36)) (.fork (.leaf 0x13a3453510f)
      (.leaf 0x7521be76b2598a5ce8f093bf8b75))) (.fork (.fork (.leaf 0x1d47256c929)
      (.leaf 0xb272c74aff)) (.fork (.leaf 0x20c56b9dadd) (.leaf 0x10493cc4df032e8814))))))

/-- A part of `db8_116`. -/
def db8_116_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8b822c08a8228) (.leaf
      (words [0xb2062c18805f816b, 0x23808d821807e81, 0x7c0b77224482f205, 0x940fcfe23cece023,
      0xc0970019a44a6904, 0x7e51]))) (.leaf 0x128c4580cb02e107fd)) (.fork (.leaf 0x1bfd29a4a4b)
      (.leaf 0x4ac91893f58fd43cc48262090822))) (.fork (.fork (.leaf 0x1987)
      (.leaf 0x126e4508dbe3248830209881c20487df1f307c21ee07ae)) (.fork (.leaf 0x1e5745cd169)
      (.leaf 0x4aa92a03ce0f2e3c40f063bf0ef23ab8eac27f88d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x414504d) (.leaf 0x3248b7a)) (.leaf 0x32d8cac30ac9c8)) (.fork (.leaf 0x74acdef)
      (.leaf 0x414104640f10323fb0fe2094024606c4192062017e))) (.fork (.fork (.leaf 0x151720cc7bb)
      (.leaf 0x6144f36256882e)) (.fork (.leaf 0x18795d35711)
      (.leaf 0x1d3c6b0118440fceff3bd0ea43724b7a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d48b502d38b4c) (.leaf 0x6fa1ac166518553c20cb12e10b782cf092824147fc))
      (.leaf 0x28d0a2a26fc75a)) (.fork (.leaf 0x11713304c49) (.leaf 0x1bfe6fa985c4eb11542dd8a4f)))
      (.fork (.fork (.leaf 0x171f08141f1) (.leaf 0x17243ff8c7f23d87ca)) (.fork
      (.leaf 0x15fb4e8d37b) (.leaf 0x19ad53c94c452f8b3828eca13)))) (.fork (.fork (.fork
      (.leaf 0x6155853) (.leaf 0x20b08221e3475a)) (.fork (.leaf 0x199940e5011) (.leaf 0x4a20ea3)))
      (.fork (.fork (.leaf 0x163925548f1) (.leaf 0x83352a93cd8833)) (.fork (.leaf 0x20cd67159b3)
      (.leaf 0x1bed667998b3bf0dd32de890e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x241090224008fe)
      (.leaf 0x1acb667585d498515d36d4cb4324cc830890222081c1fa065018a05fc16a))
      (.leaf 0x14fe4f48df63328947)) (.fork (.leaf 0x163f2eccb45)
      (.leaf 0x1af26bc1aee67059b9660197e2db0a40))) (.fork (.fork (.leaf 0xc8507e4195)
      (.leaf 0x4641186414104640f10323fb0fe23f349f2)) (.fork (.leaf 0x18814a9525f)
      (.leaf 0x61c186636c4902)))) (.fork (.fork (.fork (.fork (.leaf 0x4eb53a9) (.leaf 0x19b1))
      (.leaf 0xcc832f8c332bc89c6)) (.fork (.leaf 0x6ffceff) (.leaf 0x79619a24125035))) (.fork
      (.fork (.leaf 0x3a8c8c9) (.leaf 0x79b1e6a79a1e66)) (.fork (.leaf 0x1c09621d85d)
      (.leaf 0x1c056b450422050812203c751))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c0dee37b0dea) (.leaf 0x414d03e3a9481f)) (.leaf 0xdd23720c2b)) (.fork
      (.leaf 0x1e613334cbb) (.leaf 0x29c49bd251c887))) (.fork (.fork (.leaf 0x2cf47bb)
      (.leaf 0x7998e0c3814df837b8dd03718dbc36c8a7a2538822)) (.fork (.leaf 0x1bf753bd4db)
      (.leaf 0x1d476b058645d0560440d4f063bf0cce32e8b7f2daca5f29009c7222082f)))) (.fork (.fork
      (.fork (.leaf 0x1d4074f9d3c74e9d38) (.leaf 0x3310cb03220c74)) (.fork (.leaf 0x1727452d12f)
      (.leaf 0x5c715f036f0a3a))) (.fork (.fork (.leaf 0x44749f5)
      (.leaf 0x1d474ee0f0832c095e2560929)) (.fork (.leaf 0x20c37055c03)
      (.leaf 0x668d29a37c0dbe36eca37233c23808d81f806f01b206a0194062416b))))))

/-- A part of `db8_116`. -/
def db8_116_5 : Bank ℕ :=
  .fork db8_116_3 db8_116_4

/-- A part of `db8_116`. -/
def db8_116_6 : Bank ℕ :=
  .fork db8_116_2 db8_116_5

/-- A part of `db8_116`. -/
def db8_116_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980650192)
      (.leaf 0x414903f3ab8df03330cbb2e141fb)) (.leaf 0x20c779dde61)) (.fork (.leaf 0x13af293ca09)
      (.leaf
      (words [0xea25488c820cc828, 0xf023a90e0237b0d, 0x4b4f303cb8f123c4, 0x9464d185459d1614,
      0xe677959d2a74912b, 0x20cf7e61])))) (.fork (.fork (.leaf 0x83360c9)
      (.leaf 0x7519d327479be866417385381288)) (.fork (.leaf 0x19b345f5141)
      (.leaf 0x24f4889203c753)))) (.fork (.fork (.fork (.fork (.leaf 0x3bd4ef1) (.leaf 0x3314cb1))
      (.leaf 0x61698504020c8924007d4)) (.fork (.leaf 0x14f337acd91) (.leaf 0x79a4cb7297c9c7)))
      (.fork (.fork (.leaf 0x443c7b1) (.leaf 0xf0e3c10784)) (.fork (.leaf 0x187158655e7) (.leaf
      (words [0x2920708121f307c2, 0xc9bf253c8c2221c8, 0xc4ce0032b0b8827b, 0x24ac118445a91683,
      0x79b1e6a7971e5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27f89fc27e89f8)
      (.leaf 0x62198843338ccc320c23f07e4195)) (.leaf 0x137e4dd0a07)) (.fork (.leaf 0x66fcbb1)
      (.leaf 0x1d44414104640f10313fb0fe23f60caa2df8a52))) (.fork (.fork (.leaf 0x100907e41b3)
      (.leaf 0x44208c7)) (.fork (.leaf 0x1bf14a4527d) (.leaf 0xea83a78d5e30c87cc1f08785)))) (.fork
      (.fork (.fork (.fork (.leaf 0x54054fd) (.leaf 0x1399)) (.leaf 0x17545d28ed12d308f4)) (.fork
      (.leaf 0x7e84f39) (.leaf 0x7e650533cc4829))) (.fork (.fork (.leaf 0x118d25648c3)
      (.leaf 0x6bb1add668d2b24aa527c3f68fd43bbcdc630cc9c72338833)) (.fork (.leaf 0x20c96255881)
      (.leaf 0x19a84120df03224814)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147c1)
      (.leaf 0x12a54a7d26445c4db036b8a2a241090223f88cf)) (.leaf 0x7681d006a019e065017b)) (.fork
      (.leaf 0xe092ec4afd) (.leaf 0x79a0cb62e3ca5e))) (.fork (.fork (.leaf 0x80508a416b)
      (.leaf 0x197c614101c3bc0b8c2e08b782dc4b502d18b3c2cc87e8)) (.fork (.leaf 0x13d54aa523b)
      (.leaf 0x1ac95810efc3bd4c932e3ca4e28c081f)))) (.fork (.fork (.fork (.fork (.leaf 0x45d5171)
      (.leaf 0xc8f)) (.leaf 0x666999036e4a3624287de)) (.fork (.leaf 0x101d3bc4e97)
      (.leaf 0xc7c23ec8f1))) (.fork (.fork (.leaf 0x1c0520647f1) (.leaf 0x49692584951252)) (.fork
      (.leaf 0x1c095d4d72d) (.leaf
      (words [0x5a234c8ce1f087b1, 0xa3e284ca1027c89, 0x1f8b3c2cc8a4e293, 0xf37ecdc93308cb03,
      0xfea3cecf043be0ea, 0xb94d04a3111a40fc, 0x57e951453e14f653, 0x6374a9c197021ac1, 0x1e]))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c6f) (.leaf 0x3f6c955234c829))
      (.leaf 0x65e984e4068eee2db47e6)) (.fork (.leaf 0x6154c87) (.leaf 0xa112810887))) (.fork
      (.fork (.leaf 0x1acb08b420f) (.leaf 0x1e663814a7a2538822)) (.fork (.leaf 0x1d294f253b5)
      (.leaf 0x1fa274d573958bd60c412503c40d4fec3f88ccf2e1481f)))) (.fork (.fork (.fork
      (.leaf 0x19a866999a466899a0) (.leaf 0x163e58d0ff531c0b44)) (.fork (.leaf 0x8335053)
      (.leaf 0x13a03f88fe03f44ea43a88dcf35a48c8230c7b1))) (.fork (.fork (.leaf 0x1ae52544915)
      (.leaf 0xdce3710d6a)) (.fork (.leaf 0x1e6f6bb5acb) (.leaf 0x6bb563c4120f1337c0d9b))))))

/-- A part of `db8_116`. -/
def db8_116_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x84420b) (.leaf
      (words [0x507e419f05d816c, 0x93124108cf08802, 0x99117137f8dbe323, 0x5ca95f14a7d2914,
      0x703d98b61c973]))) (.leaf 0x12744520dc42db07e7)) (.fork (.leaf 0x19992974a35)
      (.leaf 0x1c196bb928a49cd161454512d3f50e0f32c0b842dc0b6c29288cc))) (.fork (.fork
      (.leaf 0x1721) (.leaf 0x414104640f10323fb0fe23f60fce095824c06cc1980638184)) (.fork
      (.leaf 0x1d3d461515d) (.leaf 0x8315e6c74dce02255081f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40d502f) (.leaf
      (words [0x225608ea20c87c2, 0xef237d0c6e2d20a, 0xae118c3f88f3b3bf, 0x5ca961a58615114,
      0xe7170159ad662d73, 0x7e71]))) (.leaf 0x8a8220067c18005d816c)) (.fork (.leaf 0x6fbcdd3)
      (.leaf 0x414104640f10323fb0fe2095824c06cc1980638184))) (.fork (.fork (.leaf 0x13d7207c7b1)
      (.leaf 0x197e3bc8c922dd8b74)) (.fork (.leaf 0x1f9758c5621)
      (.leaf 0x1ac961c18664124efe3bf0df0374cdb232e8b842e08814))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c98b24) (.leaf 0x83352884124f383cc4ccc2070815))
      (.leaf 0x8181fc06d81ac0624170)) (.fork (.leaf 0x411ccc5)
      (.leaf 0x12b24624fd63f50f312090822))) (.fork (.fork (.leaf 0x13df092c1d5)
      (.leaf 0x620904e2e7481a)) (.fork (.leaf 0x1f994acd29f) (.leaf 0x1fa07e590532570952)))) (.fork
      (.fork (.fork (.leaf 0x5d3d74d) (.leaf 0x8339fa23cd495e)) (.fork (.leaf 0x543cfe9)
      (.leaf 0x6ff9bed3c24ccf2e14b78))) (.fork (.fork (.leaf 0x534c91f) (.leaf 0x116427b88c2))
      (.fork (.leaf 0x1e6d66ed99d) (.leaf 0x1ad33838dc9255481e)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x234c8cf) (.leaf
      (words [0xb206a01a3063c17f, 0x21f081c1ca07201, 0xbc24908b822c089, 0xf241090223fc8cf2,
      0xe0237c0c8428b090, 0xc129149912613830, 0x187261]))) (.leaf 0x14de4ec8f0232a8929)) (.fork
      (.leaf 0x14ef2e3cb3f) (.leaf 0x28dc75a))) (.fork (.fork (.leaf 0xb71084418f)
      (.leaf 0x1c046fe8f383cb8f103c18eff3bc8eac3a88b74292091c)) (.fork (.leaf 0x176f4af5259)
      (.leaf 0x65f98524118cc42dc0815)))) (.fork (.fork (.fork (.fork (.leaf 0x4ad52b3)
      (.leaf 0x171d)) (.leaf 0x1e767528e0f2578832)) (.fork (.leaf 0x6b4cef5)
      (.leaf 0x65fd03e3c4ccc532ecb84))) (.fork (.fork (.leaf 0x31fc8f9) (.leaf 0x6b51ad26b41acc))
      (.fork (.leaf 0x1ae9623584d) (.leaf
      (words [0x5524c089220a081f, 0x8cbb2974a5528f89, 0x59d0383cc4e04370, 0x7795dd3f6fc11844,
      0x1e7])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36f8dbc36e8db8)
      (.leaf 0x1fa1798dd3d7021c026fdd2b8457503e3c4ccba2dfc95e234c833)) (.leaf 0xa4a29009c7222075c))
      (.fork (.leaf 0x7024ccd) (.leaf 0x104e41108ba))) (.fork (.fork (.leaf 0x9512094753)
      (.leaf 0x1f9c4124cbe2e48a66)) (.fork (.leaf 0x1ab153554cb) (.leaf
      (words [0x7b27fc9c8207c7be, 0x4fee3fb0ef43ab8b, 0xa0123b412503c40d, 0x654314a84af12944,
      0x7975add6b4551]))))) (.fork (.fork (.fork (.leaf 0x7055c0f) (.leaf 0x833a0c44134cce)) (.fork
      (.leaf 0x160d4575121) (.leaf 0x5c795f236f8a3a))) (.fork (.fork (.leaf 0x3abc9fd)
      (.leaf 0x13be3c38cb6)) (.fork (.leaf 0x1e6f7065bf5) (.leaf
      (words [0x922de8a4f27fc8d2, 0xfe23ab8df032c0c, 0xafd2a54a7d1913fb, 0x96fb5ac066498664,
      0x79c5c0])))))))

/-- A part of `db8_116`. -/
def db8_116_9 : Bank ℕ :=
  .fork db8_116_7 db8_116_8

/-- A part of `db8_116`. -/
def db8_116_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x76c1d9) (.leaf 0x18784a7d263))
      (.leaf 0x3f58fcc35a878f)) (.fork (.leaf 0x5874a69)
      (.leaf 0x17414a4516144310353c20eae32c09ff24c48fb23088bb))) (.fork (.fork (.leaf 0x1377)
      (.leaf 0x40d0f0832c0b84)) (.fork (.leaf 0x1ae54615149)
      (.leaf 0x7e2dd3237ecb932e28b80224481a)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf39)
      (.leaf 0x40d4b8f)) (.leaf 0x1bfe6b490463304812)) (.fork (.leaf 0x665cdbb)
      (.leaf 0x4e6138e3f88b8c2e08b782db8b462cbc7ae))) (.fork (.fork (.leaf 0x499c7dd)
      (.leaf 0x163e3cd8e0a)) (.fork (.leaf 0x1aef59055f5)
      (.leaf 0x74b504940d10323ab0ea2383cdfb3724cbb2e3cb82))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28eca37) (.leaf 0xb8e2e28b88)) (.leaf 0x1736582902e3c08a55)) (.fork
      (.leaf 0x1e712ec4b89) (.leaf 0x44b11223a889f1))) (.fork (.fork (.leaf 0x119109541bf)
      (.leaf 0x5ca8a4d)) (.fork (.leaf 0x1d394acd289) (.leaf 0x1d2c6af9ab83c4cdf13724cc5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58bd62b) (.leaf 0x12912e2c893))
      (.leaf 0x7011bfa3bfcb74292091c)) (.fork (.leaf 0x12754074fd7) (.leaf 0x53a0f0e3c30cbb)))
      (.fork (.fork (.leaf 0x4dd48ed) (.leaf 0x19a428d890a)) (.fork (.leaf 0x1c0566b5985)
      (.leaf 0x1d485900e0437ecdc9320cc3525709552410814)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x207c81d) (.leaf 0x798dd496afcf3b3bd4cc5093024208d822c088c21a086020607f0194))
      (.leaf 0x491923c3ab88d3)) (.fork (.leaf 0x129d2e54b27)
      (.leaf 0x45850323ceceaf3810cb02e1075d))) (.fork (.fork (.leaf 0x95f095c17b)
      (.leaf 0x12904a18e0c3808df837b8dd03718dbc36c8d7f27e08cc)) (.fork (.leaf 0x1713498d25b)
      (.leaf 0x20c27e58f303cb8952)))) (.fork (.fork (.fork (.fork (.leaf 0x49b5269) (.leaf 0x15f3))
      (.leaf 0x7961d2c37c4814)) (.fork (.leaf 0x4a8ceaf) (.leaf 0x74d9d2c3c4cb84))) (.fork (.fork
      (.leaf 0xa5d24c4887) (.leaf 0x57f15fa57e15f4)) (.fork (.leaf 0x20bf5d7d755) (.leaf
      (words [0x1f23247fa1d6c753, 0x4a0e27c8951249c9, 0x238c7c2e38a55291, 0xe32f8cbb32acc903,
      0xe0e3830df63708db, 0xc8fd63c08efa3a80, 0x457504440e903440, 0x91461917245c515e,
      0x5af06bb9ad166911, 0x1e7179a9e57706])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb9) (.leaf 0x1fa179c5e6374f5c0870092b8463103e3c4cdd332e8b8f2dfcb78224c833))
      (.leaf 0x19a461e10442e54810)) (.fork (.leaf 0x19a332fcc8d) (.leaf 0x1c19703daef2540824)))
      (.fork (.fork (.leaf 0x1e710944229) (.leaf 0x7e40f2f)) (.fork (.leaf 0x160f53954a7)
      (.leaf 0x8311e6d7965d3c3cb8e0c3814dc636c8829)))) (.fork (.fork (.fork (.leaf 0x6b75adb)
      (.leaf 0x1d4a750102f32c0b84)) (.fork (.leaf 0x13eb464d111)
      (.leaf 0x6b254e04e80f123bf8efc3bc8b8f2e08b712914a3b))) (.fork (.fork (.leaf 0xb7f294c9bd)
      (.leaf 0x3cacc34)) (.fork (.leaf 0x1d39703dbeb) (.leaf
      (words [0x3227d490f20cc81f, 0x4df03330c932dc4b, 0x7993de4444fe23f4, 0xc662d8845cc172a5,
      0x83360c27065ad])))))))

/-- A part of `db8_116`. -/
def db8_116_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90c241) (.leaf
      (words [0x2e08682050728171, 0x8d220bc25509082, 0x1110423ceceae37c, 0x354512bc4a8129f4,
      0xc1c70019a866919a, 0x7e89f9679d1]))) (.leaf 0x12a845f0df83330819)) (.fork
      (.leaf 0x1f9f2a1ca69) (.leaf 0x3fb8fe4))) (.fork (.fork (.leaf 0x1c0d)
      (.leaf 0x44691103a9095c254890c24088f823b88c3)) (.fork (.leaf 0x1e754645169) (.leaf
      (words [0x3a27d494f243c8c9, 0x8e0236f8b8f2cf0a, 0xfb0fe53f6cf2e3ab, 0x5496d05041190323,
      0xc3664d7554afd2a, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x44b512b) (.leaf 0x4aa4c92))
      (.leaf 0x116a4580d7327d08c8)) (.fork (.leaf 0x7984dfb) (.leaf 0x104940f0e0f3814df03314814)))
      (.fork (.fork (.leaf 0x175b207c7cf) (.leaf 0x161d)) (.fork (.leaf 0x19ad5d4d71d)
      (.leaf 0x1d3f40fcea537ecccc3308cb132b8b84))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2decb79) (.leaf 0x1ae561452a4414cfd63abcdc42db0955)) (.leaf 0x113e44d0fcc3a80b1d))
      (.fork (.leaf 0x13dd3354c5d) (.leaf 0x1c126fa985c58111543bfcdce))) (.fork (.fork
      (.leaf 0x187908d41f9) (.leaf 0x7038cd52538822)) (.fork (.leaf 0x18534e8d38f)
      (.leaf 0x221c8071d74753)))) (.fork (.fork (.fork (.leaf 0x620d881) (.leaf 0x3cd8f2c3a54c34))
      (.fork (.leaf 0x1d37414d035) (.leaf 0x4a1d0493cc4dfb3724ccf))) (.fork (.fork
      (.leaf 0x176325548f9) (.leaf 0x49d11483710b6c)) (.fork (.leaf 0x1d356b75ac1)
      (.leaf 0x105340fcf1332c481e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d)
      (.leaf
      (words [0x94062817f05c416c, 0x820406c81b106781, 0x9502360890222081, 0x23f40ea528dc8cf0,
      0x992457513440d103, 0x20c36651]))) (.leaf 0x7c81ef878c1e0875b)) (.fork (.leaf 0x17552e74b4d)
      (.leaf 0x1af26bc1aee2dac82e))) (.fork (.fork (.leaf 0xd7f071c19f)
      (.leaf 0x20c882f904f411903c40c8fec3f88fd83f38cc82e70a70)) (.fork (.leaf 0x19994a45269)
      (.leaf 0x45f11723a849f2)))) (.fork (.fork (.fork (.fork (.leaf 0x13ea4fa13e64f913e2)
      (.leaf 0x814)) (.leaf 0x41390443a5c8ba)) (.fork (.leaf 0x74dcf07)
      (.leaf 0x61e58544e61390374cdb53220c862cc8a09))) (.fork (.fork (.leaf 0x102524748b9)
      (.leaf 0x3aa0e9e3578c3220987cc1f087b81eb8785)) (.fork (.leaf 0x1d356215867)
      (.leaf 0x1bf76b05167452cdfb3724cbb2cc8a3127d495c24c48051d68753))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3814e01) (.leaf 0x40f8dd332e8b8f)) (.leaf 0x127e49d0fd6314c8ce))
      (.fork (.leaf 0xf37382cd61) (.leaf 0x4ed0f0932c4927))) (.fork (.fork (.leaf 0x3814827)
      (.leaf 0x7989e607961e563c48f10)) (.fork (.leaf 0x1d45543d4e5) (.leaf
      (words [0x47244c82e20507b1, 0xb6b297ca0325389, 0x1c8b8a2dd8b742dc, 0x93338cba32d8c903,
      0x353f90f133bf0dc, 0x75122413d04940f1, 0x6b2d3de4acd18645, 0x717975d3d6ba5ae6, 0x1e])))))
      (.fork (.fork (.fork (.leaf 0x7965e55) (.leaf 0x1e6c7961aca61c961a4f0916a)) (.fork
      (.leaf 0x176d464512d) (.leaf 0x6b2574a3bf0ef537c4b8428c48f5))) (.fork (.fork
      (.leaf 0x1167297c9f1) (.leaf
      (words [0xff25549292348828, 0xcae2e3ca4c29209, 0xf68fcc3c24eaf32c, 0x8461915645490343,
      0x6b91ac64a3118]))) (.fork (.leaf 0x1f9974fdd2b) (.leaf
      (words [0xa3063818905dc16a, 0x1ca07201bd06b01, 0x24424908e022e08b, 0x4256895825508cf2,
      0xea237c0cbb2df8a4, 0x4504940fd0323bf0, 0x79c5c106bb529a4a, 0x833df94])))))))

/-- A part of `db8_116`. -/
def db8_116_12 : Bank ℕ :=
  .fork db8_116_10 db8_116_11

/-- A part of `db8_116`. -/
def db8_116_13 : Bank ℕ :=
  .fork db8_116_9 db8_116_12

/-- A part of `db8_116`. -/
def db8_116_14 : Bank ℕ :=
  .fork db8_116_6 db8_116_13

/-- A part of `db8_116`. -/
def db8_116_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x184060017e) (.leaf
      (words [0xb206b419e062c16a, 0x821507d81be06f01, 0x6f88c20950252091, 0x23cecea53814df03,
      0x9924645171457514, 0x1d3d67199a36651]))) (.leaf 0x1fa379dde59)) (.fork (.leaf 0x4e14a09)
      (.leaf 0x8309e6a5d88f2a2554829))) (.fork (.fork (.leaf 0x7e8df9d)
      (.leaf 0x164058b161858115f0529924e)) (.fork (.leaf 0x1981452d141) (.leaf
      (words [0x223e08ee207c807, 0xccce2e2893224309, 0xc8f133bd4e0237e, 0x445cd17045b10524,
      0x9a6621174b58b118, 0x1f9974d1d2c7039]))))) (.fork (.fork (.fork (.fork (.leaf 0x3b70eda)
      (.leaf 0x1e75)) (.leaf 0x61698504020c8324007d4)) (.fork (.leaf 0x1273370cd7d)
      (.leaf 0x6b71ad241410463c18eff3330cc232c4b842070812))) (.fork (.fork (.leaf 0x101b1f9c78d)
      (.leaf 0x53313a03bc0dc4)) (.fork (.leaf 0x185357d55e9) (.leaf
      (words [0x842de895222e8832, 0x4f13374cccc32e8b, 0xf6104940f903c40d, 0xf6b95ad054293de4,
      0x830dc0])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6)
      (.leaf 0x105240fceae37c0ccc32ecb8508141f7)) (.leaf 0x112644709f3)) (.fork (.leaf 0x6624b7b)
      (.leaf 0x24008d81ac))) (.fork (.fork (.leaf 0x8dc1ad) (.leaf 0x45b0813)) (.fork
      (.leaf 0x1ae54ac5275) (.leaf 0x7b01eb07aa)))) (.fork (.fork (.fork (.fork (.leaf 0x53b54e9)
      (.leaf 0xc7d)) (.leaf 0x14fc53c8ebd2ce0a0c)) (.fork (.leaf 0x1e6f3ce4f13)
      (.leaf 0x6ff90533ce8ef337c481f))) (.fork (.fork (.leaf 0x116524c48c3)
      (.leaf 0x8331fa27e819a361e495c20b882c)) (.fork (.leaf 0x1f97623d87b)
      (.leaf 0x1d2b4a2cf3138109fc27e895520a081f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ec47ab) (.leaf
      (words [0x94063c17705c416a, 0x1fa07001be06cc1, 0x90824008d8222081, 0xa242890824108cf0,
      0xdf036d4c9328d0a2, 0x1103f3f40e9e3808, 0x621988445c515d41, 0x668d998])))
      (.leaf 0x4ae918e3828cde2ec8833)) (.fork (.leaf 0xd872cbcafd)
      (.leaf 0x1161453114840c8cb032b8b71))) (.fork (.fork (.leaf 0x7d307dc16b)
      (.leaf 0x57c95e82e30b822de0b6e2d0cb3c2cc87c4)) (.fork (.leaf 0x1387496d23d)
      (.leaf 0x6628efe3bf0ef2374cc93)))) (.fork (.fork (.fork (.fork (.leaf 0x459d165)
      (.leaf 0x113c32488c3)) (.leaf 0x18706198daf28b8902)) (.fork (.leaf 0xfeb3afce97)
      (.leaf 0x123c48e8b2f1eec7ab))) (.fork (.fork (.leaf 0x1ad120447e9) (.leaf 0x1160457915c))
      (.fork (.leaf 0x1bf55d1d731) (.leaf 0x6b0503c3fb0fe23bd0ef237ecdc936f8cbb31d4b8e2cc88fb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3120c46) (.leaf 0x40f8fd13ceceaf3814cba27fc8d3))
      (.leaf 0x5c797142d347ce)) (.fork (.leaf 0x173d32c4c7f) (.leaf 0x323cc32))) (.fork (.fork
      (.leaf 0x19bb092c207) (.leaf 0x7490def)) (.fork (.leaf 0x1ae54f653a5) (.leaf 0xb8d)))) (.fork
      (.fork (.fork (.leaf 0x662d989) (.leaf 0x13ea4f80fdf2cd0a08)) (.fork (.leaf 0x7e85049)
      (.leaf 0x53d0a1327fc9f5))) (.fork (.fork (.leaf 0x19c7257c90f) (.leaf 0x37acafe)) (.fork
      (.leaf 0x1e6b6ba5ac9) (.leaf 0x37c0ccf))))))

/-- A part of `db8_116`. -/
def db8_116_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x814201) (.leaf
      (words [0xb3065018a05f816b, 0x23608b821808141, 0x5488cf20507cc095, 0xe2dd0a4828c49542,
      0xf3b3bd4eae37c0db, 0x925846251713f40, 0x4ac92a84a7d2914a, 0xa6664997e4e612bc,
      0x5c0f7001be66afd9, 0x830de63752]))) (.leaf 0x126044d0db032107d3)) (.fork
      (.leaf 0x188129c4a2b) (.leaf 0x1aec6b29ac83714b6a))) (.fork (.fork (.leaf 0x15ff)
      (.leaf 0x256093024208e021a084020607f019f)) (.fork (.leaf 0x1d2b45d515f)
      (.leaf 0x1f986b24fdb3bf0ef52e10a31)))) (.fork (.fork (.fork (.fork (.leaf 0x4025007)
      (.leaf 0x7e8d9993f6cf3b3bf0ef23240a3b243890c20a481e)) (.leaf 0x1c186bb0cdf256082c)) (.fork
      (.leaf 0x1adf37ecdc9) (.leaf 0x49a125e3f50ea82e30b822de0b6e2d18b3c2cc8b27))) (.fork (.fork
      (.leaf 0x138d1f547ad) (.leaf 0x2e38b84)) (.fork (.leaf 0x1e5d58a5615)
      (.leaf 0x1c19463cb6a256c8ce))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29f4a7b)
      (.leaf 0x79a1d3c3830e0537b8dc636c8a7c2540824)) (.leaf 0x176a58f8f363828a85)) (.fork
      (.leaf 0xf0f32dcc35) (.leaf 0x7e79f94414104940f10323fb0fe23f60cc02e50a68))) (.fork (.fork
      (.leaf 0x129108a41c5) (.leaf 0x6608b79)) (.fork (.leaf 0x1e6f4af5291)
      (.leaf 0x129e45c90533a8881f)))) (.fork (.fork (.fork (.fork (.leaf 0x5cf5737) (.leaf 0x12aa))
      (.leaf 0x8309f963cb4952)) (.fork (.leaf 0x14df40bcfe9) (.leaf 0x61e4f3120a4815))) (.fork
      (.fork (.leaf 0x52c48f9) (.leaf 0x174a4108dea)) (.fork (.leaf 0x1e5766a599d)
      (.leaf 0x1fa37079192452cfec3cece0e3330b3c2cc89f22554832207881c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x231c8c5) (.leaf
      (words [0xa2064818b05f816a, 0x821808001b706c01, 0x90023808d821e086, 0xf20688141d702540,
      0xb7729208ff224482, 0x88f3b3becea237c0, 0x7011c00412503f3f, 0x830df9479c5c0f])))
      (.leaf 0x14cc4e80ef03710915)) (.fork (.leaf 0x52fcb3f) (.leaf 0x1bb0678194062816b))) (.fork
      (.fork (.leaf 0xb1b06ec189) (.leaf 0x12a84a78f383cb8f103c18efc3bc8eab27f08d0)) (.fork
      (.leaf 0x175f4abd255) (.leaf 0x3fb0fe22cc8a31243c905)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12aa4aa12a64a912a2) (.leaf 0xdbf)) (.leaf 0x1e747520e092570830)) (.fork
      (.leaf 0x1ac73c3cef1) (.leaf 0x6b2198a65fd16a4580fca3c4cdd3))) (.fork (.fork
      (.leaf 0xba7253c891) (.leaf 0x66299886611982)) (.fork (.leaf 0x1ad161e5851)
      (.leaf 0x1e7179b1e6a7529d482e3895b24a482c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3670d9a) (.leaf 0x6b2d03e3bf0ef43330cc232c4b7b2daca4528ec8fa1f387cc))
      (.leaf 0x85020a06c019505d016a)) (.fork (.leaf 0x6fbccbb) (.leaf 0x83320c241390493330cc2)))
      (.fork (.fork (.leaf 0x9291ff4753) (.leaf 0x1d4440c4caa2df8a52)) (.fork (.leaf 0x198b536d4c7)
      (.leaf
      (words [0xc9221c82f207c7cc, 0x49fa27e09f2251c8, 0x2b0bb02e28b7b29c, 0x43a78dfb3338cc23,
      0x16841490353f58ef, 0x9519145c916c45a9, 0x6b0599c61c12b84a, 0xf56fa9ad16b2dac8,
      0x5e6a7975e567065b, 0x7e6]))))) (.fork (.fork (.fork (.leaf 0x7005bfd)
      (.leaf 0x7e81f964114cc2)) (.fork (.leaf 0x1517464d11b) (.leaf 0x7029ade4148cce333081e)))
      (.fork (.fork (.leaf 0xcdf2a1c9c9) (.leaf 0x79c5d4532b4bb32e289fa27208c2)) (.fork
      (.leaf 0x1e63702dbf7) (.leaf 0x79c5d3d66519923238a2a2568892208875a))))))

/-- A part of `db8_116`. -/
def db8_116_17 : Bank ℕ :=
  .fork db8_116_15 db8_116_16

/-- A part of `db8_116`. -/
def db8_116_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x72c1c9) (.leaf
      (words [0xfc07e81bb05dc16b, 0x902222422e08b01, 0xe2cb3c2544932241, 0x261c103f37c0cbb2,
      0xd3d6b19ac4666187, 0x1]))) (.leaf 0xeaa3a80d6030d0783)) (.fork (.leaf 0x57d4a3f)
      (.leaf 0x12be4644e0e))) (.fork (.fork (.leaf 0x1271) (.leaf 0x3f90b3428207b0)) (.fork
      (.leaf 0x1ad345cd14d) (.leaf
      (words [0xcf20708121ff07cc, 0xb5228a890424088, 0x320cb12e10b822db, 0xc3f88f033b70db03,
      0x28c4a2905340c0fe, 0x3951152f14ba4e31, 0x61998655d5573958, 0x3e74c1d2a6af19ad,
      0x20c882f9d]))))) (.fork (.fork (.fork (.fork (.leaf 0x3cc4f2b) (.leaf 0x10343724b71))
      (.leaf 0x6fd9aca40f8cb7)) (.fork (.leaf 0x197d3714dbb)
      (.leaf 0x4639184414104640f10323fb0fe23f44c482c709f0))) (.fork (.fork (.leaf 0x48ec7b1)
      (.leaf 0x1882413881a)) (.fork (.leaf 0x1acb58655fb)
      (.leaf 0x20cc6b55191452d04940d4e0c3330b7a2908832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28bca2d) (.leaf 0x3fb0fe23bf8efc37c0cbb3248b8f2de890c))
      (.leaf 0x5c915f84070ef03710a45)) (.fork (.leaf 0x1c192ec4b75)
      (.leaf 0x20ce831104d40f10323fb0fe23f60cce))) (.fork (.fork (.leaf 0x115d08841bd)
      (.leaf 0x49489fd)) (.fork (.leaf 0x1d254a7d287) (.leaf 0x79b503e40f103b32d0b8c2e20a5c))))
      (.fork (.fork (.fork (.fork (.leaf 0x586d617) (.leaf 0x49a113c))
      (.leaf 0x6b61ace3bd4b6a28f8912)) (.fork (.leaf 0x461cfcf)
      (.leaf 0x7e89e6c620d287411903e40f0f133814df12e1495f))) (.fork (.fork (.leaf 0x129124c48cd)
      (.leaf 0x833562e4ac92a94a6925e3bc8ccf271c95f234c833)) (.fork (.leaf 0x1bf16665985)
      (.leaf 0x414cdfb372495c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2054811)
      (.leaf 0x1abf33142560930242088c21a086021008181fc0678194)) (.leaf 0x44691103a908c5)) (.fork
      (.leaf 0x11672e2cb1d) (.leaf 0x6bc13e84640f3b383c82e))) (.fork (.fork (.leaf 0x927087c175)
      (.leaf 0x1bf26b1903a3330cc232eccae3240c8631f0c7224c8806)) (.fork (.leaf 0x15f949d524d)
      (.leaf 0x139949b4eae3ab08d2)))) (.fork (.fork (.fork (.fork (.leaf 0x125a49612564951252)
      (.leaf 0x81d)) (.leaf 0x7959d2a37ac812)) (.fork (.leaf 0x12833bfceaf)
      (.leaf 0x4124ccc3308c92243c815))) (.fork (.fork (.leaf 0x9bf224c889)
      (.leaf 0x53694d853514d2)) (.fork (.leaf 0x1e715da5741) (.leaf 0x6fd4f3037ecdc9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x32c4cab) (.leaf 0x40f8f3b))
      (.leaf 0x199c61c103c3c40b89)) (.fork (.leaf 0x660cc93)
      (.leaf 0x1c0f6b9550a4f5d0533fa0829207c751))) (.fork (.fork (.leaf 0x1d490954223)
      (.leaf 0x1ad83bd4b6a28f8912)) (.fork (.leaf 0x20cd4fa53d5) (.leaf 0x1e62414904940d4815))))
      (.fork (.fork (.fork (.leaf 0x6b2dac9) (.leaf 0x1c1870390252dd0a48)) (.fork
      (.leaf 0x13cd45cd10f) (.leaf 0x1bec6b25ac03c24ef22e3cb71))) (.fork (.fork
      (.leaf 0x20bf253c945) (.leaf 0x16282d088ea)) (.fork (.leaf 0x1d2b6ffdbed)
      (.leaf 0xf1337c0cba))))))

/-- A part of `db8_116`. -/
def db8_116_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8dc235) (.leaf
      (words [0x94062017e05d816b, 0x20407e41ad067c1, 0x8e02360890223086, 0x4233c8041f307c20,
      0xc932e2caff24c490, 0x8dfe37c0db832ec, 0x3f58efc3a88e9e38, 0xa54a7d291499103f,
      0x1c0f6bb59a366612]))) (.leaf 0x129e45c8dee330880f)) (.fork (.leaf 0x1d452a14a53)
      (.leaf 0x113e36e8c8e))) (.fork (.fork (.leaf 0x1acf)
      (.leaf 0x12b84630e083370bb020bc82620708121f307c21ee07ae)) (.fork (.leaf 0x1e694615167) (.leaf
      (words [0x2232482e1f087b1, 0x8b6a28c4a0825709, 0xf90fd03ce0e0c321, 0x84e1924e49191883,
      0x54513e]))))) (.fork (.fork (.fork (.fork (.leaf 0x444510f) (.leaf 0x1bed))
      (.leaf 0x103840b8d6922e078c)) (.fork (.leaf 0x74fce03) (.leaf 0x1ee87b0))) (.fork (.fork
      (.leaf 0x163f20bc7c1) (.leaf 0x662985d3bf8ef2)) (.fork (.leaf 0x198b5ccd71f)
      (.leaf 0x74b1187457503f3cecea537ec952))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2dc4b6d) (.leaf 0x15f14ac929e4a2926e48e90113f28eaa35a08ce)) (.leaf 0xc923220af5))
      (.fork (.leaf 0x12693234c51) (.leaf 0x660197e6148dc92dac90c))) (.fork (.fork
      (.leaf 0x1855083c1fb) (.leaf 0x6fb8cb9)) (.fork (.leaf 0x171f4e6d387)
      (.leaf 0x6154ef22deca31)))) (.fork (.fork (.fork (.leaf 0x619d865) (.leaf 0x95e25508b9))
      (.fork (.leaf 0x1adb413d01d) (.leaf
      (words [0xc9333cb7020b8812, 0x8f063bc8e0f37ecd, 0x55914a3f40f383cb, 0xd7e89ad34a211904,
      0x20c])))) (.fork (.fork (.leaf 0x1723244c8f5) (.leaf 0x83352a9463cd742bcc833)) (.fork
      (.leaf 0x1d256b55abd) (.leaf 0x1e756b210533c20cb42e3c81e)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2434909) (.leaf
      (words [0x94062818005e816c, 0x81c806c81ac06781, 0x92821a08401f7072, 0x323fc8cf209024c0,
      0xfd43beceae3ab0c8, 0x1c0f4984]))) (.leaf 0x150e4f8895d)) (.fork (.leaf 0x17372dfcb4d)
      (.leaf 0x21a08401b605e8170))) (.fork (.fork (.leaf 0xcc908f4193)
      (.leaf 0x15165431050411903c40c8feb3f60fce2cf8a12)) (.fork (.leaf 0x189b4af5263)
      (.leaf 0xcba32d8cb4)))) (.fork (.fork (.fork (.fork (.leaf 0x4f0d3bf) (.leaf 0x829))
      (.leaf 0xdfa37c0d5f)) (.fork (.leaf 0x1c153cc4eff) (.leaf 0x13c94e50a3b282490f))) (.fork
      (.fork (.leaf 0x3ce495f) (.leaf 0x82620708121f307c21ee07ae07101ba0670192062016b)) (.fork
      (.leaf 0x1d2b61e5861) (.leaf 0x7015ad14108a5f20508121ff475d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37dcdf5) (.leaf 0x125849391883ab09fc257c8c920b87c2))
      (.leaf 0x11564530fd0311c8c8)) (.fork (.leaf 0xe9535a4d5f) (.leaf 0x53d13c837b0cc0))) (.fork
      (.fork (.leaf 0x3314813) (.leaf 0x4631050411903c40c8fec3f88fd83f44c462c689ee)) (.fork
      (.leaf 0x1d2d53dd4e3) (.leaf 0x7974a5f224c889)))) (.fork (.fork (.fork (.leaf 0x752dd45)
      (.leaf 0x17625d3973a5c997124e1112c)) (.fork (.leaf 0x174745a512d)
      (.leaf 0x112c4488ea227d09f2))) (.fork (.fork (.leaf 0x114929049f1) (.leaf
      (words [0x55249c8c420a0826, 0x49ff27189bd25789, 0xcc4f0832c0bb3295, 0x24ee118840d4fd03,
      0x751576]))) (.fork (.leaf 0x20cd707dc09) (.leaf 0x668d17144fcdf036f8d75))))))

/-- A part of `db8_116`. -/
def db8_116_20 : Bank ℕ :=
  .fork db8_116_18 db8_116_19

/-- A part of `db8_116`. -/
def db8_116_21 : Bank ℕ :=
  .fork db8_116_17 db8_116_20

/-- A part of `db8_116`. -/
def db8_116_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6b41a9)
      (.leaf 0x12b144d0db028b0a2a20bc25107dc16b)) (.leaf 0x7101ba0670192062016d)) (.fork
      (.leaf 0x52aca13) (.leaf 0x176f4a3112d32c0b84))) (.fork (.fork (.leaf 0x1133)
      (.leaf 0x20c279a9c1266e976254292b2)) (.fork (.leaf 0x1abf4585145)
      (.leaf 0x1c0566b57544aa51784590fda37b0dbe36f0ccf324cb6a2d3ca3a28c481b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3bfcefd) (.leaf 0xcba)) (.leaf 0x661997c4048c9324287de)) (.fork
      (.leaf 0x17613804da7) (.leaf 0x5d316204110dec))) (.fork (.fork (.leaf 0x44c47d5)
      (.leaf 0x176031e8b4e)) (.fork (.leaf 0x198b581d5f3) (.leaf
      (words [0x22e48892050812, 0xa4228d895a251c9, 0xbb8dfb3224b71291, 0x261c185a413d03b3,
      0xade6b7197a61e587, 0x74c9c006ff9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x281ca03)
      (.leaf
      (words [0x22084019f065416a, 0x475b095023808d82, 0xbd4dc82da88cc20a, 0x54a452823f50f3b3,
      0xaf06b2d99d61752a, 0x1e637025]))) (.leaf 0x5c495e636c8a2d)) (.fork (.leaf 0x1ad12e54b6d)
      (.leaf 0x79a9d3e3804952))) (.fork (.fork (.leaf 0x103f08bc1b7) (.leaf 0x4ea8efa373891d))
      (.fork (.leaf 0x1c014a7d281) (.leaf 0xb702db0b6a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57a55e7) (.leaf 0x112d)) (.leaf 0x188261e0edd28b0900)) (.fork (.leaf 0x11113f94fd1)
      (.leaf 0x198865f92874574dbf32c4c90))) (.fork (.fork (.leaf 0x48fc8d3)
      (.leaf 0x5da163c3cd0e08)) (.fork (.leaf 0x1acb667597f) (.leaf 0xef337ecdc9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f507d2)
      (.leaf 0x105240fceae37c0ccc32ecb8508641b3065417f)) (.leaf 0x2838a042720887)) (.fork
      (.leaf 0x3c44b8f) (.leaf 0x79c5e6c79a1ac76acd1613a90e043808cb02e109f4253c9152098807))) (.fork
      (.fork (.leaf 0x8890604177) (.leaf 0x199861b10383c30b8b2e08b782db8b502d18b3c2cc8804)) (.fork
      (.leaf 0x14cb49cd241) (.leaf 0x6178ef2324cb7b2410902)))) (.fork (.fork (.fork (.fork
      (.leaf 0x461d185) (.leaf 0x1851)) (.leaf 0x6b29ac0370ca44)) (.fork (.leaf 0x11673c3cea1)
      (.leaf 0x2d20b442bf89bf))) (.fork (.fork (.leaf 0x1d4520b47fb) (.leaf 0x4aa92a84a912a2))
      (.fork (.leaf 0x1d355d4d737) (.leaf 0x1192414903e3cc0f1337ecdd22dec815))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3220c863210c82) (.leaf
      (words [0x523c08d220a481c, 0x4b3a28c09f4257c9, 0x224c722e28b782dc, 0x37f8cc232c4c903,
      0x353f58f3b3ab8e0, 0xb925849492474645, 0x4a8129e4a3128a49, 0x1153113de4f612b0,
      0x59a86699867617d5, 0x6b4]))) (.leaf 0x662985e3bf8b75)) (.fork (.leaf 0x186132b4c89)
      (.leaf 0x491923c3ab88c9))) (.fork (.fork (.leaf 0x1aed094420b) (.leaf 0x4a88ead)) (.fork
      (.leaf 0x1e554f253bf) (.leaf 0x669199236f8b8f)))) (.fork (.fork (.fork (.leaf 0x66ed9b7)
      (.leaf 0x189a62410073220a30)) (.fork (.leaf 0x12b94635101) (.leaf 0x6b20f093bd4cb1))) (.fork
      (.fork (.leaf 0x1d1d24c4927) (.leaf 0x1ad928fc913)) (.fork (.leaf 0x1f996ba5ad5)
      (.leaf 0x662d8534120f373bd4df02dc0905))))))

/-- A part of `db8_116`. -/
def db8_116_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x864217)
      (.leaf 0x1998457503f3f40fcd3a78e0237c0c9328d090a242020608101c006f81b3))
      (.leaf 0x127c4540dcc2dd07f3)) (.fork (.leaf 0x1ad129a4a41) (.leaf 0x3f54d6a))) (.fork (.fork
      (.leaf 0x1857) (.leaf 0xeae3a908302098785)) (.fork (.leaf 0x1d47463d15d)
      (.leaf 0x1ac93f68efc3bd4b8428c481f)))) (.fork (.fork (.fork (.fork (.leaf 0x41210464111042)
      (.leaf 0x3c20b7a)) (.leaf 0xb8e2e10afd)) (.fork (.leaf 0x1c0b37ecdd3)
      (.leaf 0x65f18504070ef02e30b822de0b6d2d18b3c2cc87e8))) (.fork (.fork (.leaf 0x14cd1fa47b7)
      (.leaf 0x3bc8b7a2dd8b74)) (.fork (.leaf 0x20cd590562f)
      (.leaf 0x1beb457114c414d0353cc4eff37ecdd23338b7a293c815))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cecb39) (.leaf 0x5450fec3f80fde3f6ceae2cf0955)) (.leaf 0x90a24008ba2244752))
      (.fork (.leaf 0x11313224c47) (.leaf 0x70392bc4ad927d2dd0a48234c822))) (.fork (.fork
      (.leaf 0x15f308141e7) (.leaf 0x49d0fd631448ce)) (.fork (.leaf 0x20c34ad52a9)
      (.leaf 0x53f4dea2cecaff)))) (.fork (.fork (.fork (.leaf 0x5d8d761)
      (.leaf 0x94824806c41940628180)) (.fork (.leaf 0x5d9cffd) (.leaf 0x4978e0437ecccf3314c89)))
      (.fork (.fork (.leaf 0x15ef242c8ed) (.leaf 0x1f9d4ae529d2c9caf5)) (.fork
      (.leaf 0x1fa167159a9) (.leaf 0x6b79ad43bd0ef22dc0a44)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x23c48ef) (.leaf 0x6651992457513440d10323f40ea028dc21f081820407001be06c417f))
      (.leaf 0x14ee4f08f1232e8933)) (.fork (.leaf 0x16112e14b49) (.leaf 0x660c890))) (.fork (.fork
      (.leaf 0xbb10944189) (.leaf 0x20c07e50f383cc4f103c18efc3bc8eac3a88ba829f0950)) (.fork
      (.leaf 0x18674a2d263) (.leaf 0x1110443910c)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d385)
      (.leaf 0x1389)) (.leaf 0x90823806a418e061017a)) (.fork (.leaf 0x1be93c14efb)
      (.leaf 0x14ba3fb0b3e243c7b8))) (.fork (.fork (.leaf 0x36f490d) (.leaf 0x7051c127041c0e))
      (.fork (.leaf 0x1bf161b5859) (.leaf 0x103a23a882820508071ed0782))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3724dc3) (.leaf
      (words [0xfb234c82c207881c, 0x89fe27f09f525788, 0xc20eac333ccba2cc, 0xd447103e3f30fca3,
      0x24e4625171457915, 0x92bf4a952914a09, 0x6fd9aef6bb176259, 0x1d3d])))
      (.leaf 0x2dd0b6a2bd4890)) (.fork (.leaf 0x1d37333ccb1)
      (.leaf 0x8309d346b7504e37d8931207c751))) (.fork (.fork (.leaf 0xa5d201475b)
      (.leaf 0x61b903a3c38b892e08b782db8b502d18b3c2cc8806)) (.fork (.leaf 0x1aed54454cb)
      (.leaf 0x1e59414904940f1035333ccba2dec81f)))) (.fork (.fork (.fork (.leaf 0x74add29)
      (.leaf 0x928236088820e07e81e607481be)) (.fork (.leaf 0x16394625125)
      (.leaf 0x20c47e6518445c116c414903237eccce33089f2232481f))) (.fork (.fork (.leaf 0x3f8ca09)
      (.leaf 0x334caf3271c9bf)) (.fork (.leaf 0x1f957045bfd)
      (.leaf 0x12a541108cf090824007281c806cc177))))))

/-- A part of `db8_116`. -/
def db8_116_24 : Bank ℕ :=
  .fork db8_116_22 db8_116_23

/-- A part of `db8_116`. -/
def db8_116_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x79c1e3) (.leaf
      (words [0x42090020d07dc1c5, 0x88cf22247d51d6c2, 0xfcfd432ec904240, 0x4a9529149912624,
      0xadc6b19ac461c987, 0x6b79]))) (.leaf 0x491911a2cf87b5)) (.fork (.leaf 0x5caca4b)
      (.leaf 0x1e6a458512d40e90323ceccb02e109332318826))) (.fork (.fork (.leaf 0x13db)
      (.leaf 0x20c082620708121f307c21ee07ae07101ba06701920620171)) (.fork (.leaf 0x1beb4585155)
      (.leaf
      (words [0x4a28e890f2068785, 0xcc52e28b6a2d3ca, 0x108f0337ecdbe36f, 0x270019a6664d7554,
      0x7e81f957959d3]))))) (.fork (.fork (.fork (.fork (.leaf 0x3f6cfd5) (.leaf 0x4124f13))
      (.leaf 0x1c0a6b79052332481e)) (.fork (.leaf 0x19b337ecdbf)
      (.leaf 0x118c414104640f10323fb0fe23f44c462c689ee))) (.fork (.fork (.leaf 0x4a84813)
      (.leaf 0x1bf46b2103c32b0caa)) (.fork (.leaf 0x1c1d5905605) (.leaf 0x40d0e0432ecb84)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a4c2928a48) (.leaf 0x493912231c87bf))
      (.leaf 0x174c588104437b0a67)) (.fork (.leaf 0xd73311cc29)
      (.leaf 0x1050411903c40c8fec3f88fd8094024606cc192062017e))) (.fork (.fork
      (.leaf 0x125f07dc1c5) (.leaf 0x58a904e37d8a73)) (.fork (.leaf 0x1d4b4af528b)
      (.leaf 0x20ce7e8895e)))) (.fork (.fork (.fork (.fork (.leaf 0x17145c497105c3970c)
      (.leaf 0x1102)) (.leaf 0x74d9d2c3c14b84)) (.fork (.leaf 0x12ab414cfdb)
      (.leaf 0x4a1cf31381481f))) (.fork (.fork (.leaf 0x4e3c905)
      (.leaf 0x20cd4aa4f3733389c7234c833)) (.fork (.leaf 0x1c1d671598b)
      (.leaf 0x1bec6b04ef43bc8dc932c0b8f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20bc82d) (.leaf 0x95025206c41940628180)) (.leaf 0x52c138431f08f7)) (.fork
      (.leaf 0x4e64b35) (.leaf 0x20ce7e81e6079692913ce8eaf3810cc232ec8291e1475c))) (.fork (.fork
      (.leaf 0x7c4185) (.leaf 0x1bf06f98e0c3808df837b8dd33718dbc36c8a4824707f0)) (.fork
      (.leaf 0x17314a05259) (.leaf 0x70659b66604c8c2deca3b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a0527d) (.leaf 0x1ad5)) (.leaf 0x7971d3037eca702510818)) (.fork
      (.leaf 0x13e73cdceb5) (.leaf 0x11713c4cdf13314cb1))) (.fork (.fork (.leaf 0xa852564887)
      (.leaf 0x5ca17265c91722)) (.fork (.leaf 0x19856165845) (.leaf 0xf3037ecdc9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3338ccc3328cc8) (.leaf 0x1e717075bf55db1731))
      (.leaf 0x19b66228f2a2e9c822)) (.fork (.leaf 0x6ae4cab) (.leaf 0x79ad88f61b986c))) (.fork
      (.fork (.leaf 0x20c3092c243) (.leaf 0x12b03f5cc522c989fa)) (.fork (.leaf 0x174153a54ad)
      (.leaf 0x1e597521aed414904940f0dfb32e8b8e2dec81f)))) (.fork (.fork (.fork (.leaf 0x6bc5aed)
      (.leaf 0x1d4a750103532c0b84)) (.fork (.leaf 0x14d1452d119) (.leaf 0x2cfca31284c905))) (.fork
      (.fork (.leaf 0xba729ec9bd) (.leaf 0xdf437a8afc)) (.fork (.leaf 0x1d49707dbeb) (.leaf
      (words [0x4f27fc95f2554829, 0xceee3ab8df02dc4a, 0x57514c40f0fdb3ce, 0x84f612bf4a7d2914,
      0xd3874b5af06b71ac, 0x7e59f9074f9])))))))

/-- A part of `db8_116`. -/
def db8_116_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x9582540948250) (.leaf
      (words [0xb3062418505d016a, 0x821a083c20507dc1, 0x958254090824008b, 0xf23488cf20bc8290,
      0xdf02910a3727fc95, 0xc8fe23cecef53ab8, 0x65f92a5411103c40, 0x20c86bb59a3])))
      (.leaf 0x4ac91863808823)) (.fork (.leaf 0xc532c9caf5) (.leaf 0x458512d3c24e0432c0b84)))
      (.fork (.fork (.leaf 0x1e65) (.leaf 0x52c14a63fb0a4c2908a3828b8a0f27f09f2)) (.fork
      (.leaf 0x1f97461d175) (.leaf 0x11712e54b8a29a49fa26f88c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x450d13d) (.leaf 0x6b293a13c34eef)) (.leaf 0x12924a20d7f27e88ce)) (.fork
      (.leaf 0x79d4e0f) (.leaf 0x83112be41250323cece0e37ec9fc27c8955232481f))) (.fork (.fork
      (.leaf 0x18651ff47d5) (.leaf 0x20cf7051c003cecefc2de8a4e)) (.fork (.leaf 0x1ad15d35725)
      (.leaf 0xf3b3a94dfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e2cb89)
      (.leaf 0x40f8df0)) (.leaf 0x13984e38fe22cbc7ae)) (.fork (.leaf 0x161132c4c75)
      (.leaf 0x4af519025548c9))) (.fork (.fork (.leaf 0x189509441f7) (.leaf 0x4ef0d8928087aa))
      (.fork (.leaf 0x18974f9d38d) (.leaf 0x6219884620104f28a88b9)))) (.fork (.fork (.fork
      (.leaf 0x624588d) (.leaf 0x46411863f349f2)) (.fork (.leaf 0x1e5d4135039)
      (.leaf 0x1ae8662d89a61c185e614cf313720dae3220c822dc0905))) (.fork (.fork
      (.leaf 0x18912554905) (.leaf 0xb9f26fc893)) (.fork (.leaf 0x1d416ba5ac1)
      (.leaf 0xf133bfcdd3)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945)
      (.leaf 0x1e574644e052e14b710954237088821a072818f)) (.leaf 0x23d88ec22e8889)) (.fork
      (.leaf 0x6174b7b) (.leaf 0x1181))) (.fork (.fork (.leaf 0x8b41a3)
      (.leaf 0x112a3698c7a2d387cb)) (.fork (.leaf 0x19bb4ad526d)
      (.leaf 0x198865f8ccc3308cae323cc7c31c890c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c653114c253014be) (.leaf 0x129f)) (.leaf 0x45e91703a94b1c27c08c4)) (.fork
      (.leaf 0x7964f11) (.leaf 0x173640b8f02))) (.fork (.fork (.leaf 0x44248c5)
      (.leaf 0x496912e31f8b52209881c20487c91ee07ae)) (.fork (.leaf 0x1e5761ed871)
      (.leaf 0x1bed3724cb0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf
      (words [0x8227e08f423307c8, 0xd2584948c7a2e10b, 0xcc171c52c12a94a1, 0xd74d576c5cf17365,
      0x1d3]))) (.leaf 0x14d45328fe831947b4)) (.fork (.leaf 0x100736bcd69)
      (.leaf 0x7981e563c48b8f))) (.fork (.fork (.leaf 0xedd1f54785)
      (.leaf 0x79d1d483838e0c2570830)) (.fork (.leaf 0x1e7154454e9)
      (.leaf 0x830d04940d4eff3724ccc32e895523a8829)))) (.fork (.fork (.fork (.leaf 0x79ade67)
      (.leaf 0x95824208b821a08181f207781ca)) (.fork (.leaf 0x18554535139) (.leaf
      (words [0x4127f08f0207c753, 0xb6a2cd0b322bf4a, 0x7ecccc3240c8631d, 0xd4a7d03e3bd4e0c3,
      0x60657f14d0529d37, 0xddd346b2588458b1, 0x1e6374])))) (.fork (.fork (.leaf 0x494c9ff)
      (.leaf 0x6fd1aed46491904544fda2e3cb7b29309ff27bc8d22224822)) (.fork (.leaf 0x20c37505d35)
      (.leaf
      (words [0x99065018a05d816c, 0x41c706c81a306781, 0x7c0b6c093024a085, 0xd703daee4a44eae3,
      0x1d3])))))))

/-- A part of `db8_116`. -/
def db8_116_27 : Bank ℕ :=
  .fork db8_116_25 db8_116_26

/-- A part of `db8_116`. -/
def db8_116_28 : Bank ℕ :=
  .fork db8_116_24 db8_116_27

/-- A part of `db8_116`. -/
def db8_116_29 : Bank ℕ :=
  .fork db8_116_21 db8_116_28

/-- A part of `db8_116`. -/
def db8_116_30 : Bank ℕ :=
  .fork db8_116_14 db8_116_29

/-- A part of `db8_116`. -/
def db8_116_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17a05d8174)
      (.leaf 0x105240fceae37c0ccc32ecb8507ec189)) (.leaf 0x1fa179d5e57)) (.fork
      (.leaf 0x12a529c49f9) (.leaf 0xd7f27fc8f1234c7c5))) (.fork (.fork (.leaf 0x7e65f95)
      (.leaf 0x119245f916a455914244b911a)) (.fork (.leaf 0x1899464d137)
      (.leaf 0x74c9bfd37ecb9f2ddc8ba2068752)))) (.fork (.fork (.fork (.fork (.leaf 0x3af8ebc)
      (.leaf 0x103b)) (.leaf 0x17305c98c7b23e07cc)) (.fork (.leaf 0x117137b4d75)
      (.leaf 0x4520fcc3f288c9))) (.fork (.fork (.leaf 0xfff1f2c78f) (.leaf 0x7f31fa4753)) (.fork
      (.leaf 0x173958355db) (.leaf 0x830dc0f6b9550a4f793d841250353720ccc32e8b7a25488ba20c8814)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x257c95b) (.leaf
      (words [0xf906c4195061416a, 0x8224086820507f01, 0x348254090823608b, 0xc2dc4a4427fc90f2,
      0xdf03330c933240c7, 0x7d1893cecef53ab8, 0x830d9a6664998b4a])))
      (.leaf 0x44a91203f30ea035d09ef)) (.fork (.leaf 0x6604b6f) (.leaf 0x3ce4f2c3ca895c))) (.fork
      (.fork (.leaf 0xefb085c1a9) (.leaf 0x4598cb62e28805)) (.fork (.leaf 0x1ad94a95273)
      (.leaf 0x53114ba3fb0b3b)))) (.fork (.fork (.fork (.fork (.leaf 0x53954df) (.leaf 0x1adf))
      (.leaf 0x13d64f30eb32cd0a08)) (.fork (.leaf 0x1e6f3cecf0f) (.leaf 0x188c3cc4829))) (.fork
      (.fork (.leaf 0x114124348c9) (.leaf 0x45249552324829)) (.fork (.leaf 0x1e776265871) (.leaf
      (words [0xfb20a081c205075d, 0x49c7255493324148, 0xdd0b522974a3627d, 0xc31e8c722e10b7f2,
      0xcbe32c4c903210c7, 0x20efc3828e023308, 0x40c0fec3cc4f103c, 0xfa57e55e64531049,
      0x58795cf173a58395, 0xfa1af26bc1ae66b4, 0xe74f5d3274adc056, 0x20c579add3]))))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e14783)
      (.leaf 0x414903f3ab8df03330cbb2e1425506cc17f)) (.leaf 0x4ae118c3820cdc2ec082f)) (.fork
      (.leaf 0xd732c6cafd) (.leaf 0x1192464115027d09f227c0887))) (.fork (.fork (.leaf 0x724171)
      (.leaf 0x14c652f0fee2e30b822de0b6e2d40b462ce47ba)) (.fork (.leaf 0x20cd464d17d) (.leaf
      (words [0x4723e88c42308824, 0xa7128a89bf25609, 0x1f8c7c2e48b842db, 0x237e0db23314c8c3,
      0x2e3cecf0e3830e0, 0xa112c443904240c1, 0x496d25845c516a45, 0x9a4a5128c4a29282,
      0x12bf4af12a84a952, 0xd057305cb571f531, 0x9662d9885d617445, 0xac96af19c666c199,
      0xa9e547529d4874a1, 0x8321e6c79]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1160457915c4569158) (.leaf 0x6b28c92)) (.leaf 0x17405cd8da523d07c8)) (.fork
      (.leaf 0x20cd383cdf9) (.leaf 0x583512244709f523c48c9))) (.fork (.fork (.leaf 0x1ab11fc47e7)
      (.leaf 0x44e113644d1130)) (.fork (.leaf 0x1bf55d0572b) (.leaf 0xfd13a90b3327d48c8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2eccbb1) (.leaf 0x150f)) (.leaf 0x57c95e82d147c4))
      (.fork (.leaf 0x5cc4c7d) (.leaf 0x49b92643f68eae))) (.fork (.fork (.leaf 0x19b30904205)
      (.leaf 0x6fb8dd1)) (.fork (.leaf 0x1adb4f4d3a1) (.leaf 0x7960dbd)))) (.fork (.fork (.fork
      (.leaf 0x660597f) (.leaf 0x12b64ab0fd9)) (.fork (.leaf 0x7e45049)
      (.leaf 0x160657f0ccc3308cae3240c8631d0c7223c07c4))) (.fork (.fork (.leaf 0x19b9254490b)
      (.leaf 0x12b44620e0420a0826)) (.fork (.leaf 0x1e616b75acb) (.leaf 0x104940fcf1337c081f))))))

/-- A part of `db8_116`. -/
def db8_116_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7f41f9)
      (.leaf 0x1e573814b852dc425608dc22208681ca070018f)) (.leaf 0x125844b0c7c2d407cb)) (.fork
      (.leaf 0x18652954a2d) (.leaf 0x370cd6a))) (.fork (.fork (.leaf 0x1513)
      (.leaf 0x3830e0237e0dee3740dc636f0db208a8220067c18005d816c)) (.fork (.leaf 0x1c1f4645155)
      (.leaf 0x8311f984ac927d49d505233388d3208881f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fbcfed) (.leaf 0xf39)) (.leaf 0x1c146ba0cd52550828)) (.fork (.leaf 0x1ad137b4dc5)
      (.leaf 0x187c61e9878))) (.fork (.fork (.leaf 0x4af4833) (.leaf 0x127c3738dcc2dd8b74)) (.fork
      (.leaf 0x1d4158e5611) (.leaf
      (words [0xbd256c891207c7c2, 0xba72e00a8529f49, 0xc24dfb37d8cbe32d, 0x4579904940d10323,
      0xd4a7521adc66c188, 0x20c27e71])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67)
      (.leaf 0x53113983240909)) (.leaf 0x176058d0f2c3800a7b)) (.fork (.leaf 0xed331ecc35)
      (.leaf 0x125a44b8c7e2d4881c20487c91ee07ae))) (.fork (.fork (.leaf 0x128108641c9)
      (.leaf 0x5c58b51)) (.fork (.leaf 0x1e674abd291) (.leaf 0x414d0353c24dfb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5ccd731) (.leaf 0xeae)) (.leaf 0x7979e543c4cb8a2978932)) (.fork
      (.leaf 0x4f64fe5) (.leaf 0x3c4cdfb333ccbb))) (.fork (.fork (.leaf 0x529c8f1)
      (.leaf 0x14f237a8cbe)) (.fork (.leaf 0x1e57668d997)
      (.leaf 0x6ff99a65d38f3b3abce0e3830df1330895520c8814)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x23208c623108c2) (.leaf 0xdbe28e8a370814181)) (.leaf 0x14be4e4890d)) (.fork
      (.leaf 0x14b32d4cb3f) (.leaf 0x20c266dd88d413904c20a481f))) (.fork (.fork
      (.leaf 0xa85094417f) (.leaf 0x117c45c8f383cb8f103c18efc3bc8e9f27c88c6)) (.fork
      (.leaf 0x17554a95255) (.leaf 0x7064c93293ca3b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a7d29b) (.leaf 0x1980)) (.leaf 0x7999d3a3814a7a2538822)) (.fork
      (.leaf 0x19b73cacee5) (.leaf 0x65fd03f3f6cf133338cbb))) (.fork (.fork (.leaf 0xb9324ec891)
      (.leaf 0x62198846209880)) (.fork (.leaf 0x1ac961cd853) (.leaf 0x1d4a7520959249c887)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x35d0d72) (.leaf 0x1ade6b712a53708b702da89fb))
      (.leaf 0x85020a06c019305d016a)) (.fork (.leaf 0x6b84cd5)
      (.leaf 0x1e7479490323c4ccc532c0b952e30b88))) (.fork (.fork (.leaf 0x9151fa4753)
      (.leaf 0x6bb101b2da8a3e)) (.fork (.leaf 0x188153f54b7)
      (.leaf 0x7975ae56b75192462118645f0fd03a94cce3330b9f29149f826f08c2207075b)))) (.fork (.fork
      (.fork (.leaf 0x6fddbf5) (.leaf 0x1e7679b103f32e8b8e)) (.fork (.leaf 0x150145f511b) (.leaf
      (words [0xec36f8cb128c4905, 0x561741110343c20d, 0x1e587261c18695d0, 0x6665199366219826,
      0xbf1668d99e667199, 0x7961])))) (.fork (.fork (.leaf 0xccb29cc9c9) (.leaf 0x4649188461c9f4))
      (.fork (.leaf 0x1e637025bf5) (.leaf 0x70012a54a451714574df032d8b7e2de8a4a27e88c22240822))))))

/-- A part of `db8_116`. -/
def db8_116_33 : Bank ℕ :=
  .fork db8_116_31 db8_116_32

/-- A part of `db8_116`. -/
def db8_116_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7281c807181c4) (.leaf
      (words [0xfc06ec19505dc16b, 0xc950095822e08b01, 0x330cbb2e14b1b2bf, 0x4414903f3ab8df03,
      0x7e79bf04ab913]))) (.leaf 0x9fa27c09c826f875b)) (.fork (.leaf 0x5784a2d)
      (.leaf 0x116144b4f313c24e0532c0b84))) (.fork (.fork (.leaf 0x1249) (.leaf 0x35a0d5e30a0afc))
      (.fork (.leaf 0x1ad345cd14b) (.leaf
      (words [0x6a28088c41eec7aa, 0xcc23240c8631f0b, 0xcecf083830e02333, 0x2491d03040b8fde3,
      0x4aa4a3128a496125, 0x15ac96af186552c1, 0x70]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3c4cf11) (.leaf 0x41490322e3cb7b)) (.leaf 0x6fc9ac640e8cb524c8806)) (.fork
      (.leaf 0x18913814db5) (.leaf 0x7511050411903c40c4fec3f88caa2df8a52))) (.fork (.fork
      (.leaf 0x4604829) (.leaf 0xcb432a89c6)) (.fork (.leaf 0x1ac9585d5f5)
      (.leaf 0x833e0cc6b55ac9464514b41250353bf0ef53830cce3330b7a293c832))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x28c0a2e28b0a2a) (.leaf
      (words [0xb706c019405f816a, 0x222084020407e81, 0x9024108e0236089, 0x532ecc9328dc8ff2,
      0xf2b3bf0ea237c0db, 0xb59a361e503c3cec, 0x830de6374f5c106b]))) (.leaf 0x172657e8ef23718a3f))
      (.fork (.leaf 0x1bfd2e54b77) (.leaf 0x7519d3c414104640f10353fb0fe23f60cac2e00a54))) (.fork
      (.fork (.leaf 0x114908341bd) (.leaf 0x13e63cd8e0a3378959)) (.fork (.leaf 0x1c174af5283)
      (.leaf 0x14fa4a9424107741c9)))) (.fork (.fork (.fork (.fork (.leaf 0x161a58616165851612)
      (.leaf 0x15e5)) (.leaf 0x6b61ace3bc4b6a28f8912)) (.fork (.leaf 0x117b413cfcd)
      (.leaf 0x1fa14ad52a2414cf3127f081f))) (.fork (.fork (.leaf 0x1273244c8cd)
      (.leaf 0x127c3f6c8d3)) (.fork (.leaf 0x1bed664d989) (.leaf 0x3cc4e0537ec829)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x204480f) (.leaf
      (words [0x8f05fc17505c416a, 0x81be06cc19e06501, 0x900236088820407e, 0xa24208ff23082420,
      0xccc324cc8628d090, 0xb8e0237f8df036d4, 0x45c515d40fcfd03a, 0x8662112a54a7d264,
      0x59a3666199466498, 0x6bb]))) (.leaf 0xfee3f908bb)) (.fork (.leaf 0x11172cecb1d)
      (.leaf 0x79dde6a6bb90323810cb02e10823))) (.fork (.fork (.leaf 0x90107e4177)
      (.leaf 0x662197e3330cc232e0cae323cc7c31c890c)) (.fork (.leaf 0x150d4ad5247)
      (.leaf 0x74c9ade6b7104f37eca7228fc81a)))) (.fork (.fork (.fork (.fork (.leaf 0x491d241)
      (.leaf 0xcce)) (.leaf 0x6fc1be6374ca4824707f0)) (.fork (.leaf 0x12613b74eab)
      (.leaf 0x74b1985412503f324890f))) (.fork (.fork (.leaf 0x20c320a481d)
      (.leaf 0x52c94b052b14aa)) (.fork (.leaf 0x1e635d65745) (.leaf 0x1bf440f8f3037ecdc9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc91) (.leaf 0x40f8f3b3abce052320829))
      (.leaf 0x199261990323c18b81)) (.fork (.leaf 0x65fcc91) (.leaf 0x413c8b8))) (.fork (.fork
      (.leaf 0x1c1f0954219) (.leaf 0x6690ee728d890a)) (.fork (.leaf 0x20c34f853d5)
      (.leaf 0x1e627961d377041ad56b4105240f903c40d4dfb3330cba)))) (.fork (.fork (.fork
      (.leaf 0x1aca6b21ac66b11ac2) (.leaf 0x1af26ba101b2dc0a44)) (.fork (.leaf 0x13b94585111)
      (.leaf 0x7521bf76fb1ac965f973a53693ab3fb0fe23c24ef22e3cb7a2cf8a45))) (.fork (.fork
      (.leaf 0x1e692544933) (.leaf 0x620987828b0900)) (.fork (.leaf 0x20cf6bc5add)
      (.leaf 0x74f1287412503e40f0e0537eccba2e38815))))))

/-- A part of `db8_116`. -/
def db8_116_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8bc22d) (.leaf
      (words [0xfa06c8194062016b, 0x423808d822408601, 0xf307c21d6c254090, 0x2224482f20688141,
      0xc932e38b7e25508c, 0xfcfdb3838df032ec, 0x4645171457504940, 0x96bb529c4a69291,
      0x20c379c5e63703dc]))) (.leaf 0x12904590cb42e20807)) (.fork (.leaf 0x1d1d2974a53)
      (.leaf 0x79c587261c0c82297ca2d))) (.fork (.fork (.leaf 0x19af)
      (.leaf 0x129a45b8dea32f8b9220c082620708151f307c21ee07ae)) (.fork (.leaf 0x1e6145f5169) (.leaf
      (words [0xd2221c8282060814, 0x8950253890c24088, 0xda8a4a28c495c254, 0xc3808dfb3314b8f2,
      0xfe23f6cef53ab8e0, 0x9529a496d0504118, 0x4f793d54e612b54a, 0xe56b79ac96665755,
      0x8335d307065a]))))) (.fork (.fork (.fork (.fork (.leaf 0x414d051) (.leaf 0xb79))
      (.leaf 0xf123c20d5f)) (.fork (.leaf 0x74d4dfb)
      (.leaf 0xb8c2e08b782db8b462cf0b3208001f606c01a6063c16a))) (.fork (.fork (.leaf 0x162920647bf)
      (.leaf 0x67199bc3248a3a)) (.fork (.leaf 0x197f5c9d71f)
      (.leaf 0x79d1e6e66718704610fd13bfcea53724cb12e28b882de8a4f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2dc0b6e2db0b6a) (.leaf
      (words [0x4828d89ee247c8c8, 0x8df03240b7a2dd0a, 0xf28efb3a88e0c380, 0xe4ea13a44e610423,
      0x9ba666599257c13a, 0x1c046f99]))) (.leaf 0x3238c8430d0af3)) (.fork (.leaf 0x118d3374c47)
      (.leaf 0x53513a83be0dcc))) (.fork (.fork (.leaf 0x1763092c1f1) (.leaf 0x197c4048c9324287de))
      (.fork (.leaf 0x16114edd37b) (.leaf 0x1ac16604fec3f88ef23724dbc32ecb7b2cc8a3b)))) (.fork
      (.fork (.fork (.leaf 0x617585b) (.leaf 0x20b88241e3c75c)) (.fork (.leaf 0x1ab3409d01d)
      (.leaf 0x614d2874124f313a90dfb3724ccf))) (.fork (.fork (.leaf 0x171124048f7)
      (.leaf 0x113c3f28e9e)) (.fork (.leaf 0x1c056b65ab1) (.leaf 0x1ac93c24b8f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2414901) (.leaf
      (words [0xc806b01940628180, 0x821808401f707281, 0x93024a08f8234086, 0xe3ab0c83233c8240,
      0xc0f4984fd43becea, 0x1]))) (.leaf 0x54193da3ca8dfe3348955)) (.fork (.leaf 0x17252db4b4f)
      (.leaf 0x1267))) (.fork (.fork (.leaf 0xcab087c193)
      (.leaf 0x13e84f79050411903c40c8fe13f60fce2cc8a06)) (.fork (.leaf 0x188f4acd263)
      (.leaf 0x4e6138e3f88b8c2e08b782d18b31)))) (.fork (.fork (.fork (.fork (.leaf 0x4edd3b5)
      (.leaf 0xf30)) (.leaf 0xcca3300c352bd09c8)) (.fork (.leaf 0x700ceff) (.leaf 0x6ae4dc6)))
      (.fork (.fork (.leaf 0x3cbc953) (.leaf 0x83120c283020be)) (.fork (.leaf 0x1c1f626585d)
      (.leaf 0x49f119045f112c4460fd63a78dff3708cb62dd0a5f25388871ff4753))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37bcded) (.leaf 0x103e32e88c8)) (.leaf 0xefa3bc0e9630d4784)) (.fork
      (.leaf 0x1f9d3374cbf) (.leaf 0x74d5d2c3c18b84))) (.fork (.fork (.leaf 0x31cc7c5)
      (.leaf 0x6ff0f383cb8f103c18eff3bc8eac3a88b76292891e)) (.fork (.leaf 0x1c0f541d4d5)
      (.leaf 0x8339e7479b9e5932d49c9257895c2568887)))) (.fork (.fork (.fork (.leaf 0x7505d3f)
      (.leaf 0x118645c915e4529136448910e)) (.fork (.leaf 0x1739457512b)
      (.leaf 0x6b24eff3bf0ef52e10a31))) (.fork (.fork (.leaf 0x113928c49f5)
      (.leaf 0x3fb8fe43f408d0)) (.fork (.leaf 0x20c57055c0b)
      (.leaf 0x703dc00662d7305ca929a3bf8efc37f8dbe3314c932ddc233086821806a4189))))))

/-- A part of `db8_116`. -/
def db8_116_36 : Bank ℕ :=
  .fork db8_116_34 db8_116_35

/-- A part of `db8_116`. -/
def db8_116_37 : Bank ℕ :=
  .fork db8_116_33 db8_116_36

/-- A part of `db8_116`. -/
def db8_116_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x67c19d)
      (.leaf 0x129f45c514c3314237083c16b)) (.leaf 0x20cf79dde63)) (.fork (.leaf 0x13e52a14a03)
      (.leaf 0x20ce83112b94acd2a84a88f3b37eccc22578833))) (.fork (.fork (.leaf 0x110b)
      (.leaf 0x7e79f8a7951bfc669174c53d129c)) (.fork (.leaf 0x19bf463d141) (.leaf
      (words [0xee207c7df1f307ca, 0x890c242890223e08, 0x808dfb3738cce330, 0x65d5174b5cb50523,
      0xd377045c096ff59a, 0x1e6c7959]))))) (.fork (.fork (.fork (.fork (.leaf 0x3bf4ef9)
      (.leaf 0xcb12e3c829)) (.leaf 0x662197e323c90c)) (.fork (.leaf 0x16353804d9d)
      (.leaf 0x3f28dce2decb6a))) (.fork (.fork (.leaf 0x448c7c5) (.leaf 0x3c48f08)) (.fork
      (.leaf 0x188f58dd5e9) (.leaf 0x4ae12a545f917c4574fdb332c9fa27e095a253c9472308888))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27fc9fb) (.leaf 0x28dca3107e81f807d81b206a018f05f816c))
      (.leaf 0x52c94a83fb8a0f)) (.fork (.leaf 0x1ac12e14b71)
      (.leaf 0x9f827b89c626f081c20487b81eb875d))) (.fork (.fork (.leaf 0x102508541b1)
      (.leaf 0x4e20903)) (.fork (.leaf 0x1bf54a55283) (.leaf 0x45e8df63328b9e20648121f307c2))))
      (.fork (.fork (.fork (.fork (.leaf 0x545d515) (.leaf 0xb52)) (.leaf 0x188061d8edb28a88fe))
      (.fork (.leaf 0x831cf37) (.leaf 0x40f903c3834b8c))) (.fork (.fork (.leaf 0x48ec8d3)
      (.leaf 0x127c3f58fd423388cc)) (.fork (.leaf 0x1abf665597f) (.leaf 0x37ecdc928c075d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7c9) (.leaf
      (words [0x8a062017e05c416a, 0x1be06cc19e06501, 0x8881fc07e81f6070, 0x2090023608c82240,
      0xc862cc8822094024, 0xc0db036b8ccc324c, 0x3f88fd63a80e9e37, 0x5d414103c40c8fec,
      0x12a54a7d26445c51, 0x19946649886621]))) (.leaf 0x1ed07aa1e08753)) (.fork (.leaf 0x3bd4b6f)
      (.leaf 0x6ac50252474915))) (.fork (.fork (.leaf 0x81f090c171)
      (.leaf 0x199261990323c18b7f2de0b6e2d40b462cf0b32)) (.fork (.leaf 0x14ab4965247)
      (.leaf 0x40fcf313c4ce0236d4ccc3308c9328c0905)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45f517b) (.leaf 0x199f)) (.leaf 0x199c6648dbb28e090c)) (.fork (.leaf 0x11533becea1)
      (.leaf 0x5cc16043bf0dd02938a4c))) (.fork (.fork (.leaf 0x1d1d20147fb)
      (.leaf 0x4a0928049f127a)) (.fork (.leaf 0x1c195da572d) (.leaf 0xcc32dd895c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31ecc79) (.leaf 0x1165457512c23ec8c91f287c8))
      (.leaf 0x65e984e4068eee2dc47e6)) (.fork (.leaf 0x6174c89) (.leaf 0xa7d27249bf))) (.fork
      (.fork (.leaf 0x1adb08fc20d) (.leaf 0x45b0ea3)) (.fork (.leaf 0x1d3d4f753b5)
      (.leaf 0x795dd48668d73758350493ceccc42570815)))) (.fork (.fork (.fork (.leaf 0x669d9a5)
      (.leaf 0x17685d78fff31e0b4c)) (.fork (.leaf 0x12914595101) (.leaf 0xdd3333ccc52de0a4c)))
      (.fork (.fork (.leaf 0x1bfb24ec91d) (.leaf 0x2928a40222075c)) (.fork (.leaf 0x1f956b95ad1)
      (.leaf 0x23dc8b8))))))

/-- A part of `db8_116`. -/
def db8_116_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8682180858214)
      (.leaf 0x105240fceae37c0ccc32ecb85062416b)) (.leaf 0x12784530dc82dc07e9)) (.fork
      (.leaf 0x19ab29c4a3b) (.leaf 0x1e70703927c45850353808dff35a8cbb2e3c826))) (.fork (.fork
      (.leaf 0x1757) (.leaf 0x9f827b89c626f0830209881c20487b81eb875d)) (.fork (.leaf 0x1d394615161)
      (.leaf 0x1d2d6b25ac1664d0353c4ccc22e0881f)))) (.fork (.fork (.fork (.fork (.leaf 0x40ed039)
      (.leaf 0x3cec828)) (.leaf 0x8a8220068c18005d816c)) (.fork (.leaf 0x1c0537d4dcd)
      (.leaf 0x13ea4f81050411903c40c8fe12cd0a08))) (.fork (.fork (.leaf 0x13eb20cc7b1)
      (.leaf 0x49e114c3720b70)) (.fork (.leaf 0x20c158d562b)
      (.leaf 0x457105240d4eff3748cbb2de881c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b2f) (.leaf 0x6fd10533c20ef43a90df1333cb82257081e))
      (.leaf 0x8181fc06d81ac062c170)) (.fork (.leaf 0x414cccd) (.leaf 0x543cfec))) (.fork (.fork
      (.leaf 0x150309041dd) (.leaf 0x6258f362ec482e)) (.fork (.leaf 0x1fa14afd29f)
      (.leaf 0x1e63414cf123c40f09)))) (.fork (.fork (.fork (.leaf 0x5d65755) (.leaf 0x20c67e68f39))
      (.fork (.leaf 0x15d93ff4ff3) (.leaf 0x18794ad52874124fdb3cc4eae37ecccf3314833))) (.fork
      (.fork (.leaf 0x543c95b) (.leaf 0x7e7dc1946491904124fd12308815)) (.fork (.leaf 0x1e77671d99f)
      (.leaf 0x414cef53724ccf32ec815)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23bc8eb) (.leaf
      (words [0xc006f81b1065417f, 0xcc9330c8b7e087c1, 0xf40ea037c0dbe32e, 0xd44d103f40c8fe23,
      0x9a3664939845c515, 0x1d4466e9]))) (.leaf 0x14ea4ef8f0e32d8931)) (.fork (.leaf 0x57c4b49)
      (.leaf 0x6614efe374cc8e3230b7b))) (.fork (.fork (.leaf 0xb9308cc189)
      (.leaf 0x1e5c7948f383cb8f0d3c18efc3bc8eac3a88b882970930)) (.fork (.leaf 0x185349e5263)
      (.leaf 0x9f827b89c626f081c204875b)))) (.fork (.fork (.fork (.fork (.leaf 0x4afd2bd)
      (.leaf 0xe0b)) (.leaf 0x908238069c18e061017a)) (.fork (.leaf 0x1aed3cd4eef)
      (.leaf 0x197f40f8f133314cbb))) (.fork (.fork (.leaf 0x324490f) (.leaf 0x6fb1bea6fa1be6))
      (.fork (.leaf 0x1ae7623d855) (.leaf 0x1e574610dfb3724b892974927221c81f))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36fcdbd) (.leaf
      (words [0x3320707ce1f307be, 0x8b3227d495e234c8, 0xf68f083a90cc432e, 0x2464117d45c503e3,
      0xd3d6fdd2a54a4519, 0x1]))) (.leaf 0xa4e29109c9)) (.fork (.leaf 0x1d1f32dccad)
      (.leaf 0x20688101d70752))) (.fork (.fork (.leaf 0xa3f1f9c75b)
      (.leaf 0x4638e0a3378bb220bc82620708121f307c21ee07ae)) (.fork (.leaf 0x1ad153d54cd)
      (.leaf 0x7975052412503c40d4cce32e8a73271c8c2221c814)))) (.fork (.fork (.fork
      (.leaf 0x7075c19) (.leaf 0x20c682f1051)) (.fork (.leaf 0x162b45f511d)
      (.leaf 0x7021bfe3bf8efc2de0a4c))) (.fork (.fork (.leaf 0x3bfca4d) (.leaf
      (words [0xc825548c220a0826, 0x8cb032b4b8f2dfc9, 0xc8fd63f50fce32d, 0x174f9193462112d4,
      0x7515d4]))) (.fork (.leaf 0x1e71705dbf7)
      (.leaf 0x1994664915d44d0ea03a7821f08041c006f81b3))))))

/-- A part of `db8_116`. -/
def db8_116_40 : Bank ℕ :=
  .fork db8_116_38 db8_116_39

/-- A part of `db8_116`. -/
def db8_116_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x77c1db)
      (.leaf 0x105240fceae37c0ccc32ecb85086419505dc16b)) (.leaf 0x48e910e2cc87ad)) (.fork
      (.leaf 0x5c5ca3b) (.leaf 0x118844b4fdb3f2cf3b3830826))) (.fork (.fork (.leaf 0x139f)
      (.leaf 0x3cc0e042550828)) (.fork (.leaf 0x1ae5460514d) (.leaf 0x1f98798dd373cb8e02255081f))))
      (.fork (.fork (.fork (.fork (.leaf 0x3f44fcb) (.leaf 0x1033))
      (.leaf 0x6ff1ad04110cc524f0810)) (.fork (.leaf 0x19a337acdb9)
      (.leaf 0x13e84f79050411903c40c8fdf2cc8a06))) (.fork (.fork (.leaf 0x4a3c805)
      (.leaf 0x185e6170c852410902)) (.fork (.leaf 0x1bed583d605)
      (.leaf 0x40d0f3a3810dc832ecb84))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a3f)
      (.leaf 0x3c20f043830e023718784)) (.leaf 0x1742585903a3c38a5d)) (.fork (.leaf 0x1f9f2eccb95)
      (.leaf 0x113844d9134))) (.fork (.fork (.leaf 0x123d074c1c9) (.leaf 0x585903a3c38a5f)) (.fork
      (.leaf 0x1d3f4acd28d) (.leaf 0x4aad17d414cfda3cecccc27f88d3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58fd63d) (.leaf 0x49a0913)) (.leaf 0x74d1d2a3c0cb82)) (.fork (.leaf 0x129140e4fd5)
      (.leaf 0x4f4c903))) (.fork (.fork (.leaf 0x4e148fb)
      (.leaf 0x83352bc4aa4fda3f54e0f333cc5227fc8d3)) (.fork (.leaf 0x1c0966c598b)
      (.leaf 0x37ecdc9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4823)
      (.leaf 0x22e08901c406e819f0648188061017a)) (.leaf 0x52a137c31d08ed)) (.fork
      (.leaf 0x137d2d24b35) (.leaf 0x3ab8ea4))) (.fork (.fork (.leaf 0x9ef06ec17f)
      (.leaf 0x19986638e0c3808df837b8dd03718dbb36c8a3424207dc)) (.fork (.leaf 0x172749cd253)
      (.leaf 0x10493f44f3b3a94e0520c8814)))) (.fork (.fork (.fork (.fork (.leaf 0x49e5273)
      (.leaf 0xdc8)) (.leaf 0x7989d3637d481e)) (.fork (.leaf 0x12b93cd4ea9)
      (.leaf 0x1d374a0917445a8fda3ce0f2e3c40efc3bc8ea229149f4))) (.fork (.fork (.leaf 0xa712514887)
      (.leaf 0x58e163658d1630)) (.fork (.leaf 0x20c95da5755)
      (.leaf 0x7e29e546ff19a44a71042382cdf632f8bb3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3314cbf) (.leaf 0x79c5d487071c186fd9aef6bb17305908efc3748cb12dd8b742930a4520b07be))
      (.leaf 0x19b262190522e7481e)) (.fork (.leaf 0x19b3333cc93)
      (.leaf 0x1e6b7981d2c6fd1bf06fb9ac83cc4f103bfca5e))) (.fork (.fork (.leaf 0x1f9f094c235)
      (.leaf 0x1f9e3cecbb22a1895a)) (.fork (.leaf 0x171f531d4b3) (.leaf
      (words [0x6a2cf0b3223c0824, 0xc903218c742e28b, 0xbf0eac3a88dc6333, 0x940f903c40d4f133,
      0x72658195f0579904, 0x75e546bc9af06bb1, 0x79]))))) (.fork (.fork (.fork (.leaf 0x6b9dae5)
      (.leaf 0x1d4a750103132c0b84)) (.fork (.leaf 0x14bf450511b)
      (.leaf 0x7989d2a6b2587961515e65780f063bf0ef537e0ccc3310c882dc4a4528a8812))) (.fork (.fork
      (.leaf 0xb93299c9bd) (.leaf 0x12603f58eaa)) (.fork (.leaf 0x1d397045bed)
      (.leaf 0x833d0493cec833))))))

/-- A part of `db8_116`. -/
def db8_116_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x934247)
      (.leaf 0x8331e747525c1c54512bf4644eae37ec9ff234881f095422e08b0205079816a))
      (.leaf 0x12aa45f8dfa333881b)) (.fork (.leaf 0xc2b2bfcaf5)
      (.leaf 0x8309e6a752dd4874fdd346fb5bea6b957625ce91903cb0f2a3830b71291482f))) (.fork (.fork
      (.leaf 0x1d3b) (.leaf 0x150a4f78f2e380894f243090223e08ee23408c6)) (.fork
      (.leaf 0x1f954615171) (.leaf
      (words [0xc2208881a20607c2, 0xa3a255095225388, 0x314c932e3ca70291, 0xc3808dfb36f8db23,
      0x463fb0fe23bd4e0, 0x69294496d1714149, 0x6b2575557992a54a, 0x83220be74c9d30]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x44e5137) (.leaf 0x6b291933bbcdce324890b))
      (.leaf 0x12904a18d7d27e08cc)) (.fork (.leaf 0x79bce09) (.leaf 0x795904940fcdf02e08814)))
      (.fork (.fork (.leaf 0x176920b47c9) (.leaf 0x28e8a30)) (.fork (.leaf 0x19c15da5719)
      (.leaf 0x1d3c3a94dfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e14b7f)
      (.leaf 0x40fce0437c0cbb)) (.leaf 0x126e4990fda3ab8b25)) (.fork (.leaf 0x57d4c75)
      (.leaf 0x198a65f98523248b6d))) (.fork (.fork (.leaf 0x188308fc1f9) (.leaf 0x4590d7527b88c2))
      (.fork (.leaf 0x18714f05391) (.leaf 0x406c8b91e34753)))) (.fork (.fork (.fork
      (.leaf 0x621d883) (.leaf 0xf3a3cc0e97)) (.fork (.leaf 0x1e53410d039) (.leaf 0x23ac8ba)))
      (.fork (.fork (.leaf 0x186524a4901) (.leaf 0xb272bfcaf5)) (.fork (.leaf 0x1d3f6b9dabf)
      (.leaf 0xf133bfcdd232ecb82)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931)
      (.leaf
      (words [0x507281c8065416a, 0x890f1f0823708882, 0x24cc902dc4a4428e, 0x13bd4e0537c0ccc3,
      0x1abf662d19]))) (.leaf 0x23d08ea22e0887)) (.fork (.leaf 0x6134b6d)
      (.leaf 0x66f18903cc0828))) (.fork (.fork (.leaf 0xdc3082c19d) (.leaf 0x44207af)) (.fork
      (.leaf 0x19a34a6d269) (.leaf 0x174058510383c30a5f2930a422840a0627f09f2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14b252c14ae52b14aa) (.leaf 0x951)) (.leaf 0x117c45c8ea127c88c6))
      (.fork (.leaf 0x1d453cd4f03) (.leaf 0x45a91603bfceaa3aa0dd22de8a4f2330890))) (.fork (.fork
      (.leaf 0x103924c48b9) (.leaf 0x123c4440b34209881c20487cc1f087ab)) (.fork
      (.leaf 0x1d416245869) (.leaf 0x1be86b059946154f0832c4b842de0b462cf092824147fc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x383ce09) (.leaf 0x40f8cba2e3c8ce))
      (.leaf 0x13ae4e90fe4316c7b0)) (.fork (.leaf 0xff3366cd69) (.leaf 0x2dfca5f224c889))) (.fork
      (.fork (.leaf 0xeb31eac783) (.leaf 0x83320c241110423a5cccc)) (.fork (.leaf 0x1e5d53f54e9)
      (.leaf 0x1e5d414904940f103532e8814)))) (.fork (.fork (.fork (.leaf 0x798de5d)
      (.leaf 0x1f9674f9ae662396364f79186)) (.fork (.leaf 0x18514525135) (.leaf
      (words [0x4127f081f1ec0753, 0xcb6a2cd0b322bf4a, 0x13903e3bd4e0c37e, 0x95c994d0529d29f4,
      0x798dd3774d1ac])))) (.fork (.fork (.leaf 0x1247284c9ff) (.leaf 0x6bb1ac86b18b8f2dc4a5d))
      (.fork (.leaf 0x1fa1752dd2b) (.leaf 0x1c0f3bf8efc2088247085c1f606c01a9062416a))))))

/-- A part of `db8_116`. -/
def db8_116_43 : Bank ℕ :=
  .fork db8_116_41 db8_116_42

/-- A part of `db8_116`. -/
def db8_116_44 : Bank ℕ :=
  .fork db8_116_40 db8_116_43

/-- A part of `db8_116`. -/
def db8_116_45 : Bank ℕ :=
  .fork db8_116_37 db8_116_44

/-- A part of `db8_116`. -/
def db8_116_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x18e0628188)
      (.leaf 0x1f94412503f3f88f3b3808df02e5089120bc811)) (.leaf 0x20cd79dde5b)) (.fork
      (.leaf 0x13a12904a05) (.leaf 0x1fa3795dd4b37b8833))) (.fork (.fork (.leaf 0x83160bf)
      (.leaf 0x6bb9ada6b19ab265f17245331274)) (.fork (.leaf 0x1999459513d) (.leaf 0x116d2050812))))
      (.fork (.fork (.fork (.fork (.leaf 0x3bc4eef) (.leaf 0x3ceccb12e3cb7a20a481f))
      (.leaf 0x61718523214902)) (.fork (.leaf 0x13ab373cd89) (.leaf 0x2e28b8026f8892))) (.fork
      (.fork (.leaf 0x102f1fec78d) (.leaf 0x3c20f043830e023740dc6357c784)) (.fork
      (.leaf 0x186558355e5) (.leaf 0x7e650493cec815))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27cc9ef) (.leaf
      (words [0x95063c17e05b016a, 0x81b206c41ad06a01, 0x90822207dc1c006f, 0xf243c8ff095824c0,
      0xc902dc4a4f28dc9f, 0xd4eae37c0ccc324c, 0x40d10323f40f3b3b, 0x5d54512bf4575134,
      0x1aed6b2dac8662d8, 0x6bc]))) (.leaf 0x125a4940fda3ab89ff)) (.fork (.leaf 0x665cb8f)
      (.leaf 0x101b1fcc753))) (.fork (.fork (.leaf 0xf3b095c1ad) (.leaf 0x12ae37f8cd22e98825))
      (.fork (.leaf 0x1af14af5279) (.leaf 0x118e3828cde2ec882f20708121f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53e54f3) (.leaf 0xb49)) (.leaf 0x16285878ec72d088ea)) (.fork
      (.leaf 0x7e44f31) (.leaf 0x1d4674f103440c8cac2e00a54))) (.fork (.fork (.leaf 0x117b251c8c5)
      (.leaf 0x49f0fd43bbcea930cc8cc)) (.fork (.leaf 0x1f99624587d)
      (.leaf 0x8339f9679b9e57414cdfb2570952)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1eec7b5) (.leaf 0x188662112a5497cfd63338ccc324cc86090824007e4193))
      (.leaf 0x1dc0748175)) (.fork (.leaf 0xdc52db4aff) (.leaf 0x1bf124c4805))) (.fork (.fork
      (.leaf 0x7e9083416d) (.leaf 0x5c717122e30b822de0b6e2d3cb3c2cc87cc)) (.fork
      (.leaf 0x13c14a5d23b) (.leaf 0x175f40fcf313c4ce00)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45ad167) (.leaf 0x126832488c3)) (.leaf 0x186a6180db3)) (.fork (.leaf 0x10093b74e97)
      (.leaf 0x8f423a88b8))) (.fork (.fork (.leaf 0x1be91ff47f3) (.leaf 0x46211864611180)) (.fork
      (.leaf 0x1bfb5d2d72d) (.leaf
      (words [0xcc2090814204875c, 0xaff28d8a0c23f88, 0x240b762d0cb3e2cf, 0xa45a104937d0cbb3,
      0x8795d114ee4aa116, 0x459b066b599c6665, 0x79d1e637981c086b, 0x8331f94])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3170c5a) (.leaf 0x103e3f44f3b3abce0532e88c8))
      (.leaf 0x5c797142d4c7ce)) (.fork (.leaf 0x175b333cc7f) (.leaf 0x491923c3ab88d0))) (.fork
      (.fork (.leaf 0x19c50954207) (.leaf 0x1d3237eca72251881a)) (.fork (.leaf 0x1c114f753ab)
      (.leaf 0x74d5738589160c5299052412503c40c8fec3f88f103a88dfa333cb8522e081f)))) (.fork (.fork
      (.fork (.leaf 0x6655993) (.leaf 0x15145428feb2cf0a10)) (.fork (.leaf 0x831d04d)
      (.leaf 0x3bc8b79))) (.fork (.fork (.leaf 0x1ac724cc915) (.leaf 0x11523738b76)) (.fork
      (.leaf 0x1e6f6bb5ac9) (.leaf 0x1af06b45ac865f972653a50483bf8e0c3808df03708db228f880e))))))

/-- A part of `db8_116`. -/
def db8_116_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x81c205) (.leaf
      (words [0x36085c1fa05dc16b, 0xc81a205075b08e02, 0x550904240889120b, 0xb2e38a4a2910a312,
      0x3f3838e0237c0cb, 0xb987261c129c4125, 0x7e51e7174f5c0f6b]))) (.leaf 0x126a44f8dba32387dd))
      (.fork (.leaf 0x19812914a3b) (.leaf 0x7521273458512d3f50dc235a8cb02e10b71))) (.fork (.fork
      (.leaf 0x1633) (.leaf 0x256093022e089021a08401ca07001a9)) (.fork (.leaf 0x1d3545f515f)
      (.leaf 0x1f9866910493f68ef53808a4f27fc8c9208881f2070812)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4099024) (.leaf 0x66652a545f51654508dba36e0931242c8c8))
      (.leaf 0x8a8220067418005d816c)) (.fork (.leaf 0x1aef382cdc5)
      (.leaf 0x49692503f68eae2930a4228b8a1028189ff))) (.fork (.fork (.leaf 0x13bf201c7ad)
      (.leaf 0xdd332c4cac32a8b8f2e0cb7b)) (.fork (.leaf 0x1e755905619)
      (.leaf 0x3f88f10383cdd336d4cb12e14a45))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bf8afc) (.leaf 0x79d1e6a40f903c)) (.leaf 0x176e5908f3a3838a87)) (.fork
      (.leaf 0x40f4cb9) (.leaf 0x20708121f307c21ee07ae07181bc06781940628171))) (.fork (.fork
      (.leaf 0x12a508f41c5) (.leaf 0x198e40b8f022e147fa)) (.fork (.leaf 0x1e754afd295)
      (.leaf 0x4a79053207c815)))) (.fork (.fork (.fork (.fork (.leaf 0x5d15741) (.leaf 0x0))
      (.leaf 0x8301f943cc4ba829f0950)) (.fork (.leaf 0x14f54114feb)
      (.leaf 0x61e52874594eaf37ecccf))) (.fork (.fork (.leaf 0x52fc90b)
      (.leaf 0x62552b93cdce0e3830c332eccaf5)) (.fork (.leaf 0x1e6166c599d)
      (.leaf 0x7e8d17e3cecea43a88e0e27d08c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x233c8cd) (.leaf 0x19a361e4f3437c0b3c2cc882f095825408e023608041fc07e81b206a018f))
      (.leaf 0x14d64ea8efa373891f)) (.fork (.leaf 0x14d12dc4b3f) (.leaf 0x13aa3be8dce))) (.fork
      (.fork (.leaf 0xb3b076c18b) (.leaf 0x162e5890f383cb8f103c18efc3bc8ec93ab0ea22d208f0)) (.fork
      (.leaf 0x17694ae5255) (.leaf 0x6b21ac13724cb632d0b71)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ac52af) (.leaf 0xdaf)) (.leaf 0x1e767528e0b2578832)) (.fork (.leaf 0x6b34eef)
      (.leaf 0x6fb198b65fd03e3c4ccbb))) (.fork (.fork (.leaf 0x31cc8f1) (.leaf 0x66c99b066b19aa))
      (.fork (.leaf 0x1ad561f5855) (.leaf 0x1ae966eccc232b8c7c31c8b7b28d8955))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36ccdaf) (.leaf 0x1ade6b712a54574dc232a8b702da88ce))
      (.leaf 0x85020a06c019905d016a)) (.fork (.leaf 0x6ffccc5) (.leaf 0x6b759ac66a997f))) (.fork
      (.fork (.leaf 0x93d2044753) (.leaf 0x1e6840eccb62e28a5e)) (.fork (.leaf 0x19a353cd4c1)
      (.leaf 0x13c14a5d10e2e3ca02)))) (.fork (.fork (.fork (.leaf 0x702dc09)
      (.leaf 0x7e79f944124cc02e50a68)) (.fork (.leaf 0x15f14505123)
      (.leaf 0x66b50533f44ea53a7881f))) (.fork (.fork (.leaf 0x3744a4f) (.leaf
      (words [0x8f27208c220a0826, 0xfce32c0cad2ec0b, 0x4b50323f88fd63f5, 0x5750519346211674,
      0x79add4]))) (.fork (.leaf 0x1e6b704dbf7) (.leaf
      (words [0xb0065019205fc16a, 0x81fb07201c006f81, 0x89021a0860210081, 0x2090023808d822e0,
      0x2560950253093024, 0xc59a345c4b8e2308, 0x79])))))))

/-- A part of `db8_116`. -/
def db8_116_48 : Bank ℕ :=
  .fork db8_116_46 db8_116_47

/-- A part of `db8_116`. -/
def db8_116_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x74c1d1) (.leaf
      (words [0x92063c18805d816b, 0xc1c906f81b206a01, 0xd6c22208381fa07d, 0x2233c89120bc81a1,
      0xcbb28b0a2a241090, 0xfcfe23808df036c0, 0x4a4526445c504940, 0x7261c12b24ab929f,
      0x1f946fc1ac66b118]))) (.leaf 0x3f50fca35a078d)) (.fork (.leaf 0x5814a4f)
      (.leaf 0xa5f222475d))) (.fork (.fork (.leaf 0x1299) (.leaf 0x10103b90db83230a3424207dc))
      (.fork (.leaf 0x1add45fd14b) (.leaf 0x1f986b24efc3bd4df12e10a31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ce8f383cd8f34) (.leaf 0x2e3c829)) (.leaf 0x6fd9aca40f8cbb)) (.fork
      (.leaf 0x198b374cdbf) (.leaf 0x4e093783f80eb43620a4c2908a2e2840a0927f09f2))) (.fork (.fork
      (.leaf 0x494c7cb) (.leaf 0xc8c3208c32)) (.fork (.leaf 0x1add58ad5f5)
      (.leaf 0x74b11723c4cea437b8cb127c8814))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28dca35) (.leaf 0x1c1261716043cb4df02dd8a4a)) (.leaf 0x172a57f8a4d)) (.fork
      (.leaf 0x1e552e54b8b) (.leaf 0x4fa13de414104640f10323f84fd82cc8a06))) (.fork (.fork
      (.leaf 0x117908f41bb) (.leaf 0x15ee4048ee636e8a35)) (.fork (.leaf 0x1d354a8d287)
      (.leaf 0x491123a3ab08d2)))) (.fork (.fork (.fork (.fork (.leaf 0x5895621) (.leaf 0x111d))
      (.leaf 0x7011bfa3becb74292091c)) (.fork (.leaf 0x123b3f8cfdb)
      (.leaf 0x20ce7e858834a1d03c3ce8f383cc4e0537c481c))) (.fork (.fork (.leaf 0x12b125448cf)
      (.leaf 0x8335f9d4aa4f37383c9c8234c833)) (.fork (.leaf 0x1bf7667d98b) (.leaf
      (words [0x424088282050812, 0x8b3c2914a3125549, 0xd4fec3cc4dee330, 0x5614d4bb46250504,
      0x8315d2b6b4586]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2074819) (.leaf
      (words [0xa6065018805f816a, 0x81f706f81b306b41, 0x908240088820407e, 0x423fc89120bc24c0,
      0xccc32ecc93320ca3, 0xc505240fcea537c0, 0x70019a466492a545, 0x1f94])))
      (.leaf 0x491923c3ab88cd)) (.fork (.leaf 0x12552d34b25)
      (.leaf 0x116140c8f313abce043724cb02e10a45257c82d))) (.fork (.fork (.leaf 0x94508f4175)
      (.leaf 0x1c0a6b790523324cb832b8c903218c7c31c881e)) (.fork (.leaf 0x16294a9524b)
      (.leaf 0x58f963431c0b44)))) (.fork (.fork (.fork (.fork (.leaf 0x498d25f) (.leaf 0xc73))
      (.leaf 0x7959d2a37b4812)) (.fork (.leaf 0x12913c34ea9)
      (.leaf 0x61e517c45c916c4124fd52dd89f2))) (.fork (.fork (.leaf 0xa412454889)
      (.leaf 0x543150a5421506)) (.fork (.leaf 0x1f955d8574d)
      (.leaf 0x1c0e702105240fcf303c18efc3a94dfb3308cbb32d8b8e2dc0832))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x32e8cb832d8cb4) (.leaf 0x129645f917440f8f133a90cc532e88c8))
      (.leaf 0x19a261d90422e4c80e)) (.fork (.leaf 0x199d32ecc91)
      (.leaf 0x1c056bb495b251c931201c75d))) (.fork (.fork (.leaf 0x1e5708e422d) (.leaf 0x7490f07))
      (.fork (.leaf 0x15f3531d4a9) (.leaf 0x374ccb12e14b7b)))) (.fork (.fork (.fork
      (.leaf 0x6b55ad3) (.leaf 0x1c1a70410272dd8a4a)) (.fork (.leaf 0x13df462510f)
      (.leaf 0x53814bc3fb8b8c2e08b782cf8b3c28eca13))) (.fork (.fork (.leaf 0xb2727ec9bf)
      (.leaf 0x66b18804130818)) (.fork (.leaf 0x1d377025beb) (.leaf 0x40fcdf032ecb7b))))))

/-- A part of `db8_116`. -/
def db8_116_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90423d) (.leaf
      (words [0x9d065018a060416b, 0x222081020207e41, 0x33c75b08e0236089, 0xa24c890824109022,
      0x3a37acdbb32eca2, 0x9529f4a4526445c5, 0x6b1999d61c98704a]))) (.leaf 0x12a045d0df03310811))
      (.fork (.leaf 0x1e6929f4a5f) (.leaf 0x545950c414104640f10323fb8fec3f60fce2cf8a12))) (.fork
      (.fork (.leaf 0x1be5) (.leaf 0x1050411903c40c8fd83f3895825388bb2240886)) (.fork
      (.leaf 0x1e6f4645165)
      (.leaf 0x54513e84f79398414104640c8fec3f6ceae2e3cb782cf0b322cbca312840955)))) (.fork (.fork
      (.fork (.fork (.leaf 0x11244489120447911c) (.leaf 0xef3)) (.leaf 0x103a40c0d6b22e878e))
      (.fork (.leaf 0x795cdf1) (.leaf 0x4af91923838832))) (.fork (.fork (.leaf 0x17391ff47cb)
      (.leaf 0x175e3ca8dfe)) (.fork (.leaf 0x19995d05719) (.leaf
      (words [0x7727f89292348891, 0x8eae37ecdd22e10b, 0xcb8f123c18efc3bc, 0xe6fd528d4598f383,
      0x74b1bf])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2de4b75)
      (.leaf 0x19a34a7526937c0db9)) (.leaf 0x113c44c8fca3a78b1b)) (.fork (.leaf 0x129d3304c53)
      (.leaf 0x185c3bfcdd32dd8a4f))) (.fork (.fork (.leaf 0x1869088c1fb)
      (.leaf 0x1ada4138cc9251881a)) (.fork (.leaf 0x176d4fa5385)
      (.leaf 0x6fad8655cdd7325ca160c4e1928c4a2911a3c10eaa32acc7e2d4c8fa)))) (.fork (.fork (.fork
      (.leaf 0x187c61e987861d9874) (.leaf 0xe0e3810d69)) (.fork (.leaf 0x1d2b411d035)
      (.leaf 0x20ce4a852884124f3a3ce0f313bfce0c370881f))) (.fork (.fork (.leaf 0x173924a48f7)
      (.leaf 0x20cd4aa4d742bcc833)) (.fork (.leaf 0x1d2d6b55ac1)
      (.leaf 0x1f98414d0353c4ce0f32c4b84)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x243c90d) (.leaf
      (words [0x9e065018a05fc16a, 0x820407dc1b206a41, 0x8d82240888210081, 0x120bc82420502540,
      0xc8328dc95f233c89, 0x6cefb3ab8df032ec, 0x45c504940fcfe23f, 0xa366519924a45261,
      0xdd3d703dc096bb99, 0x830df94798]))) (.leaf 0x1f0079817f)) (.fork (.leaf 0x17452e3cb51)
      (.leaf 0x1890623918544e11363224c49))) (.fork (.fork (.leaf 0xcdf094c195)
      (.leaf 0x1d4674f1050411903c40d4fec3f88fd83f38cac2e00a54)) (.fork (.leaf 0x19894a0526d)
      (.leaf 0x125444a0da431e0b4c20708121f2c7c2)))) (.fork (.fork (.fork (.fork (.leaf 0x4f553d1)
      (.leaf 0x1035)) (.leaf 0x41310423a548b8)) (.fork (.leaf 0x74b4f07)
      (.leaf 0x18794e413882cd4a09))) (.fork (.fork (.leaf 0x100723fc8b9)
      (.leaf 0x82620708121f307c21ee07ae07181bc06781940628171)) (.fork (.leaf 0x1d2b61f5867)
      (.leaf 0x795cdfb3724a10207c7fd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3810e023800dfe) (.leaf 0x103e374ccba2e3c8ce)) (.leaf 0x127c49c8fd431448cc)) (.fork
      (.leaf 0xebf364cd61) (.leaf 0x40ccf08))) (.fork (.fork (.leaf 0x37e481d) (.leaf 0x37e8df0))
      (.fork (.leaf 0x1d3754054e3) (.leaf
      (words [0xc8256c9552240814, 0x8ef43810cc52dec9, 0x12503c40d4f313c1, 0xd6fd5add6b450524,
      0x20c579ade5]))))) (.fork (.fork (.fork (.leaf 0x1e587959e547949e50)
      (.leaf 0x1c126ff9bea61716044eb1154)) (.fork (.leaf 0x175f460512d) (.leaf
      (words [0xf5209081c20547c2, 0x8b482920a31257c8, 0x320c7c2e10b6c2da, 0xc3808dea36f8ccc3,
      0xefe3bf0ef23838e0, 0xb104340b8f303c4c, 0x5cb5728588160d44, 0xc966b599961e5865,
      0x1c126fc1af06b45a, 0x3220c67e8df98752, 0x8])))) (.fork (.fork (.leaf 0x1155293c9f3)
      (.leaf 0x4a092783f688d2)) (.fork (.leaf 0x1e6974f5d1f) (.leaf
      (words [0xcc1d6c1fb06c816b, 0x8c9224482920507, 0x7c0cbb324cb85255, 0xf3f58efc3a94e0e3,
      0x29145c515d412503, 0xde71703d2a54a7d, 0x83])))))))

/-- A part of `db8_116`. -/
def db8_116_51 : Bank ℕ :=
  .fork db8_116_49 db8_116_50

/-- A part of `db8_116`. -/
def db8_116_52 : Bank ℕ :=
  .fork db8_116_48 db8_116_51

/-- A part of `db8_116`. -/
def db8_116_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6dc1b3) (.leaf
      (words [0xb3065418805f816b, 0x482f20507cc07e81, 0x56895825508cf224, 0x32ecc932e14a342,
      0x4940fcefc3a94df, 0x9129f4a0926445c5, 0x833e0c3703daed66]))) (.leaf 0x7181bc06781940628171))
      (.fork (.leaf 0x14cb28fca0d) (.leaf 0x1d4a750103232c0b84))) (.fork (.fork (.leaf 0x115b)
      (.leaf 0x1e387841d70752)) (.fork (.leaf 0x1ac1457d14b)
      (.leaf 0x1d2d6b2599961e57545d2d03e3bd4ea536f8c932e3cb712910a3a28c490f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3c1cf05) (.leaf 0x1bf5)) (.leaf 0x6fb1ac040d0cab)) (.fork
      (.leaf 0x6184daf) (.leaf 0xa39))) (.fork (.fork (.leaf 0x45647fd)
      (.leaf 0x6fd103c3748cac32a8c2b)) (.fork (.leaf 0x199d58655f1)
      (.leaf 0x833104c41250353330cba))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2824a07)
      (.leaf
      (words [0x8a062017e05c416c, 0x81ca06dc1b206541, 0x8b8224088821007e, 0x123fc7cc09302410,
      0xdf032d8b7e28dca3, 0xc98704984f2b3ab8, 0x798dd3d702587961, 0x1e71])))
      (.leaf 0x5c695ee4048ee636e8a35)) (.fork (.leaf 0x1aef2eccb6d)
      (.leaf 0x12884570cac2e0081c20487fb1f307c21ee07ae))) (.fork (.fork (.leaf 0x9541b7)
      (.leaf 0x4ef8f0e32d8931)) (.fork (.leaf 0x1c094aad281)
      (.leaf 0x2e30b822de0b462cf0b3208081f806c81a8062416c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57cd5ef) (.leaf 0x8eb)) (.leaf 0x19b266a0ee528e890e)) (.fork (.leaf 0x113d4044fcb)
      (.leaf 0x1ac66af0dc929008bb1fa078d))) (.fork (.fork (.leaf 0x125323e48d3)
      (.leaf 0x20cd7e89f9c3cdccc12bcc9c7)) (.fork (.leaf 0x1acd6695981)
      (.leaf 0x37ecdc936c8a30)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fa47e7)
      (.leaf 0x1acb6174db508881fd0678195)) (.leaf 0xa122820889)) (.fork (.leaf 0x3fb4b3f)
      (.leaf 0x7f11f9c751))) (.fork (.fork (.leaf 0x8c9070417b)
      (.leaf 0x160657f0ccc3308cb832b8c903218c6f23c07c4)) (.fork (.leaf 0x14ef4a5d247)
      (.leaf 0x199440d0f0836d0db23220b842e08b782cf0a30)))) (.fork (.fork (.fork (.fork
      (.leaf 0x464518d) (.leaf 0xf08)) (.leaf 0x6b11aba3724a3e24487e6)) (.fork (.leaf 0x45ccea3)
      (.leaf 0x4e1cb842dc0b48))) (.fork (.fork (.leaf 0x1e67208c805) (.leaf 0x4e4138e4e31388))
      (.fork (.leaf 0x1d455da5737) (.leaf
      (words [0xf2272093124748b8, 0xca4c292c9ff27f09, 0xbe8ef83724b32297, 0x844390243c4cefc3,
      0xe6a6fd587048f516, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x321cc85)
      (.leaf 0x79d503e3cecf083814cba257c829)) (.leaf 0x19826158b79)) (.fork (.leaf 0x18793304c85)
      (.leaf 0x2cf8b34))) (.fork (.fork (.leaf 0x1bf708bc21b) (.leaf 0x53d0ebf2ce8a0e)) (.fork
      (.leaf 0x1e6d4f853c3) (.leaf 0x36fccbb324cb8f)))) (.fork (.fork (.fork
      (.leaf 0x19c667119c267019be) (.leaf 0x19c066d90113230a34)) (.fork (.leaf 0x138744bd111)
      (.leaf 0x6b24f093bf8ef52e3cb70))) (.fork (.fork (.leaf 0x1d33251c929)
      (.leaf 0x129e45c8dee3314814)) (.fork (.leaf 0x1f9f6bbdad1)
      (.leaf 0x58fd0483c4cdf02d38b48))))))

/-- A part of `db8_116`. -/
def db8_116_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x88c21f)
      (.leaf 0x6b79adc4a952914a08fd437208cc09082400888219083419f)) (.leaf 0x12884570cac2e007fb))
      (.fork (.leaf 0x1aed2a14a3f) (.leaf 0x1e6a7039192458512d40c8fd43f2ce043808cb02e10b82)))
      (.fork (.fork (.leaf 0x187f) (.leaf 0x125444a0da431e0b4c20c082620708121f2c7c21ee07ae)) (.fork
      (.leaf 0x1d4b464d161) (.leaf
      (words [0xc4208881e2070815, 0xb322910a2c25388, 0xe08b712d48b462cf, 0x537b0cc832c4b842,
      0x75558390353ca8ef, 0xf19ad61e98666141, 0x7065c056b95ad16a, 0x1f9974b5d2a]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x4125045) (.leaf 0x4630c922de8893)) (.leaf 0x32d0caa30a49c6)) (.fork
      (.leaf 0x1c153814dd3) (.leaf 0x65f18504070ef02e30b822de0b6b2d18b3c2cc87e8))) (.fork (.fork
      (.leaf 0x14fb20647b7) (.leaf 0x79d9d4a3838e0c2578832)) (.fork (.leaf 0x185f5ccd715)
      (.leaf 0x1ac040fcf303bfcef43a90cae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d20b462d10b42) (.leaf 0x6b059813fb0fe23bc8dc932ecb7b2cc8a3b)) (.leaf 0x90e2410893))
      (.fork (.leaf 0x4514c49) (.leaf 0x19ba664997e4e6114028ec90a))) (.fork (.fork
      (.leaf 0x161708ac1e5) (.leaf 0x5330fea31947b6)) (.fork (.leaf 0x20c94ae52a5)
      (.leaf 0x104837c0813)))) (.fork (.fork (.fork (.leaf 0x6119844) (.leaf 0x25409281b3)) (.fork
      (.leaf 0x186f40ed009) (.leaf 0x18794a1d0493cc4dfb333c833))) (.fork (.fork
      (.leaf 0x160d24a48ed) (.leaf 0x20cd7e752a93cdcaf52720833)) (.fork (.leaf 0x20c967059ad)
      (.leaf 0x668d048411090b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f5)
      (.leaf
      (words [0x606b419f065416a, 0x24008e022208402, 0xda88cc20a475b095, 0x23f50f3b3bd4dc82,
      0xacb61752a54a4528, 0x7025af06b79]))) (.leaf 0x14f44f20dec330093d)) (.fork
      (.leaf 0x161b2e3cb49) (.leaf 0x10252454753))) (.fork (.fork (.leaf 0xc4906f4195)
      (.leaf 0x118c4609050411903c40c8fec3f88fd83f44c462c689ee)) (.fork (.leaf 0x18734a5d265)
      (.leaf 0x1610583960c)))) (.fork (.fork (.fork (.fork (.leaf 0x4e6d399) (.leaf 0x1f9d))
      (.leaf 0x81a20407831d70752)) (.fork (.leaf 0x1bf53c4cefd)
      (.leaf 0x1e5674a99a25d05617412503f))) (.fork (.fork (.leaf 0x3814953)
      (.leaf 0x7501d3e74f1d38)) (.fork (.leaf 0x1bff61f585d)
      (.leaf 0x6accf0224cc91320147fb1fa47ca))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x373cdcd) (.leaf 0x4ad12a84a8929e414d03e3aa8ea8232081f)) (.leaf 0x3738dc435a8c29))
      (.fork (.leaf 0x1e5332fccb5) (.leaf 0x7959bfe53d904937a8815))) (.fork (.fork
      (.leaf 0xa71206475b) (.leaf 0x6bb8cdd3330cc232e0cae3240c8631f0c72256882e)) (.fork
      (.leaf 0x1beb53954d9) (.leaf 0x20cd8315e5d414903e3cc4e043808dee3314a732720955230c814))))
      (.fork (.fork (.fork (.leaf 0x74d5d31) (.leaf 0x255090423c08c8)) (.fork (.leaf 0x171344dd12d)
      (.leaf 0x1aed6b257695ca17263824da7))) (.fork (.fork (.leaf 0x111928449f5)
      (.leaf 0x5dbd188461d16144b4cb02e109c825789552308828)) (.fork (.leaf 0x1fa17075bff)
      (.leaf 0x129f414903f3a94df03330cbb324cb8527fc95407ec1b3))))))

/-- A part of `db8_116`. -/
def db8_116_55 : Bank ℕ :=
  .fork db8_116_53 db8_116_54

/-- A part of `db8_116`. -/
def db8_116_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7c41ef)
      (.leaf 0x1c0f6fedaee2db0954254891d2224811)) (.leaf 0x491911a2cf87bb)) (.fork
      (.leaf 0x5cfca5f) (.leaf 0x128c462116144b503a40c8fda3c24eaf32c0b8f24c88d2))) (.fork (.fork
      (.leaf 0x14b5) (.leaf 0x2e30b822de0b6e2d40b462cf0b3208001f606c01a6063c16a)) (.fork
      (.leaf 0x1bfd45c5153) (.leaf
      (words [0xcf224481f1ec075b, 0xcb12e10b822ddc8, 0xc0cefc3bc8eac383, 0x449105240c0f103,
      0xd376af160d4af119, 0x1d3e74e1]))))) (.fork (.fork (.fork (.fork (.leaf 0x3f8cfdf)
      (.leaf 0x1051)) (.leaf 0x1c0a6b79052332c81e)) (.fork (.leaf 0x19c7383cdbf)
      (.leaf 0x20c882f9053411903c40c8fec3f88cc82e70a70))) (.fork (.fork (.leaf 0x4aa481d)
      (.leaf 0x174040fcf13)) (.fork (.leaf 0x1d2b589560f)
      (.leaf 0x7079bed3cc0f2e3c24efd3738b85))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2934a4b) (.leaf 0x19986638e0c3808dee3718dbb36c8a3424207dc))
      (.leaf 0x1750589104837c0a69)) (.fork (.leaf 0xd9b31bcc29) (.leaf 0x4ae51933f58fd43cec833)))
      (.fork (.fork (.leaf 0x126908041c5) (.leaf 0x58f8f363828a87)) (.fork (.leaf 0x1e594a85297)
      (.leaf 0x1fa14fa53c8)))) (.fork (.fork (.fork (.fork (.leaf 0x171e5c7171a5c61716)
      (.leaf 0x117f)) (.leaf 0x74d9d2c3c24b84)) (.fork (.leaf 0x13954044fdf)
      (.leaf 0x199c66492874574dbc32c4c93))) (.fork (.fork (.leaf 0x4ec4927)
      (.leaf 0x53f13d037d0cc8)) (.fork (.leaf 0x1d3566c5993)
      (.leaf 0x70799ac66018903bf0ef4324ca3b2414832)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20cc82f) (.leaf
      (words [0x9f066419405fc16a, 0x820608101fa06c81, 0x8d822e0890210083, 0x41d6c25609502400,
      0x90823fc824207c81, 0xf8b712cf0a4428b0, 0x36f8cb63238c8c2d, 0xf53a78e0e3830df0,
      0x50443f6cf3b3cace, 0x6919a366612a5498, 0x830dc106bc1ac86]))) (.leaf 0x52c938631f88fb))
      (.fork (.leaf 0x13bf2e2cb31) (.leaf 0x4aa917e37e8cce207881c))) (.fork (.fork
      (.leaf 0xa410834181) (.leaf 0x1e5e74c8e0c3808dfb37b8dd03718dbc36c8a72251881a)) (.fork
      (.leaf 0x17414a45255) (.leaf 0x4a5928c27f88d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a2d287) (.leaf 0x1ad2)) (.leaf 0x79a1d3c37fca7c2540824)) (.fork
      (.leaf 0x16353cb4ec9) (.leaf 0x117245b113540fcfd13c4cdfb2e0881c))) (.fork (.fork
      (.leaf 0xb4f23dc893) (.leaf 0x5d697585d51752)) (.fork (.leaf 0x1abd6195851)
      (.leaf 0x3cc4f093814dfb3330b76))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3334ccb)
      (.leaf
      (words [0x4428b08ec232082c, 0x8c8431d0c7231c0b, 0xf8efc3bc8eac3a8, 0x34619171448911c4,
      0x5fa57993de4af119, 0x9976c58f962a5839, 0x8331c1c6b]))) (.leaf 0x19b86230f2c2ea4824)) (.fork
      (.leaf 0x6b24cbb) (.leaf 0x8071ff475d))) (.fork (.fork (.leaf 0x8b91e34751)
      (.leaf 0x5438fed)) (.fork (.leaf 0x176954454ad) (.leaf 0x1c0f292c823)))) (.fork (.fork (.fork
      (.leaf 0x1bec6fa9be86f99be4) (.leaf 0x1e7679b103932e8b8e)) (.fork (.leaf 0x14e34585119)
      (.leaf 0x1ac96b00f063bf0ef52e10b712914a31))) (.fork (.fork (.leaf 0xc4727bc9c7)
      (.leaf 0x119027c89552324829)) (.fork (.leaf 0x1e577005bf5) (.leaf 0x79c48221d68753))))))

/-- A part of `db8_116`. -/
def db8_116_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x954253)
      (.leaf 0x706505240fceae37c0ccc32ecb850954221065417f)) (.leaf 0x4ac91863808825)) (.fork
      (.leaf 0xcb72e2caf5) (.leaf 0x1e7140f90323c4ccb02e3cb71))) (.fork (.fork (.leaf 0x20bd)
      (.leaf 0x174058510383c30a5f2930a4228e0a2e2840a0627f09f2)) (.fork (.leaf 0x1fa14645175)
      (.leaf 0x172657e8ef53718a44)))) (.fork (.fork (.fork (.fork (.leaf 0x4535149)
      (.leaf 0x6bbdaca49e114b44f0c92)) (.leaf 0x14e85378d9128307b4)) (.fork (.leaf 0x1f9f382cded)
      (.leaf 0x2d3cafc))) (.fork (.fork (.leaf 0x1883206c7d5) (.leaf 0x5d6962e4148dfa)) (.fork
      (.leaf 0x1aed5da5723) (.leaf 0x1bf66b79278455d03f3cc4eff3a90dfb3748cc232c4b84))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e3cb8d) (.leaf 0xdef)) (.leaf 0x13924e20b33)) (.fork
      (.leaf 0x16253314c75) (.leaf 0x53512444460fea3fa0b3c))) (.fork (.fork (.leaf 0x198b086c207)
      (.leaf 0x5850d9d23a87be)) (.fork (.leaf 0x19ad4f45395) (.leaf 0x6fb4dd332ecb7b)))) (.fork
      (.fork (.fork (.leaf 0x626d895) (.leaf 0x46391843f44c482c709f0)) (.fork (.leaf 0x79ad03f)
      (.leaf 0x6bbcb762564891))) (.fork (.fork (.leaf 0x198f249c909)
      (.leaf 0x6bb12b94ad4fdb234c82c)) (.fork (.leaf 0x1d4b6bc5abf)
      (.leaf 0x187945c916c412503f3c4cea532e8b8e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x255494f) (.leaf
      (words [0x8805f817405b416a, 0x81b1068c19c06481, 0xf88fd03cec254091, 0xd411903c40d10323,
      0x1e71462515]))) (.leaf 0xb522d209bd)) (.fork (.leaf 0x619cb85) (.leaf 0x3cecf2f))) (.fork
      (.fork (.leaf 0xe0509341a3) (.leaf 0x44f8dba32387dd)) (.fork (.leaf 0x1ab149f5273)
      (.leaf 0x7ba1ed87b4)))) (.fork (.fork (.fork (.fork (.leaf 0x53354cb) (.leaf 0x1995))
      (.leaf 0x12aa4a80ea927f88d2)) (.fork (.leaf 0x7984f11) (.leaf 0x40fd0353cc4f13))) (.fork
      (.fork (.leaf 0x111d23ac8c9) (.leaf 0x4a091563748b7a209881c20487f11f307c21ee07ae)) (.fork
      (.leaf 0x1e616215871) (.leaf 0x185237ecdc932d8a3b27d495c243875d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a94ea1) (.leaf 0x103e3248b8f)) (.leaf 0x58095f83fd0c6f23b07c0))
      (.fork (.leaf 0x104337acd69) (.leaf 0x6fdd2964a41281))) (.fork (.fork (.leaf 0xef11fa4785)
      (.leaf 0x1c0e2538822)) (.fork (.leaf 0x1fa1543d4f3) (.leaf 0x830d04940d4dc93330cba25548ea))))
      (.fork (.fork (.fork (.leaf 0x79b5e6b) (.leaf 0x257890e23e88d2)) (.fork (.leaf 0x187945c5135)
      (.leaf 0x20cd8309d346b713de4108e9437d8df435a0b3223ac81f))) (.fork (.fork
      (.leaf 0x126328c49fd) (.leaf 0x1aee5dbd28c44b4fda3810cb02e108c9)) (.fork
      (.leaf 0x20cd752dd35) (.leaf
      (words [0xfb062417405c016a, 0xc21a086020e08181, 0x57c8241d6c25408c, 0xc2ddcb6a2928a442,
      0xea237c0ccc3218c7, 0xf10323f88f3b3bd4, 0x8321c006fa1af040])))))))

/-- A part of `db8_116`. -/
def db8_116_58 : Bank ℕ :=
  .fork db8_116_56 db8_116_57

/-- A part of `db8_116`. -/
def db8_116_59 : Bank ℕ :=
  .fork db8_116_55 db8_116_58

/-- A part of `db8_116`. -/
def db8_116_60 : Bank ℕ :=
  .fork db8_116_52 db8_116_59

/-- A part of `db8_116`. -/
def db8_116_61 : Bank ℕ :=
  .fork db8_116_45 db8_116_60

/-- A part of `db8_116`. -/
def db8_116_62 : Bank ℕ :=
  .fork db8_116_30 db8_116_61

/-- A part of `db8_116`. -/
def db8_116_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5c416b)
      (.leaf 0x1e637525abf3cecef5093024208e0236086820607f019f)) (.leaf 0x1f9979ade57)) (.fork
      (.leaf 0x128929549fb) (.leaf 0x7529d4040d103232c0b84))) (.fork (.fork
      (.leaf 0x1f987e59f947e49f90) (.leaf 0x414903e3fb8fda)) (.fork (.leaf 0x1897463d135) (.leaf
      (words [0x7a2910a2c28a88f6, 0xef53330c932e3cb, 0x1797545d2d03e3bf, 0xc6b2598b62118606,
      0x1d3774d1d2]))))) (.fork (.fork (.fork (.fork (.leaf 0x3abcead) (.leaf 0x103e))
      (.leaf 0x17305c98c7923e07cc)) (.fork (.leaf 0x11493714d75) (.leaf 0x28e4a31))) (.fork (.fork
      (.leaf 0xf3720bc785) (.leaf 0x3a5c7d31e34783)) (.fork (.leaf 0x20cd5455503) (.leaf
      (words [0xba2de895222e8832, 0x4f13374ccce3330c, 0xf793d8412503c40d, 0x37965c0f6b9550a4,
      0x20c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x257c959) (.leaf
      (words [0x507dc1b206a0189, 0xc95820bc25408d82, 0x644f3b2910a4228d, 0x668d98065f92a54,
      0x20c86bb59b]))) (.leaf 0xc7831b8c3230a09c9)) (.fork (.leaf 0x65fcb6f)
      (.leaf 0x662997f324090e))) (.fork (.fork (.leaf 0xedb07dc1a7) (.leaf 0x4a18caa2df87fb))
      (.fork (.leaf 0x1ac94a55279) (.leaf 0x19b266c19ac)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53854df) (.leaf 0x90e)) (.leaf 0x13d04f18eb32cb8a02)) (.fork (.leaf 0x1e6d3cc4f13)
      (.leaf 0x1e587959741585d0444108df1))) (.fork (.fork (.leaf 0x113d24248c3)
      (.leaf 0x45491483f308c4)) (.fork (.leaf 0x1e6b623d873)
      (.leaf 0x74c9d283c20f062e00a5d2950933)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1d7475b) (.leaf 0x105240fceae37c0ccc32ecb8509541b3065417f))
      (.leaf 0x4af1190383082d)) (.fork (.leaf 0xcdd2ec4af3) (.leaf 0x12b44644f313810826))) (.fork
      (.fork (.leaf 0x78f06cc16d) (.leaf 0x13984e38fe22e30b822de0b6e2d40b462cbc7ae)) (.fork
      (.leaf 0x20c5462517f)
      (.leaf 0x79b1e6a66c199c66659885c714c445a916836e0cba32d0c8c2bcca3426fc8c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x455d153) (.leaf 0x188349f525f35a4c92224c7d2))
      (.leaf 0x16145828d9d23a87be)) (.fork (.leaf 0x20c3380cdfb) (.leaf 0x491d23a3ab08d2))) (.fork
      (.fork (.leaf 0x19ad20647dd) (.leaf 0x4491122448111c)) (.fork (.leaf 0x1bed5ced731)
      (.leaf 0x1bec6b04fec3bd0ef23724cb02e3cb7b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea4ba7) (.leaf 0xf07)) (.leaf 0x57c95e82d0c7c4)) (.fork (.leaf 0x5c9cc7f)
      (.leaf 0x4af927d256895820b882c))) (.fork (.fork (.leaf 0x19a308cc201) (.leaf 0x6ae0dc7))
      (.fork (.leaf 0x1ad14f253a1) (.leaf 0x79899ac414d03537e8df8)))) (.fork (.fork (.fork
      (.leaf 0x65fd97d) (.leaf 0x4af12b23f5c9fc)) (.fork (.leaf 0x7e5d047)
      (.leaf 0x163c414104640f10323fb0fe231b8b42))) (.fork (.fork (.leaf 0x19ad2514909)
      (.leaf 0xfd63f30d6a)) (.fork (.leaf 0x1e616b75ac9) (.leaf 0x103f3c4cdf13310cb1))))))

/-- A part of `db8_116`. -/
def db8_116_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7f41f7)
      (.leaf 0x414903f3ab8df03330cbb2e1419505d816b)) (.leaf 0x125844b0c7c2d407c9)) (.fork
      (.leaf 0x185b292ca2d) (.leaf 0x1d4949d927440d10323f50f0935a8cb02e3ca5c27bc9312224822)))
      (.fork (.fork (.leaf 0x14ff) (.leaf 0x24208e022e089020607f01f207a0195)) (.fork
      (.leaf 0x1c15461d155) (.leaf 0x7e61ac93f6cf033bf0ef52e10a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fb4feb) (.leaf 0x1049)) (.leaf 0x1c0e6b88cd52538822)) (.fork (.leaf 0x6b24dc7)
      (.leaf 0x170e4018eda36b8a4c2908a312840a0627f09f2))) (.fork (.fork (.leaf 0x4adc82f)
      (.leaf 0xf0c3c08782)) (.fork (.leaf 0x1d3758b560f) (.leaf
      (words [0x4e242882e2050812, 0x8cbb3238a4a27b89, 0xc8fe23f28e0f32f, 0xc7e55ac441250384,
      0x1f9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x297ca5d)
      (.leaf 0x12684978fd43aa0b822de0b3c2cc8b27)) (.leaf 0x175a58b905237e8a73)) (.fork
      (.leaf 0xeb3316cc33) (.leaf 0xea83a78d5e30c87cc1f087b81eb8785))) (.fork (.fork
      (.leaf 0x1279083c1c9) (.leaf 0x52f8b3d)) (.fork (.leaf 0x1e614aa5297)
      (.leaf 0x6b71ad24e80dc9)))) (.fork (.fork (.fork (.fork (.leaf 0x17325cc172e5cb172a)
      (.leaf 0x1175)) (.leaf 0x1e5a7940f11)) (.fork (.leaf 0x4f64fdf)
      (.leaf 0x105237ecccf32c4c892e1481e))) (.fork (.fork (.leaf 0x4f7c955)
      (.leaf 0x1af06b7dadc65f92a9494cef23bb8c5128fc9c7)) (.fork (.leaf 0x1d4166ed993)
      (.leaf 0x10493838dc9324c81f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22e88b8)
      (.leaf
      (words [0x8f0628184060016a, 0x1ad06a019e06501, 0x7f01f707281b206c, 0xe088c21808182040,
      0x8141d6c256095022, 0xc88ff233c829207c, 0x3cd0df02da8b3c2c, 0x6bc9af06afd9a3])))
      (.leaf 0x53013943b90db8323090b)) (.fork (.leaf 0x13e72eccb31)
      (.leaf 0x20c9752daca4a310323810cb02e1081e))) (.fork (.fork (.leaf 0xa7108f417f)
      (.leaf 0x1e727518e0f3808df837b8dd03718dbc36c8a86256882e)) (.fork (.leaf 0x17554aa5253)
      (.leaf 0x498923a464cfd13abcb6a27fc829)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12a04a7929c4a69298) (.leaf 0xead)) (.leaf 0x1e6c7500e012550828)) (.fork
      (.leaf 0x19913c14ee7) (.leaf 0x1e6374d1bf465fd4ec498503f3f6cf133bc8815))) (.fork (.fork
      (.leaf 0xb8924c4891) (.leaf 0x61c987061b986c)) (.fork (.leaf 0x1ac161a5855)
      (.leaf 0x94524ec887))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35a8d68)
      (.leaf 0x87d60c879c505340f8c7a30d0ba72d08af5271c7be)) (.leaf 0x19c26258f362ecc82e)) (.fork
      (.leaf 0x6b74ccf) (.leaf 0x94724f4889))) (.fork (.fork (.leaf 0x90b1f7c753)
      (.leaf 0x66e10113238a36)) (.fork (.leaf 0x187353b54bb) (.leaf 0x7014a4b24f4889)))) (.fork
      (.fork (.fork (.leaf 0x6fd5bf1) (.leaf 0x79c1e6640fccb42e20a5c)) (.fork (.leaf 0x150145f5119)
      (.leaf 0x74a9ac96150ef53220b842deca2a))) (.fork (.fork (.leaf 0xcbf299c9c7)
      (.leaf 0x1d4a461d16140d0cb02e10833)) (.fork (.leaf 0x1e617025bf5)
      (.leaf 0x1af26bc0b6a209075b0958254082c16d))))))

/-- A part of `db8_116`. -/
def db8_116_65 : Bank ℕ :=
  .fork db8_116_63 db8_116_64

/-- A part of `db8_116`. -/
def db8_116_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7041bd)
      (.leaf 0x79c5ac661c987044d103a36c0cbb28a890424088cf1f5425108b822c07dc177))
      (.leaf 0x8d22320753)) (.fork (.leaf 0x15112a14a0d) (.leaf 0x458512d3cc4f093814cb02e10829)))
      (.fork (.fork (.leaf 0x1235) (.leaf 0x2bf8af426f8892)) (.fork (.leaf 0x1ac945a514d)
      (.leaf 0x61e538848ed1103ab8b3c28c48c920708121f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3c44f0f) (.leaf 0x20c44148f3b2e3cb7a208881f)) (.leaf 0x6fb1ac040d0cb1)) (.fork
      (.leaf 0x188337dcdb1) (.leaf 0x1c0937c4dc9))) (.fork (.fork (.leaf 0x45f481d)
      (.leaf 0x1c102dd8a4a)) (.fork (.leaf 0x1abd58355f9) (.leaf
      (words [0xce3330b7a293c832, 0x4f133bf0ef53830c, 0xb25191452d04940d, 0xf8331c106b95ad06,
      0x20c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x284ca0f) (.leaf
      (words [0xb206c419405f816a, 0x8224088820407e81, 0xa47cc1d6c25408d, 0xf2910a3127e890f2,
      0xdf032ecc93320ca4, 0x88fd03cb0ea53800, 0x4985171457503f3f, 0xa3664998b61e529f,
      0x830dd3d6bc19]))) (.leaf 0x171657a8a39)) (.fork (.leaf 0x1bf72e3cb7b)
      (.leaf 0x4ae12ae414104640f10323fb0fe23f6cc502c909f8))) (.fork (.fork (.leaf 0x113f080c1bd)
      (.leaf 0x4f60953)) (.fork (.leaf 0x1c1d4af5281)
      (.leaf 0x20708121f307c207181bc0678194062816d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1610583960c5829608) (.leaf 0x7c5)) (.leaf 0x1adc6b48eef2db8a42)) (.fork
      (.leaf 0x11754124fd1) (.leaf 0x6fdd03c3c4cdc9))) (.fork (.fork (.leaf 0x126924248cd)
      (.leaf 0x127b)) (.fork (.leaf 0x1aed670597b) (.leaf 0xef537ecdc9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x201c805) (.leaf
      (words [0x94063c18a05c416a, 0x1be06cc1a606781, 0x88821907e81f6070, 0x62cc824209002240,
      0xdb036b8ccc324cc8, 0x74fd63a80e9e37c0, 0x4a9529f499117145, 0x946649886621185d, 0x19])))
      (.leaf 0xfee3f908b9)) (.fork (.leaf 0x11012c94b1b) (.leaf 0x79c516140c8e0432c0b84))) (.fork
      (.fork (.leaf 0x8fb07cc17b) (.leaf 0x185a61410083330cc232e0cae3240c8531f0c7224007d4)) (.fork
      (.leaf 0x15014aa5247) (.leaf 0x1c09662505041390354044f1332c4b84)))) (.fork (.fork (.fork
      (.fork (.leaf 0x48f523b) (.leaf 0xcc5)) (.leaf 0x6fd9bec373ca4e)) (.fork
      (.leaf 0x118f3cdcea1) (.leaf 0x66b104e413081f))) (.fork (.fork (.leaf 0x1fa320cc815)
      (.leaf 0x4f813de4f713d8)) (.fork (.leaf 0x1e5d5d55741) (.leaf 0x105240f8f3037ecdc9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3244c8f) (.leaf 0x103e3ceccba))
      (.leaf 0x199461a10343c20b7f)) (.fork (.leaf 0x1889334cc89)
      (.leaf 0x20c274d13d437ecccf22e081f))) (.fork (.fork (.leaf 0x1c0f091c215)
      (.leaf 0x6200edd28a88fe)) (.fork (.leaf 0x20c54f653d3)
      (.leaf 0x1e5874ddbf46b4105240f903c40d4f1337ecccc32e8b8f)))) (.fork (.fork (.fork
      (.leaf 0x6b05abd) (.leaf 0x1aec6b8901b2da8a3e)) (.fork (.leaf 0x13b1457d111)
      (.leaf 0x1d486fddbe76b2598965f973a3fb0fe23c24efe3bc8b8f2de8a45))) (.fork (.fork
      (.leaf 0x1e5d2514931) (.leaf 0x6ae4dce)) (.fork (.leaf 0x20cd6bc5add)
      (.leaf 0xf1337c0b4f))))))

/-- A part of `db8_116`. -/
def db8_116_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8b422b) (.leaf
      (words [0xac0678194062816b, 0xc21a085c21007281, 0x8e023608b8224088, 0xc37acdae323824c0,
      0x1713f58f343bf8ef, 0x1d49703d]))) (.leaf 0x12924598cb62e28805)) (.fork (.leaf 0x1c1129f4a4b)
      (.leaf 0x79c59bc4978fd43aa0e0f32ecb8f297c75c))) (.fork (.fork (.leaf 0x199b)
      (.leaf 0x12824558dd22de8830209881c20487f11f307c21ee07ae)) (.fork (.leaf 0x1e5945d516b)
      (.leaf 0x8309adc66c188662115e64f512a53f50ea837eca2a207c7c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x414504f) (.leaf 0xb75)) (.leaf 0x3c30f02357c782)) (.fork (.leaf 0x74b4def)
      (.leaf 0xb8c2e08b782db8b462cf0b3208081f806c81a8063c16c))) (.fork (.fork (.leaf 0x1617201c7c1)
      (.leaf 0x2920a3e271c931201c75a)) (.fork (.leaf 0x18975d9d715)
      (.leaf 0x6fb5ade40fceff37eccb12e10812))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d4cb4d) (.leaf 0x67019bb28d8a34)) (.leaf 0xa3a28c09bf)) (.fork
      (.leaf 0x117b332cc49) (.leaf 0x4af11903830832))) (.fork (.fork (.leaf 0x1727083c1f3)
      (.leaf 0x18584018c8923f87d2)) (.fork (.leaf 0x160d4edd375) (.leaf 0xb302cb8a3b282490f))))
      (.fork (.fork (.fork (.leaf 0x6175859) (.leaf 0x83220a078d)) (.fork (.leaf 0x19ad4135011)
      (.leaf 0x18534a1d0493cc4ea437ecdc9333c9fe))) (.fork (.fork (.leaf 0x163f256c8ed)
      (.leaf 0x11343f30fca3a80e9e)) (.fork (.leaf 0x1bf16b15ab1) (.leaf 0x538cf0232d87b6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x240c8ff)
      (.leaf 0x795d19138142370890222086821007281bf)) (.leaf 0x150a4f78f2e3808951)) (.fork
      (.leaf 0x5c74b53) (.leaf 0x20bc75a))) (.fork (.fork (.leaf 0x83c199)
      (.leaf 0x4af12b2414104640f10323fb0fe23f549fc)) (.fork (.leaf 0x18874aa5263)
      (.leaf 0x12964a51290)))) (.fork (.fork (.fork (.fork (.leaf 0x4ebd3ad) (.leaf 0xe05))
      (.leaf 0xcce3310c33)) (.fork (.leaf 0x700cefb) (.leaf 0x4f493c82cc0a04))) (.fork (.fork
      (.leaf 0x3ab48d3) (.leaf 0x7e61f967e51f90)) (.fork (.leaf 0x1c11623585b)
      (.leaf 0x49f119045f112c4460fd63a78dff3708cb62dd0a5f2538927221c7fd))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37bcdeb) (.leaf 0x4ac903e3f44ea5)) (.leaf 0xefe3bd0c33)) (.fork
      (.leaf 0x1e693354cb7) (.leaf 0x1e627970dfb))) (.fork (.fork (.leaf 0x2d247c3)
      (.leaf 0x7518e0f3808df837b8dd03718dbc36c8a86256882e)) (.fork (.leaf 0x1c0553f54d5) (.leaf
      (words [0x5a251c8c9207c7cc, 0x4a4027e89f227209, 0x2e8b8f2decb6b29c, 0x63bd0e9e37eccce3,
      0x3c40d4fd63cecf0, 0xb116a45a10524125, 0x4a5d24e464517245, 0xd16b2dac84ae12a5,
      0x1e5d7959d4a7065a, 0x79b]))))) (.fork (.fork (.fork (.leaf 0x74fdd3d)
      (.leaf 0x3cc0f083bd0ea4)) (.fork (.leaf 0x172b454512d)
      (.leaf 0x1ac95d5174a3bf0ef52e10b8228c48f4))) (.fork (.fork (.leaf 0x44b49f3)
      (.leaf 0x1d48751dd444ee0f08382ccb02a1095e2560833)) (.fork (.leaf 0x20c3704dc09) (.leaf
      (words [0xfb06fc1b2065016b, 0x7c208e021a08601, 0x8b08cf224482f1f3, 0x36f8b852ddca372,
      0xfe23f58f3b3808df, 0xf1171457504940fc, 0x70019a34a9529a45, 0x1f94798dd2d])))))))

/-- A part of `db8_116`. -/
def db8_116_68 : Bank ℕ :=
  .fork db8_116_66 db8_116_67

/-- A part of `db8_116`. -/
def db8_116_69 : Bank ℕ :=
  .fork db8_116_65 db8_116_68

/-- A part of `db8_116`. -/
def db8_116_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x664195) (.leaf
      (words [0xb306b41890600176, 0x1e607241c006f41, 0x8b8224085c206080, 0xf231024b09082380,
      0xea037c0dbe2dd090, 0xc9171457910e3f40, 0x49b1258462518645, 0x7e61552bc4aa1294,
      0x9ae666e99a666499, 0x7e65f9674f]))) (.leaf 0x20cf79d5e61)) (.fork (.leaf 0x13d129c4a03)
      (.leaf 0x20ce831105337ec81f))) (.fork (.fork (.leaf 0x833e0cd)
      (.leaf 0x1d4a74d9bec665173c539128c)) (.fork (.leaf 0x19bd461d141)
      (.leaf 0x1c117025bfd5d5174b5cb50523338cc22ddc81f1f307ca)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3bf8efc3be8ef8) (.leaf 0x32c4b8f2de8829)) (.leaf 0x6629980323490e)) (.fork
      (.leaf 0x15d93694d9b) (.leaf 0x1e756fb5af26bb8e0c208875a))) (.fork (.fork (.leaf 0x44747bf)
      (.leaf 0x6fd1ac840f0cac32a8c29)) (.fork (.leaf 0x188358ad5e5) (.leaf
      (words [0xc9224c887207c7cc, 0xc9bc255095225388, 0xe28b7f27e09f226f, 0x63bfce0037eccce2,
      0x16c45a104940c8fd, 0xc185c4ac11914611, 0x6fa9ae56b45ac861, 0x7079a9e567065bf5,
      0x8311e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27fc9f9)
      (.leaf 0x411903c40c8fe23cecc8328dc25209401f706c81b106a0194062818805f816c))
      (.leaf 0x52c94a83fb8a0d)) (.fork (.leaf 0x1ab92e14b6b) (.leaf 0x11933f58fd43cec833))) (.fork
      (.fork (.leaf 0x101b082c1b1) (.leaf 0x52a88f9)) (.fork (.leaf 0x1bf74a3d281)
      (.leaf 0x49b914236f8c9220708121f307c2)))) (.fork (.fork (.fork (.fork (.leaf 0x543550b)
      (.leaf 0x905)) (.leaf 0x17545d28ed32d308f4)) (.fork (.leaf 0x830cf31)
      (.leaf 0x1f994a88f313a94e0437e0ccc27f895520a081e))) (.fork (.fork (.leaf 0x1193257c8c9)
      (.leaf 0x1aec6b752b24aa527c4148fda3bbcc3329089c72338833)) (.fork (.leaf 0x20cd6265887)
      (.leaf 0x1e63796587328c0904)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f387cc1f287c8) (.leaf
      (words [0x94062017e05d816a, 0x1be06cc1ad06981, 0x88821808101f7070, 0x120bc25609302420,
      0xcbb324ca3423fc89, 0x4903f3a94df03330, 0x66919924a9517141, 0x7e51c00])))
      (.leaf 0x1ed87ac1e10751)) (.fork (.leaf 0x3bccb6f)
      (.leaf 0x1e71458503e40e8ea43810e0232c0b84297c9f4209875c))) (.fork (.fork (.leaf 0x80f08cc16b)
      (.leaf 0x198661690263be8b8c2e08b7b2db8b502d18b3c2cc87f2)) (.fork (.leaf 0x13e14ad523d)
      (.leaf 0x1ac93bf0ef5324cc752e10a4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x117e45f117a45e1176) (.leaf 0x197f)) (.leaf 0x199e6650db928e890e)) (.fork
      (.leaf 0x114d3bd4ea5) (.leaf 0xa0e28109c8))) (.fork (.fork (.leaf 0x1c1920b47f1)
      (.leaf 0x49b926c49a1266)) (.fork (.leaf 0x1c0f5d7d72d)
      (.leaf 0x103f3cc0eff3a90dfb3724cc2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c73)
      (.leaf 0x8315e6d74d8829)) (.leaf 0x66018543bd0b6d)) (.fork (.leaf 0x614cc89)
      (.leaf 0x13d02cb8a02))) (.fork (.fork (.leaf 0x1ad508dc20f) (.leaf 0x79b8e0d)) (.fork
      (.leaf 0x1d2b4f2d3b9) (.leaf 0x1d2b333ccbb)))) (.fork (.fork (.fork (.leaf 0x669d9a3)
      (.leaf 0x17685d78ffd31e0b4c)) (.fork (.leaf 0x126944f5101) (.leaf 0x45f917327d08c8))) (.fork
      (.fork (.leaf 0x1be924a491f) (.leaf 0x1ade6b714cb4f4d3a137d0cc8)) (.fork
      (.leaf 0x1f8b6b6dad1) (.leaf 0x7e79f977955e5245c916c410cded37a8d683314cb62e38955224480e))))))

/-- A part of `db8_116`. -/
def db8_116_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x84420d) (.leaf
      (words [0xb2065018905d816c, 0x822c08141c006e81, 0xcf093124108cf08d, 0x13a94dfe37c0c8c2,
      0x3984a7d291499117, 0x2d97e61c97305ca9, 0x703d9b3669999266, 0x20c3])))
      (.leaf 0x12724518dc22da87e9)) (.fork (.leaf 0x19a529a4a37)
      (.leaf 0x1d48463918c458503440c8fd432c0b842e08826))) (.fork (.fork (.leaf 0x1735)
      (.leaf 0x24208e022e08901de07501ca07001b3)) (.fork (.leaf 0x1d3f462515f) (.leaf 0x128f))))
      (.fork (.fork (.fork (.fork (.leaf 0x40d5033) (.leaf 0xf3b2de8829))
      (.leaf 0x8b8224067c18405e8170)) (.fork (.leaf 0x1bfb37acdcd)
      (.leaf 0x496112c31f081c20487c91ee07ae))) (.fork (.fork (.leaf 0x13d920947b1)
      (.leaf 0x1bf16665988660974131fca3b)) (.fork (.leaf 0x1f9f58fd621)
      (.leaf 0xefe37ecdc932e8b7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cd0b322cc0b2e)
      (.leaf 0x7e652a23cc4ea53810ccc27f895520a081e)) (.leaf 0x8081f806c81a8062c16c)) (.fork
      (.leaf 0x4144ccd) (.leaf 0x4ad11913cc4e04))) (.fork (.fork (.leaf 0x14d508541d9)
      (.leaf 0x66d8f2a2e9c822)) (.fork (.leaf 0x1f994ad52a1) (.leaf 0x6b34cc2)))) (.fork (.fork
      (.fork (.leaf 0x5d4574f) (.leaf 0x8331fa03cdc95c)) (.fork (.leaf 0x543cfef)
      (.leaf 0x18794a1d0493f68f3137ecccf20cc828))) (.fork (.fork (.leaf 0x542c955)
      (.leaf 0x8335f9c4aa4f373328af5271c8d22330833)) (.fork (.leaf 0x1e75671599d)
      (.leaf 0x15e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ee23b08ea) (.leaf
      (words [0x706c81a8063c17f, 0xc24108b022408882, 0x41090223fc8cf20b, 0xb37c0c8428b090f2,
      0x264498503f3f6cf2, 0xdd3d61c98704a45, 0x20cf83]))) (.leaf 0x14e44ee0f0832c0929)) (.fork
      (.leaf 0x5784b49) (.leaf 0x19c00954205))) (.fork (.fork (.leaf 0xb85089418f)
      (.leaf 0x1d307498f383cb8f103c0cefc3bc8eac3a88b7e2948926)) (.fork (.leaf 0x184549a525f)
      (.leaf 0x19ac28ec90f)))) (.fork (.fork (.fork (.fork (.leaf 0x4af52b9) (.leaf 0x1729))
      (.leaf 0x8f8234069c18a0600176)) (.fork (.leaf 0x6b74ef5)
      (.leaf 0x19a2454d0483bf0df03740cc52938a3b243c815))) (.fork (.fork (.leaf 0x3224903)
      (.leaf 0x1ae86b99ae4)) (.fork (.leaf 0x1ae76245853)
      (.leaf 0xcb62df89ff27b89bc233881c204875d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36fcdb9) (.leaf
      (words [0x42271c95e20b87be, 0x8c7a2e9cb742da8b, 0x718dba3310cc2320, 0x8414d03e3f30dcc3,
      0x1924641171457514, 0x65ae566a19a649f1, 0x1e7170]))) (.leaf 0xa4828f89c9221875a)) (.fork
      (.leaf 0x705ccdd) (.leaf 0x198a6610b7b))) (.fork (.fork (.leaf 0xa0f1edc75d)
      (.leaf 0x4a68dea32f8b9220c082620708151f307c21ee07ae)) (.fork (.leaf 0x1ac553a54cb)
      (.leaf 0x20c54fa92b5491904940f10353cc4f103c18efc3ab0b342348828)))) (.fork (.fork (.fork
      (.leaf 0x7055c11) (.leaf 0x83320c2413cccc)) (.fork (.leaf 0x162145cd11d) (.leaf
      (words [0x3228c4a1028188f6, 0x8b6c2da8b4d2cf0b, 0x830c7f2e10b822df, 0x340c102e3bd4ea23,
      0x5f34e1129e45c905, 0x998555d517245c79, 0x74b5ac96af19b261, 0x1d4874f9d38])))) (.fork (.fork
      (.leaf 0x3bd4a43) (.leaf 0x1e6a7515635541cf313c4ce0c3814cb632c0cad2e30b7f2a189c8253882e))
      (.fork (.leaf 0x1e75707dbf5) (.leaf
      (words [0xb3062417f05d816a, 0x820007ec1c006f81, 0x6875b0954234081, 0x43a80df027e09c62,
      0xc1c57995144af113, 0x20cc79d1])))))))

/-- A part of `db8_116`. -/
def db8_116_72 : Bank ℕ :=
  .fork db8_116_70 db8_116_71

/-- A part of `db8_116`. -/
def db8_116_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x77c1d9) (.leaf 0x23c08dc18805f8174))
      (.leaf 0x48e910e2cc87ab)) (.fork (.leaf 0x5c5ca35)
      (.leaf 0x1e6a74f9d384afd16144b4f3b32c0b842548826))) (.fork (.fork (.leaf 0x138b)
      (.leaf 0x4120df03310814)) (.fork (.leaf 0x1ae7462514b) (.leaf 0x8311f983cb8954)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3f34fcb) (.leaf 0xb84)) (.leaf 0x1bf86b30cc3)) (.fork
      (.leaf 0x665cdbf) (.leaf 0x665186840d0f082dfcb782db8b462cf0b32))) (.fork (.fork
      (.leaf 0x49ec7f1) (.leaf 0x7520e0332b8b85)) (.fork (.leaf 0x1beb583d605)
      (.leaf 0x41250343ce8f1232ecb8f2e14814))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2904a3f) (.leaf 0x4e093783f80eb43620a4c2908a0927f09f2))
      (.leaf 0x173c58410343c20a55)) (.fork (.leaf 0x1f8b2e7cb95) (.leaf 0x1c1e7071c18))) (.fork
      (.fork (.leaf 0x119109541c1) (.leaf 0x5cd902e3c08a55)) (.fork (.leaf 0x1d3f4acd28b)
      (.leaf 0x79adae9623d8663bd0ef23724db22dec955)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58dd635) (.leaf 0x102f4044a34)) (.leaf 0x74c1d263c0cb7e2948926)) (.fork
      (.leaf 0x128940c4fd7) (.leaf 0x74d9d3453f53d33c24cb1))) (.fork (.fork (.leaf 0x4dec8f1)
      (.leaf 0x19b63ca8822)) (.fork (.leaf 0x1c0966cd989) (.leaf 0x383cdfb372495c)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2094823) (.leaf
      (words [0x94063c18a0610180, 0x1ca06c81a706881, 0x8b8224086821007e, 0xc095824c092823e0,
      0x89120bc81a205075, 0x8df036f895a2324, 0x40fcfe23cecf2b38, 0x7e519a34a69049])))
      (.leaf 0x52a137c31d08eb)) (.fork (.leaf 0x12b12ea4b27) (.leaf
      (words [0xbb2e3cb742da8958, 0xf2a3aa0e0f3708c, 0xa091924640fda3cb, 0x16fc585c4a7928a4,
      0xe707519d447065c1, 0x1])))) (.fork (.fork (.leaf 0x9c7064c17f)
      (.leaf 0x17465cf0e0c3808df837b8dd03718dbc36c8da523e87ce)) (.fork (.leaf 0x171f49b5259)
      (.leaf 0x11894124f3b3cc0e052070815)))) (.fork (.fork (.fork (.fork (.leaf 0x49d5273)
      (.leaf 0xa43)) (.leaf 0x7979d3237d4a72251881a)) (.fork (.leaf 0x12b13cb4eab)
      (.leaf 0x58509f3))) (.fork (.fork (.leaf 0xa6724ec887) (.leaf 0x58696185859614)) (.fork
      (.leaf 0x20c55d8d759) (.leaf 0x4a4515d32d8b6b244c8c21fec753))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3304cbf)
      (.leaf 0x79c5d487071c186fd9aef6bb1ac15cc16423bf0dd22dd8b742930a4520b07be))
      (.leaf 0x19ac620104c2e74818)) (.fork (.leaf 0x19a93314c93) (.leaf 0x6fd5acb6ae0b71))) (.fork
      (.fork (.leaf 0x1f99092c237) (.leaf 0x1f9e3cd4bb22a1895a)) (.fork (.leaf 0x1641545d4a7)
      (.leaf 0x7975e59414904940f103532e8b852de881f)))) (.fork (.fork (.fork (.leaf 0x6b7dadd)
      (.leaf 0x7519d3c40c4cac2e00a54)) (.fork (.leaf 0x14c54505119) (.leaf
      (words [0x712914a2a241481a, 0x4eac37b0dea32fcb, 0x780f383c18efc3bd, 0xc6b41ac961e55e65,
      0x1bf])))) (.fork (.fork (.leaf 0xb8929749bd) (.leaf 0x414cdfb333c81f)) (.fork
      (.leaf 0x1d3f704dbeb) (.leaf 0x20ce75210523cc4efe37c0ccd2da895c))))))

/-- A part of `db8_116`. -/
def db8_116_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x924247)
      (.leaf 0x3ab8eac27fc8d2095824208b821a08181f20614171)) (.leaf 0x4a9117837d0cc82e7081b)) (.fork
      (.leaf 0x21f72a1ca7d) (.leaf 0x458512d3810dc232c0b84))) (.fork (.fork (.leaf 0x1d27)
      (.leaf 0x52a137c31d095c254890c24088ed23408c6)) (.fork (.leaf 0x1e75464516b) (.leaf
      (words [0xff254890f2324822, 0xca4a28e8a3128409, 0x24cc862e3cb7829c, 0xe3ab8e0236f8cc53,
      0x4640c8fec3f6cf2, 0x6919146211864125, 0x54513e84afd2a54a, 0x20c35d55730]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x113844d913444c9130) (.leaf 0x1c116b291933bbce01324890b))
      (.leaf 0x11664570d7527c08c4)) (.fork (.leaf 0x79ace05) (.leaf 0x40f0cb9))) (.fork (.fork
      (.leaf 0x176120947cb) (.leaf 0x10113b9ce971f4c783)) (.fork (.leaf 0x19b35d6571d)
      (.leaf 0x4618f3b3a94833))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e04b7f)
      (.leaf 0x116a45911604530fd037388c8)) (.leaf 0x12684978fd43aa0b25)) (.fork
      (.leaf 0x15f3324cc75) (.leaf 0x3aa8ea03580c34))) (.fork (.fork (.leaf 0x187d08dc1fb)
      (.leaf 0x6bb8cdf256882e)) (.fork (.leaf 0x18554e8d38f) (.leaf
      (words [0x2e20507fb1e0c751, 0x8a4e272492922e48, 0x338ccc32acb802df, 0xe3c24ef43bc8eac3,
      0x86540d10323ce0f2, 0x74f1c056b45]))))) (.fork (.fork (.fork (.leaf 0x621d881)
      (.leaf 0x3cd0f2a3a5cc32)) (.fork (.leaf 0x74fd035) (.leaf 0x2de4b71))) (.fork (.fork
      (.leaf 0x176f257c8fb) (.leaf 0x20cd4aa4833)) (.fork (.leaf 0x1d3d6b95abd)
      (.leaf 0x6b44a3f2244887)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927)
      (.leaf 0x414903f3ab8df03330cbb2e1417f)) (.leaf 0x7ce1f1075b)) (.fork (.leaf 0x17692ec4b4d)
      (.leaf 0x1145))) (.fork (.fork (.leaf 0xdb9080419d)
      (.leaf 0x833a0c4413503c40c8fec3f88fd83f38cce)) (.fork (.leaf 0x199d4a5526f)
      (.leaf 0x9fa27c09c826f881c204875b)))) (.fork (.fork (.fork (.fork (.leaf 0x4fad3e9)
      (.leaf 0x1d3e)) (.leaf 0x117c45c8e9f27c88c6)) (.fork (.leaf 0x1d3f3cc4f07)
      (.leaf 0x1abe3c4cef532eca42))) (.fork (.fork (.leaf 0x102f249c8b9) (.leaf 0x3ab8ea42098785))
      (.fork (.leaf 0x1d3d6235865) (.leaf 0xa11))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x382ce09) (.leaf 0x44d4fd03f28daf)) (.leaf 0x13a84e78fde316c7aa)) (.fork
      (.leaf 0xfdf361cd69) (.leaf 0x7029c003bf8efc2de8a4e))) (.fork (.fork (.leaf 0xe951e34783)
      (.leaf 0x3338cc4)) (.fork (.leaf 0x1d4b545d4e5) (.leaf
      (words [0x882068810203c75c, 0xcb6b290094e23248, 0x330cba2e74b8a2de, 0xa3c4ceac3a88cce3,
      0x4940f903c40d4f2, 0x52a54a251714535, 0x79c5e5d7951add6b, 0x1f9c]))))) (.fork (.fork (.fork
      (.leaf 0x1e627981e5e7971e5a) (.leaf 0x20c274d1adc621162c4f5117c)) (.fork
      (.leaf 0x176f464512d) (.leaf 0x5d30dbe36f0a3a243c8f5))) (.fork (.fork (.leaf 0x123b281c9ff)
      (.leaf 0x11924641151452495a2560833)) (.fork (.leaf 0x1f9f751dd29) (.leaf
      (words [0xb206c4194062416c, 0x821708181f806f41, 0xbf0ea0208824a088, 0x440d10323cc0efe3,
      0x5144e612bc457513, 0x3d9a6665199265f9, 0x1e747525c1c70])))))))

/-- A part of `db8_116`. -/
def db8_116_75 : Bank ℕ :=
  .fork db8_116_73 db8_116_74

/-- A part of `db8_116`. -/
def db8_116_76 : Bank ℕ :=
  .fork db8_116_72 db8_116_75

/-- A part of `db8_116`. -/
def db8_116_77 : Bank ℕ :=
  .fork db8_116_69 db8_116_76

/-- A part of `db8_116`. -/
def db8_116_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x61417f)
      (.leaf 0x1c006ff8b952ddc23808d821a086018b)) (.leaf 0x20c379ade63)) (.fork
      (.leaf 0x139128c4a09) (.leaf 0x161640e8f0e))) (.fork (.fork (.leaf 0x20c4830a0c082fa0bc)
      (.leaf 0x18986211870617171252e9262)) (.fork (.leaf 0x1991457513f) (.leaf
      (words [0x1f20708071f30753, 0x8b8a2ddc95a23dc8, 0x148f133338ccc330, 0x75d517525d2d72d4,
      0x7965bf]))))) (.fork (.fork (.fork (.fork (.leaf 0x3b98ee4) (.leaf 0xe0d))
      (.leaf 0x6179854320c904)) (.fork (.leaf 0x129d37b4d7f) (.leaf 0x455914c3f408c8))) (.fork
      (.fork (.leaf 0x10251fc478d) (.leaf 0x40f9034)) (.fork (.leaf 0x185557f55e9)
      (.leaf 0x20cc413104940d4ccc32e8955))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d09f227c09ee) (.leaf 0x414903f3ab8df03330cbb2e14205))
      (.leaf 0x12584938fd83ab09fb)) (.fork (.leaf 0x665cb89) (.leaf 0x4a8c81c))) (.fork (.fork
      (.leaf 0xf2b091c1a7) (.leaf 0x4a8881d)) (.fork (.leaf 0x1aed4ae5273) (.leaf 0x13cc4f293c8))))
      (.fork (.fork (.fork (.fork (.leaf 0x53d54f3) (.leaf 0xa2b)) (.leaf 0x14fc53c8ebf2ce0a0c))
      (.fork (.leaf 0x7e44f2b) (.leaf 0x626988661f0c8828c0955))) (.fork (.fork
      (.leaf 0x117124f48c5) (.leaf 0x12a94a80eac27f88d2)) (.fork (.leaf 0x1f99623d87b)
      (.leaf 0x614cdfb3724a30207c75a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ee87b81ed87b4) (.leaf 0x129f4991260497917136c0dae)) (.leaf 0x7601ce069819c0648175))
      (.fork (.leaf 0xd9b2d0cafd) (.leaf 0x79c5bf145850323810cb02e3ca5f293c888))) (.fork (.fork
      (.leaf 0x7dd080416b) (.leaf 0x17185c38ffc3b40b8c2e08b782db8b4f2d18b3c2cc87c8)) (.fork
      (.leaf 0x139949b523b) (.leaf 0x6fc5bed6b2585c581103f3c4ceff2dd8b74)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45ad165) (.leaf 0x11934528f0c32488c3)) (.leaf 0x18706198db128b8902)) (.fork
      (.leaf 0xffd3b44e95) (.leaf 0x545ca1025547bb))) (.fork (.fork (.leaf 0x1ae520947e9)
      (.leaf 0x45d117245c116c)) (.fork (.leaf 0x1bff5d2d72b)
      (.leaf 0x57c95e82e08b782d18b3c2cc87c4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3148c50) (.leaf 0x58d4f3631bcc33)) (.leaf 0x5c797142d3c7ce)) (.fork
      (.leaf 0x174732ecc7f) (.leaf 0x4f593cc2cd0a08))) (.fork (.fork (.leaf 0x19c50954205)
      (.leaf 0x1d3237d4a72251881a)) (.fork (.leaf 0x1bfd4f253ab) (.leaf 0x160c23c47c5)))) (.fork
      (.fork (.fork (.leaf 0x664d98f) (.leaf 0x13e24f60fe3)) (.fork (.leaf 0x8315051)
      (.leaf 0x117f45c0ea527d48c9))) (.fork (.fork (.leaf 0x1ab3247c915) (.leaf 0x3bf8ef4)) (.fork
      (.leaf 0x1e6d6ba5acb) (.leaf 0x6fddaed65f94e94120f3137c0cbb31f0c722e38815))))))

/-- A part of `db8_116`. -/
def db8_116_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x814203) (.leaf
      (words [0x206c8194062416b, 0xc25408e0236086c2, 0x91095822448141d6, 0x3330cbb2cf0b322,
      0x9a44a6905240fcdf, 0x7e51]))) (.leaf 0x126044d0db032107d5)) (.fork (.leaf 0x18952a14a2b)
      (.leaf 0x1167458512d449103a3f409ef))) (.fork (.fork (.leaf 0x1613)
      (.leaf 0x3ce0f2e3c40f063bf0ef23ab0ea208f8234069c18a0600176)) (.fork (.leaf 0x1d2b45cd161)
      (.leaf 0x1d2b666560d4a2117c458111a3f44c7c2e288f123208c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x404d011) (.leaf 0x66652684594dba36e0931242c8c8)) (.leaf 0x1c1e6bc8cdf2578832))
      (.fork (.leaf 0x1ae93814dc9) (.leaf 0x667199236ec90c))) (.fork (.fork (.leaf 0x13a11fa47ad)
      (.leaf 0x3720dbe36d0b78)) (.fork (.leaf 0x1e6f58fd615) (.leaf
      (words [0xce20cc824207c75d, 0x89ee26fc955243c8, 0x24cb7e2dc4a4428e, 0xb37d8dc636f8cb63,
      0xef53ab0ea23810df, 0x40f063c10f023bf0, 0x41250323f28f313c, 0xbf66999924a29244,
      0x1c196fa9ade6b21a, 0x2f9f947529d3c74d, 0x20c08])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a1ca85) (.leaf 0x65f18504070ef02e08b782dacb3c2cc87e8))
      (.leaf 0x176858f0f343820a87)) (.fork (.leaf 0x40cccb1)
      (.leaf 0x1050411903c40c8fec3f88fd8094824806c41940628180))) (.fork (.fork
      (.leaf 0x129f08e41c9) (.leaf 0x198e40b8f022e047fa)) (.fork (.leaf 0x1e774add291)
      (.leaf 0x1d2c3c48df032ec814)))) (.fork (.fork (.fork (.fork (.leaf 0x5cf5739) (.leaf 0x117c))
      (.leaf 0x20bc7e40f2f)) (.fork (.leaf 0x14ef40fcfef) (.leaf 0x12b44a20fda257c833))) (.fork
      (.fork (.leaf 0x52ec905) (.leaf 0x3f68fd0)) (.fork (.leaf 0x1e6366b5997)
      (.leaf 0x7e8dc1e4520fec3cece0e3330b462cf0b3229149f52554832207881c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x23248c7)
      (.leaf 0x1af26bc0b6a2910a4228c48241d6c256095021008381fd06c81a8063c17e))
      (.leaf 0x14d64ea8efa373891d)) (.fork (.leaf 0x14cb2dacb39) (.leaf 0x25106cc1940628180)))
      (.fork (.fork (.leaf 0xb250714189) (.leaf 0x162a5880f383cb8f103c18efc3bc8ec93ab0ea22d108ec))
      (.fork (.leaf 0x17634ad5259) (.leaf 0x1bf4414cf083bd0ea437e0df1333cb82257081e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4aad2a9) (.leaf 0x171e)) (.leaf 0x79c1d44382ca84256082c))
      (.fork (.leaf 0x1ac93c44ef5) (.leaf 0x6fb198a65fd2a845a903e3f44f133314cbb))) (.fork (.fork
      (.leaf 0xbb12564891) (.leaf 0x667999c6661996)) (.fork (.leaf 0x1ad361f5853)
      (.leaf 0x2e2ca5f249c887))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x369cda5)
      (.leaf 0x4a448fb234c7cf)) (.leaf 0x2180838195)) (.fork (.leaf 0x6fd4cbb)
      (.leaf 0x7e81e58794904237c4cc52038807))) (.fork (.fork (.leaf 0x933201c753)
      (.leaf 0x1d4440d4caa2df8a52)) (.fork (.leaf 0x199d53a54bf) (.leaf
      (words [0x7b29cca2a230881a, 0xef23a78cce32e8b, 0x5e11684594fcd3bd, 0xb6b2199c61c117c4,
      0xe566fd5ae66b75ac, 0x79a9]))))) (.fork (.fork (.fork (.leaf 0x1c0a7021c067011c02)
      (.leaf 0x1f9a7e41047)) (.fork (.leaf 0x15f144f511d)
      (.leaf 0x1ac96b0504940fcf133bf0b842e08b78))) (.fork (.fork (.leaf 0x36f4a3b)
      (.leaf 0x79c1e68799912a3f30f0e3a80cb030acb8f271c8c2)) (.fork (.leaf 0x1e6b704dbf5)
      (.leaf 0x2244254090824008e021807ec1c806c01ad06a01a6067819c065019205d416a))))))

/-- A part of `db8_116`. -/
def db8_116_80 : Bank ℕ :=
  .fork db8_116_78 db8_116_79

/-- A part of `db8_116`. -/
def db8_116_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x74c1cf)
      (.leaf 0x414903f3ab8df03330cbb2e14219072419505dc16b)) (.leaf 0xeaa3a80d6030d0785)) (.fork
      (.leaf 0x57d4a45) (.leaf 0x103b29748f623b0887))) (.fork (.fork (.leaf 0x1285)
      (.leaf 0x31d0b4823c07c4)) (.fork (.leaf 0x1adb45ed149) (.leaf
      (words [0x1c20487fc1f30785, 0x9f22410902233c8, 0xd48a312840a0627f, 0x631f0c722e10b6c2,
      0xdae3320c903220c8, 0xc0fec3f88ef536c0, 0x4e3128c4a2905340, 0xe583951152f14ba,
      0x585a61417555ce57, 0xb25abc66b5866619, 0x83220be74f9d2a6]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3cc4f2d) (.leaf 0xb8f20a481f)) (.leaf 0x6fc1ac440e0cbb24c0804)) (.fork
      (.leaf 0x19813724dbf) (.leaf 0x496124e3ab09f9))) (.fork (.fork (.leaf 0x493c7c5)
      (.leaf 0x20c274d1adc4f5117c4138df629cc81a)) (.fork (.leaf 0x1ad158855f9)
      (.leaf 0x20cc6b5514b41250353830ccc2908832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28c4a2f) (.leaf 0x7529ac04a3118640c8dc832c0b842dc49f5))
      (.leaf 0x5cb16004090ef83730a4b)) (.fork (.leaf 0x1d452ec4b7f)
      (.leaf 0x20ce831105340f10323fb0fe23f60cce))) (.fork (.fork (.leaf 0x116708ac1bd)
      (.leaf 0x52a8a11)) (.fork (.leaf 0x1d2b4a7d28b) (.leaf 0x1adc4f24df13724cc5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x16245889620587961c) (.leaf 0x113c)) (.leaf 0x1c086ff8ef92de0a4c))
      (.fork (.leaf 0x461cfd1) (.leaf 0x79b1e6a5d7d63540fcf13))) (.fork (.fork
      (.leaf 0x12a525148cd) (.leaf 0x83359c062552a94a7525e383cccf3328c532ecc9ff27208d3)) (.fork
      (.leaf 0x1bf76675989) (.leaf 0x1fa03cd8e0f257c833)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x207881c2068818) (.leaf
      (words [0xb3065018a062017e, 0xc21008101c006f81, 0x24ca370918236088, 0x23fb0fe237c0dbe3,
      0x171450905040f103, 0xb5abf67199a34645, 0x1bed6b]))) (.leaf 0x445910c3a80d7431208c9)) (.fork
      (.leaf 0x118d2ec4b1b) (.leaf 0x671989a3ce8832))) (.fork (.fork (.leaf 0x93b08cc175)
      (.leaf 0x1bfc6b410443330cc532e0cae3240c8631f0c7224f0810)) (.fork (.leaf 0x160d4a2524d)
      (.leaf 0x1291496912c31f09ff23d88f42070812)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12644989260497925c) (.leaf 0x19b3)) (.leaf 0x7949d2637b4a6624e880e)) (.fork
      (.leaf 0x12893c14eab) (.leaf 0x8d1))) (.fork (.fork (.leaf 0xa37242c889)
      (.leaf 0x53e14f653d14f2)) (.fork (.leaf 0x1f895d5574b)
      (.leaf 0x1e583cc0f043c08dfb3724ccf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x32c4cad)
      (.leaf 0x40f8e05)) (.leaf 0x199661a8b8d)) (.fork (.leaf 0x198f32acc8d)
      (.leaf 0x20c279adade6b69ad858b904e410ccce207c751))) (.fork (.fork (.leaf 0x1d490954225)
      (.leaf 0x1bfc3bfcb76292891e)) (.fork (.leaf 0x15e952f54a9)
      (.leaf 0x74d5acb58310523bd0ef237e8dc936c8ccf32c4b852decb49293c95c)))) (.fork (.fork (.fork
      (.leaf 0x6b4dad1) (.leaf 0x1c1e70510252de8a4e)) (.fork (.leaf 0x13d545f510f)
      (.leaf 0x1ae56b253a03fb0f122e3cb32243c905))) (.fork (.fork (.leaf 0xaf527249bf)
      (.leaf 0x174c2d388f6)) (.fork (.leaf 0x1d317015be7) (.leaf 0x103e3c4cdf0))))))

/-- A part of `db8_116`. -/
def db8_116_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8e4237) (.leaf
      (words [0x8a062018405f816b, 0x81f906b419e06501, 0x8d8224088c218080, 0x424088cf20602380,
      0xa4a28a8932247c90, 0x88df037accbb324c, 0x40e8f383cb8efc3a, 0x9f4a4526445c5044,
      0x9abf61c98704a952, 0x1be86b1]))) (.leaf 0x4a6916e37a8cbe2e48811)) (.fork
      (.leaf 0x1e5d29c4a5d) (.leaf
      (words [0xc9224483320b87ce, 0x4b84297ca2c25788, 0xc20e0a32c0c8230d, 0xe461d1613cb0f2a3,
      0xc27529d485d8918, 0x2])))) (.fork (.fork (.leaf 0x1ae3)
      (.leaf 0x2830a02271895c254890c24088d02318887)) (.fork (.leaf 0x1e6b461d16b) (.leaf
      (words [0x7028a88c2207c7c2, 0x8fd63f50dfb36b8a, 0x11903c40c8fec3f8, 0x457993d44a950524,
      0xadc66c1999621988, 0x220c282f9d3274c1, 0x83]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x4465117) (.leaf 0xc91)) (.leaf 0x103e40d0d69)) (.fork (.leaf 0x7504e03)
      (.leaf 0x5d0173623d07c8))) (.fork (.fork (.leaf 0x172d1fc47c9) (.leaf 0xedb3a54783)) (.fork
      (.leaf 0x19935cf571d) (.leaf 0x74f1d384ac9184457503f40d0f3b3a94dfb3330cb132b8b842e088c9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2de8b782dd8b74)
      (.leaf 0x79c564259008ea20bc7c41f087be)) (.leaf 0xdb836b8d683578aff)) (.fork
      (.leaf 0x129132d4c51) (.leaf 0x6148dc9324cb6b))) (.fork (.fork (.leaf 0x185d086c1fb)
      (.leaf 0x6b30cc3)) (.fork (.leaf 0x17314eb5387) (.leaf 0x1d49457ce0e3830832)))) (.fork (.fork
      (.fork (.leaf 0x61a5867) (.leaf 0x95a25408bb2248888)) (.fork (.leaf 0x1c054135025)
      (.leaf 0x18554a812874124f313bc8dfb3724dbc333cc892dc0812))) (.fork (.fork
      (.leaf 0x172d24748f5) (.leaf 0x8cc2308890)) (.fork (.leaf 0x1d2b6b55abf)
      (.leaf 0x79d5ac8414cf082e3c81e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x243490b) (.leaf
      (words [0xb2067c19405fc16a, 0x222081820407e81, 0x5075b0950236089, 0xc24208ff209081f2,
      0xb7e2dc4b3c2910a2, 0xc0dbe32d8c8e3230, 0x3bd4e9e3838e0c37, 0x614110fdb3cecf2b,
      0x19a366618794a952, 0x41af06b2dac8669, 0x830de637]))) (.leaf 0x7b01e206c01a6067017f)) (.fork
      (.leaf 0x173d2e14b53) (.leaf 0x4e24902))) (.fork (.fork (.leaf 0xcd50924195)
      (.leaf 0x164258e1050411903c40c8ff33fb0fe23f60fce31d0b48)) (.fork (.leaf 0x197f49e526d)
      (.leaf 0x5c6170e3ff0ed02e30b822de0b4f2d18b3c2cc87c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13d64f513d24f413ce) (.leaf 0x832)) (.leaf 0x37d8dec3584afe)) (.fork
      (.leaf 0x7494f05) (.leaf 0x7af))) (.fork (.fork (.leaf 0xfcb230c8b9)
      (.leaf 0x82620708121f307c21ee07ae07181bc0678194062816b)) (.fork (.leaf 0x1d2d61e5861) (.leaf
      (words [0xf224c88720cc806, 0x8b3e2cc8a13249c9, 0x83cdee2e24b782d1, 0x940e8fda3cb0f2a3,
      0x2b4491116744e111, 0x8d98f662d85f5451, 0x795daec66])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf7) (.leaf 0x4ae103e374ccba2e3c8ce)) (.leaf 0x11524520fcc31248c4)) (.fork
      (.leaf 0xea935f4d5f) (.leaf 0x6b713c937c4dc93314b6e))) (.fork (.fork (.leaf 0x333c81d)
      (.leaf 0x7511050411903c40c4fec3f88fd83f38caa2df8a52)) (.fork (.leaf 0x1d3553ed4e1)
      (.leaf 0x8315e6b7975bf56b75ad1412503c40d4f313c18ef43810b7b27208c22240814)))) (.fork (.fork
      (.fork (.leaf 0x752dd47) (.leaf 0x19ba669999265f95f04e61140)) (.fork (.leaf 0x174f45d512d)
      (.leaf 0x20c882f90533320b842e08a67295493b249c891))) (.fork (.fork (.leaf 0x114d29149f5)
      (.leaf 0x12824a0127c)) (.fork (.leaf 0x20cf707dc0b) (.leaf
      (words [0x2e08a020d06ec18b, 0x7cc092824608d42, 0x47489120bc8291fc, 0x36f8cbb3238b8e2,
      0xea5382ce053808df, 0x11171412503f3f30, 0x61618554e612b046, 0xf66919a36649984,
      0x1f9979c5c])))))))

/-- A part of `db8_116`. -/
def db8_116_83 : Bank ℕ :=
  .fork db8_116_81 db8_116_82

/-- A part of `db8_116`. -/
def db8_116_84 : Bank ℕ :=
  .fork db8_116_80 db8_116_83

/-- A part of `db8_116`. -/
def db8_116_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6cc1b1) (.leaf
      (words [0xfa07241b3065416b, 0x482f20a425108641, 0x8a895425488cf224, 0xc3220c862e14a2c2,
      0xfd63cc0dfe36c0c8, 0x7d28249911714574, 0x624185d61412b44a, 0x1f9974b5c0f])))
      (.leaf 0x1c806f816d)) (.fork (.leaf 0x14bd28c4a13) (.leaf 0x1e6a5d00f1332ecb8f))) (.fork
      (.fork (.leaf 0x1147) (.leaf 0x6c01a60670192062017e05d016a)) (.fork (.leaf 0x1abd4575149)
      (.leaf
      (words [0xf2243c8f723d0815, 0xa4428e8a3127f09, 0x830dbe36f0cc4293, 0xe40f0fd63c4cef53,
      0x99361e58654af103, 0x74b5ad16665]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c14f03)
      (.leaf 0xcb7)) (.leaf 0x6fa1abc40c0cab24a07fc)) (.fork (.leaf 0x18553724db5)
      (.leaf 0x44b4da631e8b4e))) (.fork (.fork (.leaf 0x45147e9) (.leaf 0x1bf46fa8dd23740a4c))
      (.fork (.leaf 0x199358455f1) (.leaf
      (words [0x23b48892050812, 0x8a36256890e24309, 0xde8b422928a44290, 0x32f8caa3224c7a2,
      0xdd33738dc636e8cc, 0x88eee3830dfe37ec, 0x413104940ed0353f, 0x1558115f04e3924e,
      0x587261c185a58616, 0x6b5992662597a61e, 0x6ff9bea6b79adc6, 0xf9474c9d287049c0,
      0x20c8830d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x281ca05) (.leaf
      (words [0x8f062017e05b416a, 0x22207e81b206541, 0xa475b0950236089, 0xb2cf090f23fc8cc2,
      0xfe23f40f2b37c0cb, 0x9189457504940fc, 0x61e585d4a9529f4a, 0xf06b2d9a3667598b,
      0x830de717025a]))) (.leaf 0x170c5780a2f)) (.fork (.leaf 0x1ae52ea4b6d)
      (.leaf 0x79a9d3e37fcdf837b8dd03718dbc36c8952))) (.fork (.fork (.leaf 0x104f08fc1b3)
      (.leaf 0x5378f0232a8927)) (.fork (.leaf 0x1c054a9527d)
      (.leaf 0xccc3308cae3240c8631f0c72085820c06c819305d816c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57c55ed) (.leaf 0x1259)) (.leaf 0x19ac6688ee528d0908)) (.fork (.leaf 0x111b3fbcfd1)
      (.leaf 0x5cf173a5ce0f0323d8785))) (.fork (.fork (.leaf 0x125123c48d3)
      (.leaf 0x8335add4aa4af42720833)) (.fork (.leaf 0x1ad3669d97f)
      (.leaf 0x3bd0dfb3724db2293ca30)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f7c7dd) (.leaf 0x66748ff088820506c01a6064818805f816a)) (.leaf 0x2830a022718889))
      (.fork (.leaf 0x3f8cb35) (.leaf 0x1e714ac916140f8fce3a90e043808cb02e10a5f27d095f209875c)))
      (.fork (.fork (.leaf 0x8b906c4175) (.leaf 0xf383cb8f103c18eac3a88cca3300c332bd09c8)) (.fork
      (.leaf 0x14df4a1d241) (.leaf 0x40fcf313c4ce03)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4625187) (.leaf 0xc87)) (.leaf 0x6b29ac03714a44)) (.fork (.leaf 0x45b4e9f)
      (.leaf 0x14b24e18c7e23e88f8))) (.fork (.fork (.leaf 0x1e552044807) (.leaf 0x4af92bc4ae12b6))
      (.fork (.leaf 0x1d355d6573b) (.leaf 0x830dc05542d4fa446104d3fb0fdb3bbceae3a5cb3c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x321cc83) (.leaf 0x1e7540f8f3b3c20e0532e895f2550829))
      (.leaf 0x662185c3bf0b77)) (.fork (.leaf 0x187132ecc87) (.leaf 0x53852474460b3c284c8c9)))
      (.fork (.fork (.leaf 0x1bf108a4215) (.leaf 0x4f40eb52cb8a02)) (.fork (.leaf 0x1e694f753bf)
      (.leaf 0x7989d3d414904940d4cbb)))) (.fork (.fork (.fork (.leaf 0x66ed9b9)
      (.leaf 0x189662310093210a2c)) (.fork (.leaf 0x137d4495111) (.leaf 0x129027fc8d3))) (.fork
      (.fork (.leaf 0x1d2524ec929) (.leaf 0x12a53324b9d)) (.fork (.leaf 0x1fa16bbdacd) (.leaf
      (words [0x93291490523dc815, 0x8efe3830df036c8c, 0x19563f53a50483cd, 0x86b45ac86afd97e6,
      0x7e59e6c74f9d3])))))))

/-- A part of `db8_116`. -/
def db8_116_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x86c219) (.leaf
      (words [0xc6065018a05dc16b, 0xc23808d822408641, 0x92089120bc8141d6, 0x23808df032ecb7e2,
      0x291457504940fcfe, 0x1f946fc1ac66b11]))) (.leaf 0x12824558dd22de87f3)) (.fork
      (.leaf 0x1adb29cca41) (.leaf 0x118f44b4fcb))) (.fork (.fork (.leaf 0x186b)
      (.leaf 0x48f11102cd0830209881c20487cc1f087ab)) (.fork (.leaf 0x1d49464d15f)
      (.leaf 0x6b24fda3bf0ef52e10a31)))) (.fork (.fork (.fork (.fork (.leaf 0x411d043)
      (.leaf 0x6b28b7a)) (.leaf 0xb8a2e00aff26f8892)) (.fork (.leaf 0x1c113804dcf)
      (.leaf 0x15ec3fc8ec62e30b822de0b6e2d24b3c2cc87be))) (.fork (.fork (.leaf 0x14f3203c7b5)
      (.leaf 0x198865f8c84320890c)) (.fork (.leaf 0x18535ca5713) (.leaf 0x37ecdc932ecb7a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cfcb3b) (.leaf 0x74d929e45c90533a88dfa333ccbb))
      (.leaf 0x90823f88b8224c750)) (.fork (.leaf 0x11353214c49) (.leaf 0x491911a2cf87b8))) (.fork
      (.fork (.leaf 0x15fb083c1e9) (.leaf 0x4ea0fde316c7aa)) (.fork (.leaf 0x20c34acd2ab)
      (.leaf 0x4f64952)))) (.fork (.fork (.fork (.leaf 0x5db5769) (.leaf 0x94024606cc192062017e))
      (.fork (.leaf 0x1847404d009) (.leaf 0x1bfe37ecdd3333cb78))) (.fork (.fork
      (.leaf 0x15f924548ed) (.leaf 0x27e89f027209be)) (.fork (.leaf 0x20c366ed9b1)
      (.leaf 0x19a8669917136e8cbf3208c32)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23dc8f5) (.leaf
      (words [0x608101b1065417f, 0xc25408d822408882, 0x3fc8c222447cc1d6, 0x52cf0b3228dc9f82,
      0xea537c0cbb31f0c3, 0x7513440fcfd03be0, 0x66519924a4518945, 0x830dac66b11998])))
      (.leaf 0x14f44f20dec330093b)) (.fork (.leaf 0x16172e2cb45) (.leaf 0x1ab1409491d))) (.fork
      (.fork (.leaf 0xc3506a4195) (.leaf 0x20c87e70f3b3cb8f103c18efc3bc8eac3a88bb02a10958)) (.fork
      (.leaf 0x18714a55263) (.leaf 0x8d223388cc)))) (.fork (.fork (.fork (.fork (.leaf 0x4e3d38d)
      (.leaf 0xe03)) (.leaf 0x8f823406b418a0600176)) (.fork (.leaf 0x1bed3c24eff) (.leaf 0x7b9)))
      (.fork (.fork (.leaf 0x36fc90d) (.leaf 0x74b1d2a74a1d24)) (.fork (.leaf 0x1bf761cd85f)
      (.leaf 0x795cdfb3724b8b221881f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3724dc7)
      (.leaf 0x116d)) (.leaf 0xb7a2dc0af5)) (.fork (.leaf 0x1d453374cab) (.leaf 0x93324a4889)))
      (.fork (.fork (.leaf 0xa67203c75b) (.leaf 0x6f9902e3330cc232e0cad3240c8631f0c7224987fa))
      (.fork (.leaf 0x1beb53954d3)
      (.leaf 0x20ce79b1e5d79652bc40f903c383cdb232e8b8a2e149c7230c82c)))) (.fork (.fork (.fork
      (.leaf 0x74b5d2b) (.leaf 0x82420407fc1fa07d41f007ac)) (.fork (.leaf 0x163f463d121) (.leaf
      (words [0x2c27d090a23ec81f, 0x8c8c2e10b822d34a, 0x800dfb3330cc232e, 0x2450112d414903e3,
      0x7615cf173a5c5514, 0x1d4074dd9996195])))) (.fork (.fork (.leaf 0x110f281c9f5)
      (.leaf 0x74f9d3c37fca8729f0a532578958254895020b0826)) (.fork (.leaf 0x1f997055c01) (.leaf
      (words [0x9c0650192062416a, 0x81c006f81b306b41, 0x94822c089022207d, 0x22244824205075b0,
      0xe0237c0cbb28b08c, 0x2503f3f88ea03a78, 0x665199245c515d41, 0x7e51d3d66a19a6])))))))

/-- A part of `db8_116`. -/
def db8_116_87 : Bank ℕ :=
  .fork db8_116_85 db8_116_86

/-- A part of `db8_116`. -/
def db8_116_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7c81f007b81ec)
      (.leaf 0x414903f3ab8df03330cbb2e14219065416b)) (.leaf 0x491911a2cf87b7)) (.fork
      (.leaf 0x5cc4a4f) (.leaf 0x79a92be459d16144b503b3ceccb82e30826))) (.fork (.fork
      (.leaf 0x14a1) (.leaf 0x20c082620708121f307c21ee07ae07181bc0678194062816d)) (.fork
      (.leaf 0x1bed4585157) (.leaf 0x20cd7061c09)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f90fe23f80fde) (.leaf 0x104d)) (.leaf 0x7019ada4138ccb251881a)) (.fork
      (.leaf 0x19bd3814dbf) (.leaf 0xa3a28d8a34))) (.fork (.fork (.leaf 0x4a8c81b)
      (.leaf 0x83320c27e81f96413904c3330cc2)) (.fork (.leaf 0x1d1f585d60d)
      (.leaf 0x61c18663bf8efc374cdb23248b7a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2934a49) (.leaf 0xdfa37d8df4)) (.leaf 0x174a587904237a8a69)) (.fork
      (.leaf 0xd7d3144c29) (.leaf 0x20708121f307c21ee07ae07101ba06701920620171))) (.fork (.fork
      (.leaf 0x126307ec1c9) (.leaf 0x5d78f2a37f8a7d)) (.fork (.leaf 0x1e594a7d295)
      (.leaf 0xdf1333ccc52de0a42)))) (.fork (.fork (.fork (.fork (.leaf 0x5c5570f) (.leaf 0xfcb))
      (.leaf 0x74c1d263c24b7e2948926)) (.fork (.leaf 0x4adcfdb) (.leaf 0x10493cc4f09381481e)))
      (.fork (.fork (.leaf 0x4e74913) (.leaf 0x1f9f4ae52a93aaccc42bd4a85271c8cc)) (.fork
      (.leaf 0x1d2b669d993) (.leaf 0xe0e3724833)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20cc82d) (.leaf
      (words [0xb1067c194062817f, 0xa42095021008381, 0x838e0c3720b71291, 0x6bb5adc6b20eee3,
      0x1af]))) (.leaf 0x14aa4df88f9)) (.fork (.leaf 0x13a92dd4b2f)
      (.leaf 0x1e7040c8f31383ccb02e10833))) (.fork (.fork (.leaf 0xa37080c181)
      (.leaf 0x1e5474a0e0c3808df837acdd03718dbc36c8a6824f0810)) (.fork (.leaf 0x17334a0d25b)
      (.leaf 0x19b66604c8c2deca3b)))) (.fork (.fork (.fork (.fork (.leaf 0x128c4a292884a19284)
      (.leaf 0xef5)) (.leaf 0x7989d3637ec81e)) (.fork (.leaf 0x15d93b44ec7)
      (.leaf 0x74b1abe6ae0f1337c4dc93314b6e))) (.fork (.fork (.leaf 0xb27233c893)
      (.leaf 0x5cf173a5ce1736)) (.fork (.leaf 0x19a561e5847) (.leaf 0xf313814dfb257881f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3334cc9) (.leaf
      (words [0xfb23e082c1f307be, 0x4cb12dd8b6b29148, 0x14103e3bf0ef4372, 0x44625171448911c4,
      0xad36b2d76c590962, 0x79c186fd5aef6bb1, 0x79c5d3d70]))) (.leaf 0x19bc6240f302e9c828)) (.fork
      (.leaf 0x6afccb1) (.leaf 0x7fb1d6c751))) (.fork (.fork (.leaf 0x8871d6c751)
      (.leaf 0x12b03f6cc522c989fa)) (.fork (.leaf 0x175553f54ad) (.leaf
      (words [0x6d255489120a081f, 0x8b932e28b842decb, 0x830e0437ecdd232e, 0x940d4fec3cc4ef43,
      0x99c61c128745b104, 0x49c0e6fd9ae66b2d, 0x79add3d74ddc1470, 0x8301fa3]))))) (.fork (.fork
      (.fork (.leaf 0x6bc5aef) (.leaf 0x79c9e6840e4cb62e28a5e)) (.fork (.leaf 0x14d9455511b)
      (.leaf 0x7959ad56b2598b614504937c0dbc3220c862e08a4528e8a312824905))) (.fork (.fork
      (.leaf 0xbb12a149bd) (.leaf 0xb4c2d08afc2930a422840a0627f09f2)) (.fork (.leaf 0x1d4b707dbed)
      (.leaf 0x1d3d4ad0a4a27e88c22240829))))))

/-- A part of `db8_116`. -/
def db8_116_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x954251)
      (.leaf 0x8331e747525c1c66755144afd1913ab8dfb36f8a3a27fc8d2207c255081416a))
      (.leaf 0x4ab918237f8cd22e98825)) (.fork (.leaf 0xcab2dfcaf3)
      (.leaf 0x79c5adc6b29ac86b0197e4efd1673bc0dc32db0b6a))) (.fork (.fork (.leaf 0x1f93)
      (.leaf 0x170e57890063b68dae2930a4228e0a312840a0627f09f2)) (.fork (.leaf 0x1f9f463d171)
      (.leaf 0x664d71c36f8dbc28e89f5243c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x114c45291484519144) (.leaf 0x1aca4a451934590c92)) (.leaf 0x13bc4ec8d8728087aa))
      (.fork (.leaf 0x1f993814df1) (.leaf 0x20c44af904940c8f3b3838dfb27f09f2232481f))) (.fork
      (.fork (.leaf 0x186f201c7d5) (.leaf 0x2938a44)) (.fork (.leaf 0x1adf5d65727)
      (.leaf 0x1bf66b79278455d04940fcf313bfcea437ecdd23308cb12e10815))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e34b8b) (.leaf 0xdeb)) (.leaf 0x13984e38fe22cc47ae)) (.fork
      (.leaf 0x161732dcc71) (.leaf 0x79a92b23cc4dfe2554822))) (.fork (.fork (.leaf 0x1981083c205)
      (.leaf 0x5380d9328387b6)) (.fork (.leaf 0x19894eb5399) (.leaf 0x4f593d44f48df6280c9c9))))
      (.fork (.fork (.fork (.leaf 0x625d895) (.leaf 0x118a4600fcf)) (.fork (.leaf 0x1e63414d03f)
      (.leaf 0x189a61c14ba4af0f313bd4e043720c882dc09fc23f8832))) (.fork (.fork
      (.leaf 0x1897256c901) (.leaf 0xdf637b0afe)) (.fork (.leaf 0x1d496bc5abf)
      (.leaf 0x1d2b7009ada6b61ac065f904940fcf133ab0dd332c4815)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x254494f) (.leaf 0x320c8ff08081f706c81b0067018f062017e05b016a))
      (.leaf 0x2d30b422bf09bd)) (.fork (.leaf 0x6184b81) (.leaf 0xfcf))) (.fork (.fork
      (.leaf 0xded08d419f) (.leaf 0x4978dae32087d3)) (.fork (.leaf 0x19c54afd26d)
      (.leaf 0x4aa129e3ce0f2e3c40f063bf0ef23aac9fc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x531d4c5) (.leaf 0xa4f)) (.leaf 0x4a9929c3aa4b2627e88ce)) (.fork (.leaf 0x796cf0d)
      (.leaf 0x103f3cecf133828e08))) (.fork (.fork (.leaf 0x443c8c9)
      (.leaf 0x49b914236f8c92209881c20487df1f307c21ee07ae)) (.fork (.leaf 0x1e5961f5873)
      (.leaf 0x185237ecdc936fccc232d8a3b27d490e1d74753))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a84e9f) (.leaf 0x103e32e8b8f)) (.leaf 0x14d45328fe8319c7b4)) (.fork
      (.leaf 0x101b370cd69) (.leaf 0x14d44eb4dd3))) (.fork (.fork (.leaf 0xee71f7c785)
      (.leaf 0x6ff9ad24118cc43308812)) (.fork (.leaf 0x1f97542d4f7)
      (.leaf 0x70210503bd4dfb3724ccc)))) (.fork (.fork (.fork (.leaf 0x79ade69)
      (.leaf 0x20c881e1f387ba)) (.fork (.leaf 0x18654575135) (.leaf 0x7974b4223a87be))) (.fork
      (.fork (.leaf 0x125f28ac9f9) (.leaf
      (words [0xef2348889208875b, 0x8b842d18a4c27fc9, 0xc8fda383ccb032b, 0xc464919045451214,
      0x76858595f84af528, 0x7501aee6b19]))) (.fork (.leaf 0x20c57505d37) (.leaf
      (words [0x94063818905b016a, 0x81c806c81ac06641, 0x86020607e01f6072, 0x1092822c088821a0,
      0x95a2560954233c89, 0xecc8e2df8a4428dc, 0x3bf0eae37c0dae32, 0x9144d104940fd032,
      0x199254513984a692, 0x71c0f6bb99a6665, 0x833df9479c5d3d7])))))))

/-- A part of `db8_116`. -/
def db8_116_90 : Bank ℕ :=
  .fork db8_116_88 db8_116_89

/-- A part of `db8_116`. -/
def db8_116_91 : Bank ℕ :=
  .fork db8_116_87 db8_116_90

/-- A part of `db8_116`. -/
def db8_116_92 : Bank ℕ :=
  .fork db8_116_84 db8_116_91

/-- A part of `db8_116`. -/
def db8_116_93 : Bank ℕ :=
  .fork db8_116_77 db8_116_92

/-- A part of `db8_116`. -/
def db8_116_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5ec175)
      (.leaf 0x45c4df008e023607101bd064818b062016d)) (.leaf 0x1fa379bde57)) (.fork
      (.leaf 0x4dd4a03) (.leaf 0x27fc8f1234c7c5))) (.fork (.fork (.leaf 0x1fa27e81f9e7e71f9a)
      (.leaf 0x13e84f513c04eb13984e1123a)) (.fork (.leaf 0x197d452513f) (.leaf
      (words [0xf122e88071f10751, 0x8a4a28409f224288, 0xdb0b482d18b3c2cc, 0x53330c883218b842,
      0x5f457c929f40f8ef, 0x7974c58a560d57e9, 0x6b05884619986061, 0x74ddd346ff5ac9]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x3b48ed0) (.leaf 0x1e6b)) (.leaf 0x172a5c80c7d)) (.fork
      (.leaf 0x124d3674d7f) (.leaf 0x19a54108a37))) (.fork (.fork (.leaf 0x10091f5478f)
      (.leaf 0x74ddd2a3c20b82)) (.fork (.leaf 0x184757bd5e5)
      (.leaf 0x1e6374b1191452105240f4dfb3720ccc32e881e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26f89bc) (.leaf 0x20c337c0b3c2cc882f095023608081f806c81b1065018a0624180))
      (.leaf 0x112e4490fd03a909ef)) (.fork (.leaf 0x660cb77) (.leaf 0x66b19a228d0908))) (.fork
      (.fork (.leaf 0xf0d08a41a7) (.leaf 0x129a37a8cbe2e4880f)) (.fork (.leaf 0x1adf4aa5277)
      (.leaf 0x17465d11740)))) (.fork (.fork (.fork (.fork (.leaf 0x53954e1) (.leaf 0x1727))
      (.leaf 0x13d24f20eb52cc0a04)) (.fork (.leaf 0x1e6f3cd4f13) (.leaf 0x7959741585d04940fcdf1)))
      (.fork (.fork (.leaf 0x114524548c9) (.leaf 0x2e4c9bd2244889)) (.fork (.leaf 0x1f8b620d879)
      (.leaf 0x701560554014fa53814d852c0fec207c7bb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ec07ae1eb07aa) (.leaf
      (words [0x8a062017e05d816a, 0x1b306b41a606541, 0x89022208641fa072, 0xa095424709082400,
      0xa2a27fc954254881, 0x58cb63238c883218, 0x4a7d26440d10323f, 0x3d7071bf461752a5, 0x79c5d])))
      (.leaf 0x4af9192383882f)) (.fork (.leaf 0xd7d2c94afd)
      (.leaf 0x79c5bf14ad116140c8e0432c0b8f297ca4f2914888))) (.fork (.fork (.leaf 0x7c507a4171)
      (.leaf 0x15ec5788ff23b18b8c2e08b782db8b502d24b3c2cc87be)) (.fork (.leaf 0x20cd464517f)
      (.leaf 0x1e5c794974145a91683c4ccba31f8c7c31e8b882d389ef25448ec23a88c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x458515d) (.leaf 0xc923238b89242c8c3)) (.leaf 0x17405cd8da723d07c8))
      (.fork (.leaf 0x20cf383cdfb) (.leaf 0x464c9f22324829))) (.fork (.fork (.leaf 0x1abd1ff47e9)
      (.leaf 0x453114a4521144)) (.fork (.leaf 0x1bf15d0572d) (.leaf
      (words [0x4527d48c820a47bb, 0xcbb2deca4e2930a, 0xf10323f44f3b3a9, 0xc45cd16845790464,
      0x5144fa1193464117, 0x75ad16b05abe6199, 0x74f9d2a7065beb6b, 0x1e71])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x30d0c32) (.leaf 0x104940d4f3b))
      (.leaf 0x57b95e43fd0ec82d247c0)) (.fork (.leaf 0x5cc4c7f) (.leaf 0x53f14f22ce0a0c))) (.fork
      (.fork (.leaf 0x19b90924203) (.leaf 0x1e5237aca6624e880e)) (.fork (.leaf 0x1add4f553a5)
      (.leaf 0xdbd)))) (.fork (.fork (.fork (.leaf 0x6625985) (.leaf 0x4ae92b03f6cc522c989fa))
      (.fork (.leaf 0x7e85047) (.leaf 0x1e6c7500e022550828))) (.fork (.fork (.leaf 0x19c5257c90d)
      (.leaf 0xb9d26f4891)) (.fork (.leaf 0x1e696b95ac7) (.leaf 0x4118dfb333ccbb))))))

/-- A part of `db8_116`. -/
def db8_116_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8182040808200) (.leaf
      (words [0x3707e819405f816b, 0x48cf22447cc09502, 0x7c0cb63238b852dc, 0x43bf8efc3ab8e053,
      0x19145c503a3f58f3, 0xb998b4a9529f4a45, 0x7e65d3d74b5c0f6b]))) (.leaf 0x125244987cd)) (.fork
      (.leaf 0x186f297ca2d) (.leaf 0x128c44b4e0532c0b84))) (.fork (.fork (.leaf 0x15eb)
      (.leaf 0x3830e0237e0dee3740dc636f0db208b8224068c18405e8170)) (.fork (.leaf 0x1d2945c515d)
      (.leaf
      (words [0x4a231081f1e0c75b, 0xccc232e8b842e08a, 0xf8f053bf8efc37e, 0xc668d9905cdd4df4,
      0xc57e55d377025ab, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x3ff8ffc)
      (.leaf 0x40d0f3b2de881f)) (.leaf 0x1c1a6bb8cdd256882e)) (.fork (.leaf 0x1adb37dcdc5)
      (.leaf 0x65f18504070ef02e30b822de0b712d18b3c2cc87e8))) (.fork (.fork (.leaf 0x13831f2c7ad)
      (.leaf 0x4a2115c32b0b80)) (.fork (.leaf 0x1e555885617) (.leaf
      (words [0xbf243c833207c75d, 0x8b712910a3a27209, 0x6f8cb6324cb882df, 0x5383cdfb37d8dc63,
      0xfe23f28f043c08ef, 0x39052411904240c8, 0x66999924a2924446, 0x346fa9ade6b21abf,
      0x20cd830a0be7529d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29cca71)
      (.leaf 0x6b19abc3830e0237b8dc936c8a4024507e8)) (.leaf 0x176058d0f2c3800a7d)) (.fork
      (.leaf 0xf0332acc33) (.leaf 0x45e8df63328b9e20648121f307c21ee07ae))) (.fork (.fork
      (.leaf 0x128108641cb) (.leaf 0x6130b6f)) (.fork (.leaf 0x1e6b4ad5295)
      (.leaf 0x13c837c4cc5)))) (.fork (.fork (.fork (.fork (.leaf 0x5ce5737) (.leaf 0x8d2))
      (.leaf 0x8309f963cac952)) (.fork (.leaf 0x4fa4fe5) (.leaf 0x41249fc207c815))) (.fork (.fork
      (.leaf 0x52ac8f7) (.leaf 0x83352a93cdcea8383c9c8234c833)) (.fork (.leaf 0x1e53668d999)
      (.leaf 0x4124e0e372481f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x231c8c3)
      (.leaf
      (words [0x9f064818b05f816a, 0x23e08e023608541, 0x7c0b742920254090, 0x97010f3b3becea23,
      0x830df8]))) (.leaf 0x14cc4e80ef03710913)) (.fork (.leaf 0x52fcb39)
      (.leaf 0x11924620fd03f389f4))) (.fork (.fork (.leaf 0xaf5065418b)
      (.leaf 0x117e45d0f383cb8f103c18efc3bc8ea527d08c8)) (.fork (.leaf 0x17594aa5259)
      (.leaf 0x127c4554dd3)))) (.fork (.fork (.fork (.fork (.leaf 0x4a7d29d) (.leaf 0x197b))
      (.leaf 0x1e6c7500e052550828)) (.fork (.leaf 0x1ac13c24ef5) (.leaf 0x197f40fcfdb3c4ccce)))
      (.fork (.fork (.leaf 0xb9d2514891) (.leaf 0x62698986259894)) (.fork (.leaf 0x1acb61cd855)
      (.leaf 0x931221c751))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3620d86)
      (.leaf 0x74f57624a4524e464d18945c503e3f68f083abccc432e89fe27d48fb2320833))
      (.leaf 0x2180838193)) (.fork (.leaf 0x6fbccb5) (.leaf 0x20c279add346b7504e37d8931207c751)))
      (.fork (.fork (.leaf 0x91f1fcc753) (.leaf 0x70410252dd8a4a)) (.fork (.leaf 0x1981532d4bf)
      (.leaf 0x1e5d6bb5052412503c40d4cba2da8814)))) (.fork (.fork (.fork (.leaf 0x7005bfb)
      (.leaf 0x7e81f96410ccc2)) (.fork (.leaf 0x150d462511b) (.leaf 0x6b24efc3bd4b842914a31)))
      (.fork (.fork (.leaf 0xcd529f49c9) (.leaf 0x12b9464cfd63f50f3b20cc826)) (.fork
      (.leaf 0x1e61700dbf7)
      (.leaf 0x668d17132d88c2094824808e023608b822c07d81c006f81b3069819405fc16a))))))

/-- A part of `db8_116`. -/
def db8_116_96 : Bank ℕ :=
  .fork db8_116_94 db8_116_95

/-- A part of `db8_116`. -/
def db8_116_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7241c7)
      (.leaf 0x6b1987261c103a32ec932249c90424087d5)) (.leaf 0x9fa27c09c826f875d)) (.fork
      (.leaf 0x579ca31) (.leaf 0x46211843f58fd43f2cf3b27d0826))) (.fork (.fork (.leaf 0x125d)
      (.leaf 0x3f40ea427d08c8)) (.fork (.leaf 0x1ad545b514b)
      (.leaf 0x1abc40c0cb12e10b822ddc92822447fc)))) (.fork (.fork (.fork (.fork (.leaf 0x3cb4f2b)
      (.leaf 0x10522e3c829)) (.leaf 0x6fd9aca40f8cb5)) (.fork (.leaf 0x189b383cdb5)
      (.leaf 0xfda3f58fd4))) (.fork (.fork (.leaf 0x461c829) (.leaf 0x3748dc8)) (.fork
      (.leaf 0x1ac7585d5f9) (.leaf 0x8331c006b55ac9464514b41250353bf0ef53830ccc2de8832))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28bca2b) (.leaf
      (words [0x94062818805f816a, 0x81b006b41a806981, 0x8e021008101f706c, 0x4207c75b09582540,
      0xb32293ca3723fc82, 0xd0df0324cc832da8, 0x1c106bc9af03c]))) (.leaf 0x172657e8ef23718a41))
      (.fork (.leaf 0x1c0f2e9cb75) (.leaf 0x11884619184))) (.fork (.fork (.leaf 0x115108541bb)
      (.leaf 0x13e63cd8e0a337895f)) (.fork (.leaf 0x1c1f4afd283) (.leaf 0x4a78eae27f081f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5865615) (.leaf 0x1268464d13c)) (.leaf 0x1ade6b50ef12dc0a44))
      (.fork (.leaf 0x4604fcb) (.leaf 0x36d4cb13224b85))) (.fork (.fork (.leaf 0x1287249c8cd)
      (.leaf 0x162e4ac92a9497923a4148fda3f58ccf2338833)) (.fork (.leaf 0x1bed665598b)
      (.leaf 0x4148dfb3724829)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x205480f)
      (.leaf
      (words [0x9405fc17b05d016a, 0x81b006a01a606781, 0x8101f707201c006f, 0x89022208402060,
      0x256095024c090824, 0x30cb43220c862308, 0x4574df0370cdae33, 0xcb62198844a95291, 0x1a])))
      (.leaf 0x44691103a908c3)) (.fork (.leaf 0x11512dd4b1b) (.leaf 0x1bf66fb0dd23740a4e))) (.fork
      (.fork (.leaf 0x91d0854175) (.leaf 0x1be66ae902e3330cc232e0cad3240c8631f0c7224987fa)) (.fork
      (.leaf 0x15f149b524f) (.leaf 0x1f946b259a24eb118445c104940f8f3b3bf0ef52e10a4f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1250493924c4929248) (.leaf 0x1e5d)) (.leaf 0x6fd9bec374ca4e))
      (.fork (.leaf 0x12733bbcea9) (.leaf 0x414d03f3c4cdfb))) (.fork (.fork (.leaf 0x20cf20cc81f)
      (.leaf 0x53194c453014be)) (.fork (.leaf 0x1e6b5d8d745)
      (.leaf 0x6fd9ade40fcf303c4ceff3a94dfb3748ccc32e8b76))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32b4cab) (.leaf 0x40f8f3b3abce05)) (.leaf 0x198c6180b83)) (.fork (.leaf 0x6624c91)
      (.leaf 0x7011ada6b6104e4130cc92068818))) (.fork (.fork (.leaf 0x1d3108f421f)
      (.leaf 0x1ad83bc4b6a28f8912)) (.fork (.leaf 0x20c54f7d3d5)
      (.leaf 0x1e6b7975d3d74ddbf4414903e40f0dfb32e881e)))) (.fork (.fork (.fork (.leaf 0x6b25ac7)
      (.leaf 0x1aee6b9101d2db0a40)) (.fork (.leaf 0x13bf459d10d)
      (.leaf 0x1bf76b2598b3fb0efc3bc8dbc3218b7a2cf8a45))) (.fork (.fork (.leaf 0x1f89251493b)
      (.leaf 0x104c41088b8)) (.fork (.leaf 0x1d1d6fc5be7) (.leaf 0x20cc40d4f133830e0537c0815))))))

/-- A part of `db8_116`. -/
def db8_116_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8d4233)
      (.leaf 0x37c0ccc3240c8631f0c72085820c06c819405d816c)) (.leaf 0x129645a8cba2e38807)) (.fork
      (.leaf 0x1d3129c4a53) (.leaf 0x6fad99c66219823734db928e090c))) (.fork (.fork (.leaf 0x1abb)
      (.leaf 0x12b04610e003350ba820c082920708121f307c21ee07ae)) (.fork (.leaf 0x1e6145f516b)
      (.leaf 0x83220be74c9052411903c40c8fec3f88dfb3320946224481a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1110443910c4429108) (.leaf 0x185d)) (.leaf 0x3c38f043584784)) (.fork
      (.leaf 0x74e4e01) (.leaf 0x1c0e4af127d2dd0a48234c822))) (.fork (.fork (.leaf 0x163920a47c5)
      (.leaf 0xa3628b075c)) (.fork (.leaf 0x198b5cc571d)
      (.leaf 0x20c47e81d414ac918940fcf2e380895c25488c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2dbcb6b) (.leaf 0x833dc127025c006649866414903f3f28ea23808df032ecc922cc89ee232081a))
      (.leaf 0x3230c8230c8af5)) (.fork (.leaf 0x125331fcc51) (.leaf 0x6bb551654514cb))) (.fork
      (.fork (.leaf 0x176d09541f1) (.leaf 0x1be640b8cb124987fa)) (.fork (.leaf 0x16174efd379)
      (.leaf 0x4fa13de3f90fe22cc8a06)))) (.fork (.fork (.fork (.leaf 0x617d85d)
      (.leaf 0x95825388b92240886)) (.fork (.leaf 0x1ad1411501d)
      (.leaf 0x6719879615528746211564124fd03cc4dfb333cc89))) (.fork (.fork (.leaf 0x171d243c8f9)
      (.leaf 0x8335f9d4aa518f45d51443374c8f2c90833)) (.fork (.leaf 0x1c196bb5ab1)
      (.leaf 0x798dac8414cf0832c0b8f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x243890c2428908) (.leaf 0x1c103f508cf2090249085421008381ca0720177))
      (.leaf 0x15144fa0f383830959)) (.fork (.leaf 0x172b2decb4f) (.leaf 0x188c3224a31))) (.fork
      (.fork (.leaf 0xcbb08bc199) (.leaf 0x13ea4f81050411903c40c8fe13f60fce2cd0a08)) (.fork
      (.leaf 0x18954ae525f) (.leaf 0x4e6138e3f88b31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f053bd) (.leaf 0xf2b)) (.leaf 0x37d0dea357cafc)) (.fork (.leaf 0x1c0f3cacef9)
      (.leaf 0x7001ad44120cc43308814))) (.fork (.fork (.leaf 0x3cc4953) (.leaf 0x79d1d48382495c))
      (.fork (.leaf 0x1d1f61bd865) (.leaf
      (words [0x45253888720b0753, 0x4cb632d0b85297ca, 0xbd0ef23a78dfb372, 0xc457511840d0fd63,
      0x76349f1190461d17, 0x79c1bf76b05])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4def)
      (.leaf 0x40f8eaf32e8829)) (.leaf 0x11504518fca311c8c2)) (.fork (.leaf 0x21f53374cd3)
      (.leaf 0x1aca6b00dc83718a44))) (.fork (.fork (.leaf 0x31fc7cd)
      (.leaf 0x74c0f383cb8f103c24efc3bc8eac3a88b7e2948926)) (.fork (.leaf 0x1c13542d4db)
      (.leaf 0x459095f25548c9)))) (.fork (.fork (.fork (.leaf 0x751dd45)
      (.leaf 0x150a53d94e253394ba5299118)) (.fork (.leaf 0x17414595129)
      (.leaf 0x833dfa37521af061e56204640f3b3838e0c31c8a31257c83220547c2))) (.fork (.fork
      (.leaf 0x113f28dc9f1) (.leaf
      (words [0x5527fc9c62334889, 0xe0236f0db232c0a, 0xd4fe23f40f08383, 0xa4ee13844a292764,
      0x751d3e]))) (.fork (.leaf 0x20c97065c05)
      (.leaf 0x129a45c504237c08911f307c208e023608541c406f4192062016b))))))

/-- A part of `db8_116`. -/
def db8_116_99 : Bank ℕ :=
  .fork db8_116_97 db8_116_98

/-- A part of `db8_116`. -/
def db8_116_100 : Bank ℕ :=
  .fork db8_116_96 db8_116_99

/-- A part of `db8_116`. -/
def db8_116_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6a41a7)
      (.leaf 0x57c4ef53718dbe324ca44090823808b8224083c20507f0195)) (.leaf 0x7181bc0678194062816b))
      (.fork (.leaf 0x52aca0f) (.leaf 0x74a9d245dbd193461516144b503f3cc0f023a90e0532ecb8f2320833)))
      (.fork (.fork (.leaf 0x111f) (.leaf 0x1fa27961c0066a175053e12a0)) (.fork
      (.leaf 0x19c74645141) (.leaf 0x19ad4a8929e45c90533a8881f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3bf4efb) (.leaf 0x32c4b8f)) (.leaf 0x198265e0c91)) (.fork (.leaf 0x17253714da7)
      (.leaf 0x6b34ef2))) (.fork (.fork (.leaf 0x44b47cf) (.leaf 0x20c8828)) (.fork
      (.leaf 0x189758fd5e5) (.leaf
      (words [0xc922e48881f30782, 0x49fa27e095425488, 0xe10b762dd0b70291, 0xe3330cb12e28b882,
      0xfdb3c4ce0037eccc, 0x6124e464504940d4, 0x61c185c4ae12a549, 0xf06b95ad16b21ac6,
      0x830da])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2820a062810a02)
      (.leaf 0x414903f3ab8df03330cbb2e14255)) (.leaf 0x5c495e636c8a2b)) (.fork
      (.leaf 0x1ac72e2cb6d) (.leaf 0x48f11102cd081c20487cc1f087ab))) (.fork (.fork
      (.leaf 0x102f087c1b1) (.leaf 0x5328eee3708913)) (.fork (.leaf 0x1bfb4a6d27d)
      (.leaf 0x6ff1ad04110ccc3314cae3240c8631f0c7224f0810)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15e857995e457895e0) (.leaf 0x185e)) (.leaf 0x188661f0edb28c0904)) (.fork
      (.leaf 0x8334f39) (.leaf 0x6b2d9883bd0dc936c8cb13248b7b2d24a4f257075a))) (.fork (.fork
      (.leaf 0x48fc8cf) (.leaf 0x1898621188061a185c4a1926236d0cce3248c7e28c09c8)) (.fork
      (.leaf 0x1ac16655981) (.leaf 0x19a265fd03537eccbb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1f3c7cb) (.leaf 0x105240fceae37c0ccc32ecb8506cc19505fc16d))
      (.leaf 0x7ba1ec0753)) (.fork (.leaf 0x3bfcb79)
      (.leaf 0x79c5e6c79a1c0e6bb5ac76ac52914584ea429209f427c091d1fcc7e7))) (.fork (.fork
      (.leaf 0x82f094c16d) (.leaf 0x199461a10343c20b7f2de0b6e2d40b462cf0b32)) (.fork
      (.leaf 0x14b3496d247) (.leaf 0x6fc5ac940fcf3b3c4cefc3bc8c932e10a30)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45fd17d) (.leaf 0x1852)) (.leaf 0x19966630dbd)) (.fork (.leaf 0x11613c24ea5)
      (.leaf 0x173f))) (.fork (.fork (.leaf 0x1d2920447fd) (.leaf 0x4a592944a4128e)) (.fork
      (.leaf 0x1d1d5d05737) (.leaf 0x3cc0ea437ecdc9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31fcc7b) (.leaf 0x1ad166a19a64a8129e49a4fd6243890c23488ce))
      (.leaf 0x66118584090ef82dd47f0)) (.fork (.leaf 0x186132c4c85)
      (.leaf 0x150a53894ce52991182cfca0e))) (.fork (.fork (.leaf 0x1ae7092c20f)
      (.leaf 0x129c3aa4b2627e88ce)) (.fork (.leaf 0x1d414f653b5)
      (.leaf 0x1d3d74ddd2a668d04940d4dfb2054812)))) (.fork (.fork (.fork
      (.leaf 0x19b266c19ae66b19aa) (.leaf 0x189462290073208a2a)) (.fork (.leaf 0x12a545e5101)
      (.leaf 0x1f9946210533abcdf13308815))) (.fork (.fork (.leaf 0x1c05251491d)
      (.leaf 0x1c094a912a24a0927c)) (.fork (.leaf 0x1f916b95ad5) (.leaf 0x1aed58f10483c4cdf0))))))

/-- A part of `db8_116`. -/
def db8_116_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x864215) (.leaf
      (words [0x1b07241c006cc17e, 0x8254090823808902, 0x9081a205075c095, 0xa2560954233c8912,
      0xa4f2910a4228dc95, 0xb8e0c3808df02ddc, 0x4960fdb3cecefc3a, 0xa84a692944a45282,
      0x9aed671998b4ac92, 0x20cf703dc006f9]))) (.leaf 0x127e4548dce2dd87f1)) (.fork
      (.leaf 0x1ac52974a3f) (.leaf
      (words [0xf32ecb8f25608c5, 0xcfd43cb0f2a3aa0e, 0x9d924e48e918f40f, 0x1617129e4a292814,
      0xe707519d447045bf, 0x1])))) (.fork (.fork (.leaf 0x176b)
      (.leaf 0xea83a78d5e30c883020987cc1f087b81eb8785)) (.fork (.leaf 0x1d3f461d161)
      (.leaf 0x29cc9452244887)))) (.fork (.fork (.fork (.fork (.leaf 0x40fd03b) (.leaf 0x6b2cf13))
      (.leaf 0x2978a54222075c)) (.fork (.leaf 0x1c0337dcdd3)
      (.leaf 0x36e0dae35a0d5e2de0b6e2d18b3c2cc8aff))) (.fork (.fork (.leaf 0x14b31f3c7bb)
      (.leaf 0x187061714ba4988c8228c48fe)) (.fork (.leaf 0x20c558dd62d)
      (.leaf 0x20c56fad62b457114c40d4eff3748b7a293c833207881c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cd4b33) (.leaf 0x17305810efc2938a4c)) (.leaf 0x8081f806c81a8063c16c)) (.fork
      (.leaf 0x1103314cc49) (.leaf 0x374cdc9))) (.fork (.fork (.leaf 0x15f108141e7)
      (.leaf 0x4540fca311c8c2)) (.fork (.leaf 0x1fa14af52a1)
      (.leaf 0x79c576c5d10db432ecc8931fca30257c905)))) (.fork (.fork (.fork (.leaf 0x5d8575f)
      (.leaf 0x8329f9e3cecbb22a1895a)) (.fork (.leaf 0x172d4094ffd) (.leaf 0x7959d2a37ec812)))
      (.fork (.fork (.leaf 0x545495f) (.leaf 0x12894598fcc3a80c513120b2727c08c4)) (.fork
      (.leaf 0x1f9566e59a5) (.leaf 0x14f74f20df1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23bc8ed) (.leaf
      (words [0xb2065418f05fc16a, 0xc2360890222081c1, 0x8e890f233c82f207, 0x537c0cbb324cb7e2,
      0x13440fcfd03cacea, 0x4919146251714575, 0x545129f499125849, 0x92662d8725cc172a,
      0xdd3d7071c0f668d9, 0x20cf830]))) (.leaf 0x14e84ef0f0c32d0933)) (.fork (.leaf 0x16072decb49)
      (.leaf 0x14d3))) (.fork (.fork (.leaf 0xb9f08fc18b)
      (.leaf 0x1e5e7950f383cb8f133c18efc3bc8eac3a88b8a2978932)) (.fork (.leaf 0x185f4a05263)
      (.leaf 0x4ae118c3820cdc2ec082f20708121f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4df537b) (.leaf 0x1fa3)) (.leaf 0x8f823406a418a0600176)) (.fork
      (.leaf 0x1af33cecef5) (.leaf 0x1aca65fcf133338cba))) (.fork (.fork (.leaf 0x36cc905)
      (.leaf 0x7001bfe6ff1bfa)) (.fork (.leaf 0x1af3626d855) (.leaf 0x795cdfb3724b89297881f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3714dc3) (.leaf
      (words [0x7431c8c702d108ec, 0x8efc3bc8eac3a88c, 0x57914a449512240f, 0xa57993de46251724,
      0xae658f962a58395f, 0x1]))) (.leaf 0x2dd8b6c2bcc892)) (.fork (.leaf 0x1d313324cab)
      (.leaf 0x7951e5274a1d2437c4cc5))) (.fork (.fork (.leaf 0xa531fec75b)
      (.leaf 0x57b0ff23b18b8c2e08b782db8b502d24b3c2cc87be)) (.fork (.leaf 0x1ad953f54cb)
      (.leaf 0x1e5d414904940f10353338cba29cc9c72308814)))) (.fork (.fork (.fork (.leaf 0x7479d1c)
      (.leaf 0x833a0c4414ccce)) (.fork (.leaf 0x16314625121) (.leaf 0x5cdd25532a8b4d))) (.fork
      (.fork (.leaf 0x3f649ff)
      (.leaf 0x7521d4458d561953a4f2a3c38e0b3348cb42e20af52a10a5426fc95520b07ce)) (.fork
      (.leaf 0x1e77707dbf7) (.leaf
      (words [0xc006f81b3062417b, 0xc215081820007981, 0x43c8c2224481a08f, 0x945c4ea037d8dbe2,
      0x9a6668d99265f987, 0x20c366c1])))))))

/-- A part of `db8_116`. -/
def db8_116_103 : Bank ℕ :=
  .fork db8_116_101 db8_116_102

/-- A part of `db8_116`. -/
def db8_116_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7a01e607901e2) (.leaf
      (words [0x8f062017e05d816b, 0xc1b206b41a806481, 0x8401fc07e81ba06d, 0x208e0236088821a0,
      0x7cc1f0875c095824, 0xb081a20608142040, 0x28dc908241090220, 0xa23808df0324cc7c,
      0x504440fcf3b3bf0e, 0x4512bc4a95258464, 0x2661188662118795, 0xaed66919a3665199, 0x7071])))
      (.leaf 0x123444207af)) (.fork (.leaf 0x5c9ca45)
      (.leaf 0x462116144b50323f68f093abccb02e3c8c62310887))) (.fork (.fork (.leaf 0x13c7)
      (.leaf 0x20a08141f107b0)) (.fork (.leaf 0x1af3464514b)
      (.leaf 0x664d71c5c60dbc28e89f5243c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f68fd83f58fd4) (.leaf 0x1993)) (.leaf 0x7019ada4138cc9251881a)) (.fork
      (.leaf 0x19a937c4dbf) (.leaf 0x67019853230a3a28d094e))) (.fork (.fork (.leaf 0x4a7c813)
      (.leaf 0x62698903220a30)) (.fork (.leaf 0x1bf5586d605) (.leaf 0x10343810dc932ecb84)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a41) (.leaf 0x5c717122e08b782d3cb3c2cc87cc))
      (.leaf 0x1742585903a3c38a5f)) (.fork (.leaf 0x21f72eccba9)
      (.leaf 0x163c414104640f10323fccfec3f88fd831b8b42))) (.fork (.fork (.leaf 0x1245077c1c9)
      (.leaf 0x5d2904237a8a69)) (.fork (.leaf 0x1d494add289) (.leaf 0x45c4f1337c4cc5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x590563f) (.leaf 0x12a5)) (.leaf 0x74c9d283c14b802950928))
      (.fork (.leaf 0x129b410cfd5) (.leaf 0x160c40d4f09))) (.fork (.fork (.leaf 0x4e24901)
      (.leaf 0x20cd4aa4f373aa0e0f27fc9c8234c833)) (.fork (.leaf 0x1c0f66dd985)
      (.leaf 0xf313814dc9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4827) (.leaf
      (words [0x9f063c18a05fc16a, 0x20e07d81ad06981, 0x95024308b8224084, 0x4207c8141d6c2560,
      0xb7e2da8b3c242082, 0x30df036f8cb63230, 0x6660fd43cd0f2b38, 0x830daf26bc19a3])))
      (.leaf 0x52c138431f08f5)) (.fork (.leaf 0x4e24b35) (.leaf 0x116140c8e0432c0b842dec782)))
      (.fork (.fork (.leaf 0xa13077c185) (.leaf 0x1ac66af0e0c3808df837b8dd03724dbc36c8a4024507e8))
      (.fork (.leaf 0x173349f5253) (.leaf 0x795cf1237ec813)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49e5275) (.leaf 0x1abf)) (.leaf 0x7989d3637dc81e)) (.fork (.leaf 0x12bf3ceceaf)
      (.leaf 0x117c45c91343f30fca27c88c6))) (.fork (.fork (.leaf 0xa7b253c887)
      (.leaf 0x5c517125c4170e)) (.fork (.leaf 0x20cf5db5759) (.leaf
      (words [0x942e00b6c2c9c95f, 0x8dc23378bb32ea0b, 0xcd8e9e3838e0c382, 0x6664997e4e60fd63,
      0x1c1966e99a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3314cc1)
      (.leaf 0x6b2dac157f4ef43724db22daca4528ec8fb)) (.leaf 0x19ae620904e2e7c81a)) (.fork
      (.leaf 0x19b93354c8f) (.leaf 0x20cd79ade5a7015add620104d256093120b882c2068751))) (.fork
      (.fork (.leaf 0x20c3092c241) (.leaf 0x118c3f44c462c689ee)) (.fork (.leaf 0x173153654b3)
      (.leaf 0x6b2503e32e8b7b)))) (.fork (.fork (.fork (.leaf 0x1af26bc1aee6bb1aea)
      (.leaf 0x7511d3a40d4caa2df8a52)) (.fork (.leaf 0x14cd4525117)
      (.leaf 0x6ffdac93c18efc3bd4dec37a8cc42dc4a4528c481a))) (.fork (.fork (.leaf 0xb9d29c49bd)
      (.leaf 0x5d516284130df4)) (.fork (.leaf 0x1d417055bed)
      (.leaf 0x1f954f793d84ad529f48f518545d510e))))))

/-- A part of `db8_116`. -/
def db8_116_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x934249)
      (.leaf 0x1e637525abf3cecef5331424c090823608b021a086020607f019f))
      (.leaf 0x4ab918237f8cd22e98823)) (.fork (.leaf 0xc492c74af5)
      (.leaf 0x1d48458512d3f44e0c370ccb02e10b71))) (.fork (.fork (.leaf 0x1e51)
      (.leaf 0x125a4940fda3ab8a4c2908a3828b8a1028189ff)) (.fork (.leaf 0x1f974625173) (.leaf
      (words [0x5a253c8c4230881a, 0xcb6c29cca4827fc9, 0x7eccc53230b9f2e3, 0xc3f88fd63f50eae3,
      0x28a45c50524118fe, 0xa12a54a692944a31, 0x6fc1ac966652bc4a, 0xbe74c9c147049c00, 0x83220])))))
      (.fork (.fork (.fork (.fork (.leaf 0x44fd13d) (.leaf 0x6b2910e3c34eef373cc9229248c3))
      (.leaf 0x12964a30d7d27f88d2)) (.fork (.leaf 0x79bce0f) (.leaf 0x8309f9658d0e05))) (.fork
      (.fork (.leaf 0x18451f747d3) (.leaf 0x20cf707dc003cecefc2de8a4e)) (.fork
      (.leaf 0x1abf5ced727) (.leaf 0x7e510493cec815))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e14b83) (.leaf 0x1ac93c24cc5)) (.leaf 0x126a4980fd63aa8b27)) (.fork
      (.leaf 0x5814c73) (.leaf 0x48e910e2cc87b61ed0753))) (.fork (.fork (.leaf 0x188f092c1fb)
      (.leaf 0x4a20d7f27e88ce)) (.fork (.leaf 0x18814f4d389) (.leaf 0x8071ff4753)))) (.fork (.fork
      (.fork (.leaf 0x1890623988c6229888) (.leaf 0x46411863f2c9f2)) (.fork (.leaf 0x1e57411d03f)
      (.leaf 0x4a1d0493cc4dfb333cb71))) (.fork (.fork (.leaf 0x187924f4901)
      (.leaf 0x6bb12b9464cfdb257095a256082c)) (.fork (.leaf 0x1d396b95ac1)
      (.leaf 0x1acb374ccb1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b)
      (.leaf 0x414903f3ab8df03330cbb2e1423708141f7)) (.leaf 0x8fa23c0887)) (.fork (.leaf 0x614cb6f)
      (.leaf 0x6b9985257e914a3bd4dc9))) (.fork (.fork (.leaf 0xdd3086c1a3) (.leaf 0x44707c3))
      (.fork (.leaf 0x19ad4a95269) (.leaf 0x14b84e30edc36c0c84257095224308ff23e08ee)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14bc52e94b852d94b4) (.leaf 0x80f)) (.leaf 0x117645b0ea3))
      (.fork (.leaf 0x1d493cecf07) (.leaf 0x11343f44ea5))) (.fork (.fork (.leaf 0x104f251c8bb)
      (.leaf 0x49511283690c782d3082620708121f2c7c21ee07ae)) (.fork (.leaf 0x1d4b626d869)
      (.leaf 0x1ac865fcef53338cb1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x383ce0b)
      (.leaf 0x706173740f8cba3248b8f)) (.leaf 0x13aa4e80fe031747ac)) (.fork (.leaf 0xffd3694d69)
      (.leaf 0x1e627960f123c40b8e))) (.fork (.fork (.leaf 0xed31f2c785)
      (.leaf 0x1e6274d8dfa37e081e)) (.fork (.leaf 0x1e67541d4e9) (.leaf 0x414d049)))) (.fork (.fork
      (.fork (.leaf 0x1e6c79a9e687999e64) (.leaf 0x1fa27529af262696424fa9192)) (.fork
      (.leaf 0x18534535137) (.leaf 0x1d3237ecb9322e08892068750))) (.fork (.fork (.leaf 0x493c9ff)
      (.leaf 0x1aef46491904545149256082c)) (.fork (.leaf 0x1fa17525d2d)
      (.leaf 0x1c0f3cc0efe3bf0249085c1a9))))))

/-- A part of `db8_116`. -/
def db8_116_106 : Bank ℕ :=
  .fork db8_116_104 db8_116_105

/-- A part of `db8_116`. -/
def db8_116_107 : Bank ℕ :=
  .fork db8_116_103 db8_116_106

/-- A part of `db8_116`. -/
def db8_116_108 : Bank ℕ :=
  .fork db8_116_100 db8_116_107

/-- A part of `db8_116`. -/
def db8_116_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x63c189)
      (.leaf 0x830df896ba118945c514c254424c091824208f823808d821606f41b2066416c))
      (.leaf 0x20cf79bde5d)) (.fork (.leaf 0x13a92924a03) (.leaf 0x5d01192464116144b4cb02e1095e)))
      (.fork (.fork (.leaf 0x83160c3) (.leaf 0x1af26b79aca66017285341278)) (.fork
      (.leaf 0x19ad45e513d) (.leaf
      (words [0xa24088f722e4807, 0xb482d18a4a24309, 0xbd4c883218b842db, 0xd57e95f457c903e3,
      0x85e5d5174b5cb560, 0x59a662118666181, 0x1d2c7025ac96b]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3bd4eef) (.leaf 0x7985bf5666517c4124f3a3bfcc892de8a4f20a481c))
      (.leaf 0x18566130c87)) (.fork (.leaf 0x13e7382cd89) (.leaf 0x1ac945a5148))) (.fork (.fork
      (.leaf 0x1039201478d) (.leaf 0x14cc3fa87b6)) (.fork (.leaf 0x186958455e9) (.leaf
      (words [0x5425488c922e47cc, 0x8a4028f89f827c89, 0xe10b762dd0b702da, 0x37eccce32c4b8a2,
      0x4940d4fd63bfce0, 0x1987061711914611, 0x7529ae56b45ac86b, 0x20c3])))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27d49f1) (.leaf 0x795dacb667585d3cecef5093024208881ad067c195))
      (.leaf 0x4e1937c3f90a03)) (.fork (.leaf 0x66acb9d) (.leaf 0x24b07ec1bf))) (.fork (.fork
      (.leaf 0xfcd06f41b3) (.leaf 0x12ae37f8cd22e98829)) (.fork (.leaf 0x1beb4a2d281)
      (.leaf 0x12744520dc42db081c20487e71f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150254014fe53f14fa) (.leaf 0x909)) (.leaf 0x16285878ec92d088ea)) (.fork
      (.leaf 0x7e5cf31) (.leaf 0x1fa34120833))) (.fork (.fork (.leaf 0x1187254c8c9)
      (.leaf 0x7079c146bb12a94a0d27c4124fdb2bcc8cf)) (.fork (.leaf 0x20c16235883)
      (.leaf 0x3fb4f3137ecdc2333082e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f107c21f007be) (.leaf
      (words [0x8805f817605c416a, 0x81c006f81b306501, 0x890222086420407e, 0xf095424209002360,
      0xc862cc8a3728a890, 0xc0db036b8ccc324c, 0x3bf0ea23a80e9e37, 0x714574fd63ce0f2e,
      0x185d4a9529f49911, 0x68d9946649886621, 0x79c5c1c6]))) (.leaf 0x1dc0748177)) (.fork
      (.leaf 0xdeb2e4cafd) (.leaf
      (words [0x1c24548d023307f0, 0x8b6c2da8a4f27d09, 0x520ea4374ccb032b, 0x6b01ab14ae11614,
      0x7075bf])))) (.fork (.fork (.leaf 0x7f3085c16d)
      (.leaf 0x197c614101c3bc0b8c2e08b782dacb502d18b3c2cc87e8)) (.fork (.leaf 0x13cd4a7d23b)
      (.leaf 0x20c240fcf133808db53330cc2324ca302548905)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45cd16d) (.leaf 0xc92)) (.leaf 0x187261a0db528c0904)) (.fork (.leaf 0x10133b9ce97)
      (.leaf 0x11184438ea223208c6))) (.fork (.fork (.leaf 0x1bfb203c7f1) (.leaf 0x4919244490123e))
      (.fork (.leaf 0x1c095d5572b) (.leaf 0x1d3d66519924a3128a49a4c8e28a89fe27f075a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31d0c7231c0c6e)
      (.leaf 0x7e612a8464d04840d4fd13838cb1232481c)) (.leaf 0x65f98523bc8b6b)) (.fork
      (.leaf 0x6134c83) (.leaf 0x4a7926949850493f6c815))) (.fork (.fork (.leaf 0x1abf089420f)
      (.leaf 0x1e663804a7a2538822)) (.fork (.leaf 0x1c154f653ab)
      (.leaf 0x7975d3574a574b588505241250353c08ea237e8ccf32ec81f)))) (.fork (.fork (.fork
      (.leaf 0x6675999) (.leaf 0x163e58d0ff331c0b44)) (.fork (.leaf 0x8335051)
      (.leaf 0x1adc6b48ef43bc8a42))) (.fork (.fork (.leaf 0x1ad92514913) (.leaf 0x12723708b6a))
      (.fork (.leaf 0x1e756bc5ac9) (.leaf 0x1aed5da50483c4cdf0324cb532d38b48))))))

/-- A part of `db8_116`. -/
def db8_116_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x83420b) (.leaf
      (words [0x3808d821707e816b, 0x481a20508101d6c2, 0x8c49542410902224, 0xe37c0cbb2e38a442,
      0x29c411104240fce0, 0xf5c0f6bb587261c1, 0x1e7174]))) (.leaf 0x126a44f8dba32387df)) (.fork
      (.leaf 0x198f294ca35) (.leaf
      (words [0x4023388cc224c826, 0xccb02e10b822928a, 0x4b503440c8fd4383, 0xa49d916145451494,
      0x1e706bb928])))) (.fork (.fork (.leaf 0x170d)
      (.leaf 0x414104640f10323fb0fe23f60fce094024606cc192062017e)) (.fork (.leaf 0x1d3545f5161)
      (.leaf 0x1f986b24efc3bd4b8428c4892)))) (.fork (.fork (.fork (.fork (.leaf 0x40c502f)
      (.leaf 0x3cecc922de8829)) (.leaf 0x8b8224067418405e8170)) (.fork (.leaf 0x6facdd3)
      (.leaf 0x164258e1050411903c40c8ff33fb0fe231d0b48))) (.fork (.fork (.leaf 0x13d120647ab)
      (.leaf 0x1bf66b2903e32e8cb8)) (.fork (.leaf 0x1f8b58ad621)
      (.leaf 0x1992660197e374cc922e3cb7a28ec90e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c70b1a) (.leaf 0x117d44b112231c89ff234c7c2)) (.leaf 0x8081f806c81a8062416c)) (.fork
      (.leaf 0x40fccb9) (.leaf 0x20708121f307c21ee07ae07181bc0678194062816d))) (.fork (.fork
      (.leaf 0x12bf09541c9) (.leaf 0x66890422e4c80e)) (.fork (.leaf 0x1e774afd297)
      (.leaf 0x1f976b95ad34619173)))) (.fork (.fork (.fork (.leaf 0x5d3d74b)
      (.leaf 0x8329f9e3cd4bb22a1895a)) (.fork (.leaf 0x14fb4134feb)
      (.leaf 0x1e594a81174459cdf032ec814))) (.fork (.fork (.leaf 0x531490f)
      (.leaf 0x83352a93cdc9c8234c833)) (.fork (.leaf 0x1e6366cd99f)
      (.leaf 0x11923f44f3b3838832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x234c8cd)
      (.leaf 0x104640f10323f88f3b09501b106501920628188060017e)) (.leaf 0x14e04ed0f0432b0927))
      (.fork (.leaf 0x14db2decb3f) (.leaf 0x1c17))) (.fork (.fork (.leaf 0x7ec18f)
      (.leaf 0x1ade6b50f383cb8f103c18eef3ab0ea22dc0a44)) (.fork (.leaf 0x176d4af5259)
      (.leaf 0x45a91684598cb6230c893)))) (.fork (.fork (.fork (.fork (.leaf 0x4acd2b1)
      (.leaf 0x903)) (.leaf 0x79c1d44383ca84256082c)) (.fork (.leaf 0x6b4cef3)
      (.leaf 0x65fd03e3f44f133abccc532ecb85))) (.fork (.fork (.leaf 0x31f48f9)
      (.leaf 0x6b01abe6af1ab8)) (.fork (.leaf 0x1add6215853) (.leaf
      (words [0x4028f8927221c828, 0x8b8b2974a4e2930a, 0x808dfb3724cbb31c, 0xc45f10383c24ea23,
      0xc127015ae66b45ab, 0x15e7179b1e6a7051, 0x83])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36d4db1) (.leaf 0x1f99493d03e3c20eaf333ccba27d48d3)) (.leaf 0x86821006d819905e8170))
      (.fork (.leaf 0x700cccb)
      (.leaf 0x8339fa07521add66a99a3620d0443ce8f383828dc928d894e20cc82e204080e))) (.fork (.fork
      (.leaf 0x947206c753) (.leaf 0x1e6840fccb62e28a5e)) (.fork (.leaf 0x19b7542d4bf)
      (.leaf 0x1e5d414904940f10353814cce32e8a73271c8c22220814)))) (.fork (.fork (.fork
      (.leaf 0x7045c0f) (.leaf 0x83220be4134cc82e70a70)) (.fork (.leaf 0x15fd4535125)
      (.leaf 0x66b52a24a79172414cea227f081f))) (.fork (.fork (.leaf 0x3a8c9f5)
      (.leaf 0x1e6840f8cb62e3ca5e)) (.fork (.leaf 0x1e777065bef) (.leaf
      (words [0xfb07281c006cc16a, 0x8240089021a08401, 0x8a881a095824c090, 0x32c0c922de8a4f2,
      0x7025bed6198df])))))))

/-- A part of `db8_116`. -/
def db8_116_111 : Bank ℕ :=
  .fork db8_116_109 db8_116_110

/-- A part of `db8_116`. -/
def db8_116_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7541d3) (.leaf
      (words [0xf906b41950628176, 0x23808d820608101, 0x4c490424088cf201, 0xc30d4b8b2cf0a372,
      0x383ab8df036c0cc, 0xe52a54a4526445c5, 0x668d99861]))) (.leaf 0xfda3f4078d)) (.fork
      (.leaf 0x5824a55) (.leaf 0x174145850353c20eae32c0b8f27fc93123ec8bb2218805))) (.fork (.fork
      (.leaf 0x12ad) (.leaf 0x3bd0dc82dc0a44)) (.fork (.leaf 0x1add45f514d)
      (.leaf 0x52e938e36c8c862410902)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf35)
      (.leaf 0x10522e3cb7a)) (.leaf 0x1bfe6b4904632fc812)) (.fork (.leaf 0x664cdbf)
      (.leaf 0x664986640c8f062e04b782db8b462cf0b32))) (.fork (.fork (.leaf 0x49647cd)
      (.leaf 0x67018943cd082c)) (.fork (.leaf 0x1ae958e55fd) (.leaf 0x4124f313814814))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28eca35) (.leaf 0x1e6a74f8e0137b8dc636c8952))
      (.leaf 0x173858310303c10a53)) (.fork (.leaf 0x1e672e9cb89)
      (.leaf 0x1f9c414104940f10323fb0fe23f60cbe2e48a66))) (.fork (.fork (.leaf 0x1187092c1bf)
      (.leaf 0x17224068eee3708a41)) (.fork (.leaf 0x1d374aad28d) (.leaf 0x446110e3a888c8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58b5629) (.leaf 0x9f3)) (.leaf 0x1c0a7000efb2de8a4e)) (.fork
      (.leaf 0x12473fbcfdb) (.leaf 0x4a1d0533cc4e0520cc81f))) (.fork (.fork (.leaf 0x12bf257c8d3)
      (.leaf 0x83352b93cd0cca2bd09c820cc81e)) (.fork (.leaf 0x1bff669d989)
      (.leaf 0x497cfd6320cc35)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x207481b)
      (.leaf
      (words [0x94064c18f062816a, 0x1be06cc1a606781, 0x89022207e81f6070, 0x6320c90009082400,
      0xdf036d4ccc324cc8, 0xc515d3f58ea03a78, 0x61412a54a7d26445, 0x946649886621185d, 0x6b2d9])))
      (.leaf 0x491123a3ab08cf)) (.fork (.leaf 0x12872dfcb25)
      (.leaf 0x1e6a74f91853810e022dd8a4a2098822))) (.fork (.fork (.leaf 0x94f091c175)
      (.leaf 0x1c1a6bb8cdd3330cc232e0cae3240c8631f0c72256882e)) (.fork (.leaf 0x16414af524f)
      (.leaf 0x1e564124dea3314815)))) (.fork (.fork (.fork (.fork (.leaf 0x498d261) (.leaf 0x15f5))
      (.leaf 0x1e507490def)) (.fork (.leaf 0x4a7ceaf) (.leaf 0x1d3465fd0493f58f133bc89f2207c815)))
      (.fork (.fork (.leaf 0xa53249c887) (.leaf 0x57a15e657915e0)) (.fork (.leaf 0x1fa15dbd74f)
      (.leaf 0x1d3d703ca4b253c75b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x32eccb5)
      (.leaf 0x1d3d7065c052dfcb6a271c893)) (.leaf 0x19a861f10482e4c814)) (.fork
      (.leaf 0x199732dcc93) (.leaf 0x20ce79d1e6e74b0f3a3ce0df637d095924c4833))) (.fork (.fork
      (.leaf 0x1e63090422d) (.leaf 0x7968f11)) (.fork (.leaf 0x160553654a7)
      (.leaf 0x1052412503e40d4dfa32e881f)))) (.fork (.fork (.fork (.leaf 0x6b75ad9)
      (.leaf 0x7519d3c40bccac2e00a54)) (.fork (.leaf 0x13e7463d10d) (.leaf 0x700dac93c24ef5)))
      (.fork (.fork (.leaf 0xb6b28fc9bd) (.leaf 0x19b83238a36)) (.fork (.leaf 0x1d37702dbed)
      (.leaf 0x40f0f313814df0))))))

/-- A part of `db8_116`. -/
def db8_116_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90423f) (.leaf
      (words [0x9f065018f062016b, 0x21806c81ad06a01, 0xd6c23808d8235089, 0xf20507f31f307c21,
      0x952233c8c2224482, 0xecc932e38b7e2550, 0x3a78e0237f8df032, 0x4940fcfd63bf0ea2,
      0x529f4a4526445c50, 0x9c5c0f6bb9aed4a9, 0x1f947]))) (.leaf 0x4a6916e37a8cbe2e48815)) (.fork
      (.leaf 0x1f8929c4a67) (.leaf 0x116144b4fd43810dc232c0b84))) (.fork (.fork (.leaf 0x1bf9)
      (.leaf 0xfee3f90fd023408bb)) (.fork (.leaf 0x1e6f4645167) (.leaf
      (words [0x312840a0227d4952, 0x8b8f2de0b3c2cc8a, 0x1190323fb0fdb3ab, 0x54e6118544390494,
      0x830d5144fa13d]))))) (.fork (.fork (.fork (.fork (.leaf 0x112e44b112a44a1126)
      (.leaf 0x3248829)) (.leaf 0x11644568d7327b88c2)) (.fork (.leaf 0x796cdfb)
      (.leaf 0x79d1e6a74ad04940f0df03314814))) (.fork (.fork (.leaf 0x174f20547cd)
      (.leaf 0x19c06614c8c28e8a3828d094e)) (.fork (.leaf 0x19a35d2d719)
      (.leaf 0x40fcf133a94e0f37ecccc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2de4b77)
      (.leaf 0x105240fcdf03330cbb)) (.leaf 0x114244e0fd03a90b1b)) (.fork (.leaf 0x12b93374c51)
      (.leaf 0x31f8c74))) (.fork (.fork (.leaf 0x186f08ac1f9) (.leaf 0x7008ccd)) (.fork
      (.leaf 0x18554e85389) (.leaf 0x619502f1e34783)))) (.fork (.fork (.fork (.leaf 0x61f5879)
      (.leaf 0xe0e3810d6b)) (.fork (.leaf 0x1d33413d031) (.leaf 0x197f4a1d0493cc4dfb3724ccf)))
      (.fork (.fork (.leaf 0x175525148f5) (.leaf 0x4ae5192464118e4610fcb35d49f0)) (.fork
      (.leaf 0x1d336b6dabd) (.leaf 0x414903e3c4ce0432c4b8f)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2454913) (.leaf
      (words [0x94063c18a05fc16a, 0x820407dc1b206781, 0x9502360890222081, 0xf224482f20a48140,
      0xc8328dc95f23fc8c, 0x40efb3ab8df032ec, 0x44d104940fcfe23f, 0x924a4526145c515d,
      0x5c096bb99a366519, 0x20c37e51e6374f]))) (.leaf 0x7b81e406c81a80678181)) (.fork
      (.leaf 0x174b2e4cb4d) (.leaf 0x498113436c0c84))) (.fork (.fork (.leaf 0xd6b06cc19f)
      (.leaf 0x1f9c7e49050412503c40c8fec3f88fd83f38cbe2e48a66)) (.fork (.leaf 0x198b4a0526d)
      (.leaf 0x171c5c48b8c2e08b782d3cb3c2cc87cc)))) (.fork (.fork (.fork (.fork (.leaf 0x4f5d3d5)
      (.leaf 0x1191)) (.leaf 0x10524120e95)) (.fork (.leaf 0x74acf09) (.leaf 0x197f293ca31)))
      (.fork (.fork (.leaf 0x101b244c8b9) (.leaf 0x27e09ee27189bc209881c20487b81eb875d)) (.fork
      (.leaf 0x1d2d61f5869) (.leaf 0x1ad1669188152f10443fa8b3f2838a0c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3814dff) (.leaf
      (words [0x2428d89f823488cc, 0x8cc43308c923240b, 0xaa526e4500fdb3ab, 0xe57c14c14ae12ae4,
      0x66a19a6664997]))) (.leaf 0x128249e0fda31448d2)) (.fork (.leaf 0xed3369cd61)
      (.leaf 0x74d0f1337c4cc5))) (.fork (.fork (.leaf 0x37ec81d) (.leaf 0x20cf8314dfb)) (.fork
      (.leaf 0x1d4154354e5) (.leaf 0x6b4491322e48142048751)))) (.fork (.fork (.fork
      (.leaf 0x7965e53) (.leaf 0x7999e527471ac461b16144ef1164)) (.fork (.leaf 0x1763462512d)
      (.leaf 0x1bf06b2572d40b8efe3bf0e0c3808a4824707f0))) (.fork (.fork (.leaf 0x115d29549f1)
      (.leaf 0x128345490343c24eaf32c0cae2930a4827fc887)) (.fork (.leaf 0x1f9574f5d29)
      (.leaf 0x833daed6b9529a3cecefc3a88e0c37c0bb02ea4a4429089582244889))))))

/-- A part of `db8_116`. -/
def db8_116_114 : Bank ℕ :=
  .fork db8_116_112 db8_116_113

/-- A part of `db8_116`. -/
def db8_116_115 : Bank ℕ :=
  .fork db8_116_111 db8_116_114

/-- A part of `db8_116`. -/
def db8_116_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6f41bb)
      (.leaf 0x1c003314b77222481a20508101fc475c)) (.leaf 0x23388c42248751)) (.fork
      (.leaf 0x14d12914a13) (.leaf 0x5db96423ce8e0e))) (.fork (.fork (.leaf 0x116f)
      (.leaf 0x22e88922220752)) (.fork (.leaf 0x1ac1458514d) (.leaf
      (words [0x932da8a3a243c8f6, 0xccc3310cc232e8c, 0xabce0c37c4dbe36f, 0x245f5134412103e3,
      0x9ad664d7545d2d71, 0x798dc056ffd]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c24f07)
      (.leaf 0xb83)) (.leaf 0x6fb1ac040d0cad)) (.fork (.leaf 0x6184db5) (.leaf 0xbb32ea4af5)))
      (.fork (.fork (.leaf 0x45b4811) (.leaf 0x7061c0e2dd0a48)) (.fork (.leaf 0x19b158bd5f1)
      (.leaf 0x1e587041af26ba114c412503537eccce3330cb02dec9ff))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x283ca0d) (.leaf 0xf3437c0c93320cb3220bc256095020408081f706c81a8065018f))
      (.leaf 0x5c795f236f8a35)) (.fork (.leaf 0x1be92e04b77)
      (.leaf 0x414104640f10323f6095825388bb2240886))) (.fork (.fork (.leaf 0x113707ec1bf)
      (.leaf 0x53c8dea32f893b)) (.fork (.leaf 0x1c094aa5283)
      (.leaf 0x2e30b822de0b462cf0b3208181fc06d81ac0624170)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15fc57e95f857d95f4) (.leaf 0x14a7)) (.leaf 0x19ae6690ee728d890a)) (.fork
      (.leaf 0x115d40c4fcd) (.leaf 0x74dd0533c4cdfb))) (.fork (.fork (.leaf 0x125b23ec8d3)
      (.leaf 0x8335fa24640f36383c82e)) (.fork (.leaf 0x1add66cd97f) (.leaf 0x197f37ecdc9))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fcc7f1)
      (.leaf 0x105240fceae37c0ccc32ecb8506cc195)) (.leaf 0xb3e2cd0891)) (.fork (.leaf 0x40ccb85)
      (.leaf 0x1e7145850323810cb02e10807))) (.fork (.fork (.leaf 0x74c17b)
      (.leaf 0x17305c98ccc3308cb832b8c903218c7b23e07cc)) (.fork (.leaf 0x14fd4a95241)
      (.leaf 0x1ac93bf0ef5324cb84)))) (.fork (.fork (.fork (.fork (.leaf 0x464518f) (.leaf 0xf05))
      (.leaf 0x6b29ac03724a44)) (.fork (.leaf 0x45ccea5) (.leaf 0x5c4d5e836d0a2e))) (.fork (.fork
      (.leaf 0x1f952094811) (.leaf 0x4e913a24e8139c)) (.fork (.leaf 0x1d495db573d)
      (.leaf 0x20c3704dc05542d4fa))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c87)
      (.leaf 0x79d503e3cece0532e8829)) (.leaf 0x661985a4098efa2dec7f2)) (.fork
      (.leaf 0x18813324c83) (.leaf 0x2ddc890))) (.fork (.fork (.leaf 0x1bfd08d4217)
      (.leaf 0x58a0ec92d088ea)) (.fork (.leaf 0x1f994f653c9) (.leaf
      (words [0x502538824208881e, 0x8cb632c0b8f29089, 0xf0ea53814dfb36c, 0x44a31185452d0524,
      0xd3c703dbf46b219a, 0x1]))))) (.fork (.fork (.fork (.leaf 0x671d9c1)
      (.leaf 0x19c666f10113248a3a)) (.fork (.leaf 0x139144e5111) (.leaf 0x6fb1ac93c24eff))) (.fork
      (.fork (.leaf 0x1d3d2544929) (.leaf 0x4a68dea3314b92)) (.fork (.leaf 0x20c36b9dadd)
      (.leaf 0x4120f1337c0b4e))))))

/-- A part of `db8_116`. -/
def db8_116_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x88c221)
      (.leaf 0x1c097000cc520502410860216062017e05d016b)) (.leaf 0x12864568caa2df87fd)) (.fork
      (.leaf 0x1be7294ca49) (.leaf 0x464112d3f50fcb3abce04))) (.fork (.fork (.leaf 0x1893)
      (.leaf 0x125a44b8c7e2d48830209881c20487c91ee07ae)) (.fork (.leaf 0x1e5745b5167) (.leaf
      (words [0xc222408872060805, 0xcb6a2cc8a4a28c48, 0x830e0237ecccb2e3, 0x4e612a53f88ef53,
      0xade6b253e84f793d, 0x74c1c196b95]))))) (.fork (.fork (.fork (.fork (.leaf 0x4149050413904c)
      (.leaf 0xc922de8893)) (.leaf 0xcba32c0c29)) (.fork (.leaf 0x1c1f383cdd3)
      (.leaf 0x53194bc3fb8b8c2e08b782db8b462ce47ba))) (.fork (.fork (.leaf 0x150d20a47bb)
      (.leaf 0xcb632b09c8)) (.fork (.leaf 0x18695cf5715) (.leaf 0x1ac03f44dfb3724b7a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d24b43) (.leaf 0x1e6266b105340d4dfa))
      (.leaf 0x28d8a2c26f475c)) (.fork (.leaf 0x116532d4c47) (.leaf 0x12b7))) (.fork (.fork
      (.leaf 0x163d09441e3) (.leaf 0x57d0c73)) (.fork (.leaf 0x20cd4af52ab)
      (.leaf 0x1bec6b51ad34120f123c40eff3748cc43308cbb2e38b7b20cc814)))) (.fork (.fork (.fork
      (.leaf 0x614d851) (.leaf 0x94024606dc192062017e)) (.fork (.leaf 0x1883413d009)
      (.leaf 0xb6f))) (.fork (.fork (.leaf 0x161724cc8ed) (.leaf 0x20cd4aa4f372720833)) (.fork
      (.leaf 0x20cd671d9b1) (.leaf 0x6b4d4f6414cea43838dc93310b70257c81e)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x23ec8f7) (.leaf
      (words [0x36080c1f705fc16d, 0xc814095825408e02, 0xcece0237c089120b, 0x4668d04940fcfe23,
      0x1f9]))) (.leaf 0x14fe4f48df63328945)) (.fork (.leaf 0x162b2e7cb45)
      (.leaf 0x86821006d819205e8170))) (.fork (.fork (.leaf 0xc7f07cc199)
      (.leaf 0x118e4611050411903c40c8fec3f88fd83f44c482c709f0)) (.fork (.leaf 0x187b4a7d263)
      (.leaf 0x61b903a3c38b892e08b782d18b3c2cc8806)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e8d3a1) (.leaf 0xb33)) (.leaf 0x81a20407851d70752)) (.fork (.leaf 0x6ffcefd)
      (.leaf 0x18686190b85))) (.fork (.fork (.leaf 0x383495f) (.leaf 0x7961e567951e52)) (.fork
      (.leaf 0x1c03620585d) (.leaf 0x1d1f297c933))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x374cdcf) (.leaf 0x40f8eaf32e88c8)) (.leaf 0x3730dc235a0c2b)) (.fork
      (.leaf 0x1e593314cbb) (.leaf 0x129e3ab89fc234081f))) (.fork (.fork (.leaf 0xa7b208c75b)
      (.leaf 0x7948e0c3808df837acdd03718dbc36c8a6624e880e)) (.fork (.leaf 0x1bf153a54d5)
      (.leaf 0x7975052412503c40d4cba29cc814)))) (.fork (.fork (.fork (.leaf 0x74ddd33)
      (.leaf 0xba82e50b802db0b442cc0b1c)) (.fork (.leaf 0x171d450d12d) (.leaf
      (words [0x3a2568958243c824, 0x8c883218b6a2d34a, 0x7e0deb36f8dbc36c, 0xd3cece0e3830e023,
      0x8606179712464512, 0x21af26bc1ac96b05, 0x83])))) (.fork (.fork (.leaf 0x44749ef)
      (.leaf 0x1d4a461d1613374cb032acb842bcc833)) (.fork (.leaf 0x1fa37075bff)
      (.leaf 0x668d29a37c0dbe08e023607e01c606f01b206a0194062416b))))))

/-- A part of `db8_116`. -/
def db8_116_118 : Bank ℕ :=
  .fork db8_116_116 db8_116_117

/-- A part of `db8_116`. -/
def db8_116_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7cc1f1) (.leaf
      (words [0x36085c1fc07e816b, 0x8814204075b08e02, 0x5509042408891206, 0xe37c0cbb2e38a442,
      0x29c411104240fce0, 0x3daed669187261c1, 0x79c5d3d70]))) (.leaf 0x124e4488c722d187bf)) (.fork
      (.leaf 0x5d9ca87) (.leaf 0x49f12723f508cc))) (.fork (.fork (.leaf 0x14c9)
      (.leaf 0x2e30b822de0b6e2d40b462cf0b3208081f806c81a8063c16c)) (.fork (.leaf 0x1c0b45f5155)
      (.leaf 0x7e612b24624f2e38088c9208881f20708121f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f8cfe1) (.leaf 0x20c3)) (.leaf 0x1c0a6b79052333c81e)) (.fork (.leaf 0x6ae4dc5)
      (.leaf 0x171e5c71718))) (.fork (.fork (.leaf 0x4acc827) (.leaf 0x8311c0e3cc0f2e20a4815))
      (.fork (.leaf 0x1d3558bd609) (.leaf 0x4124f3b383cdf1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x293ca4d) (.leaf 0x15e857995e4)) (.leaf 0x175658a904e37d8a71)) (.fork
      (.leaf 0xe0b337cc2b) (.leaf 0x12744520dc42db081c20487e71f307c21ee07ae))) (.fork (.fork
      (.leaf 0x126d081c1c9) (.leaf 0x44f0fca3a78b1d)) (.fork (.leaf 0x1e614a8d291) (.leaf 0xdd1))))
      (.fork (.fork (.fork (.fork (.leaf 0x5c7d71d) (.leaf 0xfdb)) (.leaf 0x7989e583c34b8e)) (.fork
      (.leaf 0x13bf40ecfe1) (.leaf 0x4a1d0483cc4e05))) (.fork (.fork (.leaf 0x4f1493d)
      (.leaf 0x1ad56b4927c3bc0ccf2daca42)) (.fork (.leaf 0x1d3766c5993)
      (.leaf 0x83259ac4124e0e3724c9330d481f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2220886) (.leaf
      (words [0x94063c18a05fc16a, 0x81a8069819e06741, 0x8e023607f41c006c, 0xf205075b09582540,
      0xb3228c49f2224482, 0x8df032ecc832cf0, 0x40fcfe23f50ea038, 0x9a46251714575049,
      0x1f94668d2]))) (.leaf 0x14ba4e38db232188ff)) (.fork (.leaf 0x13c32e3cb35)
      (.leaf 0x6ff1bec6b14f383cb8f063bfcef23ab0ea23748cbb2e3c915))) (.fork (.fork
      (.leaf 0xa53087c17f) (.leaf 0x1e6874f0e0c3814df837b8dd03718dbc36c8a7c2540824)) (.fork
      (.leaf 0x174b4a7d253) (.leaf 0x1aca40f8dd32e3cb7b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a2d289) (.leaf 0x187b)) (.leaf 0x1e6c7500dff2550828)) (.fork (.leaf 0x18473b9cedd)
      (.leaf 0x3c4cdf13314cbb))) (.fork (.fork (.leaf 0xb752474891) (.leaf 0x5db976c5da1766))
      (.fork (.leaf 0x1ac1619d853) (.leaf 0x1e714af095f25548d320b882c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x333cccd) (.leaf
      (words [0x4525788fb232082c, 0x8dd232c4b8f2dfca, 0xbf0ef43bc8eac3a8, 0x2447104e40f8f083,
      0x1934619171457512, 0x57304af12914965, 0x7065aef6b41acb6b, 0x8331e71])))
      (.leaf 0x19c06250f342ec482c)) (.fork (.leaf 0x6b34cc1) (.leaf 0x1d2c74a0f09))) (.fork (.fork
      (.leaf 0x8f71f2c753) (.leaf 0x5d80ffd31e8b4e)) (.fork (.leaf 0x185d53654bb)
      (.leaf 0x1aed65e988662112a541110273ca8dae3238b6d28a891322e47f1)))) (.fork (.fork (.fork
      (.leaf 0x6fadbe9) (.leaf 0x79c9e6840eccb62e28a5e)) (.fork (.leaf 0x14e94595115)
      (.leaf 0x6b0586961456112914a31))) (.fork (.fork (.leaf 0xc5327ec9c9) (.leaf 0xbb32ea49bf))
      (.fork (.leaf 0x1e576ffdbf7) (.leaf
      (words [0xc906cc194064816b, 0x8218084020607ec1, 0x3108c220a4256086, 0x827e8954254890a2,
      0xb6a2cf0b322928a4, 0xf8df036b8c8c2db0, 0x49911714108fd037, 0xf062412bf4a69291,
      0x1c127001be66bc9a, 0x830dd3d705])))))))

/-- A part of `db8_116`. -/
def db8_116_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x95c255)
      (.leaf 0x414903f3ab8df03330cbb2e1425508641b3065417f)) (.leaf 0x12ac4600827)) (.fork
      (.leaf 0xcc92e74af3) (.leaf 0x1e7440c8f1332c0b8f))) (.fork (.fork (.leaf 0x75105d416b)
      (.leaf 0xdb836b8d683578b782db8b502d18b3c2cc8aff)) (.fork (.leaf 0x20c1461517b)
      (.leaf 0x7001bfe45c4ef23738b932de8b76)))) (.fork (.fork (.fork (.fork (.leaf 0x454d151)
      (.leaf 0x1aca464cc92)) (.leaf 0x14e85378d9328307b4)) (.fork (.leaf 0x1fa3383cdf1)
      (.leaf 0x58b96243ce0f2e3c40f063bf0ef23ab0ea22d208f0))) (.fork (.fork (.leaf 0x189720bc7d5)
      (.leaf 0x230c892)) (.fork (.leaf 0x1bed5cdd72b)
      (.leaf 0x103f3cc0eff3bc8ea437ecdc932c4b84))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e54b93) (.leaf 0x1d25)) (.leaf 0x14c452e8fec2cec7b8)) (.fork (.leaf 0x162f333cc75)
      (.leaf 0x6bbcb6a20bc75b))) (.fork (.fork (.leaf 0x19910884203) (.leaf 0x5ce0da723d87ca))
      (.fork (.leaf 0x1ac14edd3a3) (.leaf 0x1e5d795dbf44118ef537ecccf3308812)))) (.fork (.fork
      (.fork (.leaf 0x626d897) (.leaf 0x4ae92b03f54c522c989fa)) (.fork (.leaf 0x79d503d)
      (.leaf 0x18553724c933238b71))) (.fork (.fork (.leaf 0x199924c4909) (.leaf 0x7e85c187059bff))
      (.fork (.leaf 0x1e576b4dac9) (.leaf 0x40fcf1337c0dd33338cb1)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2554953) (.leaf
      (words [0x9e065418b05f816a, 0x822e08b021506c81, 0x308254093024608d, 0x62ddca4a2920a2a2,
      0xea53814df036f8cb, 0x1103c3cecefb3be0, 0x4625171457514241, 0x8462198846161191,
      0x19c6668d99466499, 0x30de7174f5c046fa, 0x8]))) (.leaf 0x2d38b442bf89bf)) (.fork
      (.leaf 0x61d4b93) (.leaf 0x20607ec1b606b0170))) (.fork (.fork (.leaf 0xe0b094c19f)
      (.leaf 0x49c8dc22da87e7)) (.fork (.leaf 0x1abd4a25275)
      (.leaf 0x3be0eee3a50cae3240c8631f0c7230d4782)))) (.fork (.fork (.fork (.fork
      (.leaf 0x533d4cd) (.leaf 0xa44)) (.leaf 0x4a9929c3aacb2627e88ce)) (.fork (.leaf 0x796cf13)
      (.leaf 0x752103f3cecf13))) (.fork (.fork (.leaf 0x112523c48c9)
      (.leaf 0x129a37a8cbe2e4882620708151f307c21ee07ae)) (.fork (.leaf 0x1e63621d873)
      (.leaf 0x665199224a490b1fec753))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ab8eac3aa8ea8) (.leaf 0x103e3310829)) (.leaf 0x160657f0c6f23c07c4)) (.fork
      (.leaf 0x104f37dcd6b) (.leaf 0x324cb712914a3b))) (.fork (.fork (.leaf 0xefb1fcc785)
      (.leaf 0x14ca3bb8dc2)) (.fork (.leaf 0x20c3542d501)
      (.leaf 0x20c479d9e5974b1ae540f8f2e3c4ce0537ecdc836c8ccf32e8829)))) (.fork (.fork (.fork
      (.leaf 0x79d5e71) (.leaf 0x2938a3a28489fe)) (.fork (.leaf 0x188345ed135)
      (.leaf 0x8315d3774d188458b129f411903e40f0ef537ecccc32e8b3c2cc8afd281881f))) (.fork (.fork
      (.leaf 0x126928d49f9) (.leaf 0x176f4a3112d3f68cb02e108c9)) (.fork (.leaf 0x20cd7525d37)
      (.leaf
      (words [0x8e062418005dc16a, 0x1ad067019406481, 0x81020007d81c8070, 0x208e022e08b02180,
      0x3c249ff092024])))))))

/-- A part of `db8_116`. -/
def db8_116_121 : Bank ℕ :=
  .fork db8_116_119 db8_116_120

/-- A part of `db8_116`. -/
def db8_116_122 : Bank ℕ :=
  .fork db8_116_118 db8_116_121

/-- A part of `db8_116`. -/
def db8_116_123 : Bank ℕ :=
  .fork db8_116_115 db8_116_122

/-- A part of `db8_116`. -/
def db8_116_124 : Bank ℕ :=
  .fork db8_116_108 db8_116_123

/-- A part of `db8_116`. -/
def db8_116_125 : Bank ℕ :=
  .fork db8_116_93 db8_116_124

/-- A part of `db8_116`. -/
def db8_116_126 : Bank ℕ :=
  .fork db8_116_62 db8_116_125

/-- A part of `db8_116`. -/
def db8_116_127 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5b416b)
      (.leaf 0x3cecef5093024208e021a08181fc06b419f)) (.leaf 0x1f9579a5e55)) (.fork
      (.leaf 0x1283293c9ff) (.leaf 0x7521d3e40d103232b8b82))) (.fork (.fork (.leaf 0x7e29f88)
      (.leaf 0x3ce8f123bf8eae)) (.fork (.leaf 0x1891461d137) (.leaf
      (words [0x2a23d08ea207c751, 0x8eac3a88b882d08a, 0xcb8f133c18efc3bc, 0x95d5171d40ecf383,
      0x1e5266c199]))))) (.fork (.fork (.fork (.fork (.leaf 0x3abceab) (.leaf 0x414903e))
      (.leaf 0x58095f83fd0c7523b07c0)) (.fork (.leaf 0x113f36ecd75) (.leaf 0x44f91343f30ea0)))
      (.fork (.fork (.leaf 0xf2d2094785) (.leaf 0x1aee256882e)) (.fork (.leaf 0x20cd5455501)
      (.leaf 0x1ae557ed3de4f6137b31d08ed20a47c5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2574959) (.leaf
      (words [0xca06c818b05f816a, 0x821808141fc07e81, 0xd7025408d8222086, 0x2224482f20688141,
      0xa4a2920a2a23fc8c, 0x14df036f8cbb320c, 0x3f40efb3be0ea538, 0x714575142412503f,
      0x529f498519146251, 0x21988461e58584a9, 0x3667599466499846, 0xc0f70119c666c19a,
      0x20c37e51e7174f5]))) (.leaf 0xc7e31d09c7)) (.fork (.leaf 0x6224ba9) (.leaf 0x1131))) (.fork
      (.fork (.leaf 0xeab071c1a9) (.leaf 0x4548dce2dd87f3)) (.fork (.leaf 0x1ac94a3d279)
      (.leaf 0x198865f8ccc3308cae3234c7c31c890c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14da53614d653514d2) (.leaf 0x15f0)) (.leaf 0x12a24a60ead)) (.fork
      (.leaf 0x1e6b3cc4f11) (.leaf 0x662197e6184cb1))) (.fork (.fork (.leaf 0x113924148c9)
      (.leaf 0x1e747520e0e383095c)) (.fork (.leaf 0x1e6b6245871) (.leaf
      (words [0xc20a0818205075d, 0x89f5271c95524389, 0xd48a5f2938a4c28d, 0xb32f8caa31e8b842,
      0xf133bf0ef23810df, 0x9904240c0f383cc4, 0x5cf173a583960557, 0xad665199261e5864,
      0x5bfe6fa9ae66b459, 0x4f5d307051c12701, 0x7971e527521d3e7, 0x8315fa]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1d7075a) (.leaf
      (words [0xbe06cc19505fc176, 0x420407f01fa07001, 0x6875b0908240088, 0xa27e090f23088912,
      0xdae3330cb6324ca2, 0xfcfd03ab8e0237c0, 0x4a6929145c515d40, 0x19a366612a5])))
      (.leaf 0x4ad11883810829)) (.fork (.leaf 0xcd52ea4af5) (.leaf 0x1af06b71ac85c98eee3708b71)))
      (.fork (.fork (.leaf 0x783069c16b) (.leaf 0x12684978fd43aa0b8c2e08b782db8b502d18b3c2cc8b27))
      (.fork (.leaf 0x20c5461d17d) (.leaf 0x17325ca0ccc3308cae3240c8631f8c7c23e87ce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4555153) (.leaf 0x6b28f0d32488c3))
      (.leaf 0x16165830d9b23b07c0)) (.fork (.leaf 0x20c33814df9)
      (.leaf 0x123b44b51102cd081c20487ae))) (.fork (.fork (.leaf 0x19a3203c7dd)
      (.leaf 0x44691184459114)) (.fork (.leaf 0x1beb5cf5731)
      (.leaf 0x10493ceceaf3330cc22070815))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ea0ba6)
      (.leaf 0x95d)) (.leaf 0x57c15e62d0c7c2)) (.fork (.leaf 0x171f324cc7f) (.leaf 0x28ac75c)))
      (.fork (.fork (.leaf 0x199d08b4207) (.leaf 0x6658dbd)) (.fork (.leaf 0x1acb4f053a3)
      (.leaf 0x1ac13fb0ef43bc8dc936f0cbb32c0b822cc8a4f)))) (.fork (.fork (.fork (.leaf 0x660597b)
      (.leaf 0x4ae92b03f5cc522c989fa)) (.fork (.leaf 0x7e45043)
      (.leaf 0x62698863cc4c8e3220a30255490a))) (.fork (.fork (.leaf 0x19a524f490b)
      (.leaf 0x110335fcc53)) (.fork (.leaf 0x1e5b6b65ac7)
      (.leaf 0x1d366bb127c4120f1337c4dd33310cc232c4814))))))

/-- A part of `db8_116`. -/
def db8_116_128 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7ec1f7) (.leaf
      (words [0xfa065418a05d816b, 0x8224088820407f01, 0x448071d6c23808d, 0x1243c90424088cf2,
      0xc8e2e2cb3c28dc93, 0xe0eae37c0db03330, 0x4a95291499117140, 0x19a36661879])))
      (.leaf 0x495912a3698c7a2d387c9)) (.fork (.leaf 0x18592924a2b)
      (.leaf 0x7525aca65f927640d10323c24dc532c0cae))) (.fork (.fork (.leaf 0x14f1)
      (.leaf 0x3330cc232e0cae3240c8631f0c72085820c06c819305d816c)) (.fork (.leaf 0x1c154605153)
      (.leaf 0x8311f9870412b24ab92754148cce234c81f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fb8fec3fa8fe8) (.leaf 0x1047)) (.leaf 0x1c146ba0cd32550828)) (.fork
      (.leaf 0x6afcdc9) (.leaf 0x7e71050412503c40c8fec3f88cbe2e48a66))) (.fork (.fork
      (.leaf 0x4adc82d) (.leaf 0x40e102e22e078c)) (.fork (.leaf 0x1d3558bd60f)
      (.leaf 0x1bed40fcf3b3cb8f093810dc832ecb85))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2978a5c) (.leaf 0xa122838a0c)) (.leaf 0x175658a904e37d8a73)) (.fork
      (.leaf 0xeab314cc35) (.leaf 0x4fa93e0414104640f10323f7cfd82cd0a08))) (.fork (.fork
      (.leaf 0x1277083c1c9) (.leaf 0x4e20b33)) (.fork (.leaf 0x1e634aa5295)
      (.leaf 0x53813b43c10cac)))) (.fork (.fork (.fork (.fork (.leaf 0x5ca5727) (.leaf 0xea5))
      (.leaf 0x7989e583c3cb8e)) (.fork (.leaf 0x13d7414cfe5) (.leaf 0x128736f0db232c4b8f2e14902)))
      (.fork (.fork (.leaf 0x4f64955)
      (.leaf 0x4aa50523bc8e0f374ccdf333cc512ec4b272a14a3f27f89c82568833)) (.fork
      (.leaf 0x1d3966e5993) (.leaf 0x83250493838dc9324c81f)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x224c891) (.leaf
      (words [0x84060017405b416a, 0x1ad067819406281, 0x81820307f01b706c, 0x6095022e088c2180,
      0xb6a20908141d6c25, 0xc9af06afd9a33314, 0x6b]))) (.leaf 0x14c44e60dbc3240909)) (.fork
      (.leaf 0x13e52ec4b2f) (.leaf
      (words [0xc532c0b8f27c8783, 0x8f093a88df13748c, 0xfd03440c8f383cb, 0xf6b2988d45c91614,
      0xc97e55e5c7959d3, 0x2])))) (.fork (.fork (.leaf 0xa6908d4181)
      (.leaf 0x1e727518e093808df837b8dd03718dbc36c8a86256882e)) (.fork (.leaf 0x17534aa5253)
      (.leaf 0xa0c28089c6)))) (.fork (.fork (.fork (.fork (.leaf 0x4a55291) (.leaf 0x8c3))
      (.leaf 0x1e6a74f8e012548826)) (.fork (.leaf 0x186f3c3cedd) (.leaf 0x4124fdb3abc815))) (.fork
      (.fork (.leaf 0xb8124a4893) (.leaf 0x61a18666191860)) (.fork (.leaf 0x1abf619d855)
      (.leaf 0x2e24933224c889))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d5e) (.leaf
      (words [0xf525788fb2320833, 0xccc432e8b7f27f89, 0xf8fcc3f28f083ab, 0x34625171457511c4,
      0xd3d5d89291493919, 0x1]))) (.leaf 0x19c06250f342ecc82c)) (.fork (.leaf 0x6b74ccd)
      (.leaf 0x6b6904e3338ccc251881a))) (.fork (.fork (.leaf 0x9091f74751)
      (.leaf 0x62510093208a2a)) (.fork (.leaf 0x186753954bb)
      (.leaf 0x7975aed414904940f103532e8b6a20a0814)))) (.fork (.fork (.fork
      (.leaf 0x1bf66fd1bf26fc1bee) (.leaf 0x1e6e799103d)) (.fork (.leaf 0x14f745cd11b)
      (.leaf 0xf133c1cb82))) (.fork (.fork (.leaf 0xcb7297c9c9) (.leaf 0x49a4f3b3abc833)) (.fork
      (.leaf 0x1e5d700dbf5) (.leaf 0x20d06cc16d))))))

/-- A part of `db8_116`. -/
def db8_116_129 : Bank ℕ :=
  .fork db8_116_127 db8_116_128

/-- A part of `db8_116`. -/
def db8_116_130 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6fc1bd)
      (.leaf 0x1c006fc1be637c0b77292080f08e023605dc16b)) (.leaf 0x23388c42248753)) (.fork
      (.leaf 0x14fd29c4a0d) (.leaf 0x176e458512d3ce8f313838e0532c0b84))) (.fork (.fork
      (.leaf 0x118b) (.leaf 0x2bf0af226f0890)) (.fork (.leaf 0x1ac945ad14b)
      (.leaf 0x15014aa4eae3ab08d2)))) (.fork (.fork (.fork (.fork (.leaf 0x3c4cf0d)
      (.leaf 0x1bed3f88efe3bf0ef2374cc922de8a45)) (.leaf 0x6fa1abc40c0cb124a07fc)) (.fork
      (.leaf 0x187d37c4db5) (.leaf 0x53ccdf42cecaff))) (.fork (.fork (.leaf 0x45d4813)
      (.leaf 0x2578954)) (.fork (.leaf 0x19c559055f1) (.leaf
      (words [0x7c2de8b772540832, 0x4e0c3720cce3330c, 0x1250353c4cefc3bd, 0xc6b95ad06b251914,
      0x833e0c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2844a0f) (.leaf
      (words [0xa8065018a062017e, 0x20407dc1b206c41, 0xcc8a3720bc256095, 0x23cecdf0324cc832,
      0x103c40c8fe]))) (.leaf 0x5c795f236f8a37)) (.fork (.leaf 0x1bf52e3cb79)
      (.leaf 0x44b11223a889ef))) (.fork (.fork (.leaf 0x113d08041bb) (.leaf 0x4f48df63328947))
      (.fork (.leaf 0x1c194ae527d) (.leaf 0x20708121f307c207181bc0678194062816b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x581d605) (.leaf 0x174f)) (.leaf 0x6b69ad03bbcb6c2900914)) (.fork
      (.leaf 0x116b40fcfd1) (.leaf 0x1609))) (.fork (.fork (.leaf 0x126524148d3)
      (.leaf 0x83352a93cd4af3271c833)) (.fork (.leaf 0x1ae766ed981) (.leaf 0x79b8ef537ecdc9))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2018804) (.leaf
      (words [0xa6065018f05fc16a, 0x20407001be06cc1, 0x93024208d8223084, 0xa24208ff23082560,
      0xdae32ecc9328d090, 0x40eae3808dfe37c0, 0x4a45171457503f3f, 0x1aed668d998])))
      (.leaf 0xfe83f78e9435a08b9)) (.fork (.leaf 0x40fcb8d) (.leaf 0x1e714585032383ccb02e1075c)))
      (.fork (.fork (.leaf 0x8f707bc177) (.leaf 0x185861390063330cc232e0cae3240c8931f0c7223f87d2))
      (.fork (.leaf 0x14fb4a95247) (.leaf 0x5c64f2a37f8822)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48ed237) (.leaf 0xf11)) (.leaf 0x6fd1bea373ca4c)) (.fork (.leaf 0x11893cc4ea5)
      (.leaf 0x1e5874b0814))) (.fork (.fork (.leaf 0x1f9f20bc811) (.leaf 0x4f593d44f493d0)) (.fork
      (.leaf 0x1e595d3d745) (.leaf 0x6fd505240f8f3037ecdc9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x324cc8d) (.leaf 0x8331fa07e65053)) (.leaf 0x199261990323c18b7f)) (.fork
      (.leaf 0x188d3354c85) (.leaf 0x45a916027d08c8))) (.fork (.fork (.leaf 0x1c09090421b)
      (.leaf 0x6200edb28a88fe)) (.fork (.leaf 0x1fa14fa53cd) (.leaf 0x7989e583c40b8e)))) (.fork
      (.fork (.fork (.leaf 0x1ac06af9abc6ae9ab8) (.leaf 0x19c666f10133248a3a)) (.fork
      (.leaf 0x13ab454d10d) (.leaf 0x53b93c23c48cba))) (.fork (.fork (.leaf 0x1e5324ec931)
      (.leaf 0x161423a87be)) (.fork (.leaf 0x20c96bb5ad9) (.leaf 0x3c4cdf02e10b4f))))))

/-- A part of `db8_116`. -/
def db8_116_131 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8bc229) (.leaf
      (words [0x8f062017e05c016c, 0x821806c819f06501, 0x8d822e08b0224086, 0x1093024208f02380,
      0xdf036ecc932cc8a3, 0x25abf668cf3b3bd4, 0x1e6375]))) (.leaf 0x12904590cb42e20805)) (.fork
      (.leaf 0x1c0529c4a49) (.leaf 0x79c52b2462516140d4fd63f50e0232c0b842324826))) (.fork (.fork
      (.leaf 0x198d) (.leaf 0x12744520dc42db0830209881c20487e71f307c21ee07ae)) (.fork
      (.leaf 0x1e5745cd16b) (.leaf 0x20cd54554fa496cfdb3ab8eac2cf0a7128408d220a0814)))) (.fork
      (.fork (.fork (.fork (.leaf 0x414d04d) (.leaf 0xb7a)) (.leaf 0xcba32c0c2b)) (.fork
      (.leaf 0x74acdf1) (.leaf 0xb8c2e08b782db8b462cf0b3208081f806c81a8062416c))) (.fork (.fork
      (.leaf 0x15ed1f747bf) (.leaf 0x82c208875a)) (.fork (.leaf 0x18815d5570f)
      (.leaf 0x6b00dfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d3cb4d)
      (.leaf 0x11553f28dce)) (.leaf 0x28d8a2c26fc75c)) (.fork (.leaf 0x11793324c47)
      (.leaf 0x6bc8eff3834832))) (.fork (.fork (.leaf 0x171d08141f3) (.leaf 0x6130c87)) (.fork
      (.leaf 0x15fb4e9537b) (.leaf 0x186836d0cb028c0904)))) (.fork (.fork (.fork
      (.leaf 0x185e617185a6161856) (.leaf 0x20b88241e3475c)) (.fork (.leaf 0x19a3410d011)
      (.leaf 0x614d2b44a1d0493cc4ea137ecdc9333c9fe))) (.fork (.fork (.leaf 0x163d25648eb)
      (.leaf 0x44d0fcc3f28ea03a78b1d)) (.fork (.leaf 0x1be96af5ab3) (.leaf 0x1e6274d881e))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24048ff) (.leaf
      (words [0x406c8194062817f, 0xc255089022208182, 0xd10323f40ea028d, 0x4664919145751344,
      0x74f599]))) (.leaf 0x150a4f78f2e380894f)) (.fork (.leaf 0x5c4cb53) (.leaf 0x13a03bd4dc9)))
      (.fork (.fork (.leaf 0xc93081c199) (.leaf 0x12b84ab9050411903c40c8fec3f88fdb3f38c502c909f8))
      (.fork (.leaf 0x18874a8d25f) (.leaf 0x61c186636bc902)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4eb53ab) (.leaf 0xf2f)) (.leaf 0xcca3300c332bd09c8)) (.fork (.leaf 0x700cef9)
      (.leaf 0x74a9d246af59a241250353bd4ef23724cbb))) (.fork (.fork (.leaf 0x3a948c7)
      (.leaf 0x79d9e7479c1e6e)) (.fork (.leaf 0x1c0b621d85f)
      (.leaf 0x7015ad14a94b762938a4c2308889))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37b4deb) (.leaf 0x40f8cba2e108c8)) (.leaf 0xefa3bc0e9630cc784)) (.fork
      (.leaf 0x1e63333ccbb) (.leaf 0x1875))) (.fork (.fork (.leaf 0x2d1c7c5)
      (.leaf 0x7518e093808df837b8dd03718dbc36c8a86256882e)) (.fork (.leaf 0x1bfb53cd4d5) (.leaf
      (words [0x5a232483220b87c2, 0x8df431c8b9d2d189, 0xf103b40c8fec3f8, 0x458115fa49390494,
      0xe677065ae55d5161, 0x1]))))) (.fork (.fork (.fork (.leaf 0x74f5d39)
      (.leaf 0x3810df03720db4)) (.fork (.leaf 0x172d4545129)
      (.leaf 0x6b257545d28efc3bd4c882e10b8228c48f4))) (.fork (.fork (.leaf 0x448c9f5)
      (.leaf 0x20c27529762461d1613cb0f2a3c20cb02e109c926fc95e25548c920a07ce)) (.fork
      (.leaf 0x20c5703dc03) (.leaf 0x6fecb952ddc23808d821a086018b))))))

/-- A part of `db8_116`. -/
def db8_116_132 : Bank ℕ :=
  .fork db8_116_130 db8_116_131

/-- A part of `db8_116`. -/
def db8_116_133 : Bank ℕ :=
  .fork db8_116_129 db8_116_132

/-- A part of `db8_116`. -/
def db8_116_134 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x654193) (.leaf
      (words [0x3608541c006f816b, 0x952233c81408e02, 0x5c4df02dd0a48255, 0x6f992b44ac92914,
      0x703dc0]))) (.leaf 0x20cd79dde61)) (.fork (.leaf 0x13c929a4a05) (.leaf
      (words [0x8c25788c820cc828, 0x8f103c08ea43814b, 0x59d16144b4f303c4, 0x45d152b9464d1854,
      0x799de5674a9d2])))) (.fork (.fork (.leaf 0x833e0c9) (.leaf 0x1d4874d1bea664973a538928a))
      (.fork (.leaf 0x19b9461513f)
      (.leaf 0x74ddc107025bfd5d5174b5cb50523c4ce0c37eccce3308a4a23dc8ba207c7cc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3bd4ef3) (.leaf 0x3ceccb12e3c829)) (.leaf 0x662197e323490c)) (.fork
      (.leaf 0x14fd37d4d91) (.leaf 0x1e6d40f903c40eccb832d0b8c2e20a5c))) (.fork (.fork
      (.leaf 0x44647bb) (.leaf 0xf3b3c20f043808dd03718784)) (.fork (.leaf 0x187958855e5) (.leaf
      (words [0xf8255095223247cc, 0x8cb12e3cb7b27e89, 0xbd0e0037f8dfb333, 0xc41250353f58f133,
      0x7374a95258464504, 0xdae56b75acb6b21, 0x83])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27f49f9) (.leaf
      (words [0x95063c18805f816a, 0x81b206c41ad06a01, 0x8881fa07201c006f, 0x6093024209002240,
      0xa3727fc90f23fc25, 0x40c832df8b71293c, 0x37c0ccc32d8c9332, 0x323f40f3b3bd4eae,
      0x5261457513440d10, 0x62d85d54512bf4a9, 0x6bb5acb6b2199d6, 0x1af])))
      (.leaf 0x52c14a63fb0a0d)) (.fork (.leaf 0x66fcbb3) (.leaf 0xfd03f30fca))) (.fork (.fork
      (.leaf 0x1013080c1b3) (.leaf 0x4dd08ef)) (.fork (.leaf 0x1bf54a5d281)
      (.leaf 0x125a44b8c7e2d4881c20487c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0x8fb)) (.leaf 0x17565d30ed12d388f6)) (.fork
      (.leaf 0x7e84f3b) (.leaf 0x1c196b510483bfccc43308b7b2928a4820cc814))) (.fork (.fork
      (.leaf 0x118f256c8c5) (.leaf 0x66c9886414881e)) (.fork (.leaf 0x20cd6265885)
      (.leaf 0xfec3f88b822de0a3b243c905)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f147c3) (.leaf 0x795dacb370c256093024208b4218084020607f01b0067819405d016a))
      (.leaf 0x1ed07aa1e08751)) (.fork (.leaf 0xe0b2eccaff)
      (.leaf 0x1e7145850323810cb02e1091f201c7f3))) (.fork (.fork (.leaf 0x80708ac16d)
      (.leaf 0x198461610243be0b8c2e08b7b2db8b502d18b3c2cc87f0)) (.fork (.leaf 0x13df4ad523b)
      (.leaf 0x1ac93bf0ef5324cc752e1081f)))) (.fork (.fork (.fork (.fork (.leaf 0x45d5173)
      (.leaf 0x90d)) (.leaf 0x199c6648db928e090c)) (.fork (.leaf 0x113d3b94e9f)
      (.leaf 0x6b20c922e3cb712908a3b243890c))) (.fork (.fork (.leaf 0x1c0f208c7f1)
      (.leaf 0x4991262498125e)) (.fork (.leaf 0x1c0f5d8572b)
      (.leaf 0x1ac165f8fec3f88ef43bc8dc932ecc7f2decb3225508c8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31d4c71) (.leaf 0x7e61f974afd17245b10353f6cf3b38388d3))
      (.leaf 0x65f98523bc8b6d)) (.fork (.leaf 0x6134c89) (.leaf 0x13bc28087aa))) (.fork (.fork
      (.leaf 0x1ad108d420d) (.leaf 0x1d463824a86256882e)) (.fork (.leaf 0x1d2d4f2d3b7)
      (.leaf 0x1e627959d2a414904940d4ccf32ec812)))) (.fork (.fork (.fork (.leaf 0x66959a3)
      (.leaf 0x164258e0ff531d0b48)) (.fork (.leaf 0x126144d5103) (.leaf 0x1adb413c947))) (.fork
      (.fork (.leaf 0x1aef256c915) (.leaf 0x1ade6b714cb4e84df637d0ccf)) (.fork
      (.leaf 0x1e756bc5acb) (.leaf 0x1f9e7e51e52410cded3300b93224480e))))))

/-- A part of `db8_116`. -/
def db8_116_135 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x83c20d) (.leaf 0x4504ea508141f907001ba))
      (.leaf 0x12784530dc82dc07e7)) (.fork (.leaf 0x19a3299ca35)
      (.leaf 0x706528a49cd161454512d3f50e0f32c0b842dc0b6c29288cc))) (.fork (.fork (.leaf 0x172f)
      (.leaf 0x24208e022e08901de07501ca07001b1)) (.fork (.leaf 0x1d3f461d15f) (.leaf
      (words [0x4a28e890f208881f, 0x8cc2324cc7c2dd8a, 0x7ecdce36f8dbc333, 0xc44690523f28e023,
      0x50a4619174458111, 0xddd2b664d7305c49, 0x7e65e5674]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x40d5031) (.leaf 0x7051c12623572d497cfd637f8c932dc48ff2308822)) (.leaf 0x22c088819f))
      (.fork (.leaf 0x6fd4dd3) (.leaf 0x496112c31f07c9))) (.fork (.fork (.leaf 0x13d9208c7b1)
      (.leaf 0x6ff8ccd2deca4c)) (.fork (.leaf 0x1f9958e5625)
      (.leaf 0x4148fe2383ce0437ecdc832e8814))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c9cb25) (.leaf 0x199c61c103c3c40b8e)) (.leaf 0x8001f606c01a6062c16a)) (.fork
      (.leaf 0x4124cc3) (.leaf 0x15165431050411903c40c8fee3fb0fd82cf8a12))) (.fork (.fork
      (.leaf 0x14bb07ec1df) (.leaf 0x620904e2e7c81a)) (.fork (.leaf 0x1f974acd2a1)
      (.leaf 0x1bfe4120cc32dd895c)))) (.fork (.fork (.fork (.leaf 0x5d4574d)
      (.leaf 0x8321f9c3cdcbb02a10958)) (.fork (.leaf 0x543cfeb)
      (.leaf 0x61e52874124fda3cc4eaf37ecccf20cc828))) (.fork (.fork (.leaf 0x53ec947)
      (.leaf 0x8335f9f7065aef6b55ad24aa527c46491903cdcef2337cccf2dd09ff271c8c9)) (.fork
      (.leaf 0x1e716705999) (.leaf 0x1fa23bc8e0e372481e)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x234c8d1) (.leaf
      (words [0x407e81b2065417f, 0xc82408dc22408882, 0x43c90423fc8cf20b, 0x53330c8428dca2c2,
      0xe0c3814e0237c0db, 0x452644984f2b3ab8, 0x61c985d4a9529f4a, 0x9974f5acb6651992, 0x1f])))
      (.leaf 0x14e04ed0f0432b0929)) (.fork (.leaf 0x15112ec4b39) (.leaf 0x19bf))) (.fork (.fork
      (.leaf 0xb77085c18b) (.leaf 0x1c066ff0f383cb8f103c18eff3bc8eac3a88b76292891e)) (.fork
      (.leaf 0x176f4afd25b) (.leaf 0x1ac13bd4cbb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12be4af12ba4ae12b6) (.leaf 0xc7f)) (.leaf 0x8f0232069c18805f8174)) (.fork
      (.leaf 0x6b74ef3) (.leaf 0x65fcdfb3314cb832b8a4f243c815))) (.fork (.fork (.leaf 0x321c905)
      (.leaf 0x6b79adc6b69ad8)) (.fork (.leaf 0x1ae56235851) (.leaf 0x1d3f461d15c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x36ecdb9) (.leaf
      (words [0x1c20547cc1f087be, 0x8a4a271c94e20b88, 0xe9cb812dd4b6c2d0, 0xe36e8cb13208c7a2,
      0x171457505340f8dc, 0x45abc66a19a64a95, 0x7015ae56b79adc6b, 0x20c879c5c19])))
      (.leaf 0xa4e29109c7)) (.fork (.leaf 0x7024ccf)
      (.leaf 0x8335e5274ddadd413903f2908886207c8071d68751))) (.fork (.fork (.leaf 0x95b20bc753)
      (.leaf 0x8319051)) (.fork (.leaf 0x1abf53954cf)
      (.leaf 0x20c579ade5d6fd5add6b4523b412503c40d4f063bd0e042dec9c82308814)))) (.fork (.fork
      (.fork (.leaf 0x704dc11) (.leaf 0x83220be413ccc82e70a70)) (.fork (.leaf 0x1617459d121)
      (.leaf 0x57cd2644968fda3ab8a4c2908a1028189ff))) (.fork (.fork (.leaf 0x3bcca45)
      (.leaf 0x464cfd63f50f3b20cc826)) (.fork (.leaf 0x1e757075bf5)
      (.leaf 0x1c0f2ddc891094024208e021a08601b306b01920638175))))))

/-- A part of `db8_116`. -/
def db8_116_136 : Bank ℕ :=
  .fork db8_116_134 db8_116_135

/-- A part of `db8_116`. -/
def db8_116_137 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7741d9)
      (.leaf 0x105240fceae37c0ccc32ecb8508641c9065416b)) (.leaf 0xfda3f4078f)) (.fork
      (.leaf 0x5c4ca31) (.leaf 0x4a4116432d0b88))) (.fork (.fork (.leaf 0x137f)
      (.leaf 0x40f8f1232e8b8e)) (.fork (.leaf 0x1ae7461d14b)
      (.leaf 0x7e81f957e2de5674c9c0066997394108dfb3314b8a2da8b4f292881a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3f40fce3f30fca) (.leaf 0xb8f)) (.leaf 0x1c006b510483304814)) (.fork
      (.leaf 0x6674dbd) (.leaf 0x4e6138e3f88b8c2e08b782db8b462cc47ae))) (.fork (.fork
      (.leaf 0x499c7df) (.leaf 0x8339fa27e81d484640f3a3ce0f36382882e)) (.fork (.leaf 0x1aef58fd5f9)
      (.leaf 0x74b504940d0f123810dfb32ecb8f2e1481f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2910a422900a3e) (.leaf 0x2d30b422bf0a4c2908a0627f09f2))
      (.leaf 0x173858310303c10a55)) (.fork (.leaf 0x1f892e74b93) (.leaf 0x14da53614d4))) (.fork
      (.fork (.leaf 0x1191095c1bf) (.leaf 0x5cd902e3c08a53)) (.fork (.leaf 0x1d3d4ac5289)
      (.leaf 0x52e8fec2cf890f)))) (.fork (.fork (.fork (.fork (.leaf 0x163858d963458c9630)
      (.leaf 0x3f40783)) (.leaf 0x7019bfc3bfcb76292891e)) (.fork (.leaf 0x128740bcfd5)
      (.leaf 0x20cd4a1d04940f0f313c4ce0536c8ccf28b8902))) (.fork (.fork (.leaf 0x4dd48f1)
      (.leaf 0x669126527fc8d3)) (.fork (.leaf 0x1c0966c5989) (.leaf 0xe0f3810dfb372495c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a08262090822) (.leaf
      (words [0x8f0628184060017a, 0x1f806c81a7067c1, 0xd7024908f822e089, 0xa224482f20688141,
      0xf3b3808df036f895, 0x8d29a412503f3f88, 0x1f9466]))) (.leaf 0x529937a31c88eb)) (.fork
      (.leaf 0x12a52e74b25) (.leaf 0x45850323810cb02e10b71291075a))) (.fork (.fork
      (.leaf 0x9bd062417f) (.leaf 0x13c24ee0e0c3808df837b8dd03718dbc36c8d8728207b0)) (.fork
      (.leaf 0x171d49b5259) (.leaf 0x11894124f3038148292070815)))) (.fork (.fork (.fork (.fork
      (.leaf 0x127849d927449c9270) (.leaf 0x12a3)) (.leaf 0x7971d3037d4a702510818)) (.fork
      (.leaf 0x4aa4eaf) (.leaf 0x198b65fca4f))) (.fork (.fork (.leaf 0xa5f24cc889)
      (.leaf 0x584160e5831608)) (.fork (.leaf 0x20c35d8d759) (.leaf
      (words [0x1f244c8c91d6c753, 0x4a4527c8951249c9, 0x238c7c2e38b7b295, 0xe32f8cbb32d8cab3,
      0xe0e3830df63708db, 0xc8fd63c08efa3a80, 0x457504440e903440, 0x91461917245c515e,
      0x9ad1669185a4a451, 0x9a9e577065af06bb, 0x1e717])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3310cc23300cbe) (.leaf 0x79c563d25647be)) (.leaf 0x19a861f10482e54814)) (.fork
      (.leaf 0x19a53304c8f) (.leaf 0x79adc136fc1bee))) (.fork (.fork (.leaf 0x1f8908f4233)
      (.leaf 0x20be3cc4ba629e894e)) (.fork (.leaf 0x1637542d4a7) (.leaf 0x36c8cb12e3cb85)))) (.fork
      (.fork (.fork (.leaf 0x6b7dadb) (.leaf 0x7511d3a40c4caa2df8a52)) (.fork (.leaf 0x14bb44dd119)
      (.leaf
      (words [0x882dc4a4528a881a, 0xdec37a8ccc3304c, 0xce0f063bf0ef53ab, 0x6b2585457995e03,
      0x6ffdad])))) (.fork (.fork (.leaf 0xb8129549bf) (.leaf 0x66e188c3cb0824)) (.fork
      (.leaf 0x1d397045beb) (.leaf 0x40fcf313abcdf03330cbb))))))

/-- A part of `db8_116`. -/
def db8_116_138 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x93024a0920246) (.leaf
      (words [0x2f08dc1fa06cc16a, 0x4df02e14b7123488, 0x1110423ceceae381, 0x44af12a04a7d1914,
      0xc0066a19a4668d51, 0x65f9679d1d2d7071, 0x7e]))) (.leaf 0x12aa45f8dfa3338819)) (.fork
      (.leaf 0x21f52a14a7b) (.leaf 0x1190458512d40d10323f58fca3abce0f3738dcd32c0b84))) (.fork
      (.fork (.leaf 0x1c1b) (.leaf 0x52a137c31d095c254890c24088eb23408c6)) (.fork
      (.leaf 0x1e6f464516b) (.leaf
      (words [0xff27d494f243c8c9, 0xcb3c29cca3a28c49, 0xab8e0236f8c862e3, 0x640c8fec3f6cf2e3,
      0x3d44afd2a5414104, 0x830d9935d55]))))) (.fork (.fork (.fork (.fork (.leaf 0x44bd12d)
      (.leaf 0x129146391643248c32)) (.leaf 0x11644568d7527b88c2)) (.fork (.leaf 0x79ace03)
      (.leaf 0x40f0caf))) (.fork (.fork (.leaf 0x175f208c7c9) (.leaf 0x1f987e50f31)) (.fork
      (.leaf 0x19b35d4d71d) (.leaf 0x74f9d3c40fd0323cc4cae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e10b822e00b7e) (.leaf 0x3f44f3b3a94e0e)) (.leaf 0x114244e0fd03a90b1d)) (.fork
      (.leaf 0x15e93224c75) (.leaf 0x4af92b43f689fe))) (.fork (.fork (.leaf 0x187b08dc1fb)
      (.leaf 0x6bb8cdd256882e)) (.fork (.leaf 0x18534e9538f) (.leaf 0x6b448b920508121fa4751))))
      (.fork (.fork (.fork (.leaf 0x6215881) (.leaf 0xf3a3cc0e95)) (.fork (.leaf 0x74e5035)
      (.leaf 0x3bfcdfb374cccf))) (.fork (.fork (.leaf 0x176525548fb)
      (.leaf 0x83212b94aa527c463d15d41490503cdce0f30ccaf2272495a256082e)) (.fork
      (.leaf 0x1d376b7dac1) (.leaf 0x414d0353c48815)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24a0926) (.leaf 0x798d9a361e4df036d4b3c08e023608881fa07d81b006a419e063c16a))
      (.leaf 0x7ca1f0078e1e1075b)) (.fork (.leaf 0x17612ea4b4f) (.leaf 0x625988c322475a))) (.fork
      (.fork (.leaf 0xdb507f41a3) (.leaf 0x20c882f9053411903c40c8fec3f88fd83f38cc82e70a70)) (.fork
      (.leaf 0x199d4a5526d) (.leaf 0x45f11723a7c9f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4fa53e7) (.leaf 0x1ac0)) (.leaf 0x10524120e97)) (.fork (.leaf 0x74d4f09)
      (.leaf 0x126836fcc93))) (.fork (.fork (.leaf 0x1027247c8bb) (.leaf 0x3ab8ea42098783)) (.fork
      (.leaf 0x1d3f6235861) (.leaf 0x1e5737ecdc9284081f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3838e0c3828e08) (.leaf 0x17305cb564258f963c581503e32e8b8f2dac7be))
      (.leaf 0x128249e0fda314c8d2)) (.fork (.leaf 0xfcb35ccd69) (.leaf 0x13b43c24cb1))) (.fork
      (.fork (.leaf 0x3834833) (.leaf 0x7e8df964120cc2)) (.fork (.leaf 0x1d47543d4e5)
      (.leaf 0x7975052412503c40d4cba230c814)))) (.fork (.fork (.fork (.leaf 0x7965e57)
      (.leaf 0x1f9674a9ad261e96224f29172)) (.fork (.leaf 0x176d464d12d)
      (.leaf 0x1ac95d5174a3bf0ef52e10a31))) (.fork (.fork (.leaf 0x117129a49f1)
      (.leaf 0x176f4a3112d32c0b8425548c9)) (.fork (.leaf 0x1f997505d2d) (.leaf
      (words [0x94063818905b016a, 0x81ac068c19e06641, 0x8541ca07201bd06c, 0x4233c891092822c0,
      0xb7e291095a256095, 0xc8efc3a94df032ec, 0x4a45189412503f40, 0x9479c5c0f6bb929a,
      0x833df])))))))

/-- A part of `db8_116`. -/
def db8_116_139 : Bank ℕ :=
  .fork db8_116_137 db8_116_138

/-- A part of `db8_116`. -/
def db8_116_140 : Bank ℕ :=
  .fork db8_116_136 db8_116_139

/-- A part of `db8_116`. -/
def db8_116_141 : Bank ℕ :=
  .fork db8_116_133 db8_116_140

/-- A part of `db8_116`. -/
def db8_116_142 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x60417f)
      (.leaf 0x668d98b61754f353114be3fb0a0e08541fb077018b)) (.leaf 0x20c579ade61)) (.fork
      (.leaf 0x138f28c4a07) (.leaf 0x464919044b4fcb))) (.fork (.fork (.leaf 0x7e8dfa1)
      (.leaf 0x176c5d617445cc171c52c1258)) (.fork (.leaf 0x1985454513d) (.leaf
      (words [0x223e08ee207c807, 0x8b8a255093224309, 0xc4cef53808dfb333, 0x445c116c41490323,
      0x9a6621174b58b118, 0x65d3474b1c116b05, 0x7e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b74edb) (.leaf 0xcaf)) (.leaf 0x6171852320c902)) (.fork (.leaf 0x129b37acd7d)
      (.leaf 0x4ac926248e8fca3abcb6a27fc8ce))) (.fork (.fork (.leaf 0x101d1fa478f)
      (.leaf 0x4024e971e3c783)) (.fork (.leaf 0x185357ed5e9)
      (.leaf 0x1e606b71ac941410463c48f103330cc232c4b842070812))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27249c7) (.leaf
      (words [0x9e065018a060016a, 0x41ca07181b206c41, 0x95023608b822c07e, 0x261c129123fc82f0,
      0x830d87]))) (.leaf 0x12584938fd83ab09f9)) (.fork (.leaf 0x664cb85) (.leaf 0x543c95c)))
      (.fork (.fork (.leaf 0x9041ad) (.leaf 0x129a37a8cbe2e48815)) (.fork (.leaf 0x1ae74acd279)
      (.leaf 0x6b71ad23bbca42)))) (.fork (.fork (.fork (.fork (.leaf 0x14f853d94f453c94f0)
      (.leaf 0x173b)) (.leaf 0x14fe53d0ebd2ce8a0e)) (.fork (.leaf 0x1e773cecf13)
      (.leaf 0x189a620185e61718543220c86320c955))) (.fork (.fork (.leaf 0x116724cc8c5)
      (.leaf 0x7061aec256082c)) (.fork (.leaf 0x1f97624587b)
      (.leaf 0x18523fb0dfb3724a30243875d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ec47ad) (.leaf 0x4a94dae28a81f7064c175)) (.leaf 0x4af91923838833)) (.fork
      (.leaf 0xd932cecaff) (.leaf 0x79c5aca6b21ac54a44b6a))) (.fork (.fork (.leaf 0x7d507e416d)
      (.leaf 0x57c95e82e30b822de0b6e2d24b3c2cc87c4)) (.fork (.leaf 0x138f498d23b)
      (.leaf 0x1ac95cc172a3bf0ef5324cc752e1081f)))) (.fork (.fork (.fork (.fork (.leaf 0x45a5165)
      (.leaf 0x127249a0f0c32488c3)) (.leaf 0x187261a0daf28c0904)) (.fork (.leaf 0xff53b24e97)
      (.leaf 0x833a0cc831103c40c8fec3f88ccb))) (.fork (.fork (.leaf 0x1adb206c7e9)
      (.leaf 0x45a91684599164)) (.fork (.leaf 0x1bf75d15731)
      (.leaf 0x1ac140f0fec3f88ef43bc8dfb3724cb031d4b8e2cc88fb))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3124c47)
      (.leaf 0x171c52b12b24a2927c496524e3f28eee3abcb822de0b6a2cfcb3c2cc88d3))
      (.leaf 0x5c717122d3c7cc)) (.fork (.leaf 0x174132d4c79) (.leaf 0x4f64fe2))) (.fork (.fork
      (.leaf 0x19c10944201) (.leaf 0x1e5237c4a6624e880e)) (.fork (.leaf 0x1be94ed53ab)
      (.leaf 0x17465cf0e0c3808dee3718db223e87ce)))) (.fork (.fork (.fork
      (.leaf 0x19946649990663998c) (.leaf 0x13e84f78fe12cc8a06)) (.fork (.leaf 0x830d051)
      (.leaf 0x13c5))) (.fork (.fork (.leaf 0x1ab12474913) (.leaf 0x234c8c9)) (.fork
      (.leaf 0x1e6b6b9dacb) (.leaf 0x414cf1337c0cb1))))))

/-- A part of `db8_116`. -/
def db8_116_143 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x81c201)
      (.leaf 0x20c83cece0e3830deb2a1095809582540624181)) (.leaf 0x125e44c8dae32087d5)) (.fork
      (.leaf 0x188329cca2d) (.leaf 0x6bb9ae42db0a40))) (.fork (.fork (.leaf 0x160b)
      (.leaf 0x3ce0f2e3c40f063bf0ef23ab0ea208f023206b418805f8174)) (.fork (.leaf 0x1d2d45cd15f)
      (.leaf 0x19935c7d2824950fda3bd4dbc28e8a31243c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4049010) (.leaf
      (words [0xf027b888920a47cc, 0xcb712cf0a4a29209, 0x6e0cc43210c822e2, 0x13cd8efe37f8dba3,
      0x17145a11644520fd, 0x612b549a12444639, 0x66e99a866995f04f, 0x1c127015bf0])))
      (.leaf 0x1c1a6bb8cdf256882e)) (.fork (.leaf 0x1ae53804dc5) (.leaf 0x667199236e490c))) (.fork
      (.fork (.leaf 0x13951f747ab) (.leaf 0x65f98523bd4b70)) (.fork (.leaf 0x1e6958d5617) (.leaf
      (words [0xce20cc824207c75d, 0xa3a26fc955243c8, 0x24cb8b2df8b71291, 0xb37d8dc636f8cb63,
      0xef53ab0ea23810df, 0x40f063c10f023bf0, 0x41250323f28f313c, 0xbf66999924a29244,
      0x1c196fa9ade6b21a, 0x2f9f947529d3c74d, 0x20c08])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a18a84) (.leaf 0x65f18504070ef02e08b782db4b3c2cc87e8))
      (.leaf 0x176e5908f3a3838a85)) (.fork (.leaf 0xf2b334cc33)
      (.leaf 0x49111182cf081c20487cc1f087b7))) (.fork (.fork (.leaf 0x129f08dc1c9)
      (.leaf 0x185a4098efa2dec7f2)) (.fork (.leaf 0x1e714ae5291) (.leaf 0x1e63414cf123c40df1))))
      (.fork (.fork (.fork (.fork (.leaf 0x5ced739) (.leaf 0x1123)) (.leaf 0x8311f983cb4954))
      (.fork (.leaf 0x14e540d4fef) (.leaf 0x20cd4a210493ce0f3137e0ccc2070815))) (.fork (.fork
      (.leaf 0x52c48fb) (.leaf 0x1c016b410493314815)) (.fork (.leaf 0x1e6166b5997)
      (.leaf 0x45f512c4488c722d189ff234c7c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23248c5) (.leaf
      (words [0x608141b205f816a, 0x88141d70240088c2, 0x8e88ff224482f206, 0x36f8cbb2cf0a4f2,
      0x3f3f88efb3a88df, 0x25c0f701199d4125, 0x830df9479c5e6375]))) (.leaf 0x14d44ea0ef8373091d))
      (.fork (.leaf 0x5314b3f) (.leaf 0x1cf06a019e0650175))) (.fork (.fork (.leaf 0xb1d06f418b)
      (.leaf 0x12aa4a80f383cb8f103c18efc3bc8ea927f88d2)) (.fork (.leaf 0x17634acd259)
      (.leaf 0x37e481c)))) (.fork (.fork (.fork (.fork (.leaf 0x4aa52a5) (.leaf 0xdb4))
      (.leaf 0x1e767528e092578832)) (.fork (.leaf 0x1ac93c4cef3) (.leaf 0x1aca40f8f133724cbb)))
      (.fork (.fork (.leaf 0xba92544893) (.leaf 0x6651992664198e)) (.fork (.leaf 0x1ad361ed853)
      (.leaf
      (words [0x45256c955249c828, 0xcb892e14b7b297ca, 0xe0f313a88e0432e, 0x6b052a84a8917c4,
      0xe7179b1e6a7015bf, 0x8315])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3698da4)
      (.leaf 0x1d3d4acd24e464d18945c503e3c20eaf3310cba27f89f52320833))
      (.leaf 0x85820c06c819505d816c)) (.fork (.leaf 0x6fd4cb9)
      (.leaf 0x8309e6a74ddd2441390353338ccc))) (.fork (.fork (.leaf 0x9312014751)
      (.leaf 0x74e1033)) (.fork (.leaf 0x198f537d4c1) (.leaf 0x7975aed414904940f103532e8814))))
      (.fork (.fork (.fork (.leaf 0x7005bff) (.leaf 0x7e89f984114cc4)) (.fork (.leaf 0x15e944dd123)
      (.leaf 0x41249f2207c815))) (.fork (.fork (.leaf 0x36cca31)
      (.leaf 0x1e7079996163c38cb42e20a5c)) (.fork (.leaf 0x1e67703dbf1) (.leaf
      (words [0xa60670194064816a, 0xc1c006f81b306b41, 0x90823608b822c07e, 0x41d6c25509202460,
      0xa2c2308891209081, 0xc8fe23ceccc532d8, 0x6699171412503c40, 0x7e519a8])))))))

/-- A part of `db8_116`. -/
def db8_116_144 : Bank ℕ :=
  .fork db8_116_142 db8_116_143

/-- A part of `db8_116`. -/
def db8_116_145 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7441cf)
      (.leaf 0x61b5291499126224c490424088cf)) (.leaf 0xeae3a90783)) (.fork (.leaf 0x57d4a41)
      (.leaf 0x53913b83c20cb0))) (.fork (.fork (.leaf 0x127f) (.leaf 0x3fb8b3e28487ba)) (.fork
      (.leaf 0x1ad545d514d) (.leaf 0x1ad161e58654a8129e49912623f589fa241090223488ce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3cbcf2d) (.leaf 0x104640d0fe23bc8cc22e3cb7a))
      (.leaf 0x1bee6b08cb9)) (.fork (.leaf 0x197f3724dbd)
      (.leaf 0x4639184414104640f10323fb0fe23f2cc482c709f0))) (.fork (.fork (.leaf 0x49147bb)
      (.leaf 0x3ce8f30)) (.fork (.leaf 0x1acb586d5fd)
      (.leaf 0x20c36b5504940f10353330b7b2908829))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28c4a2d) (.leaf 0x414903f3ab8df03330cbb)) (.leaf 0x17305810efc3740a49)) (.fork
      (.leaf 0x1d3d2ea4b81) (.leaf 0x83220be414d04640f10323fb0fe23f60cc82e70a70))) (.fork (.fork
      (.leaf 0x116508a41bb) (.leaf 0x4dd0a07)) (.fork (.leaf 0x1d294a75289)
      (.leaf 0x1add66b197f)))) (.fork (.fork (.fork (.fork (.leaf 0x586d619) (.leaf 0x44f0fd1))
      (.leaf 0x6b69ad03bd4b6c2900914)) (.fork (.leaf 0x4604fd1) (.leaf 0x20ce414ce0537ec81f)))
      (.fork (.fork (.leaf 0x129b24ec8cd) (.leaf 0x12a94a68b2427e08cc)) (.fork
      (.leaf 0x1bf5667d989) (.leaf 0x61c185c36b8c8228c4905)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2054813) (.leaf
      (words [0xa6065018805f816a, 0x8236084020506c01, 0x88256095024c090, 0x727fc8ff234882f2,
      0xdf03230a4f28e8a3, 0x2cf3b3bd4eae37f8, 0x7525c0f6afd99d66, 0x1e63]))) (.leaf 0x111244208c7))
      (.fork (.leaf 0x11712e54b1d) (.leaf 0x1e7040c8e0f32c0b84257c833))) (.fork (.fork
      (.leaf 0x93308ac177) (.leaf 0x1bfc6b410443330cc132e0cae3240c8631f0c7224f0810)) (.fork
      (.leaf 0x16054a05251) (.leaf 0x20cc829)))) (.fork (.fork (.fork (.fork (.leaf 0x496d259)
      (.leaf 0x1add)) (.leaf 0x7961d2c37ac814)) (.fork (.leaf 0x12873c0cea9)
      (.leaf 0x4aa129e3aac9fc))) (.fork (.fork (.leaf 0x9ef230c887) (.leaf 0x53b94ec53a14e6))
      (.fork (.leaf 0x1e775dbd747) (.leaf 0x414cf3037ecdc92548833))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x32bccad) (.leaf 0x4a18cc532c4b82)) (.leaf 0x199c61c103c3c40b8b)) (.fork
      (.leaf 0x6624c93) (.leaf 0x833e0c279adc056b7962e41390433308cbe207c751))) (.fork (.fork
      (.leaf 0x1d49095c223) (.leaf 0x7008efd)) (.fork (.leaf 0x20cd4fa53d7)
      (.leaf 0x1fa27e8174b5884f3b3828e08)))) (.fork (.fork (.fork (.leaf 0x1ad46b49ad06b39acc)
      (.leaf 0x1c1a70410252dd8a4a)) (.fork (.leaf 0x13cd45d5111) (.leaf 0x6bb4fed))) (.fork (.fork
      (.leaf 0xaf3271c9bd) (.leaf 0x5d416244120df0)) (.fork (.leaf 0x1d2d7005bed)
      (.leaf 0x19a465f98502dc4a45))))))

/-- A part of `db8_116`. -/
def db8_116_146 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8e4235) (.leaf
      (words [0x8f062017e05d816b, 0x81ad06a019f06501, 0x8e0236089021806c, 0x4233c8041f307c20,
      0xc932e2caff24c490, 0x8dfe37c0db832ec, 0x3f58efc3a88e9e38, 0xa54a7d291499103f,
      0x1c0f6bb59a366752]))) (.leaf 0x12a045d0df0331080f)) (.fork (.leaf 0x1d472a1ca55)
      (.leaf 0x6fad7453f2cdcd35accbb324cb8f))) (.fork (.fork (.leaf 0x1ad7)
      (.leaf 0x12ba4638e0a3378bb220bc82620708121f307c21ee07ae)) (.fork (.leaf 0x1e6b461d169) (.leaf
      (words [0x55243c828207c814, 0x4a3a28c4a1027fc9, 0x218b8c2da8b3c29c, 0x53ab8e0c37ecdbe3,
      0x1883f6cfd03ce0ef, 0xf5d37664d884496d, 0x83360c574]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x111a44611164451112) (.leaf 0xcc3)) (.leaf 0x103a40c0d6922e878e)) (.fork
      (.leaf 0x74fce05) (.leaf 0x52fcb3c))) (.fork (.fork (.leaf 0x164320cc7c5)
      (.leaf 0x6200c882410903)) (.fork (.leaf 0x19935ced71d) (.leaf 0x74b4dfb32c4b82))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2dc4b6f) (.leaf 0x124e4488c721f107c2))
      (.leaf 0xdbe36d0afd)) (.fork (.leaf 0x128732acc51) (.leaf 0x19816148c892daca36))) (.fork
      (.fork (.leaf 0x185d08641fb) (.leaf 0x1ac640e8cbb24c8806)) (.fork (.leaf 0x17314eb5385)
      (.leaf 0x13d94ed50323c24cae2e0895c)))) (.fork (.fork (.fork (.leaf 0x61a5865)
      (.leaf 0x95825388bb2240886)) (.fork (.leaf 0x1bfb410d025)
      (.leaf 0x7e8d87d4a1d0493cc4f1337ecdbc333c812))) (.fork (.fork (.leaf 0x172524548f7)
      (.leaf 0x7e89fa061e52b94aa518e463518444f8fcb35ccb1b2bcc9f827c08cc)) (.fork
      (.leaf 0x1d296b45abd) (.leaf 0x79b1e6a7971e523c4cb882dfca5f253c893)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x243c909) (.leaf
      (words [0x94063c18a060016a, 0x23708881fa06c81, 0x3fc8cf2324824095, 0x32e14b712cf095f2,
      0xeae3814df036d4c8, 0x8525e4644fd43bec, 0x703d8724a7d29149, 0x1f99])))
      (.leaf 0x54493e63cd8e0a337895f)) (.fork (.leaf 0x17392e04b4f) (.leaf 0x3cdcc32))) (.fork
      (.fork (.leaf 0xccb08fc195) (.leaf 0x163c58c9050411903c40c8ff33fb0fe23f60fce31b8b42)) (.fork
      (.leaf 0x197b49cd269) (.leaf 0x445910c3a80d74312095c254890c24088f823b88c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13cc4f293c84f193c4) (.leaf 0x1d41)) (.leaf 0x37d0dea3584afc)) (.fork
      (.leaf 0x1c1f3ceceff) (.leaf 0x1109))) (.fork (.fork (.leaf 0x3cec95d)
      (.leaf 0x82620708121f307c21ee07ae07101ba06701920620171)) (.fork (.leaf 0x1d2b61f5861) (.leaf
      (words [0x1027d49552410902, 0x8db23218b3c2914a, 0xc8fec3f44ea43a8, 0x34461050411903c4,
      0x6b45853462517])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37ecdf5)
      (.leaf 0x12584938eac27f09f523247c2)) (.leaf 0x11504518fca31248c2)) (.fork
      (.leaf 0xe9735acd61) (.leaf 0x6b013c93c4cdf13720dc63314a44))) (.fork (.fork (.leaf 0x333481f)
      (.leaf 0x58f1050411903c40c8ff33fb0fe23f60fce31b8b42)) (.fork (.leaf 0x1d3153f54df)
      (.leaf 0x1e70799903e40f0cb42e20a5c)))) (.fork (.fork (.fork (.leaf 0x7525d47)
      (.leaf 0x188e61e986661495e64e39136)) (.fork (.leaf 0x174d45b512d)
      (.leaf 0x1bf03c0cefe3bf0dd3292091c1fc0785))) (.fork (.fork (.leaf 0x114b290c9f5)
      (.leaf 0x5dbd187458512d32c0b8425548c9)) (.fork (.leaf 0x20cf7075c09) (.leaf
      (words [0x2808341bb067818b, 0x7c2092824608b82, 0xddc91d20a47f01f3, 0x537c0dbe3238b8e2,
      0x13f4108f34382ce0, 0x553984ac118445c5, 0x664998465f985861, 0x6a703dae8668d99d,
      0x79c5e])))))))

/-- A part of `db8_116`. -/
def db8_116_147 : Bank ℕ :=
  .fork db8_116_145 db8_116_146

/-- A part of `db8_116`. -/
def db8_116_148 : Bank ℕ :=
  .fork db8_116_144 db8_116_147

/-- A part of `db8_116`. -/
def db8_116_149 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b606c81b0)
      (.leaf 0x185a61412b144d0db03220c8628b0a2a233c82f09441fc07e81b3065416b))
      (.leaf 0x7181bc0678194062816d)) (.fork (.leaf 0x52c4a13) (.leaf 0x5d0161440e0f0c))) (.fork
      (.fork (.leaf 0x113b) (.leaf 0x20cc79d1c1c671176c54512bc)) (.fork (.leaf 0x1ab94585149)
      (.leaf
      (words [0x8f2dc4a3a28c490f, 0x8ef53a94dbe324cb, 0x1e57545d310353f6, 0xd7015ac96b059996,
      0x1d2]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c20f063c10f02) (.leaf 0xcb5))
      (.leaf 0x6629980324c90e)) (.fork (.leaf 0x184d370cdb5) (.leaf 0xb4f2d08afc))) (.fork (.fork
      (.leaf 0x45147e7) (.leaf 0x703cefe3748a4d)) (.fork (.leaf 0x1993583d5f1) (.leaf
      (words [0x73251890b222481a, 0x8c8231e8b772d08a, 0xf88dfe37ecdd332f, 0x493904940f10323,
      0x629586160457cd5f, 0xf9bea66b59896171, 0x830dd327049c006f, 0x20c8])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2824a03)
      (.leaf 0x20c3798dc093cac24108b8224088821007281b7065418805f816d)) (.leaf 0x5c515e836d0a2d))
      (.fork (.leaf 0x1adb2e7cb6d) (.leaf 0x79a9d3e3804df837b8dd03718dbc36c8952))) (.fork (.fork
      (.leaf 0x104908e41b7) (.leaf 0x4ea8efa373891f)) (.fork (.leaf 0x1c0b4aa527b)
      (.leaf 0x14c652f0fee2e30b822de0b462cec7ba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15f257c15ee57b15ea) (.leaf 0x1253)) (.leaf 0x188661f0edd28c0904)) (.fork
      (.leaf 0x11153fa4fcb) (.leaf 0x1d1f2954929))) (.fork (.fork (.leaf 0x49148d3) (.leaf
      (words [0x343724b6b29149c8, 0x928349612524640f, 0x1713e84ae52a94a1, 0xd7065add6b058876,
      0x20c]))) (.fork (.leaf 0x1acb667d981) (.leaf 0x61a4dfb3724a30)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1f787dc) (.leaf 0x414903f3ab8df03330cbb2e141b3065417f))
      (.leaf 0xa122820887)) (.fork (.leaf 0x3c4cb8d) (.leaf 0x79c516140c8e0432c0b84201c7f3)))
      (.fork (.fork (.leaf 0x8910624175) (.leaf 0x199a61b903a3c38b892e08b782db8b502d18b3c2cc8806))
      (.fork (.leaf 0x14db4a0d247) (.leaf 0x1ac961a585e3bf0ef2324ca3b2410902)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4625185) (.leaf 0x1855)) (.leaf 0x6b21abe3714a42)) (.fork
      (.leaf 0x116b3c4cea5) (.leaf 0xb482d10afe))) (.fork (.fork (.leaf 0x1d4720bc7fd)
      (.leaf 0x4ad12b24ac12ae)) (.fork (.leaf 0x1d355d4d739)
      (.leaf 0x20c354513e8412504640f10353f6cf3b3ab8dc93330a1025548ff))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3214c83) (.leaf
      (words [0x523c48d220887cc, 0x4b822de0b6c28c09, 0xab0dfe36d0caa322, 0xe3f88fd63c20eae3,
      0x2a04a7928c4a2926, 0x5185f5cc172a4e11, 0x7049ad166a19a666, 0x1c14])))
      (.leaf 0x66118584090ef82ddc7f0)) (.fork (.leaf 0x186932c4c89) (.leaf 0x53a14de28307b4)))
      (.fork (.fork (.leaf 0x1bed088c219) (.leaf 0x4f40eb32cb8a02)) (.fork (.leaf 0x1e5d4f453bd)
      (.leaf 0x18706198db436c8902)))) (.fork (.fork (.fork (.leaf 0x66f59b7)
      (.leaf 0x189462290093208a2a)) (.fork (.leaf 0x137b449510f) (.leaf 0x6fa903232c0cae2e3cb7b)))
      (.fork (.fork (.leaf 0x1d1f24cc929) (.leaf 0xb742da8890)) (.fork (.leaf 0x1f9d6bbdacd)
      (.leaf 0x1e6c74f589a621986558fd5e83cd8f313808c93))))))

/-- A part of `db8_116`. -/
def db8_116_150 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x86c217) (.leaf
      (words [0xfa06cc194062016b, 0x881a205075b08d81, 0x7c0cbb324cb8e2df, 0x1412503f3bf0eae3,
      0xc3703d2a84a7d17, 0x833e]))) (.leaf 0x127e4548dce2dd87f3)) (.fork (.leaf 0x1ad929c4a3f)
      (.leaf 0x116144b4e043708d6a32c0b84))) (.fork (.fork (.leaf 0x1863)
      (.leaf 0x48e910e2cc8830209881c20487cc1f087ab)) (.fork (.leaf 0x1d49464515f)
      (.leaf 0x6b25ac140d4f133bf8efc37ecb842de081e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4115043) (.leaf 0x2de895f)) (.leaf 0xb882df8aff26f0890)) (.fork
      (.leaf 0x1c0f37fcdcd) (.leaf 0x1f9e7e51050412503c40c8fec3f88cc02e50a68))) (.fork (.fork
      (.leaf 0x14df1fec7b5) (.leaf 0x36f8db4)) (.fork (.leaf 0x21f758fd635)
      (.leaf 0x45709f027b88c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cfcb39)
      (.leaf 0x103e40f0e0d)) (.leaf 0x90e2410891)) (.fork (.leaf 0x11313224c49)
      (.leaf 0x617127d454cdd336d4c89))) (.fork (.fork (.leaf 0x15f108141e9)
      (.leaf 0x49d0fd6314c8ce)) (.fork (.leaf 0x20c54acd2a9) (.leaf 0xb4e2d10afe)))) (.fork (.fork
      (.fork (.leaf 0x176e5db176a5da1766) (.leaf 0x25409281b1)) (.fork (.leaf 0x18454045007)
      (.leaf 0x3bd4dfb3724ccf))) (.fork (.fork (.leaf 0x15f3243c8f1) (.leaf 0x12b94634cdd)) (.fork
      (.leaf 0x20bf66dd9ad) (.leaf 0x13e84f791113f88fd12cc89f5)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x23e88f823d88f4) (.leaf
      (words [0x608101b2065417f, 0x875b095422408882, 0x3fc8c222447cc1f0, 0x52cf0b3228dc9f82,
      0xe9e37c0cbb31f0c3, 0xfd0323f40ef83a80, 0x4a45191457513440, 0xc66b119986651992, 0x1a])))
      (.leaf 0x14f24f18dea32f893b)) (.fork (.leaf 0x16152e24b43) (.leaf 0x21505d416b))) (.fork
      (.fork (.leaf 0xbb3094c18b) (.leaf 0x20c87e70f373cb8f103c18efc3bc8eac3a88bb02a10958)) (.fork
      (.leaf 0x186d4a4525f) (.leaf 0x199061910303c10b8c2e14b782d18b3c2cc87fc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13904e3938c4e29388) (.leaf 0x199c)) (.leaf 0x8f023206b418805f8174))
      (.fork (.leaf 0x1beb3c1ceff) (.leaf 0x123f))) (.fork (.fork (.leaf 0x36f490f)
      (.leaf 0x7079c1c7061c16)) (.fork (.leaf 0x1bf561cd85d) (.leaf
      (words [0x2820508071fec7e7, 0x89bd256494e23a88, 0xbd0ef23828cb432a, 0xf626103a3cc4f023,
      0xbe7e81d486bc1ae, 0x2])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3724dc5)
      (.leaf 0x1f9940f8f083abccba27d48c8)) (.leaf 0x2dd8b6c2bd4892)) (.fork (.leaf 0x1d3d3354cad)
      (.leaf 0x32c0b83))) (.fork (.fork (.leaf 0xa5f201c75d)
      (.leaf 0x61610063330cc232e0cae3240c8931f0c7223f87d2)) (.fork (.leaf 0x1aed543d4cd) (.leaf
      (words [0xce32e8952234c81f, 0xf083bd0dfb36c8c, 0x14905040f903c3cc, 0x67e41e5974b1ad14,
      0x1f9]))))) (.fork (.fork (.fork (.leaf 0x74b5d29) (.leaf 0x930238089021007f01e807501c0))
      (.fork (.leaf 0x1641463d11d) (.leaf
      (words [0xf424288c9209081f, 0xcccc3308cba2ea09, 0x50104940f8e0037e, 0x4750199945b11424,
      0x8315f9])))) (.fork (.fork (.leaf 0x3fb4a13) (.leaf 0x4ab8dfe3348ba620a0826)) (.fork
      (.leaf 0x1f97704dbff) (.leaf
      (words [0xc806cc199064816a, 0x8218084420607ec1, 0x6875b0928242086, 0xc28e89f8243c8912,
      0xdf036f8ccc32ecc7, 0x7d171414903f3a94, 0x668d99466492a54a, 0x1d3d66c19a6])))))))

/-- A part of `db8_116`. -/
def db8_116_151 : Bank ℕ :=
  .fork db8_116_149 db8_116_150

/-- A part of `db8_116`. -/
def db8_116_152 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7a41e3) (.leaf
      (words [0x95063c18805d816b, 0x81c806dc1b206a01, 0x86820d07f01f7072, 0x6090824008e02220,
      0x8891f307c21d6c25, 0xa895a2410902233c, 0x32ecc8e2bfca3728, 0x3f3f50e0e3808df0,
      0x12a54a4526449890, 0xb79ac66b1187261c, 0x1f9e6]))) (.leaf 0x49111182cf07b7)) (.fork
      (.leaf 0x5caca4f) (.leaf 0x8f623b08ba))) (.fork (.fork (.leaf 0x13e3)
      (.leaf 0x20c082620708121f307c21ee07ae07181bc0678194062816b)) (.fork (.leaf 0x1beb457d157)
      (.leaf 0x1f9536f8c932d38a3a243c8fb)))) (.fork (.fork (.fork (.fork (.leaf 0x3f6cfd7)
      (.leaf 0x1052)) (.leaf 0x7011ad84130ccb2510818)) (.fork (.leaf 0x19b93804dbb)
      (.leaf 0x496112c31f07cb))) (.fork (.fork (.leaf 0x4a8c819) (.leaf 0x188028a88fe)) (.fork
      (.leaf 0x1c1f5905605) (.leaf 0xf3b3cc495c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x292ca49) (.leaf 0x493912231c87c1)) (.leaf 0x1750589104837c0a67)) (.fork
      (.leaf 0xd753124c2b) (.leaf 0x1050411903c40c8fec3f88fd8095824c06cc1980638184))) (.fork (.fork
      (.leaf 0x126107e41c7) (.leaf 0x5d78f2a37f8a7b)) (.fork (.leaf 0x1e574a7d295)
      (.leaf 0x833d0533cc4dfb)))) (.fork (.fork (.fork (.fork (.leaf 0x5c4d70f) (.leaf 0xfd0))
      (.leaf 0x1d2e7490f07)) (.fork (.leaf 0x4accfdb) (.leaf 0x20cd8311d494140f0937ec81e))) (.fork
      (.fork (.leaf 0x4e6490f) (.leaf 0x6bb0a43)) (.fork (.leaf 0x1d1d666598f)
      (.leaf 0x4120e0e3724833)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c482d)
      (.leaf
      (words [0x94063c18a05fc16a, 0x41b206a01a6067c1, 0x8e0236084020e07f, 0x820bc81409582540,
      0xc8c2df8b3c28d090, 0x30df036f8cb63238, 0x3cd0f2b3a78e0e38, 0xed668d9983f58fd4, 0x1a])))
      (.leaf 0x52c938631f88f7)) (.fork (.leaf 0x13a52dc4b35) (.leaf 0x45850323810cb02e10782)))
      (.fork (.fork (.leaf 0xa3107f4185) (.leaf 0x1e527498e0c3808df837acdd03718dbc36c8a6624e880e))
      (.fork (.leaf 0x17334a05259) (.leaf 0x79c4a5f208875d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a0d27d) (.leaf 0x1bea)) (.leaf 0x7979d3237eca72251881a)) (.fork
      (.leaf 0x14cb3bbcebd) (.leaf 0x18784124815))) (.fork (.fork (.leaf 0xa87256c889)
      (.leaf 0x5cc97305cb172a)) (.fork (.leaf 0x199961b5845) (.leaf 0x9452244887))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x332ccc9) (.leaf 0x15fd3bd0dc931fcb6b2914a3b))
      (.leaf 0x19b86230f2c2e9c824)) (.fork (.leaf 0x6ae4cb1) (.leaf 0x617985c6150c8832188ff)))
      (.fork (.fork (.leaf 0x20cf0954241) (.leaf 0x4ad8fd9)) (.fork (.leaf 0x175153dd4b1) (.leaf
      (words [0x6d255489120a075d, 0xcb9f2e28b842decb, 0xbd0e043748cb1324, 0xc41250353fb0f313,
      0xae66b2d99c4a2116, 0xadd3d74ddc116fd9, 0x8301fa379]))))) (.fork (.fork (.fork
      (.leaf 0x6bcdaed) (.leaf 0x79c1e6640e4cb42e20a5c)) (.fork (.leaf 0x14cf452d11b)
      (.leaf 0x74a9d246b24f063bf0ef52e10b712914a31))) (.fork (.fork (.leaf 0xba929f49bf)
      (.leaf 0x5da175e31e0b4c)) (.fork (.leaf 0x1d497075bed)
      (.leaf 0x74f5bed617d2bf462515d374ccb02e14a4f23241fb06cc16b))))))

/-- A part of `db8_116`. -/
def db8_116_153 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x94c251)
      (.leaf 0x105240fceae37c0ccc32ecb8506cc189)) (.leaf 0x4ad11883810823)) (.fork
      (.leaf 0xc5b2cbcaf3) (.leaf 0x4a3112d32c0b84))) (.fork (.fork (.leaf 0x1e73)
      (.leaf 0x52c94a83fb8a4c2908a3828b8a0d27f09f2)) (.fork (.leaf 0x1f994625175)
      (.leaf 0x1f994a9519145c916c2e28a7127e89be251c8c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x450513f) (.leaf 0x6b29193446ceef324890b)) (.leaf 0x12964a30d7f27f88d2)) (.fork
      (.leaf 0x1f913814deb) (.leaf 0x12be4648e0e))) (.fork (.fork (.leaf 0x186d20147d3)
      (.leaf 0xf343ca8c32)) (.fork (.leaf 0x1add5d65727) (.leaf 0x3a94dfb3724b7a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e3cb89) (.leaf 0xdf0)) (.leaf 0x139a4e40fe42cbc7b0)) (.fork
      (.leaf 0x161532d4c6f) (.leaf 0x2dac892))) (.fork (.fork (.leaf 0x1897094c1f9)
      (.leaf 0x5380d9128387b6)) (.fork (.leaf 0x197f4e8d399) (.leaf 0x1add4f553a0)))) (.fork (.fork
      (.fork (.leaf 0x189a62618966251892) (.leaf 0x46491883f349f4)) (.fork (.leaf 0x1e61414503f)
      (.leaf 0x7e81d485900f36257c833))) (.fork (.fork (.leaf 0x189525648ff)
      (.leaf 0x20ce7e88f3a3ce095e)) (.fork (.leaf 0x1d476bbdabd)
      (.leaf 0x7009bed6b2597e4124f13374cdb232c4b8f2914815)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2550952254094e) (.leaf
      (words [0x95062818805f8171, 0x823708881ca06dc1, 0x2d8b852dc47cc092, 0xc3ab8e0537c0ccc3,
      0x2a53ce0f2e3cacef, 0x74f5]))) (.leaf 0x8fa23c0889)) (.fork (.leaf 0x6184b7f) (.leaf 0x827)))
      (.fork (.fork (.leaf 0xdeb08cc19d) (.leaf 0x49487cd)) (.fork (.leaf 0x19c14ae5269)
      (.leaf 0x4a68dea32f8b9220708151f307c2)))) (.fork (.fork (.fork (.fork (.leaf 0x53154c1)
      (.leaf 0x81f)) (.leaf 0x4a9129a3aa4b2427e08cc)) (.fork (.leaf 0x795cf13)
      (.leaf 0x74a4f082e10b82))) (.fork (.fork (.leaf 0x44248c9)
      (.leaf 0x49b914236f8c92209881c20487dd1f307c21ee07ae)) (.fork (.leaf 0x1e5761f5871)
      (.leaf 0x197f3bd4dfb3724cb1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a90ea23a80e9e)
      (.leaf 0x40f8cba3248b8f)) (.leaf 0x14d65330fea31947b6)) (.fork (.leaf 0x101336ecd6b)
      (.leaf 0x7981d3437c481c))) (.fork (.fork (.leaf 0xee51f74783) (.leaf 0x1159)) (.fork
      (.leaf 0x1f8953f54f3) (.leaf 0x20c341250353724ccc32e895523a8829)))) (.fork (.fork (.fork
      (.leaf 0x79b5e67) (.leaf 0x82c20608041fc07dc1f207b4)) (.fork (.leaf 0x185b454d135) (.leaf
      (words [0xf623d08f01d70750, 0x4b322bf4a4427f08, 0x330c9031d0b712d2, 0xf40f8ef53830dfb3,
      0x88458194b052a129, 0x1e6374ddd346b25])))) (.fork (.fork (.leaf 0x49649ff) (.leaf
      (words [0xef2348889208875b, 0xcb462974a4c27fc9, 0xf68e0f32c0cae2e3, 0x2464115144850323,
      0xac65da15f84af519, 0x6bb9]))) (.fork (.leaf 0x20c374fdd37)
      (.leaf 0x703cfd63cd0efe3bf0dae3238217071c1a9))))))

/-- A part of `db8_116`. -/
def db8_116_154 : Bank ℕ :=
  .fork db8_116_152 db8_116_153

/-- A part of `db8_116`. -/
def db8_116_155 : Bank ℕ :=
  .fork db8_116_151 db8_116_154

/-- A part of `db8_116`. -/
def db8_116_156 : Bank ℕ :=
  .fork db8_116_148 db8_116_155

/-- A part of `db8_116`. -/
def db8_116_157 : Bank ℕ :=
  .fork db8_116_141 db8_116_156

/-- A part of `db8_116`. -/
def db8_116_158 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5dc175) (.leaf
      (words [0xfb067c18b05b416a, 0x23808d821508181, 0x7c08c9224481a1d7, 0x34a9529a45c50493,
      0x70019b066919a]))) (.leaf 0x1fa179dde57)) (.fork (.leaf 0x12b92a149f9)
      (.leaf 0x585960c23b07c0))) (.fork (.fork (.leaf 0x7e65f97)
      (.leaf 0x12bc4aa12944a0126c4961244)) (.fork (.leaf 0x189b4645137)
      (.leaf 0x7e65c146b5518445d4954)))) (.fork (.fork (.fork (.fork (.leaf 0x3b20ec6)
      (.leaf 0x103d)) (.leaf 0x17325ca0c7b23e87ce)) (.fork (.leaf 0x117937d4d73)
      (.leaf 0x6b21abe3720a42))) (.fork (.fork (.leaf 0x10071f4c78d) (.leaf 0x1ae1)) (.fork
      (.leaf 0x176158d55db) (.leaf 0x20c3703dae554293de4f6104940d4dc83330cba25488ba20c8814)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x257c95d) (.leaf
      (words [0x95062418505d016a, 0x820507f01fa06c81, 0x95024208d822e086, 0x7256090f234882f0,
      0xc352ddcb712910a3, 0xb8df03330c9331f0, 0x46250523cecef53a, 0x8b61e52a54a7d191,
      0x1aed6afd9a666499, 0x700]))) (.leaf 0x112c4488fce3a889ef)) (.fork (.leaf 0x660cb75)
      (.leaf 0x3be8ef03a58784))) (.fork (.fork (.leaf 0xf0908941ad) (.leaf 0x4598cb62e28807))
      (.fork (.leaf 0x1add4aa5277) (.leaf 0x15f257a0b8c2e08b782d24b3c2cc87c4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x538d4e1) (.leaf 0xa3f)) (.leaf 0x13d04f18eb52cb8a02)) (.fork
      (.leaf 0x1e753cecf11) (.leaf 0x7e89f984118cc4))) (.fork (.fork (.leaf 0x1143243c8c9)
      (.leaf 0x2078814)) (.fork (.leaf 0x1e77626d873)
      (.leaf 0x185257e55e63fb0dfb3724a3b27d490e23ec75d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1e3878c) (.leaf 0x1886621185d4110a2a2410902090824008501fa06cc19505dc16a))
      (.leaf 0x4af1190383082f)) (.fork (.leaf 0xd752c74aff)
      (.leaf 0x1e716fc516140c8e0432c0b842dd8a4e))) (.fork (.fork (.leaf 0x7bb077c171)
      (.leaf 0x14c652f0fee2e30b822de0b6e2d40b462cec7ba)) (.fork (.leaf 0x20cf464517d) (.leaf
      (words [0x2234888720a481f, 0xc95c254895124309, 0x800c7b2d30a7126f, 0x84610f2e3ab0e023,
      0x4fa4ad52b0496d25, 0x797585d117305c71, 0x830d7645d]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x457d15d) (.leaf 0x4a4513c32488c3)) (.leaf 0x17425ce0da523d87ca)) (.fork
      (.leaf 0x20cd3834dfb) (.leaf 0x12584938eac27f89fc))) (.fork (.fork (.leaf 0x1ab31fcc7e9)
      (.leaf 0x450914044f913c)) (.fork (.leaf 0x1bf75d0572b) (.leaf 0x44691103a908c8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x30a8c28) (.leaf 0xfed)) (.leaf 0x15ea5780b47)) (.fork
      (.leaf 0x5cacc7f) (.leaf 0x14f42ce8a0e))) (.fork (.fork (.leaf 0x19b7091c201)
      (.leaf 0x1be8374ca4a24787f2)) (.fork (.leaf 0x1add4f553a3) (.leaf 0xdf9)))) (.fork (.fork
      (.fork (.leaf 0x198a66219866611982) (.leaf 0x4ae12ae3f6cc502c909f8)) (.fork (.leaf 0x7e5d049)
      (.leaf 0x66a187c4120814))) (.fork (.fork (.leaf 0x19bb255490d) (.leaf 0x2bd4a7b271c9bd))
      (.fork (.leaf 0x1e636b7dacb) (.leaf 0x105240fcdf0333ccb1))))))

/-- A part of `db8_116`. -/
def db8_116_159 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7f41fb) (.leaf
      (words [0xa30678194062416b, 0x81ca06f01b206b01, 0x92822e08b020e07e, 0xf22447cc095824c0,
      0xdf032d8c8e2db08c, 0x58f343bf8efc3ab8, 0x6bb998b4a4503a3f, 0x74f5c0f])))
      (.leaf 0x125a44b8c7e2d487cb)) (.fork (.leaf 0x186d2974a2b) (.leaf 0x49c8fd43708cbb2e3c8cc)))
      (.fork (.fork (.leaf 0x15e3) (.leaf 0x3830e0237e0dee3740dc636f0db208b8224067c18405e8170))
      (.fork (.leaf 0x1d1f459d15d) (.leaf 0x1f9874ddac940f8fdb3c4ce0c37ec8d3207c75c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3fd0ff2) (.leaf 0x40d4829)) (.leaf 0x1c186bb0cdd256082c))
      (.fork (.leaf 0x1ad537c4dc9) (.leaf 0x185a4098efa2e30b822decb6e2d18b3c2cc87f2))) (.fork
      (.fork (.leaf 0x137d1f147b1) (.leaf 0x1be94a20dce32b0b802dd87f3)) (.fork
      (.leaf 0x1d4758fd60d) (.leaf
      (words [0x4e2338828207c7c2, 0xb7e29289ee25409, 0x738cbe32d8cb42e0, 0xc3a88e0f37ecdf63,
      0xf093c18efc3bc8ea, 0xd10323f28f313c40, 0x4ac128a461104940, 0xdc66c199262115e6,
      0x9c19703dbea6b95a, 0x2f9f9c7e51e6c752, 0x20c08])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29c8a70) (.leaf 0x5311398324090b)) (.leaf 0x175e58c8f2a37f8a7d)) (.fork
      (.leaf 0xedb320cc33) (.leaf 0x49b914236f8c9220708121f307c21ee07ae))) (.fork (.fork
      (.leaf 0x1281086c1c9) (.leaf 0x197a4068eee2db47e6)) (.fork (.leaf 0x1e6b4acd295)
      (.leaf 0x1e587029ade41490353338ccc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x173c5ce97385cd9734) (.leaf 0x9f4)) (.leaf 0x7989e583c4cb8e)) (.fork
      (.leaf 0x4f7cfe5) (.leaf 0x74d1d2d61e4f13))) (.fork (.fork (.leaf 0x52ac8f5)
      (.leaf 0x8335f9f4aa4f373bc8e0f333ccc52ec49fe2720833)) (.fork (.leaf 0x1e59668d997)
      (.leaf 0x703dae54ac8fdb25548d3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23148c3) (.leaf
      (words [0x607e81b2065017e, 0xc24108d822308602, 0x1f0b6c28e88141d6, 0x36f8ccc3240c863,
      0x9a33cecefb3bd4df, 0x8dd49703daee6afd, 0x20c379]))) (.leaf 0x14ca4e78eee3708913)) (.fork
      (.leaf 0x52ecb3f) (.leaf 0x752d28c40c8e0432c0b84))) (.fork (.fork (.leaf 0xa87094c181)
      (.leaf 0x117c45c8f383cb8f103c18efc3bc8ea127c88c6)) (.fork (.leaf 0x17534a95259)
      (.leaf 0x66c99a828e890e)))) (.fork (.fork (.fork (.fork (.leaf 0x4a8529b) (.leaf 0xfd5))
      (.leaf 0x79a1d3c3814a7c2540824)) (.fork (.leaf 0x1abf3c1cef5)
      (.leaf 0x1bf56fb197f40fcf133314cb1))) (.fork (.fork (.leaf 0xb9524f4893)
      (.leaf 0x624188e6231888)) (.fork (.leaf 0x1ac961c5855) (.leaf
      (words [0x2c20688182050812, 0x895e257095a20b88, 0x330cbb2e38b7628f, 0xa6b4503837eccce3,
      0xe5c7529d486fc1ad, 0x79c5e6c79a9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35f8d7c)
      (.leaf
      (words [0x3b27ec9ee271c7ce, 0xcb6b2cc8af52914a, 0x1fcc7a3124ba72e3, 0xc3bd0ef232dccb13,
      0x18c414d03e3f44ef, 0xc5c196bbdacb5cc1, 0x20c879]))) (.leaf 0x85820c06c819305d816c)) (.fork
      (.leaf 0x6faccb1) (.leaf 0x1bf66fd5bec40f8dd228eca36243890c))) (.fork (.fork
      (.leaf 0x91d1fc4751) (.leaf 0x6bb101d2da8a3e)) (.fork (.leaf 0x189554454b7)
      (.leaf 0x7974cc932a8a71)))) (.fork (.fork (.fork (.leaf 0x1c006ff9bfc6fe9bf8)
      (.leaf 0x7e79f94410ccc02e50a68)) (.fork (.leaf 0x150b4625119) (.leaf 0x5d5174a2d308f4)))
      (.fork (.fork (.leaf 0xcd329ec9c7) (.leaf 0x4afd1933cec826)) (.fork (.leaf 0x1e5d700dbf7)
      (.leaf 0x104640f10323f88f3b2244250091824208e01b306b41920638175))))))

/-- A part of `db8_116`. -/
def db8_116_160 : Bank ℕ :=
  .fork db8_116_158 db8_116_159

/-- A part of `db8_116`. -/
def db8_116_161 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7241c5) (.leaf 0xb952244887204475b))
      (.leaf 0x9fe27d075b)) (.fork (.leaf 0x5784a31) (.leaf 0x176e458512d3cc4e0532c0b84))) (.fork
      (.fork (.leaf 0x1257) (.leaf 0xfcc3a80d743120b1c27c08c4)) (.fork (.leaf 0x1ad345d514b)
      (.leaf 0x128c4a2928632a88cf)))) (.fork (.fork (.fork (.fork (.leaf 0x3cc0f2e3cb0f2a)
      (.leaf 0x4148b8f20a481f)) (.leaf 0x6fd1ac840f0cb5)) (.fork (.leaf 0x18953824daf)
      (.leaf 0x665186840d0f082e04b782db8b462cf0b32))) (.fork (.fork (.leaf 0x461c827)
      (.leaf 0x3328cc02bd09c8)) (.fork (.leaf 0x1acb58655f5)
      (.leaf 0x20cf8331ad56b25191452d04940d4efc3bd4e0c3330b7a293c832))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x28b4a2b) (.leaf 0x9341b706501920628188060017e))
      (.leaf 0x5c895f64068eee3708a41)) (.fork (.leaf 0x1c052e74b75) (.leaf 0x19c667119c0))) (.fork
      (.fork (.leaf 0x114b083c1bf) (.leaf 0x543895d)) (.fork (.leaf 0x1c1d4af5283)
      (.leaf 0x124648f0eae)))) (.fork (.fork (.fork (.fork (.leaf 0x585d615)
      (.leaf 0x49a117e44f0fd1)) (.leaf 0x1adc6b48ef12db8a42)) (.fork (.leaf 0x117f414cfd1)
      (.leaf 0x188061c0e0532c4b85257c905))) (.fork (.fork (.leaf 0x127524548cf)
      (.leaf 0x20cd6b752a93cdcef229089c7234c833)) (.fork (.leaf 0x1beb664d98b)
      (.leaf 0x105237ecdc920a4814)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x204c80f)
      (.leaf
      (words [0xf707001be064c17f, 0xc86230822408881, 0x6b8cce3330cb4322, 0x662112a54a4515d3,
      0x188]))) (.leaf 0x446110e3a888c3)) (.fork (.leaf 0x11212d14b1d)
      (.leaf 0x1e7779a90323810cb02e10b7128f875a))) (.fork (.fork (.leaf 0x90f081c17b)
      (.leaf 0x66c19a66671992662197e5c715f0323c90c)) (.fork (.leaf 0x15174afd247)
      (.leaf 0x7e79f947951d284124ded3300a68224c810)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491d245) (.leaf 0xc74)) (.leaf 0x6fc9be8374ca4a24787f2)) (.fork
      (.leaf 0x12693b94ea9) (.leaf 0x1d2c3c4cdf13314b84))) (.fork (.fork (.leaf 0x20c520a481f)
      (.leaf 0x52f14ba52e14b6)) (.fork (.leaf 0x1e675d7d741) (.leaf 0x40f8f3037ecdc9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x32c0cae32b0caa) (.leaf 0x83320c67e819ad20cc81f))
      (.leaf 0x199461a10343c20b81)) (.fork (.leaf 0x65fcc93) (.leaf 0x830904e4130f3120a481f)))
      (.fork (.fork (.leaf 0x1d2d08dc223) (.leaf 0x1ad83bbcb6a28f8912)) (.fork
      (.leaf 0x20c54f653d5) (.leaf 0x20c47989052412503537ec815)))) (.fork (.fork (.fork
      (.leaf 0x6b2dac5) (.leaf 0x1aec6b8901d2da8a3e)) (.fork (.leaf 0x13bd459d109)
      (.leaf 0x667999436f8dbc28e890e))) (.fork (.fork (.leaf 0x1e712564931) (.leaf 0xfd43f28d68))
      (.fork (.leaf 0x21f76bbdae5) (.leaf 0x103c3c4cdf032e8b85))))))

/-- A part of `db8_116`. -/
def db8_116_162 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8e023608d0232)
      (.leaf 0x1c0f6bb4f343bb8ee537f8dc83710dbb36e0dae2bfc782)) (.leaf 0x12924598cb62e28807))
      (.fork (.leaf 0x1d1f297ca55) (.leaf 0x150f257895c))) (.fork (.fork (.leaf 0x19c3)
      (.leaf 0x12a645e8df63328b9e20c082620648121f307c21ee07ae)) (.fork (.leaf 0x1e6345f5169)
      (.leaf 0x4a948c22240889)))) (.fork (.fork (.fork (.fork (.leaf 0x4409100) (.leaf 0xefd))
      (.leaf 0x3c30f023584782)) (.fork (.leaf 0x74e4dff)
      (.leaf 0x545950c414104640f10323fb8fec2cf8a12))) (.fork (.fork (.leaf 0x162f207c7c5)
      (.leaf 0x2438904)) (.fork (.leaf 0x19815ca571f)
      (.leaf 0x40fd0343cece0f37ecccc32c4cae2e10b82))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2db4b6b) (.leaf 0x61e4a36203c75b)) (.leaf 0xc923220af3)) (.fork
      (.leaf 0x118f337cc49) (.leaf 0x45091383f40ea4))) (.fork (.fork (.leaf 0x1765092c1f1)
      (.leaf 0x6ae0caf)) (.fork (.leaf 0x16194efd375) (.leaf 0xcdf2bd49c9)))) (.fork (.fork (.fork
      (.leaf 0x617d85b) (.leaf 0x83220a078f)) (.fork (.leaf 0x1ab940d501b)
      (.leaf 0x197e4a1d0493cc4ef237ecdc9333cb7b))) (.fork (.fork (.leaf 0x171524148fb)
      (.leaf 0x7065aef46491904460fca3cc4eae23108c2)) (.fork (.leaf 0x1c116b95ab3)
      (.leaf 0x1ac8414d03f3c20b8f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2414903)
      (.leaf 0x4984eae3ab08cf07dc1ca07201b2069c19e065018a060016c)) (.leaf 0x54493e63cd8e0a3378959))
      (.fork (.leaf 0x17292dc4b53) (.leaf 0x4adc82e))) (.fork (.fork (.leaf 0xcad0884195)
      (.leaf 0x13ea4f81050411903c40c8fdf3f60fce2cd0a08)) (.fork (.leaf 0x18914acd263)
      (.leaf 0x4e6138e3f88b2f)))) (.fork (.fork (.fork (.fork (.leaf 0x4efd3bd) (.leaf 0x19ac))
      (.leaf 0xcce3310c35)) (.fork (.leaf 0x7024eff) (.leaf 0x1e627960f043c08b8e))) (.fork (.fork
      (.leaf 0x3cbc955) (.leaf 0x833a0cc83220c6)) (.fork (.leaf 0x1d1d61cd861)
      (.leaf 0x1e70457503f32d8cb4297c82c1fec75d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c4ded) (.leaf 0x40f8eaf32e881f)) (.leaf 0xefe3bd0c35)) (.fork
      (.leaf 0x1f9f337ccc1) (.leaf 0x15fc57e0a45))) (.fork (.fork (.leaf 0x31d47c3)
      (.leaf 0x74c0f383cb8f103c0cefc3bc8eac3a88b7e2948926)) (.fork (.leaf 0x1c13542d4d9)
      (.leaf 0x119246209f4)))) (.fork (.fork (.fork (.leaf 0x1d4a7521d467511d42)
      (.leaf 0x12b24a7928a49d9262493923a)) (.fork (.leaf 0x173b458512d)
      (.leaf 0x197e6178efe3bf0ef23248b7a))) (.fork (.fork (.leaf 0x113d28d49ef)
      (.leaf 0xa5f2954889)) (.fork (.leaf 0x20cd7065c03) (.leaf
      (words [0xc606c8194062416b, 0x821808181fc07e01, 0x5075b08e0236086, 0x72db0a3725509522,
      0xefc37f8df0324cb7, 0xc172a4a691713bf8, 0x7001aee6afd9a35c, 0x830de637525c0f])))))))

/-- A part of `db8_116`. -/
def db8_116_163 : Bank ℕ :=
  .fork db8_116_161 db8_116_162

/-- A part of `db8_116`. -/
def db8_116_164 : Bank ℕ :=
  .fork db8_116_160 db8_116_163

/-- A part of `db8_116`. -/
def db8_116_165 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac06a01a6)
      (.leaf 0x129f4625049095023906c816b)) (.leaf 0x7101ba0670192062016b)) (.fork (.leaf 0x529ca13)
      (.leaf
      (words [0x8f25788c820cc828, 0x8f023a90e0532ecb, 0x61516144b4f303c4, 0xa74917454ae51934,
      0x799dd2])))) (.fork (.fork (.leaf 0x1113) (.leaf 0x1fa07959bfe669974e53d929e)) (.fork
      (.leaf 0x19c54645141) (.leaf 0x1d2c6b257543bf0ef52e10a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3bfcef9) (.leaf 0x164132c4b8f)) (.leaf 0x6629980323c90e)) (.fork
      (.leaf 0x163f382cd9d) (.leaf 0x4aa117c37e0ccc207881c))) (.fork (.fork (.leaf 0x44b47cd)
      (.leaf 0x6fd1ac840f0cac32a8c2b)) (.fork (.leaf 0x189558fd5e1) (.leaf
      (words [0xc922e48881f30782, 0x89f82550952251c8, 0xdd8b742dc0a4527e, 0xc32c4b8a2e20b842,
      0xf133800dfb3338cc, 0x3919141250353f6c, 0x61712b84a9525849, 0xe56b45ac86b19870,
      0x20c36bc1a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27fc9fd)
      (.leaf 0x1e57668d99d61e4f3b3bd4a4f28dc24c0908236088820407e41ad067c17e))
      (.leaf 0x14aa5280a11)) (.fork (.leaf 0x1ac52e24b6b)
      (.leaf 0x4ae118c3820cdc2ec082f20708121f307c21ee07ae))) (.fork (.fork (.leaf 0x1027085c1b3)
      (.leaf 0x52f890d)) (.fork (.leaf 0x1bf74a5d283) (.leaf 0x6b71ad23bc4a42)))) (.fork (.fork
      (.fork (.fork (.leaf 0x57695d8) (.leaf 0x8f0)) (.leaf 0x188261e0edb28b0900)) (.fork
      (.leaf 0x831cf3b) (.leaf 0x1acb662997f61a17133f88ef43724db23240c892d24a302570952))) (.fork
      (.fork (.leaf 0x48fc8cd) (.leaf 0x12743f588ce)) (.fork (.leaf 0x1ac1664d97f)
      (.leaf 0x668905240d4cbb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f347cb)
      (.leaf 0x105240fceae37c0ccc32ecb8509541b3)) (.leaf 0x1ed87ac1e10753)) (.fork
      (.leaf 0x3bf4b7b) (.leaf 0x1e7145850323810cb02e10a4a201c7f3))) (.fork (.fork
      (.leaf 0x8290934171) (.leaf 0x199261990323c18b812de0b6e2d40b462cf0b32)) (.fork
      (.leaf 0x14b14965247) (.leaf 0x6b24efc3bd4c9331d4b84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45fd17b) (.leaf 0x14bf)) (.leaf 0x199e6650dbb28e890e)) (.fork (.leaf 0x11573bfcea5)
      (.leaf 0x662cefc2de8a3b))) (.fork (.fork (.leaf 0x1d1f201c7fd) (.leaf 0x4a3128a4a21286))
      (.fork (.leaf 0x1c1d5dbd731) (.leaf 0xf303c20ea437ecdc9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31fcc79) (.leaf 0x496124e3ab0ea231f0c7227f09f523247c2))
      (.leaf 0x66018543bd0b71)) (.fork (.leaf 0x186132c4c83) (.leaf 0x32dc9c6))) (.fork (.fork
      (.leaf 0x1ae5092420d) (.leaf 0x11783a94b1a27b88c2)) (.fork (.leaf 0x1d3f4f653b5)
      (.leaf 0x79890524125035333ccbb)))) (.fork (.fork (.fork (.leaf 0x66a59a5)
      (.leaf 0x176a5d80fff31e8b4e)) (.fork (.leaf 0x129d45c5103)
      (.leaf 0x1bf76b7d0533bfcdf837c4cae207881c))) (.fork (.fork (.leaf 0x1bfd24f491f)
      (.leaf 0x1ab324547e9)) (.fork (.leaf 0x1f976b9dad3) (.leaf 0x74f504837c0b4e23d8815))))))

/-- A part of `db8_116`. -/
def db8_116_166 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x85c215) (.leaf
      (words [0xfa07241ad065016b, 0x24208e022408641, 0x43c8cf224875b093, 0x53ab8cbb2df895a2,
      0x258457503f3cecef, 0xc92a84a512914a09, 0x662d85d4af12b44a, 0x703dbed6b19ac4])))
      (.leaf 0x127c4540dcc2dd07f1)) (.fork (.leaf 0x19b929f4a37)
      (.leaf 0x1e707519d44383c95a2560833))) (.fork (.fork (.leaf 0x175d)
      (.leaf 0x9fa27c09c826f8830209881c20487b81eb875b)) (.fork (.leaf 0x1d39461d161) (.leaf
      (words [0xf2338828208881f, 0xb842e08a4a28e89, 0x7ecdbe3308c9331f, 0xa41490303f28e023,
      0x174458115d447111, 0xf17305c4950a4619, 0x74f5d3774adac96a, 0x7e65e56]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x40fd039) (.leaf 0x10353718828)) (.leaf 0x8b8224068c18405e8170)) (.fork
      (.leaf 0x1c0337d4dd3) (.leaf 0x13ea4f81050411903c40c8fdf2cd0a08))) (.fork (.fork
      (.leaf 0x14a91f147bb) (.leaf 0x125e36b8c82)) (.fork (.leaf 0x20c558c562d)
      (.leaf 0x8315beb58ad19045710353bfceaf3748b7a207881c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b31) (.leaf 0x171c57c0a3a)) (.leaf 0x8001f606c01a6063c16a)) (.fork
      (.leaf 0x11013144c47) (.leaf 0x7051ae82550828))) (.fork (.fork (.leaf 0x15e907ec1e7)
      (.leaf 0x6258f362ecc82e)) (.fork (.leaf 0x1fa34af529f) (.leaf 0x1e63414cf12)))) (.fork (.fork
      (.fork (.leaf 0x17645d897605d7975c) (.leaf 0x8321f9c3cecbb02a10958)) (.fork
      (.leaf 0x161740ecff5) (.leaf 0x18794a1d0493cc4f133a94dfb333ccc420cc812))) (.fork (.fork
      (.leaf 0x543c95f) (.leaf 0x1c196bbd19246411514460f373cc4ea2337cc512c9c9c723108c2)) (.fork
      (.leaf 0x1f8966b59a3) (.leaf 0x414d03c3bd4dc9333c81e)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x23c48eb) (.leaf
      (words [0xb206c41a8065417f, 0x224088820707001, 0x2ecc9330c8b7e095, 0x23f40ea03a78df03,
      0x15d44d103f40c8fe, 0xc172a4e6118945c5, 0x703d9a3664998b5c, 0x7511d3d])))
      (.leaf 0x14ee4f08f1232e8931)) (.fork (.leaf 0x15fd2dc4b49) (.leaf 0x139d))) (.fork (.fork
      (.leaf 0xb9508d418b) (.leaf 0x1e5c7948f383cb8f133c18efc3bc8eac3a88b882970930)) (.fork
      (.leaf 0x185949f525f) (.leaf 0x9f827b89c626f081c204875d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x137c4de93784dd9374) (.leaf 0x1d49)) (.leaf 0x8f023206a418805f8174)) (.fork
      (.leaf 0x1aef3cdcef1) (.leaf 0xcb9))) (.fork (.fork (.leaf 0x324c90d)
      (.leaf 0x6fd9bf46fc1bee)) (.fork (.leaf 0x1aef625d851)
      (.leaf 0x795d18437ecdc92e24a5d221c81f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3720dc63710dc2) (.leaf
      (words [0x4528ec9f5230c7ce, 0x8cb13240c7f2daca, 0xf8fcc3f28ef43bc, 0xb45c514b41390484,
      0xd2d6fd9aef6b4dac, 0x1]))) (.leaf 0x2dd0b6a2bcc890)) (.fork (.leaf 0x1d2d3314cb1)
      (.leaf 0x7969d2866b599661b986c58a1614414d03f37eccc5))) (.fork (.fork (.leaf 0xa4b1fcc75d)
      (.leaf 0x5c390063b68dae2930a4228e0a312840a0627f09f2)) (.fork (.leaf 0x1ad353dd4cf)
      (.leaf 0x1ad12dd8a732244889)))) (.fork (.fork (.fork (.leaf 0x707dc19)
      (.leaf 0x83220be414ccc82e70a70)) (.fork (.leaf 0x162d45f5125)
      (.leaf 0x20c445cd05240c8eaf37eccce33089f427c881f))) (.fork (.fork (.leaf 0x3f449f3)
      (.leaf 0x32e8cb0)) (.fork (.leaf 0x1e757075bf7)
      (.leaf 0x66e99a6664997e58a11343a80dbe243c20608001e607901bd06cc189))))))

/-- A part of `db8_116`. -/
def db8_116_167 : Bank ℕ :=
  .fork db8_116_165 db8_116_166

/-- A part of `db8_116`. -/
def db8_116_168 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x77c1dd)
      (.leaf 0x1e57381425608dc22e0890222086821007281c0)) (.leaf 0x48f11102cd07ad)) (.fork
      (.leaf 0x5c74a3b) (.leaf 0x118844b4fdb3ceceaf3830826))) (.fork (.fork (.leaf 0x13b3)
      (.leaf 0x3ce8e0e2578832)) (.fork (.leaf 0x1aef463d149) (.leaf
      (words [0x52233c891208881f, 0x4b842e08b7727f09, 0xf50f2e3c0cdfb32c, 0x44a3118841110303,
      0xabc66b59a4621988, 0x2dd3e74e1d3774ad, 0x20c57e59f957e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f44fcd) (.leaf 0x1867)) (.leaf 0x7011ad84130cc92510818)) (.fork
      (.leaf 0x19a537b4dbb) (.leaf 0x1d4674f1050411903c40d4fec3f88cac2e00a54))) (.fork (.fork
      (.leaf 0x4a3c807) (.leaf 0x6bc9ae82dc0a44)) (.fork (.leaf 0x1bf55865605)
      (.leaf 0x1bed3c08dc932eccae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x290ca41)
      (.leaf 0x5c6170e3ff0ed02e08b782d3cb3c2cc87c8)) (.leaf 0x174058510383c30a5f)) (.fork
      (.leaf 0x21f52ec4ba7) (.leaf 0x13a44e893a0))) (.fork (.fork (.leaf 0x124507741c9)
      (.leaf 0x5d2904237a8a67)) (.fork (.leaf 0x1d454ae5287) (.leaf 0x12ab45f50533f68ccf27f88d3))))
      (.fork (.fork (.fork (.fork (.leaf 0x590563d) (.leaf 0x1268)) (.leaf 0x74d9d2c3c0cb84))
      (.fork (.leaf 0x129740fcfdb) (.leaf 0x8335287412503c3cc4f133814ccf))) (.fork (.fork
      (.leaf 0x4e248ff) (.leaf 0x83352a93cdcea8383cccf27fc9c8234c833)) (.fork (.leaf 0x1c0b66cd98b)
      (.leaf 0x37c495d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4825) (.leaf
      (words [0x8a0620184060016a, 0x241088c20606c81, 0x24482f20688141d7, 0xe32ecb3c25688c92,
      0xfdb3caceae37c0db, 0x4525e412503f3f88, 0x7525c09668d29a4a, 0x20c37e51e63])))
      (.leaf 0x14a04dd08ef)) (.fork (.leaf 0x13872d4cb35)
      (.leaf 0x20ce7e81e6079692913ce8f383cd8eaf3810cc232ec82f20a4822))) (.fork (.fork
      (.leaf 0x9ff072c185) (.leaf 0x1ac46ae8e0c3808df837b8dd03714dbc36c8a3e24487e6)) (.fork
      (.leaf 0x172349cd255) (.leaf 0x104940d4f123814814)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49dd275) (.leaf 0xdc3)) (.leaf 0x7981d3437dc81c)) (.fork (.leaf 0x12bd3ce4eaf)
      (.leaf 0x234c8c7))) (.fork (.fork (.leaf 0xa73251c889) (.leaf 0x590964058f963c)) (.fork
      (.leaf 0x20cd5db5759) (.leaf
      (words [0x8221c8142048753, 0xb702da8a5f251c9, 0x708cbe324cb8e2dd, 0x63a78e0e3830df63,
      0x15d410903440c8fd, 0x8d98f65e929c49f1, 0x7065bfc6b459a466, 0x79c5e54])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x330ccc1) (.leaf
      (words [0xfb23e082c207881c, 0x8b6b27f89fc25788, 0xa88dd2333ccba2dd, 0xc448911c40f8eac3,
      0x24e4625171457912, 0x92bf4a952914a09, 0x6fd5aef6bb176259, 0x1d357015bf6])))
      (.leaf 0x19ac620104c2e7c818)) (.fork (.leaf 0x19b7334cc8d)
      (.leaf 0x8335e6b7981e5a74b1c056bb1add6b190502560931247882c1d74751))) (.fork (.fork
      (.leaf 0x1fa30954237) (.leaf 0x4600fcf)) (.fork (.leaf 0x173153654b1)
      (.leaf 0x1e5d414904940d4cba2de8814)))) (.fork (.fork (.fork (.leaf 0x6ba5ae5)
      (.leaf 0x1d4274e1033)) (.fork (.leaf 0x14c5450511b) (.leaf 0x6b24f093bd4b8f))) (.fork (.fork
      (.leaf 0xb9529a49bf) (.leaf 0x7065aef4afd1903f4495f)) (.fork (.leaf 0x1d3f704dbed)
      (.leaf 0x1d49702597e45f105240d0f3037c0ccc32c0b852db081e))))))

/-- A part of `db8_116`. -/
def db8_116_169 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x92c249) (.leaf 0x36f8a3708141f1))
      (.leaf 0x12a245d881d)) (.fork (.leaf 0xc472c6caf3)
      (.leaf 0x7521abf458512d3f44e0c370ccb02e10b71))) (.fork (.fork (.leaf 0x1d43)
      (.leaf 0x2d30b422bf0a4c2908a1028189fc27c89bd)) (.fork (.leaf 0x1f97461d173) (.leaf
      (words [0x4f23108c2224481a, 0xca4827fc9bd25689, 0x314c8c2e3cb6c29c, 0x23f58fd43ab8dfb3,
      0x17141490463fb0fe, 0x9529a4a5128c4a29, 0x6b259994af12a84a, 0x327051c127001bf0,
      0x20c882f9d]))))) (.fork (.fork (.fork (.fork (.leaf 0x1142450113e44f113a)
      (.leaf 0x1aef66b5883459d13d3c30ef03248c8f2924908)) (.leaf 0x12924a20d7d27e88ce)) (.fork
      (.leaf 0x79bce0b) (.leaf 0x79a913d40f8e0f))) (.fork (.fork (.leaf 0x176f20cc7cf)
      (.leaf 0x28d475c)) (.fork (.leaf 0x19c55db571f)
      (.leaf 0x1156452503f3cecf133a94dfb3330cc2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e14b81) (.leaf 0x103f37c0cbb)) (.leaf 0x12684978fd43aa0b27)) (.fork
      (.leaf 0x57ecc75) (.leaf 0x25689502248888))) (.fork (.fork (.leaf 0x188d09241f9)
      (.leaf 0x4a20d7d27e88ce)) (.fork (.leaf 0x18794f2538d) (.leaf 0x1865457915c40c4f0932b0b80))))
      (.fork (.fork (.fork (.leaf 0x621d885) (.leaf 0x46391843f2cc482c709f0)) (.fork
      (.leaf 0x1e57412503d) (.leaf 0x1c0566b598b5cc172a58a104c37d08ea))) (.fork (.fork
      (.leaf 0x186d24c48ff) (.leaf 0x337cbb12bd49c9)) (.fork (.leaf 0x1d416b9dabf)
      (.leaf 0x3c4ceff32ecb82)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a)
      (.leaf
      (words [0xc806dc194062816d, 0x22e08b020507dc1, 0xdf889120bc75b095, 0xf37c0ccc32ecb8e2,
      0x3984af1291464503, 0x4998b5cc172a5451, 0x79c5d3d703dac666, 0x20cf])))
      (.leaf 0x23d88ec22e8887)) (.fork (.leaf 0x6134b71) (.leaf 0x101b247c753))) (.fork (.fork
      (.leaf 0xdc5083419f) (.leaf 0x48f87b9)) (.fork (.leaf 0x19a74a7d26d)
      (.leaf 0x18584018ccc3308cae3240c8931f0c7223f87d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52cd4b1) (.leaf 0x150b)) (.leaf 0x117e45d0ea127d08c8)) (.fork (.leaf 0x1d473cdcf05)
      (.leaf 0x12783f68eff293c8d2))) (.fork (.fork (.leaf 0x103b24cc8bb)
      (.leaf 0x12444460b3c209881c20487cc1f087b7)) (.fork (.leaf 0x1d47625d865)
      (.leaf 0x3bfcdfb3724cb63248b822978a4e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3834e0b) (.leaf 0x670503e32e8c822ec0b8f)) (.leaf 0x13a84e78fde31747aa)) (.fork
      (.leaf 0xff53674d6b) (.leaf 0x24c4927201c751))) (.fork (.fork (.leaf 0xec71efc783)
      (.leaf 0x20cf831481f)) (.fork (.leaf 0x1e6354054ed) (.leaf 0x79890524125035)))) (.fork (.fork
      (.fork (.leaf 0x798de61) (.leaf 0x1fa07521af062616404fa1190)) (.fork (.leaf 0x1853452d137)
      (.leaf
      (words [0x4a28b0a2a27f08f0, 0xcb712d24b322bf4a, 0x330c903220c742e3, 0xe4a7d03e40e4ef53,
      0x85e58195f353114b, 0xa19a666658666181, 0x74ddd346b25ac166, 0x7951e52])))) (.fork (.fork
      (.leaf 0x493c9fd) (.leaf 0x11924641151452503a32ecb8f2930a48256888920b8824)) (.fork
      (.leaf 0x1fa37525d2b) (.leaf
      (words [0x8e062417405b016a, 0x1ac068c19e06501, 0x7281c807001b206c, 0xa085c21007e01f60,
      0x247090823808b821, 0xf0a37233c8220930, 0x1c0f4a44efe3b])))))))

/-- A part of `db8_116`. -/
def db8_116_170 : Bank ℕ :=
  .fork db8_116_168 db8_116_169

/-- A part of `db8_116`. -/
def db8_116_171 : Bank ℕ :=
  .fork db8_116_167 db8_116_170

/-- A part of `db8_116`. -/
def db8_116_172 : Bank ℕ :=
  .fork db8_116_164 db8_116_171

/-- A part of `db8_116`. -/
def db8_116_173 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x62c189) (.leaf
      (words [0xb2064818805b416a, 0x823808d820607ec1, 0xa481a1f3075c091, 0xe2e0095f25508912,
      0xea53814df032ecb8, 0xc515d450904940fc, 0x4a9529a4a4519145, 0x8b61754c452f92bf,
      0x99b066919a366499, 0x30de7174f5c00671, 0x8]))) (.leaf 0x20c979c5e5d)) (.fork
      (.leaf 0x13a52914a09) (.leaf 0x795dd4b3cb0f2a383cdee2578833))) (.fork (.fork
      (.leaf 0x83160c1) (.leaf 0x1af06b71ac865f97265339276)) (.fork (.leaf 0x19a545c513f) (.leaf
      (words [0xf7207c8071f30753, 0xca4a255090c24088, 0x808dfb3338ccc2e3, 0xb5cb562c4148ef53,
      0x9a662117545d4974, 0xd1d2c6fddac96b05, 0x74]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3bcceef) (.leaf 0x66656213cc4eff3abcdd22de8a4f20a4814)) (.leaf 0x61798543214904))
      (.fork (.leaf 0x13c937b4d89) (.leaf 0x1d3c6bc9aee4af92bc4649035374ccac32a8b8520c8824)))
      (.fork (.fork (.leaf 0x10311ff478f) (.leaf 0xf083c10e0c3808dd03718784)) (.fork
      (.leaf 0x1867583d5e9) (.leaf
      (words [0xce32a8b7b27e88c9, 0x8f023bd0dfb3748c, 0xd4fe23c30f083c1, 0xa496119141310494,
      0xadd6b2d7374a9528, 0xdf997065bf66fa9, 0x83])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d49ef) (.leaf 0x6b2d98b6174f3b3bd4df00930242088821b06b4195))
      (.leaf 0x4e1137a3f88a03)) (.fork (.leaf 0x6674b8f) (.leaf 0x5330fed))) (.fork (.fork
      (.leaf 0xfcb06ec1b1) (.leaf 0x4600827)) (.fork (.leaf 0x1be74a1d27d)
      (.leaf 0x1be640b8ccc3308cad3240c8631f0c7224987fa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53dd4f5) (.leaf 0x1619)) (.leaf 0x162e5890ec72d208f0)) (.fork (.leaf 0x7e5cf2f)
      (.leaf 0x414d047))) (.fork (.fork (.leaf 0x118525448c5) (.leaf 0x1aec2da8a3e)) (.fork
      (.leaf 0x1f9f625d879) (.leaf 0x3fb0dfb3724a30243875d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1eec7b7) (.leaf
      (words [0x93063c18a05c416a, 0x81b3069819e06501, 0x7f01fa07d81c006f, 0x2090824008902220,
      0xdae3330c933218b3, 0x58ea03a78df036c0, 0x4a7d26445c515d3f, 0x94664988662112a5, 0x19])))
      (.leaf 0x7601ce069819c0648177)) (.fork (.leaf 0xdcf2ddcaff)
      (.leaf 0x1e716fc516140c8e0432c0b84))) (.fork (.fork (.leaf 0x7f1085416b)
      (.leaf 0x5c797142e30b822de0b6e2d3cb3c2cc87ce)) (.fork (.leaf 0x13cb4a7d23b)
      (.leaf 0x79b1e6a3808dff36d4c8828c09522414828)))) (.fork (.fork (.fork (.fork
      (.leaf 0x117445c917045b916c) (.leaf 0x32488c3)) (.leaf 0x61b986436d4a2c24007d4)) (.fork
      (.leaf 0x10113b94e95) (.leaf 0x52c138431f08f1))) (.fork (.fork (.leaf 0x1bf120147f1)
      (.leaf 0x4649190463918c)) (.fork (.leaf 0x1bff5d3d733) (.leaf
      (words [0xf225688cc1f307c2, 0x8a4c28f8a1028309, 0x2c0c7e2cf0b32293, 0xf37ecdc936fccc23,
      0x3f3cecf043be0ea, 0xb94b34e1928c4469, 0x7065c086b055fa53, 0x798dd2a])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3198c64) (.leaf 0x40f8f3b3abce0532e88c8))
      (.leaf 0x65f18504070ef02dac7e8)) (.fork (.leaf 0x17613354c7b)
      (.leaf 0x123c48e8b342cc87b01eb8753))) (.fork (.fork (.leaf 0x1abf088c20f)
      (.leaf 0x1e6637fca7a2538822)) (.fork (.leaf 0x1c134f653ab)
      (.leaf 0x1e5d589160c4124f103c18ea2333c8ea207c7c5)))) (.fork (.fork (.fork
      (.leaf 0x199e667199a6661996) (.leaf 0x150e5410fed)) (.fork (.leaf 0x831d04f)
      (.leaf 0xdfb333ccc5))) (.fork (.fork (.leaf 0x1ad124f4915) (.leaf 0x373cd68)) (.fork
      (.leaf 0x1e6f6bcdac9) (.leaf 0x6bb4e0b370cb6b))))))

/-- A part of `db8_116`. -/
def db8_116_174 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x84020e083020a) (.leaf
      (words [0xb2065018905dc16b, 0xc23808d821a07e81, 0x688141f307c21d6, 0xe25508cf224482f2,
      0xe0e37c0cbb324cb8, 0x69171412503f3bf0, 0x798dc0f6bb929c4a, 0x830de71])))
      (.leaf 0x126844f0db832307df)) (.fork (.leaf 0x198b293ca3b) (.leaf 0xb762db0892))) (.fork
      (.fork (.leaf 0x163b) (.leaf 0x414104640f10323fb0fe23f60fce094024606c4192062017e)) (.fork
      (.leaf 0x1d3745f515f) (.leaf
      (words [0xc2208881f2070812, 0x8ef53808a4f23248, 0x18185261310493f6, 0x86b059a466658666,
      0x1f9]))))) (.fork (.fork (.fork (.fork (.leaf 0x40d103240c102e) (.leaf
      (words [0xc820a481e201c751, 0x9f027b890b24008, 0x928a4828ac9fe27f, 0x83224b712cf0a5e2,
      0xf363c48dfe36e8db, 0xc516845911483f44, 0x57c13d84ad518e45, 0xa66665884619585a,
      0x5c126bbd9ba66a19, 0x74f]))) (.leaf 0x22c088819d)) (.fork (.leaf 0x1af3383cdc9)
      (.leaf 0x58f1050411903c40c8ff33fb0fe231b8b42))) (.fork (.fork (.leaf 0x13cd20547b1)
      (.leaf 0x6fc5999662d7415cc172a5c71716)) (.fork (.leaf 0x1e75590d619)
      (.leaf 0x660197e374cdbf324890e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bfcafd)
      (.leaf 0x12a845f0ccc207881c)) (.leaf 0x8001f606c01a6062416a)) (.fork (.leaf 0x40f4cbb)
      (.leaf 0x20708121f307c21ee07ae07181bc0678194062816b))) (.fork (.fork (.leaf 0x12b5092c1c9)
      (.leaf 0x6658b8d)) (.fork (.leaf 0x1e754af5297) (.leaf 0x1053207c815)))) (.fork (.fork (.fork
      (.leaf 0x5d3574b) (.leaf 0x8311f983cc4954)) (.fork (.leaf 0x14fd4134fe9)
      (.leaf 0x7e8d8794a1d0493cc4f1337ecccf))) (.fork (.fork (.leaf 0x52fc90f)
      (.leaf 0x20cd7e752a93cdce0e2bd49c72330833)) (.fork (.leaf 0x1e6166c599f)
      (.leaf 0x1fa3414cf3b3bfce0e29149f42554832207881c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x23448cd) (.leaf
      (words [0x94063c18a060016a, 0x41a8069819f06641, 0x81020007f01b206b, 0x6095021008382060,
      0xb3c23fc82f209025, 0x38e0c37c0dbe3238, 0x3f58f3b3bd4e9e38, 0x7041aed668d171])))
      (.leaf 0x14de4ec8f0232a8927)) (.fork (.leaf 0x14d52dd4b39) (.leaf 0x70393d9))) (.fork (.fork
      (.leaf 0xb43078c189) (.leaf 0x1ada6b40f383cb8f103c18efc3bd4eac3a88b6c2900914)) (.fork
      (.leaf 0x176f4add255) (.leaf 0x6b94b702da894f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ad52af) (.leaf 0xdb1)) (.leaf 0x1e6e7508e0d)) (.fork (.leaf 0x6b34ef1) (.leaf
      (words [0xaf374ccc52df8b30, 0x52404580fca3c4ce, 0x64998565fd3bc4a4, 0xb6fd1bee6fb1ac86,
      0x1d2])))) (.fork (.fork (.leaf 0x31d48ef) (.leaf 0x67199c467019be)) (.fork
      (.leaf 0x1add620d84d) (.leaf 0x20c279a9c1266e950a4ac8e043808c7c20a07cb))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36d4daf)
      (.leaf 0x74d588c61c987061712623bd0dc936c8b6b2914a3024088f1)) (.leaf 0x85820c06c819905d816c))
      (.fork (.leaf 0x700ccc9) (.leaf 0x65f984c3724c8930d0a36243890c))) (.fork (.fork
      (.leaf 0x9452064751) (.leaf 0x79b903d)) (.fork (.leaf 0x19ad53f54c1)
      (.leaf 0x830de5d4ad523a3cb8eae3808a7327fc9c8253c8d2233481f)))) (.fork (.fork (.fork
      (.leaf 0x1c147049c107039c0c) (.leaf 0x7e89f984124cc4)) (.fork (.leaf 0x15f94525121)
      (.leaf 0x19ad4aa12a2414cfdb3aa8ea8))) (.fork (.fork (.leaf 0x374ca4d)
      (.leaf 0x79b1e6a7999d4558d4f0e3830e0a3814cb82e30b7f2a18a7a253882e)) (.fork
      (.leaf 0x1e6d7055bf7) (.leaf
      (words [0xfb07201be06cc16a, 0x8814093024b09081, 0x33c8c22244824208, 0x32ecb852de895a2,
      0xfe23cecefc3a94df, 0xf5bed45c504940f0, 0x20c37e65e7174])))))))

/-- A part of `db8_116`. -/
def db8_116_175 : Bank ℕ :=
  .fork db8_116_173 db8_116_174

/-- A part of `db8_116`. -/
def db8_116_176 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7541d1)
      (.leaf 0x19a44110814204881008e023607e416b)) (.leaf 0x3f58fcc35a878d)) (.fork
      (.leaf 0x5824a53) (.leaf 0x12bc464112d3f58fd43f2cf3b3830826))) (.fork (.fork (.leaf 0x12a7)
      (.leaf 0x36f8c9228e890e)) (.fork (.leaf 0x1adf45f514b) (.leaf 0x7e559a54108c8e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3cdcf35) (.leaf 0x3f8c828)) (.leaf 0x6ff1ad04110cbf24f0810))
      (.fork (.leaf 0x664cdbd) (.leaf 0x186e40e8f0e2e24b822de0b6e2d18b3c2cc8806))) (.fork (.fork
      (.leaf 0x494c7cf) (.leaf 0x79d9e6c40f903c32e8b8e)) (.fork (.leaf 0x1adb58ad5f9)
      (.leaf 0x833504940f10353814814))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e4a35)
      (.leaf 0x79c59ad4149050413903440c890e24308fe208881a)) (.leaf 0x1736582902e3c08a53)) (.fork
      (.leaf 0x1e5d2e74b89) (.leaf 0x126e49b1268))) (.fork (.fork (.leaf 0x117f09041bf)
      (.leaf 0x5c58a39)) (.fork (.leaf 0x1d354aa528b) (.leaf 0x48ed12d4440b342070812)))) (.fork
      (.fork (.fork (.fork (.leaf 0x58ad629) (.leaf 0xdba)) (.leaf 0x1c086ff8efb2de0a4c)) (.fork
      (.leaf 0x123d3f94fdb) (.leaf 0x7e61046330c833))) (.fork (.fork (.leaf 0x12b525548d3)
      (.leaf 0x8321f9c4ae4f373aaccca314cb2627e89c825608ce)) (.fork (.leaf 0x1c01668d983)
      (.leaf 0x7e8de6b3810dfb3724c852570955)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x207c819) (.leaf 0x1acb6174db508881fd0678193)) (.leaf 0x49012363aa0d7c31408cf))
      (.fork (.leaf 0x12732dacb25) (.leaf 0x45850323abce0432c0b84291475a))) (.fork (.fork
      (.leaf 0x94708fc177) (.leaf 0x1c0a6b79052332ccb832b8c903218c7c31c881e)) (.fork
      (.leaf 0x16374acd24f) (.leaf 0x87dd18c3f44c492bf49fb27b89c7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x499525f) (.leaf 0x7c3)) (.leaf 0x7961d2c37b4814)) (.fork (.leaf 0x12973c4ceaf)
      (.leaf 0x74d197f4aa12614124fd63f50f133bc8815))) (.fork (.fork (.leaf 0xa4b247c889)
      (.leaf 0x5459514544150e)) (.fork (.leaf 0x1f9d5da574b) (.leaf 0x7038f3037ecdc9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x32dccb5) (.leaf 0x4ad12913f689f5257c8d320b881c))
      (.leaf 0x19a461e10442e4c810)) (.fork (.leaf 0x199732d4c93)
      (.leaf 0x1c187015880414104640f10324090f2a3be0b78256093122ec82e20b0751))) (.fork (.fork
      (.leaf 0x1e5708dc22f) (.leaf 0x1d303c24b7e2948926)) (.fork (.leaf 0x15fb533d4a7)
      (.leaf 0x79add355d3160c414903e40f0f313c4cef237e8db2333ccba2e1495c256881f)))) (.fork (.fork
      (.fork (.leaf 0x1ade6b71ada6b61ad6) (.leaf 0x1c1e70510272de8a4e)) (.fork
      (.leaf 0x13e14625111) (.leaf 0x6b95ac9662997e53813a03fb0f123bf8ef23248b8f2e08a45))) (.fork
      (.fork (.leaf 0xb3128149bf) (.leaf 0x19b6414cdfb3230a30207c75a)) (.fork (.leaf 0x1d357025bed)
      (.leaf 0x103f40d4df0))))))

/-- A part of `db8_116`. -/
def db8_116_177 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90c23d) (.leaf
      (words [0xb2065018a062016b, 0x8224086021707e81, 0xf0875b095024008d, 0xf206881820507cc1,
      0x954233c8c2224482, 0xc0cbb324cb8e2df8, 0x3a88e9e3838e0237, 0x5d412503f3f58efc,
      0xd291499118945c51, 0x4f5c0f6bb92a54a7, 0x7e51e717]))) (.leaf 0x129845b0813)) (.fork
      (.leaf 0x1e712a14a5d) (.leaf 0x53614d249d111a3fb8fec3fa8fcb3c4cdc43708cbb2cfc7b6))) (.fork
      (.fork (.leaf 0x1bf3) (.leaf 0xfee3f90fd023408b9)) (.fork (.leaf 0x1e714635165)
      (.leaf 0x13e84f813de4f59398461510e412504640c8fe22e3cb782cc8b2f28c49f5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x448d121) (.leaf 0xb71)) (.leaf 0x103e40d0d6b)) (.fork
      (.leaf 0x7964def) (.leaf 0x4145049))) (.fork (.fork (.leaf 0x174b203c7c9)
      (.leaf 0x82e209075c)) (.fork (.leaf 0x199d5d1571d) (.leaf 0x74f1ae53a94dfb3724b7a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2decb75)
      (.leaf 0x15f14ac929e4a2926e48e8fca3aa8dbb35a08ce)) (.leaf 0x113e44d0fcc3a80b1b)) (.fork
      (.leaf 0x12a53324c51) (.leaf 0x185261311353724c932dc4b6a))) (.fork (.fork
      (.leaf 0x186d08a41f7) (.leaf 0x1ada4138ccb251881a)) (.fork (.leaf 0x18534e85389)
      (.leaf 0x583502f23d88b9)))) (.fork (.fork (.fork (.leaf 0x61ed879)
      (.leaf 0xe0837f8d6b30a0afc)) (.fork (.leaf 0x1d2d4125035) (.leaf 0x45b4ea2))) (.fork (.fork
      (.leaf 0x174124c48f5) (.leaf 0x110335d4c49)) (.fork (.leaf 0x1d376b75ab9)
      (.leaf 0x20c279b1d406b25ac141490353c4cefe3810e023720cba2e10828)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2450912) (.leaf
      (words [0x9e065018a05fc16d, 0x820608101f706c81, 0x8e023608b8224088, 0xf224482f20502540,
      0xf3b3808df028dc95, 0x51992412503f3f88, 0x1f9474f59a366]))) (.leaf 0x7b01e206c01a60670181))
      (.fork (.leaf 0x17472e3cb53) (.leaf 0x1889))) (.fork (.fork (.leaf 0xd6906c419d)
      (.leaf 0x1e707999050411903940c8fec3f88fd83f38cb42e20a5c)) (.fork (.leaf 0x19894a0d26d)
      (.leaf 0x171c5c48b8c2e08b782d34b3c2cc87cc)))) (.fork (.fork (.fork (.fork (.leaf 0x4f553d3)
      (.leaf 0x954)) (.leaf 0x41390443a548ba)) (.fork (.leaf 0x7494f09)
      (.leaf 0x13984e38fe22cd0b32))) (.fork (.fork (.leaf 0x1013242c8bb)
      (.leaf 0x27e09ee27189bc209881c20487b81eb875b)) (.fork (.leaf 0x1d2b61ed869)
      (.leaf 0xa5f22247fb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x380cdff) (.leaf
      (words [0x5e2568950224482e, 0x8b842ddcb6a28d09, 0xcd95e640d4cb131e, 0x174f5abc619d73c5,
      0x1e7]))) (.leaf 0x127e49d0fd631448ce)) (.fork (.leaf 0xec7366cd5f)
      (.leaf 0x1ac13bd4df1374ccc5))) (.fork (.fork (.leaf 0x37e481f) (.leaf 0x3838e04)) (.fork
      (.leaf 0x1d3f542d4e3) (.leaf 0x79753bf4dd1167448911c4445052412503e40f103a3c38947)))) (.fork
      (.fork (.fork (.leaf 0x795de53) (.leaf 0x1d3e74a9abe619960e4ed915e)) (.fork
      (.leaf 0x1763461d12d) (.leaf 0x6bc1ac944b10433bf0ef53838df12e10a3123d4824))) (.fork (.fork
      (.leaf 0x1157293c9f5) (.leaf 0x115645490323f68d6832c0cae2e3ca4c29209ff2348887)) (.fork
      (.leaf 0x1e717515d1d) (.leaf 0x113407ec1bf))))))

/-- A part of `db8_116`. -/
def db8_116_178 : Bank ℕ :=
  .fork db8_116_176 db8_116_177

/-- A part of `db8_116`. -/
def db8_116_179 : Bank ℕ :=
  .fork db8_116_175 db8_116_178

/-- A part of `db8_116`. -/
def db8_116_180 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7001be06f01ba)
      (.leaf 0x12bc4aa12944a012583ab890f081c1c9)) (.leaf 0x23308c22240751)) (.fork
      (.leaf 0x14cd2904a0f) (.leaf 0x464116144b4f313c24e0532c0b84))) (.fork (.fork (.leaf 0x1163)
      (.leaf 0x22e08902218750)) (.fork (.leaf 0x1abf457d14d)
      (.leaf 0x83320c68309f9979b9e637015bff5da57635d1104e413103e37c4ccc3308cba)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3c24f05) (.leaf 0xcb1)) (.leaf 0x6fa9abe40c8cad)) (.fork
      (.leaf 0x6184db1) (.leaf 0xb51))) (.fork (.fork (.leaf 0x45b480f)
      (.leaf 0x1bf440f0dd232b0caa)) (.fork (.leaf 0x19ad58a55ed)
      (.leaf 0x79d9d346bc9ad53cece0e3830cbb2e08a422578832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2848a102838a0c) (.leaf 0x414903f3ab8df03330cbb2e14195)) (.leaf 0x5c715f036f0a35))
      (.fork (.leaf 0x1be72dfcb75) (.leaf 0x4ad11883810828))) (.fork (.fork (.leaf 0x113507e41bd)
      (.leaf 0x4ef8f0e32d8933)) (.fork (.leaf 0x1c0b4aa5281)
      (.leaf 0x2e30b822de0b462cf0b3208081f806c81a8063c16c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57cd5f1) (.leaf 0x8ed)) (.leaf 0x19ac6688ee728d0908)) (.fork (.leaf 0x11514094fcb)
      (.leaf 0x19ab))) (.fork (.fork (.leaf 0x125923e48d3) (.leaf 0x83352b93cd0cc12bcc9c720cc81e))
      (.fork (.leaf 0x1add66c597f) (.leaf 0xdfb3724a30)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1fc87f0) (.leaf
      (words [0xb30698195063c16a, 0x1fa07d81c006f81, 0xbc75b094420407f, 0xb324c90424008cf2,
      0xea23a78e0237c0cb, 0xc515d40fcfd03bf0, 0x4ae129f499118c45, 0x79c5e5c6bb5998])))
      (.leaf 0xb3a2cc0afe2bd0891)) (.fork (.leaf 0x3fbcb3d)
      (.leaf 0x1e7179a1bf74584fce3a90e043808cb02e10b7a29009f4253c826201c753))) (.fork (.fork
      (.leaf 0x8cf071c177) (.leaf 0x160657f0ccc3308cb832b8c903218c7123c07c4)) (.fork
      (.leaf 0x14f94a7d245) (.leaf 0x6b2503f3bf0ef5324cb84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x464d18d) (.leaf 0xf03)) (.leaf 0x6b19abc3724a4024507e8)) (.fork (.leaf 0x45b4ea5)
      (.leaf 0x660197f6150ef4))) (.fork (.fork (.leaf 0x1e7120b4805) (.leaf 0x4e693984e59394))
      (.fork (.leaf 0x1d495db573b) (.leaf 0x1c0f6fd505240f8f3037ecdc92e10a4b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3224c85) (.leaf 0x414d03e40f0f093ab8e0e32e89fc))
      (.leaf 0x66118584090ef82dec7f0)) (.fork (.leaf 0x187d3314c89) (.leaf 0x1e6840f0cb62e28a5e)))
      (.fork (.fork (.leaf 0x1bfb08cc215) (.leaf 0x58a0ec72d088ea)) (.fork (.leaf 0x1f954f753c9)
      (.leaf 0x19a361e4f3b20cc815)))) (.fork (.fork (.fork (.leaf 0x67159c1)
      (.leaf 0x19c266e10113238a36)) (.fork (.leaf 0x139144dd10f) (.leaf 0x1ac93c24ef52e3cb70)))
      (.fork (.fork (.leaf 0x1d392554929) (.leaf 0xb9d2e4c891)) (.fork (.leaf 0x1fa16bc5ad3)
      (.leaf 0x10483c4cdf02d38b43))))))

/-- A part of `db8_116`. -/
def db8_116_181 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x89421f) (.leaf
      (words [0xfa06c8194062016b, 0xc25408e023608641, 0xbc8141f307c21d6, 0xc29108cf23088912,
      0xe0237c0cbb2df8b3, 0x7504940fcfe23f6c, 0x4a952914a0917145, 0x7174f5c096bb598b, 0x7e51e])))
      (.leaf 0x128c4580cb02e107fb)) (.fork (.leaf 0x1aef2a1ca41)
      (.leaf 0x49c916144b4fd43810dc232c0b84))) (.fork (.fork (.leaf 0x188b)
      (.leaf 0x125844b0c7c2d40830209881c20487c91ee07ae)) (.fork (.leaf 0x1e5545c5167)
      (.leaf 0x6b24efc3bd4dfa2e10a31)))) (.fork (.fork (.fork (.fork (.leaf 0x4125047)
      (.leaf 0x49a0c922de8892)) (.leaf 0x32d8cac30a49c8)) (.fork (.leaf 0x1c193824dcd)
      (.leaf 0x53194bc3fb8b8c2e08b782db8b462cec7ba))) (.fork (.fork (.leaf 0x1503207c7bb)
      (.leaf 0x128827e88ce)) (.fork (.leaf 0x18675ced713) (.leaf 0x1bed462515c455d03f3cc4eff)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d14b43)
      (.leaf 0x6b04fec3bd0ef23724cbb32c0b822cc8a4f)) (.leaf 0x28d0a2a26f475a)) (.fork
      (.leaf 0x115d32b4c49) (.leaf 0x198a6600c92324090e))) (.fork (.fork (.leaf 0x162b08fc1e5)
      (.leaf 0x5330fea319c7b6)) (.fork (.leaf 0x20cd4afd2a9) (.leaf 0x798d05337c4cbb)))) (.fork
      (.fork (.fork (.leaf 0x18546149850613984c) (.leaf 0x95824c06cc1980638184)) (.fork
      (.leaf 0x18794115009) (.leaf 0x6b70ef43314a42))) (.fork (.fork (.leaf 0x161524c48eb)
      (.leaf 0x83352a93cdcaf52720833)) (.fork (.leaf 0x20cd67159b1) (.leaf 0x79bdad3372481e))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f7)
      (.leaf 0x105240fceae37c0ccc32ecb8509582540900219084020606c019e0654174))
      (.leaf 0x14fc4f40df43320945)) (.fork (.leaf 0x16292e74b43)
      (.leaf 0x1c1966d99886608c8c293ca3b))) (.fork (.fork (.leaf 0xc53071c195)
      (.leaf 0x118e4611050411903c40c8fec3f88fd83f2cc482c709f0)) (.fork (.leaf 0x18794a75261)
      (.leaf 0x4ac11843800cd42ea082920708121f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13a44e893a04e7939c) (.leaf 0xf3b)) (.leaf 0x81e2050783)) (.fork
      (.leaf 0x1bf73c4ceff) (.leaf 0x665cb8c))) (.fork (.fork (.leaf 0x383495d)
      (.leaf 0x7529d487519d44)) (.fork (.leaf 0x1c056205859) (.leaf 0x1e5737ecdc9297881f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x374cdcd) (.leaf 0x103e3abccba27d48c8))
      (.leaf 0xdd23720c29)) (.fork (.leaf 0x1e57330ccbb) (.leaf 0x58310353c24a53))) (.fork (.fork
      (.leaf 0xa73206c75d) (.leaf 0x6b10e0c3808df837b8dd03714dbc36c8a3e24487e6)) (.fork
      (.leaf 0x1bed538d4d9) (.leaf 0x1e5d414904940f10353cc4cba29cc814)))) (.fork (.fork (.fork
      (.leaf 0x74ddd31) (.leaf 0x2910a3028209f4)) (.fork (.leaf 0x171d450512d)
      (.leaf 0x6bbcb6a209075b))) (.fork (.fork (.leaf 0x111b284c9f5) (.leaf 0xcdf33549c9)) (.fork
      (.leaf 0x1fa1707dbff) (.leaf 0x4afd191095416b))))))

/-- A part of `db8_116`. -/
def db8_116_182 : Bank ℕ :=
  .fork db8_116_180 db8_116_181

/-- A part of `db8_116`. -/
def db8_116_183 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7cc1ef) (.leaf
      (words [0x1a08601bb05dc16b, 0xc8141d6c23808d82, 0x920954254889120b, 0x940fce0237c0cbb2,
      0xf94703daee4a4504, 0x1]))) (.leaf 0x49311203670c702d107bf)) (.fork (.leaf 0x5d9ca85)
      (.leaf 0x4ac929e4a2924e48e8fd63aa88ce))) (.fork (.fork (.leaf 0x14c3)
      (.leaf 0x2e30b822de0b6e2d40b462cf0b3208081f806c81a8062416c)) (.fork (.leaf 0x1c0545e5151)
      (.leaf
      (words [0xf23c4891207c75b, 0x4b842e08b7728e89, 0xbf0ef23ab0e0c32c, 0xb41490303c40f033,
      0x9935c717184af123, 0x61d3e74e1d376af1, 0x7e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f94fdf) (.leaf 0xccd)) (.leaf 0x1c026b58ccd)) (.fork (.leaf 0x6ae4dc3)
      (.leaf 0x833a0c4414d03c40c8fec3f88cce))) (.fork (.fork (.leaf 0x4aa481f) (.leaf 0x4149048))
      (.fork (.leaf 0x1d2b588d611) (.leaf 0x7e89fa04120f0932ecb8e2570952))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x293ca4b) (.leaf 0x57c15e62e08b782d0cb3c2cc87c2))
      (.leaf 0x175458a104c37d0a71)) (.fork (.leaf 0xe013354c2b)
      (.leaf 0x118e3828cde2ec882f20708121f307c21ee07ae))) (.fork (.fork (.leaf 0x126d08141c9)
      (.leaf 0x44f0fca3a78b1b)) (.fork (.leaf 0x1e5d4a95291) (.leaf 0x1bef)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5c7d719) (.leaf 0x12b2)) (.leaf 0x7981e563c34b8c)) (.fork
      (.leaf 0x13b940d4fe5) (.leaf 0x1fa27e85e6c4a1d04640f8f133814df1))) (.fork (.fork
      (.leaf 0x4f1493b) (.leaf 0x1ad53bc0eee3724ccf)) (.fork (.leaf 0x1d3566cd993)
      (.leaf 0x8325c1e66c99a86600fec3f88f343bf0ef4324ca2a255490520c882c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x20cc831) (.leaf
      (words [0x9d065018f0628180, 0x1c006c81b106a01, 0xbc25408e023607e, 0xb3a80e0237c08912,
      0x4940fcfe23f50f3, 0x519a44a6918945c5, 0x7e]))) (.leaf 0x52e138c3b70db032108ff)) (.fork
      (.leaf 0x13c12e3cb33) (.leaf 0x1adc3bd0cc52db8a42))) (.fork (.fork (.leaf 0xa4f086c185)
      (.leaf 0x1e6674e8e0c3814df837b8dd03718dbc36c8a7a2538822)) (.fork (.leaf 0x17474a5d25b)
      (.leaf 0x4594e0d27c88c9)))) (.fork (.fork (.fork (.fork (.leaf 0x4a35287) (.leaf 0xa4d))
      (.leaf 0x1e6a74f8dff2548826)) (.fork (.leaf 0x17373c0ced1) (.leaf 0x44d4cb13224b85))) (.fork
      (.fork (.leaf 0xb6b244c891) (.leaf 0x5d917625d8175e)) (.fork (.leaf 0x1abf61a5853)
      (.leaf 0x20ce7e59e7479b9e57414cdfb2570952))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x333cccb) (.leaf
      (words [0x5e23ec8c820b07ce, 0x4b8f2dfca4528ec9, 0xbc8eac3a88dd232c, 0xe40f8f083bf0ef43,
      0x1714575122447104, 0xc172a4af11934619, 0x6b41acb6b0576c5c, 0x8331e717065aef])))
      (.leaf 0x19bc6240f302ea4828)) (.fork (.leaf 0x6b34cbf) (.leaf 0x621987c28c0904))) (.fork
      (.fork (.leaf 0x8bb1e3c753) (.leaf 0x58f0ff531b8b42)) (.fork (.leaf 0x1853533d4bb)
      (.leaf 0x701598461610423be0b822decb462cf0b321fc0753)))) (.fork (.fork (.fork
      (.leaf 0x6fb5be7) (.leaf 0x79c1e6640eccb42e20a5c)) (.fork (.leaf 0x14e5458511b)
      (.leaf 0x665186840d0f082e10b822de0b462cf0b32))) (.fork (.fork (.leaf 0xc5127e49c7)
      (.leaf 0x49a125e3f50ea8)) (.fork (.leaf 0x1e596ffdbf5) (.leaf
      (words [0xb30678194062416b, 0x236086821807181, 0xcf0b32242882408e, 0x36b8c8c2ddcb6a2,
      0x1714108fd037f8df, 0xd12b24a692644989, 0x7001af26bc188d4a, 0x1c0f])))))))

/-- A part of `db8_116`. -/
def db8_116_184 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x95c253) (.leaf
      (words [0x1f08101b30654176, 0x8a52243c89108fc2, 0x7c0ccc32acc7c2df, 0x5496119141490503,
      0x98f65f95144af12a, 0xd1c1c66c19a66649, 0x20cc79]))) (.leaf 0x4ad11883810825)) (.fork
      (.leaf 0xcc12e54af5) (.leaf 0x7060b762dd0a4f))) (.fork (.fork (.leaf 0x20cb)
      (.leaf 0xe0c3808df837b8dd03718b882df8aff26f0890)) (.fork (.leaf 0x1fa3464d175)
      (.leaf 0x45a91684590cac27208c2)))) (.fork (.fork (.fork (.fork (.leaf 0x11564551152454114e)
      (.leaf 0x6b2919332488c3)) (.leaf 0x14ea5380d9128387b6)) (.fork (.leaf 0x1fa13834df1)
      (.leaf 0x14de3c08caa))) (.fork (.fork (.leaf 0x188d20947d5) (.leaf 0x8c32248753)) (.fork
      (.leaf 0x1beb5cdd72b) (.leaf 0xdfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e50b92) (.leaf 0x813)) (.leaf 0x14c452e8fec2ce47b8)) (.fork (.leaf 0x16293324c6f)
      (.leaf 0x12b2461895e25709581d70753))) (.fork (.fork (.leaf 0x198f087c201)
      (.leaf 0x5ce0da523d87ca)) (.fork (.leaf 0x1abd4ed53a1) (.leaf 0x74b4f0937eccb1)))) (.fork
      (.fork (.fork (.leaf 0x6265897) (.leaf 0x46491883f449f4)) (.fork (.leaf 0x79bd03b)
      (.leaf 0x171e5c507ce))) (.fork (.fork (.leaf 0x199124a490b) (.leaf 0x8ce2310892)) (.fork
      (.leaf 0x1e556b45ac7) (.leaf 0x412503f3c4ccba2e38815)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2554951) (.leaf 0x249065418b)) (.leaf 0x2d30b422bf09bf)) (.fork
      (.leaf 0x61c4b8f) (.leaf 0x617985c49f515336d4c89))) (.fork (.fork (.leaf 0xe09094419d)
      (.leaf 0x44f8dba32387df)) (.fork (.leaf 0x1ab94a25273)
      (.leaf 0x52a137c31d095c254890c24088ed)))) (.fork (.fork (.fork (.fork (.leaf 0x533d4cb)
      (.leaf 0x1d36)) (.leaf 0x4a9129a3aacb2427e08cc)) (.fork (.leaf 0x798cf11)
      (.leaf 0x103f40d4f13))) (.fork (.fork (.leaf 0x112323bc8c9)
      (.leaf 0x4a2115c32b0b80209881c20487fb1f307c21ee07ae)) (.fork (.leaf 0x1e61621d871)
      (.leaf 0x1ae46af52b54530e0227c09ee2554828))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a94ea3) (.leaf 0x40f8b8f)) (.leaf 0x160457e8c6f23b87c2)) (.fork
      (.leaf 0x104537b4d6b) (.leaf 0x3f5cd68))) (.fork (.fork (.leaf 0xef91fc4783)
      (.leaf 0x1bea6af903232c0cae)) (.fork (.leaf 0x1fa154554f7)
      (.leaf 0x83320c4413104940d4f3b3814dc832e8833)))) (.fork (.fork (.fork
      (.leaf 0x1e7679d1e7279c1e6e) (.leaf 0xa8429c0a5c2920a3428309f8)) (.fork (.leaf 0x187d45d5139)
      (.leaf
      (words [0xfb23d88f423c0750, 0xa2a27f090a24208, 0xe3cb7a2d3ca4428b, 0xe3bd4dbe3330c932,
      0x60657cd4c44a7d03, 0x1186061797545c75, 0x74b1ac9666598462, 0x74ddd34])))) (.fork (.fork
      (.leaf 0x126528c49ff)
      (.leaf 0x6bbd192464115145250343f68f093abccb032b8b8f2930a4827fc95a25608d2)) (.fork
      (.leaf 0x20cf7525d35) (.leaf
      (words [0x607ec1c9062416a, 0xc236086821808382, 0x57c89120688141d6, 0x3330cbb2e38a442,
      0x171414903f3a94df, 0x1e7174f59a44a45])))))))

/-- A part of `db8_116`. -/
def db8_116_185 : Bank ℕ :=
  .fork db8_116_183 db8_116_184

/-- A part of `db8_116`. -/
def db8_116_186 : Bank ℕ :=
  .fork db8_116_182 db8_116_185

/-- A part of `db8_116`. -/
def db8_116_187 : Bank ℕ :=
  .fork db8_116_179 db8_116_186

/-- A part of `db8_116`. -/
def db8_116_188 : Bank ℕ :=
  .fork db8_116_172 db8_116_187

/-- A part of `db8_116`. -/
def db8_116_189 : Bank ℕ :=
  .fork db8_116_157 db8_116_188

/-- A part of `db8_116`. -/
def db8_116_190 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5c416d)
      (.leaf 0xa3707e01b206a019e065018905d816c)) (.leaf 0x1f9979b5e59)) (.fork
      (.leaf 0x129129749f9) (.leaf 0x103c32eccaf))) (.fork (.fork (.leaf 0x7e5df95)
      (.leaf 0x119045f1168455114044b1118)) (.fork (.leaf 0x18994645137) (.leaf
      (words [0xa23c48ba1f10752, 0x8b3c2cc8a1027c89, 0x218b842d20b462d0, 0xf40f8ef53330c883,
      0x85e58b160d57c929, 0x25ac162118666181, 0x1d3774d1bfd6b]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ad0eb2) (.leaf 0x1039)) (.leaf 0x17325ca0c7923e87ce)) (.fork (.leaf 0x1153373cd75)
      (.leaf 0x4a5916a32e8b8e))) (.fork (.fork (.leaf 0xfdf1eac78d)
      (.leaf 0x6fa0dd329288bb1fc878d)) (.fork (.leaf 0x21f7543d507)
      (.leaf 0x1e6f6b00f133bd4dc832c4b6a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x257495b)
      (.leaf 0x4504ea508141f907001b1)) (.leaf 0xc7e31d09c9)) (.fork (.leaf 0x65fcb71)
      (.leaf 0x6ac501b22e4753))) (.fork (.fork (.leaf 0xef508441ad) (.leaf 0x4a18caa2df87fd))
      (.fork (.leaf 0x1ad14a75275) (.leaf 0x53114ba3fb0b39)))) (.fork (.fork (.fork (.fork
      (.leaf 0x538d4df) (.leaf 0x1d31)) (.leaf 0x13d24f20eb32cc0a04)) (.fork (.leaf 0x1e713cd4f0d)
      (.leaf 0x7959bfe4124dea32f8815))) (.fork (.fork (.leaf 0x113f242c8c5)
      (.leaf 0x7041ae42540824)) (.fork (.leaf 0x1e71625586d) (.leaf
      (words [0xfb20a081c1ff075d, 0x49c8255492824148, 0xdd0b5229f0a3627d, 0xc31e8c722e10b7f2,
      0xcbe32c4c903210c7, 0x28e043808cd53308, 0x3cc4f103c18efc38, 0xe6453104940c0fec,
      0x173a58395fa57e55, 0xbc9af06b998795cf, 0xb74f9d3d74adbe86, 0x8315e6]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1e10782) (.leaf 0xe0c3808df00888220067418005d816c))
      (.leaf 0x4af9192383882d)) (.fork (.leaf 0xcdf2eccaf5) (.leaf 0x6fc4a5f292c889))) (.fork
      (.fork (.leaf 0x6fc171) (.leaf 0x13984e38fe22e30b822de0b6e2d40b462cc47ae)) (.fork
      (.leaf 0x20cd464517d) (.leaf
      (words [0x113730c7e2dd08fa, 0x125b496112c44a91, 0x3112bc4aa129449b, 0x85d117305cb571f5,
      0x66c199c662175]))))) (.fork (.fork (.fork (.fork (.leaf 0x455d155) (.leaf 0x1aca32488c3))
      (.leaf 0x16165830d9d23b07c0)) (.fork (.leaf 0x20c53814dfb) (.leaf 0x37ecdef))) (.fork (.fork
      (.leaf 0x19b7208c7dd) (.leaf 0x44b912c44a9128)) (.fork (.leaf 0x1bed5cf5733)
      (.leaf 0x6b04fec3bd0ef23724cb0293ca45))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ec8bb0) (.leaf 0xdfb)) (.leaf 0x57c15e62d147c2)) (.fork (.leaf 0x5cacc7b)
      (.leaf 0x12b24a29262493923a3f28eaf2da88ce))) (.fork (.fork (.leaf 0x19ad08f4201)
      (.leaf 0x1ac43724a3e24487e6)) (.fork (.leaf 0x1ad54f2d3a3) (.leaf 0x1e5937e0dbd)))) (.fork
      (.fork (.fork (.leaf 0x660597d) (.leaf 0x4af92b43f5c9fe)) (.fork (.leaf 0x7e65047)
      (.leaf 0x62698863cc4c9328c0955))) (.fork (.fork (.leaf 0x19b7253c909) (.leaf 0x12bf464c95f))
      (.fork (.leaf 0x1e636b75ac9) (.leaf 0x40fcf1337c4cb1))))))

/-- A part of `db8_116`. -/
def db8_116_191 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7ec1f9)
      (.leaf 0x105240fceae37c0ccc32ecb85065416b)) (.leaf 0x495912a3698c7a2d387cb)) (.fork
      (.leaf 0x185f293ca31) (.leaf 0x49d4fd735a4cbb2e3c8cc))) (.fork (.fork (.leaf 0x1505)
      (.leaf 0x3830e0237e0dee3740dc636f0db208a8220067418005d816c)) (.fork (.leaf 0x1c194635151)
      (.leaf 0x74dd1894148fdb3c4ce0c3808dfb33388d3207c75c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fbcfeb) (.leaf 0x1e63)) (.leaf 0x1c106b90cd52540824)) (.fork (.leaf 0x6b24dc9)
      (.leaf 0x5c415e44020edc36c0a4c2908a312840a0627f09f2))) (.fork (.fork (.leaf 0x4adc833)
      (.leaf 0x49f0dce3730b762dd07f1)) (.fork (.leaf 0x1d3d58d560d) (.leaf
      (words [0xa2e2ca7c2540833, 0x8efc3bc8eac3a88e, 0x638f383cc4f103c1, 0x78301f9479b1e6a4,
      0x21f])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a0a66) (.leaf 0x199e6671998))
      (.leaf 0x175e58c8f2a37f8a7b)) (.fork (.leaf 0xec731bcc33) (.leaf 0x1fa17061bff))) (.fork
      (.fork (.leaf 0x127d08541c5) (.leaf 0x5780b47)) (.fork (.leaf 0x1e634aad297)
      (.leaf 0x14cd37087b7)))) (.fork (.fork (.fork (.fork (.leaf 0x5cc572d) (.leaf 0x8c9))
      (.leaf 0x7971e523c4cb882970930)) (.fork (.leaf 0x4f64fe1)
      (.leaf 0x74b12874148f1337ecccf32c481e))) (.fork (.fork (.leaf 0x4fa495f) (.leaf
      (words [0x6728fc9fe271c891, 0xccc53144b772c9ca, 0xaa50523bc8eee333, 0x87009af06b4197e4,
      0x7029c0]))) (.fork (.leaf 0x1d4b671d995) (.leaf 0x10493838dc92de8814)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf
      (words [0x607e81b205fc16a, 0x4829207c75b088c2, 0x56890823fc8c9224, 0xc2df8b3c2910a3a2,
      0xdf036f8cbb3238c8, 0xfcfdb3caceae3838, 0x4625171457504940, 0x9668d9984a95261,
      0x20c37e51c]))) (.leaf 0x14c44e60dbc324090b)) (.fork (.leaf 0x14a92d24b3f)
      (.leaf 0x8325d4b4a310323810cb02e1081e))) (.fork (.fork (.leaf 0xa7b091c17f)
      (.leaf 0x117845b8f383cb8f103c18efc3bc8eac3a94b1a27b88c2)) (.fork (.leaf 0x175b4aa5253)
      (.leaf 0x83320c67065c087008e0f37ecdd3)))) (.fork (.fork (.fork (.fork (.leaf 0x4a7529b)
      (.leaf 0xdc7)) (.leaf 0x1e6474e0e03)) (.fork (.leaf 0x19993c34ee5)
      (.leaf 0x1aca6b214e9532d3bf3bc0dc4))) (.fork (.fork (.leaf 0xb8b24cc893)
      (.leaf 0x61f187a61e1874)) (.fork (.leaf 0x1ac761bd851) (.leaf 0x24cc9292014753))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35acd69) (.leaf
      (words [0xee271c8fb20787be, 0x4ba72e3cb3227ec9, 0x33ccbf32dccb1312, 0x340f8fda3c20ea43,
      0xe716fdd18c45c505, 0x8321]))) (.leaf 0x19c66268f3a2ecc832)) (.fork (.leaf 0x6b84cd3)
      (.leaf 0x79add3d747d89061b1865))) (.fork (.fork (.leaf 0x9131f9c751)
      (.leaf 0x66e10133238a36)) (.fork (.leaf 0x187953d54b9) (.leaf 0xb842e089272244887)))) (.fork
      (.fork (.fork (.leaf 0x6fddbf1) (.leaf 0x79c9e6840fccb62e28a5e)) (.fork (.leaf 0x150345f5119)
      (.leaf
      (words [0x31241481c2068815, 0xb822de0b702cf0a, 0x85105237d0dbe2e1, 0xa665188662097415,
      0x7981e5])))) (.fork (.fork (.leaf 0xcc929c49c7) (.leaf 0x7529d4675111874584cb02e10833))
      (.fork (.leaf 0x1e61702dbf5)
      (.leaf 0x830de7174f5bed6bc12bf4a7cf3b3bf0df02e14b7a209082207ec1c906cc16a))))))

/-- A part of `db8_116`. -/
def db8_116_192 : Bank ℕ :=
  .fork db8_116_190 db8_116_191

/-- A part of `db8_116`. -/
def db8_116_193 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7041bf) (.leaf
      (words [0xf706ec19505dc16b, 0x8256095022e08b01, 0x8a890424088cf230, 0xb2ec4b1b2bfca872,
      0xdb0334ccce3330cb, 0xc98704a9513440e8, 0x79c5ac661]))) (.leaf 0x9f827b89c626f075b)) (.fork
      (.leaf 0x5784a2b) (.leaf 0x79a975f58d503a3cc4f1332ecb8f))) (.fork (.fork (.leaf 0x1243)
      (.leaf 0x30d0c2a2bd09c8)) (.fork (.leaf 0x1ad145c5149) (.leaf
      (words [0x1e20708121f307c2, 0xc9ff23d88d220c88, 0xab8e0c3808b32293, 0x948e902e3fb0fdb3,
      0xad16b2585d53112a, 0x1d357015]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c4cf0f)
      (.leaf 0x83110522e3cb7a208881f)) (.leaf 0x6fc1ac440e0cb524c0804)) (.fork
      (.leaf 0x188737ecdb5) (.leaf 0xfd52dd88c2))) (.fork (.fork (.leaf 0x45f481f)
      (.leaf 0x2de8b70)) (.fork (.leaf 0x1ac158455fd)
      (.leaf 0x20cf8331c106b55ac9464514b41250353bf0ef53830cce3330b7a293c832))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x284ca11) (.leaf
      (words [0x94062818805f816a, 0x1f706dc1b006701, 0x93023e08f0210081, 0x324ca3723fc8240,
      0xf3b3cacefc3a88df, 0x7041aed668c]))) (.leaf 0x5c795f236f8a3b)) (.fork (.leaf 0x1bfb2e4cb75)
      (.leaf 0x4fa13de414104640f10323f7cfd82cc8a06))) (.fork (.fork (.leaf 0x114108141bf)
      (.leaf 0x15063ca8dfe3348955)) (.fork (.leaf 0x1c1d4afd281)
      (.leaf 0x20708121f307c207101ba0670192062016b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x583d60d) (.leaf 0x15e8)) (.leaf 0x1ade6b50eef2dc0a44)) (.fork (.leaf 0x11794134fcb)
      (.leaf 0x4a209fd))) (.fork (.fork (.leaf 0x126f243c8d3) (.leaf 0x1c094aa527c)) (.fork
      (.leaf 0x1be7663d985) (.leaf 0x79bcf31)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2050812204080e)
      (.leaf 0x19a34a451713ab8e0837f8df036b8d6b2308236088820107001be067417f))
      (.leaf 0xfe83f78e9435a08bb)) (.fork (.leaf 0x11032c9cb1d)
      (.leaf 0x79dd0323cc4e0f32c0b842578833))) (.fork (.fork (.leaf 0x8ff07dc175)
      (.leaf 0x662197e3330cc232e0cae3234c7c31c890c)) (.fork (.leaf 0x150b4ad5245)
      (.leaf 0x496112c3ab0ea227f08f123a87c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12464911242490123e) (.leaf 0x1e60)) (.leaf 0x1bee6f90dd1)) (.fork
      (.leaf 0x11933cecea5) (.leaf 0x5d5104e4130dfb))) (.fork (.fork (.leaf 0x20bf208c819)
      (.leaf 0x4fa93e84f993e4)) (.fork (.leaf 0x1e615d6d745) (.leaf 0x6fd0f133748cb1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x324cc8f) (.leaf 0x6b49173452103e3cecf0833089f5))
      (.leaf 0x663986240b8f022e047fa)) (.fork (.leaf 0x18953374c83)
      (.leaf 0x20c274d1adc4f5104e37d881f))) (.fork (.fork (.leaf 0x1c190944215)
      (.leaf 0x6690ee528d890a)) (.fork (.leaf 0x20c34f7d3d5)
      (.leaf 0x7961d377041bf5414903e40d4dfb3330cba)))) (.fork (.fork (.fork (.leaf 0x6b05abf)
      (.leaf 0x1aee6b9101b2db0a40)) (.fork (.leaf 0x13b7457d111)
      (.leaf 0x1ac952b13c34e80b8f2d4ca45))) (.fork (.fork (.leaf 0x1e67253c931)
      (.leaf 0x7e2ca71299c9bd)) (.fork (.leaf 0x20cd6bcdadd) (.leaf 0x40f0f1337c0cba2e1481f))))))

/-- A part of `db8_116`. -/
def db8_116_194 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8bc22b)
      (.leaf 0x4a4515d37c0b7e201c7cc1f0822408881c9067819c065018a062016b))
      (.leaf 0x129645a8cba2e38805)) (.fork (.leaf 0x1c192a14a49)
      (.leaf 0x126e4508dbe324882620708121f307c21ee07ae))) (.fork (.fork (.leaf 0x19a1)
      (.leaf 0x12884570cac2e00830209881c20487fb1f307c21ee07ae)) (.fork (.leaf 0x1e5d45e5165) (.leaf
      (words [0xd2224488720a0814, 0xccc52cf0a1025408, 0xf6ceae3ab0e0c332, 0x411903c40c8fec3,
      0x3e84ad529a496d05, 0x833575553e9]))))) (.fork (.fork (.fork (.fork (.leaf 0x414d04f)
      (.leaf 0xb77)) (.leaf 0x3c38f04357c784)) (.fork (.leaf 0x74d4df9)
      (.leaf 0xb8c2e08b782db8b462cf0b3208181fc06d81ac0624170))) (.fork (.fork (.leaf 0x162520547c5)
      (.leaf 0x61c986836d0db228c0904)) (.fork (.leaf 0x18995db5715)
      (.leaf 0x79d1e6e6671870461115c3bfcea53724cb12de8a4f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d4cb4f) (.leaf 0x1be866118583be0df02de8a4a24788b9)) (.leaf 0x3230c8230c8af3))
      (.fork (.leaf 0x11853354c49) (.leaf 0x1af26bb92be4648dd320c875a))) (.fork (.fork
      (.leaf 0x1737087c1ed) (.leaf 0x6608c91)) (.fork (.leaf 0x160f4edd37b)
      (.leaf 0x52e938e3fb0fe22e30b822de0a3b283890f)))) (.fork (.fork (.fork (.leaf 0x617d859)
      (.leaf 0x20b08221e3c75a)) (.fork (.leaf 0x1ab1409501b) (.leaf 0x12a04a78dfb3310cc22050812)))
      (.fork (.fork (.leaf 0x1643257c8f1) (.leaf 0x12a94124fd1)) (.fork (.leaf 0x1bfd6b45ab3)
      (.leaf 0x4a1ccb632ac9fb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24148ff)
      (.leaf 0x4984eae3ab08cf08f823407dc1ca07201a70628180)) (.leaf 0x15044f60953)) (.fork
      (.leaf 0x17232dacb4d) (.leaf 0x1ae4461d14b))) (.fork (.fork (.leaf 0x864199)
      (.leaf 0x13e84f79050411903c40c8fdf3f60fce2cc8a06)) (.fork (.leaf 0x188d4ac5261)
      (.leaf 0x4e6138e3f88b8c2e08b782d18b2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13b84ed93b44ec93b0) (.leaf 0x1e6d)) (.leaf 0xcc832f8c352bc89c6)) (.fork
      (.leaf 0x7024efd) (.leaf 0x1053411ccc2))) (.fork (.fork (.leaf 0x3abc8d1)
      (.leaf 0x7e89fa07e79f9c)) (.fork (.leaf 0x1c196255859)
      (.leaf 0x1c056b45042221c8142048751))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4deb)
      (.leaf 0x10533cc4ea520a4815)) (.leaf 0xef83bb8e9430d4782)) (.fork (.leaf 0x1e713374cb5)
      (.leaf 0x6fb1ac040d0cae))) (.fork (.fork (.leaf 0x2d4c7cd)
      (.leaf 0x45e0f383cb8f103c18efc3bc8eac3a94b1a27b88c2)) (.fork (.leaf 0x1c0b54054d9)
      (.leaf 0x7975052412503c40d4f3032e8814)))) (.fork (.fork (.fork (.leaf 0x7505d3d)
      (.leaf 0x41210343f90fd0)) (.fork (.leaf 0x172b454d12d) (.leaf 0x6184db2))) (.fork (.fork
      (.leaf 0x44b49f5) (.leaf 0x8309d4a5d893b846391874584f2a3c20cb02ec4b8427249bd257895520cc7ce))
      (.fork (.leaf 0x20c37055c09) (.leaf
      (words [0xb206a0194062416b, 0x821a08601f807181, 0x5488141d6c23808d, 0xe2ddcb6c28dc9542,
      0x29a45c4df036f8c8, 0x1c0f7001aee668d])))))))

/-- A part of `db8_116`. -/
def db8_116_195 : Bank ℕ :=
  .fork db8_116_193 db8_116_194

/-- A part of `db8_116`. -/
def db8_116_196 : Bank ℕ :=
  .fork db8_116_192 db8_116_195

/-- A part of `db8_116`. -/
def db8_116_197 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1a2067819c) (.leaf
      (words [0xfc06cc198062416b, 0x821a086020f08141, 0xd70254093024208b, 0x4224482f20688141,
      0x95a2550952243c8c, 0xecb3c2928a4828dc, 0x3a94e0237c0dbe32, 0x5e443904940fcfd0,
      0x129f496118645c51, 0x6498554af12b24aa, 0x7e65d3e703d9a66]))) (.leaf 0x20cd79d5e63)) (.fork
      (.leaf 0x13d329cca05) (.leaf 0x4ac8fd13808828))) (.fork (.fork (.leaf 0x87da1f4)
      (.leaf 0x1e747981bf4667174453b1294)) (.fork (.leaf 0x19c1463513d)
      (.leaf 0x7e65e5670399a65d3918445c10523808dfb3338cc2243090223e08ee20a481f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3becef9) (.leaf 0x1c053bc8c922deca4f))
      (.leaf 0x661197a4040c8f24207dc)) (.fork (.leaf 0x15f93714d9d) (.leaf 0xda735acd61))) (.fork
      (.fork (.leaf 0x44747c5) (.leaf 0x1e6f3838e0c)) (.fork (.leaf 0x188f58c55e9) (.leaf
      (words [0x4723248b9221c7cc, 0x9f226fc95425489, 0xdd0b7029149fa27e, 0x12e28b882e10b762,
      0xeff3800dfb3338cb, 0xa904940d4fd63c4c, 0x61712a5464518445, 0xdd6b45ac86b19870,
      0x20c36b95a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27f49fb)
      (.leaf 0x668d8793cecef5293ca37093024208e0236081820407e41ad067c17e)) (.leaf 0x52c14a63fb0a0f))
      (.fork (.leaf 0x1abd2e04b6d) (.leaf 0x9f827b89c626f081c20487b81eb875b))) (.fork (.fork
      (.leaf 0x101d08341b3) (.leaf 0x13823b48da631e88fb)) (.fork (.leaf 0x1bf74a55281)
      (.leaf 0xdb836b8d683578b782d18b3c2cc8aff)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15165451512544150e) (.leaf 0x7ce)) (.leaf 0x17565d30ed32d388f6)) (.fork
      (.leaf 0x831cf35) (.leaf 0x1e6b6ba588f6198ef43bc8dc936c8b7b28b8955))) (.fork (.fork
      (.leaf 0x48f48d1) (.leaf 0x49f0fd63f50c5323388cc)) (.fork (.leaf 0x21f7625d88d)
      (.leaf 0x187261a0db228c0904)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f2c7c9)
      (.leaf
      (words [0xb3067818805f8175, 0x20107f41c006f81, 0x9402360888218084, 0x120bc822205075b0,
      0x95224108cf230889, 0xf0a4428c49582550, 0x32ecc8c2e38b7e2c, 0xa23a80e0237c0dbe,
      0x503f3f58fcc3bf0e, 0xa7d2914991171412, 0xd668d87261698504, 0xf9479c5d3d703dae, 0x8321])))
      (.leaf 0x7ba1ec0751)) (.fork (.leaf 0x3bccb71)
      (.leaf 0x79c5ab345850323810cb02e10a4a201c7f3))) (.fork (.fork (.leaf 0x81108d416d)
      (.leaf 0x199061910303c10b8c2e14b782db8b502d18b3c2cc87fc)) (.fork (.leaf 0x14b1496d245)
      (.leaf 0x105340fcf133808db53308c9328c0905)))) (.fork (.fork (.fork (.fork (.leaf 0x45fd179)
      (.leaf 0xc89)) (.leaf 0x666198e36eca3424207dc)) (.fork (.leaf 0x11513be4e9f)
      (.leaf 0x16043bf0dd031fca4e))) (.fork (.fork (.leaf 0x1c1720cc7f3) (.leaf 0x49e127649d1272))
      (.fork (.leaf 0x1c135d8d731) (.leaf 0x40fcf303a90dfb3724cc2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31f8c7c31e8c78) (.leaf 0x79d503e3cecf133814cc532e8829))
      (.leaf 0x19786130b6f)) (.fork (.leaf 0x6174c87) (.leaf 0x14e028387b6))) (.fork (.fork
      (.leaf 0x1ad908f420b) (.leaf 0x1d46383ca86256882e)) (.fork (.leaf 0x1d334f4d3b5)
      (.leaf 0x74b0ccf32ec813)))) (.fork (.fork (.fork (.leaf 0x66a59a3)
      (.leaf 0x176a5d80ffd31e8b4e)) (.fork (.leaf 0x12894575103) (.leaf 0x7020df1374ccc52de0a4c)))
      (.fork (.fork (.leaf 0x1bf124c491d) (.leaf 0x27f89f4)) (.fork (.leaf 0x1f976b95acd)
      (.leaf 0x1aed4120f1337c0afe))))))

/-- A part of `db8_116`. -/
def db8_116_198 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x84420f) (.leaf
      (words [0xb2065018905d816c, 0x475b08d820507001, 0x33c8c2224482f204, 0xc2e38b7e2cf09042,
      0xea537f8df032ecc8, 0xc515d412503f3f88, 0x4a9529f4a4526445, 0x8b61c97305ca9398,
      0xdac466c19a366499, 0x20c37e51e71703]))) (.leaf 0x12744520dc42db07e9)) (.fork
      (.leaf 0x19ad29c4a35) (.leaf 0x1e7079ad03a32ecb8f))) (.fork (.fork (.leaf 0x1743)
      (.leaf 0x9f827b89c626f0830209881c20487b81eb875b)) (.fork (.leaf 0x1d41461d15f)
      (.leaf 0x20c474ddac93f68efc3bd4b8428c481f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40f903c40e9038) (.leaf 0x2de8829)) (.leaf 0x8a021e068c17e05d016a)) (.fork
      (.leaf 0x1c0137c4dd3) (.leaf 0x666186c40e0f0c2e2cb822de0b6e2d18b3c2cc8804))) (.fork (.fork
      (.leaf 0x13e120a47b1) (.leaf 0x115d32d8b8a20147fb)) (.fork (.leaf 0x1fa35905623)
      (.leaf 0x3bf8dfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cccb2f)
      (.leaf 0x6fddadf414ceff37c4cae207881c)) (.leaf 0x20407e818b)) (.fork (.leaf 0x4144ccf)
      (.leaf 0x46491883f409f4))) (.fork (.fork (.leaf 0x150109041dd) (.leaf 0x66d8f2a2ea4822))
      (.fork (.leaf 0x1f9d4ae529b) (.leaf 0x66c99a8662cfec3f88ef23218b7b2cc8a4f)))) (.fork (.fork
      (.fork (.leaf 0x175a5d617565d51752) (.leaf 0x8339fa23cdc95e)) (.fork (.leaf 0x5454fef)
      (.leaf 0x128c41250323ce8f123ab8e0437ecccf3314814))) (.fork (.fork (.leaf 0x543c959)
      (.leaf 0x6b40ef23bc0eee3724ccf)) (.fork (.leaf 0x1e75671d99d) (.leaf 0xb47)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b48eb) (.leaf
      (words [0xf207c255081c17f, 0x4dbe324cc7c28e89, 0xa9529f4961252464, 0x9707173054512bc4,
      0x833e0cc79d1d4]))) (.leaf 0x14e84ef0f0c32d0931)) (.fork (.leaf 0x579cb49)
      (.leaf 0x661585f374cc8e3230b7b))) (.fork (.fork (.leaf 0xb8b08ac18b)
      (.leaf 0x1d307498f383cb8f103c24efc3bc8eac3a88b7e2948926)) (.fork (.leaf 0x185149d5261)
      (.leaf 0x197f6154a31)))) (.fork (.fork (.fork (.fork (.leaf 0x4afd2b9) (.leaf 0xe09))
      (.leaf 0x24008d81a7)) (.fork (.leaf 0x1ae93cc4ef5)
      (.leaf 0x74adabf668997f619915341210353bd4df03740cc52938952243c815))) (.fork (.fork
      (.leaf 0x324490d) (.leaf 0x6bc9af06bb9aec)) (.fork (.leaf 0x1ae9623d853) (.leaf
      (words [0x4e29149fe27d48c8, 0x8b822df8b7b2948a, 0xc08ef43a90ea232a, 0xc40c90313f88fd13,
      0x1684551049411903, 0xfd190462517c45cd, 0x6b4550e4a])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36fcdbb) (.leaf
      (words [0x2e20708151f307be, 0x8a4a27d49c725788, 0xe04b6c2da8b3c2cc, 0xa3310cb13224ba72,
      0x3e3f44dce3730db, 0x4117d45c515d414d, 0x57a538e4a9519246, 0xa8669985261315f0,
      0x5c056b95ad16af19, 0x1e71706]))) (.leaf 0xa4a29009c9222075c)) (.fork (.leaf 0x705ccdf)
      (.leaf 0x20c274d1add4138df624c481f1d68751))) (.fork (.fork (.leaf 0xa371f7c75d)
      (.leaf 0x45e8df63328b9e20c082620648121f307c21ee07ae)) (.fork (.leaf 0x1acd53cd4cd)
      (.leaf 0x8315e5d48e904940f10353cc4f103c18efc3ab0e0428088d22308828)))) (.fork (.fork (.fork
      (.leaf 0x1c1e7071c1a7061c16) (.leaf 0x833a0c4413ccce)) (.fork (.leaf 0x162145c5121) (.leaf
      (words [0x6a28e8a31243c8f4, 0x8c932e10b822db0b, 0x14d0353bd4e0c36f, 0x261317545d297304,
      0x6b25ac1617585])))) (.fork (.fork (.leaf 0x3bf4a4f) (.leaf 0x5d816343cb0e00)) (.fork
      (.leaf 0x1e777075bf5) (.leaf
      (words [0xac068c17f05b016a, 0x81fb07001be06cc1, 0x90823808d021f081, 0x8206875b09542490,
      0xea037c0cbb28dc9f, 0x995144af113440fc, 0x74f5c1c665199257])))))))

/-- A part of `db8_116`. -/
def db8_116_199 : Bank ℕ :=
  .fork db8_116_197 db8_116_198

/-- A part of `db8_116`. -/
def db8_116_200 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7741db) (.leaf 0x3ab8eac35f4d5f314cc29))
      (.leaf 0x48f11102cd07ab)) (.fork (.leaf 0x5c5ca37) (.leaf 0x1e6a40e8f1332ecb8f))) (.fork
      (.fork (.leaf 0x1393) (.leaf 0x4148dfa333881e)) (.fork (.leaf 0x1ae9461d14b) (.leaf
      (words [0x22207c8142048785, 0xcb6a2928a4822408, 0xcb8f033bf8efc374, 0x87e55c006ff9bf03,
      0x1f9]))))) (.fork (.fork (.fork (.fork (.leaf 0x3f3cfcb) (.leaf 0xb7f))
      (.leaf 0x6fe9ace4108cc524e880e)) (.fork (.leaf 0x6674dbf) (.leaf 0x12be4af12b8))) (.fork
      (.fork (.leaf 0x49ec7f3) (.leaf 0x1d393810e02)) (.fork (.leaf 0x1beb5845605)
      (.leaf 0x10343ce8ef53810dc832ecb84))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x290ca3f)
      (.leaf 0x7981e563c48f10)) (.leaf 0x174058510383c30a5d)) (.fork (.leaf 0x1f9d2ec4b93)
      (.leaf 0x114c4529148))) (.fork (.fork (.leaf 0x123b074c1c9) (.leaf 0x585903a3c38a5d)) (.fork
      (.leaf 0x1d414acd28b) (.leaf 0x199945c51424500a3627b8909)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1642590163e58f163a) (.leaf 0x7e25ad937d4928244c9002310818))
      (.leaf 0x74c9d283c0cb802950928)) (.fork (.leaf 0x128d40d4fdb) (.leaf 0xa2f))) (.fork (.fork
      (.leaf 0x4e148f9) (.leaf 0xeae3a90826)) (.fork (.leaf 0x1c0366b598b)
      (.leaf 0xdfb372495c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x209c823)
      (.leaf 0x12914978fd437c022e08b020107141a9)) (.leaf 0x529937a31c88ed)) (.fork
      (.leaf 0x12b92ec4b25) (.leaf 0x116140c8eaf3810cb02e1075d))) (.fork (.fork
      (.leaf 0x9c90654181) (.leaf 0x17465cf0e0c3808df837b8dd03718dbc36c8da723e87ce)) (.fork
      (.leaf 0x171f49bd25b) (.leaf 0x12bc4648fd13cec832)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49dd273) (.leaf 0x11933f6c8d3)) (.leaf 0x7981d3437d481c)) (.fork
      (.leaf 0x12b53cc4eaf) (.leaf 0x44749f2))) (.fork (.fork (.leaf 0xa6924f4889)
      (.leaf 0x16245889620)) (.fork (.leaf 0x20cf5db5753) (.leaf
      (words [0x121fec7cc1f08753, 0x8c2221c82920708, 0xdd0b70254494724a, 0x63708cbe32d8cab2,
      0x423f58e0e3830df, 0x9129c4a451844575, 0x6fa1ae56b45abc66, 0x87dde547065bfc])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x330ccbf) (.leaf
      (words [0x762daca4525787ce, 0x8cb732c4c7f2e3cb, 0xbd0ef23ab0ea2374, 0xc413904c40f8efc3,
      0x171457912c448911, 0x95281493918945c9, 0x5d5173a5cc13844a, 0xd06b2d76c5da1762,
      0x5e716fd9bf56bbda, 0x7e8]))) (.leaf 0x19ae620904e2e7481a)) (.fork (.leaf 0x19ad3324c8d)
      (.leaf 0x20cd7045add2dc0a4a291091e))) (.fork (.fork (.leaf 0x1f9d0944233) (.leaf 0x8318f39))
      (.fork (.leaf 0x171552f54b3) (.leaf 0x1e5d7965052412503532e8b852de881f)))) (.fork (.fork
      (.fork (.leaf 0x1ae86b99ae46b89ae0) (.leaf 0x1d4874f903132b8b82)) (.fork
      (.leaf 0x14bf44f511b) (.leaf 0x185e6150c883218904))) (.fork (.fork (.leaf 0xb8b297c9bf)
      (.leaf 0x23e88f0)) (.fork (.leaf 0x1d3f7055beb) (.leaf 0x40fcf3137c0cbb))))))

/-- A part of `db8_116`. -/
def db8_116_201 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x92c247) (.leaf 0x36f8a3a08141e7))
      (.leaf 0x12a845f0df8333081b)) (.fork (.leaf 0xc292bf4af3) (.leaf 0x1aec6b29ac8370cb6a)))
      (.fork (.fork (.leaf 0x1d2f) (.leaf 0x14b84e30edc36c0c84257095224308ff23e08ee23408c6)) (.fork
      (.leaf 0x1f8b45ed171) (.leaf
      (words [0x4428e889120607c2, 0x4c932e74b8f29c0a, 0x808dfb36f8db2331, 0xa4a5125b3bd4e0c3,
      0xac95d555e64a9529, 0x74c1]))))) (.fork (.fork (.fork (.fork (.leaf 0x44dd135)
      (.leaf 0x7040c92)) (.leaf 0x116a4580d7527d08c8)) (.fork (.leaf 0x79b4e03)
      (.leaf 0x79a903e383ccba))) (.fork (.fork (.leaf 0x176520a47cf) (.leaf 0x19a2410880e)) (.fork
      (.leaf 0x19b75d7d719) (.leaf 0x74f0f093a94dfb3724b7a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e0cb7f) (.leaf 0x40fcdf03330cbb)) (.leaf 0x126a4980fd63aa8b25)) (.fork
      (.leaf 0x57ecc73) (.leaf 0x324cc89))) (.fork (.fork (.leaf 0x188108f41f7)
      (.leaf 0x4590d7327b88c2)) (.fork (.leaf 0x18674edd38f) (.leaf 0x6194a5528d89291fec753))))
      (.fork (.fork (.fork (.leaf 0x6215883) (.leaf 0x3cd8f2c3a5cc34)) (.fork (.leaf 0x7525035)
      (.leaf 0x12874124f3137ecccf2dd8b71))) (.fork (.fork (.leaf 0x185924748ff)
      (.leaf 0x12b94634af5)) (.fork (.leaf 0x1d396b95abf) (.leaf 0x1aca40f8f133bd4cbb2910a42))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24c8930) (.leaf
      (words [0xb706c018b05f816a, 0x821808141ca07201, 0xd6c24c0928237088, 0xf22448291f307c21,
      0x954254890823fc8c, 0xdcb6a2910a372560, 0x37c0cb6320cb8e2d, 0x3b3bf0ef53a88e00,
      0x12a54a451843f50f, 0x68d99d65f95144af, 0x174f5c1c703daed6, 0x20c879d1e7])))
      (.leaf 0x7ce1f1075d)) (.fork (.leaf 0x6134b6b) (.leaf 0x1aed2dac82e))) (.fork (.fork
      (.leaf 0xdbb080c19f) (.leaf 0x833a0c4414d03c40c8fec3f88fd83f38cce)) (.fork
      (.leaf 0x199f4a5d26f) (.leaf 0x15f05798b8c2e08b782d0cb3c2cc87c2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x52a54a7) (.leaf 0x94f)) (.leaf 0x117e45d0e9f27d08c8)) (.fork
      (.leaf 0x1d413cc4f09) (.leaf 0x6fb4dc932acb76))) (.fork (.fork (.leaf 0x103124a48bb)
      (.leaf 0x123a4438b32209881c20487cc1f087ab)) (.fork (.leaf 0x1d41623d867)
      (.leaf 0x6fdceff37ecdc9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3834e09)
      (.leaf 0x103e32e8c922e3c8ce)) (.leaf 0x13aa4e80fe0316c7ac)) (.fork (.leaf 0xfeb364cd6b)
      (.leaf 0x13c93c24df13314cb1))) (.fork (.fork (.leaf 0xe971e3c785) (.leaf 0x833e0c5207c78d))
      (.fork (.leaf 0x1e5353cd4e9) (.leaf
      (words [0x8720b88061fa4753, 0x8cb632d4cb12e288, 0xd4fdb3f58efa3ab, 0x84efd2b545811114,
      0xc116b19abc4f793d, 0x74f5]))))) (.fork (.fork (.fork (.leaf 0x7985e5d)
      (.leaf 0x20c474d9ade621962e4f5917e)) (.fork (.leaf 0x176f464d12f)
      (.leaf 0x1e5c79499996194f132e20a2a23fc751))) (.fork (.fork (.leaf 0x123d28249ff)
      (.leaf 0x6b1903a32eca5f222475d)) (.fork (.leaf 0x1fa17525d2b) (.leaf
      (words [0x8e062817705d016a, 0x1b706b01a306501, 0x86821007281c8070, 0xc092024208e022e0,
      0x1291233c24])))))))

/-- A part of `db8_116`. -/
def db8_116_202 : Bank ℕ :=
  .fork db8_116_200 db8_116_201

/-- A part of `db8_116`. -/
def db8_116_203 : Bank ℕ :=
  .fork db8_116_199 db8_116_202

/-- A part of `db8_116`. -/
def db8_116_204 : Bank ℕ :=
  .fork db8_116_196 db8_116_203

/-- A part of `db8_116`. -/
def db8_116_205 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x614181) (.leaf
      (words [0x9e064818805b416a, 0x23607ec1c906c81, 0xbc8291f3024608e, 0xe2e0095f25508912,
      0xe0537c0cbb2e50b8, 0x75142412503f3a94, 0x4a69291464517145, 0x5d53114be4afd2a5,
      0x99a4668d992662d8, 0x20c379c5d3d671]))) (.leaf 0x20c579b5e63)) (.fork (.leaf 0x139b28eca09)
      (.leaf 0x4a4128627e08cc))) (.fork (.fork (.leaf 0x830e0bf)
      (.leaf 0x19c466c199c662171c531126c)) (.fork (.leaf 0x1997459d13d) (.leaf 0x1049207c815))))
      (.fork (.fork (.fork (.fork (.leaf 0x3bd0ef23bc0eee) (.leaf 0x4124f3b372481f))
      (.leaf 0x61698504020c8524007d4)) (.fork (.leaf 0x139736ecd89) (.leaf 0xa85271c9bd))) (.fork
      (.fork (.leaf 0x10271fcc78f) (.leaf 0x7961d2b37c0814)) (.fork (.leaf 0x185f581d5e9)
      (.leaf 0x103f40d4f3b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27c49ef)
      (.leaf 0x44d0fd03f30ea0080c1c006f81b1)) (.leaf 0x125249209fd)) (.fork (.leaf 0x665cb8b)
      (.leaf 0x53e92a548f824107741c9))) (.fork (.fork (.leaf 0xf2d09241a9)
      (.leaf 0x12ae37f8cd22e98823)) (.fork (.leaf 0x1aed4add275)
      (.leaf 0x20708121f307c207101ba06701920620171)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53dd4f3) (.leaf 0x1713)) (.leaf 0x14fe53d0ebf2ce8a0e)) (.fork (.leaf 0x7e44f2d)
      (.leaf 0x102f249c7fb))) (.fork (.fork (.leaf 0x117925148c3)
      (.leaf 0x1c0a70210524140ccb207881c)) (.fork (.leaf 0x1f97623d87d)
      (.leaf 0x1ade6b710523338ccc207881c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1edc7b5) (.leaf 0x125f3f58c933218c84)) (.leaf 0x7681d006a019e0650175)) (.fork
      (.leaf 0xdc32dacafd) (.leaf 0x1e716fc516140c8e0432c0b842dd8a5f))) (.fork (.fork
      (.leaf 0x7df080c16d) (.leaf 0x5c717122e30b822de0b6e2d34b3c2cc87cc)) (.fork
      (.leaf 0x139949b523d) (.leaf 0x830903f3cecf133330cc2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45a5167) (.leaf 0xf0d32488c3)) (.leaf 0x187261a0db128c0904)) (.fork
      (.leaf 0x10073b6ce95) (.leaf 0x31f0a1128248f1))) (.fork (.fork (.leaf 0x1aef20bc7e9)
      (.leaf 0x45f917c45e9178)) (.fork (.leaf 0x1c015d2d72b) (.leaf
      (words [0x627f09f223a8822, 0x8a4c2908a362840a, 0x7d8cc531b8b4c2d0, 0x640f10323f88f3b3,
      0xe7161e5255412504, 0x7e51])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x314cc51) (.leaf
      (words [0xfe25488fe232081e, 0xccb13208b6a28d89, 0x6410353f44f3b3ab, 0x149f126449391934,
      0x85c5c714ba4a9529, 0xc19a86699870619d, 0x1fa36b]))) (.leaf 0x17165c30b51)) (.fork
      (.leaf 0x17513314c7f) (.leaf 0x12aa4a90eaf))) (.fork (.fork (.leaf 0x19c70954205)
      (.leaf 0x7968df9)) (.fork (.leaf 0x1c054f453a9)
      (.leaf 0x74d562458314a6414904940f10323fb0fe23c40ea237e8ccf2e148b8207c7c5)))) (.fork (.fork
      (.fork (.leaf 0x664d991) (.leaf 0x15145428fe92cf0a10)) (.fork (.leaf 0x830d053)
      (.leaf 0x49f5193257c833))) (.fork (.fork (.leaf 0x1ac524c4913) (.leaf 0xeab35fcc53)) (.fork
      (.leaf 0x1e716bb5ac5) (.leaf 0x414cf3b383cdfb))))))

/-- A part of `db8_116`. -/
def db8_116_206 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x81c203)
      (.leaf 0x1f94703dc006bb904940fce0237c0cbb2550952247489120bc8111fcc75b))
      (.leaf 0x126844f0db832307dd)) (.fork (.leaf 0x197d2904a37)
      (.leaf 0x1d486afd273458512d3f50dc235a8cb02e10b71))) (.fork (.fork (.leaf 0x161f)
      (.leaf 0x256093022e089021a08401ca07001a7)) (.fork (.leaf 0x1d2d45d5161) (.leaf
      (words [0x28243c8c2224481a, 0xcb6a293ca3a28c49, 0x808dfb324cb842dd, 0x40b8fda3bd4e0c3,
      0x17c458111a410903, 0x25abc666598b5d55, 0x7e81f957025c006b]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x407101a) (.leaf
      (words [0xc820a481e201c751, 0x9f027b890b24008, 0x928a4828ac9fe27f, 0x92e2cb712cf0a5d2,
      0xf1237f8dba36e0c8, 0xc51684520fd13cd8, 0x4f612b54a4518e45, 0x84619585a61415f0,
      0x99ba66a19a666658, 0x704]))) (.leaf 0x8a021e067417e05d016a)) (.fork (.leaf 0x1aed3824dc3)
      (.leaf 0x14b252a0fee2930a4228b8a0d27f09f2))) (.fork (.fork (.leaf 0x13bd20147ab)
      (.leaf 0xc8e3210c34)) (.fork (.leaf 0x1e7158f5615)
      (.leaf 0x82f9bea6b7999241490323f28f313c08ef5383cdfb32b4b71271c9bd20cc81f))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2bd0af2) (.leaf 0x6fd9bec3748a4e))
      (.leaf 0x176a58f8f363828a87)) (.fork (.leaf 0x40d4caf)
      (.leaf 0x1050411903c40c8fec3f88fd8094024606c4192062017e))) (.fork (.fork
      (.leaf 0x129f08dc1cb) (.leaf 0x6180b83)) (.fork (.leaf 0x1e754af5295)
      (.leaf 0x1fa37e59e57752187941490503cb8dfb333895c2548815)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17465d117425d0173e) (.leaf 0x9fe)) (.leaf 0x82f9f923cc4ba629e894e)) (.fork
      (.leaf 0x14f3410cfe9) (.leaf 0x4598f1237ecccf))) (.fork (.fork (.leaf 0x52fc909) (.leaf
      (words [0xc725608cc23208c6, 0xf37333cc332bd49, 0xbbd2b94aa5171411, 0x27e81f9c7e65c196,
      0x8321fa]))) (.fork (.leaf 0x1e5d66b5999) (.leaf 0x1fa349e11883ceceff33309f4207881c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23488d023388cc) (.leaf
      (words [0xcf230889120bc75b, 0xa4a28b090424088, 0x2ecc832e38b7e2cf, 0xf3f88efb3808df03,
      0x2644985171412503, 0xc987061698504a45, 0x79c5ac66b1187861, 0x1f94])))
      (.leaf 0x14d44ea0ef8373091f)) (.fork (.leaf 0x14cf2dc4b3d) (.leaf 0x625988c3210a2c))) (.fork
      (.fork (.leaf 0xb27071c18b) (.leaf 0x162e5890f383cb8f103c18efc3bc8ec73ab0ea22d208f0)) (.fork
      (.leaf 0x17694afd253) (.leaf 0x6b21ac13bd0dc832c0cae)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12b44ac92b04ab92ac) (.leaf 0xe0e)) (.leaf 0x1e747520e0b2570830)) (.fork
      (.leaf 0x1acb3c4cef5) (.leaf 0x6fb103e3c4cdd232eca4e))) (.fork (.fork (.leaf 0xbb3256c893)
      (.leaf 0x66a19a666919a2)) (.fork (.leaf 0x1ad361ed855) (.leaf
      (words [0x45256c955249c828, 0xcb8e2e14b7b297ca, 0xe0f313a88e0432e, 0x14aa12a245f103a4,
      0xe6c79a9c056fc1ac, 0x20c579c5])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36d0db236c0dae) (.leaf 0x1bf75db96364f792b3461905340f8f083a90ccf32c4b8f23c481e))
      (.leaf 0x86821006d819505e8170)) (.fork (.leaf 0x6ffccc3)
      (.leaf 0x662984c3724db03240c8928d890e))) (.fork (.fork (.leaf 0x93b203c751)
      (.leaf 0x1e6840e4cb62e28a5e)) (.fork (.leaf 0x1999539d4c5) (.leaf
      (words [0xc22220822206875c, 0xca7327fc9c723488, 0xa78e023338cba2de, 0x93f6cef43ab8eac3,
      0x17c45e1168459504, 0x5150e4afd2a54a5d, 0x6b2dac8667187054, 0x196ff9bf56b99add,
      0x79a9e5674ddc]))))) (.fork (.fork (.fork (.leaf 0x7025c05) (.leaf 0x7e71f924124cbe2e48a66))
      (.fork (.leaf 0x15f144fd11d) (.leaf 0x6b2503f3bf0ef5324cb842e08a31))) (.fork (.fork
      (.leaf 0x3724a43) (.leaf 0x7514f2a3c38f0c32b4c35)) (.fork (.leaf 0x1e6b7055bf5) (.leaf
      (words [0x92062417f05c416a, 0xc1c807001b006501, 0x868218084020607e, 0x8e023608b82240,
      0x256095024c090824, 0x19a345c4])))))))

/-- A part of `db8_116`. -/
def db8_116_207 : Bank ℕ :=
  .fork db8_116_205 db8_116_206

/-- A part of `db8_116`. -/
def db8_116_208 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7541cf) (.leaf
      (words [0x92062017e05d816b, 0xc1e607241be06c81, 0x8d822208381fa07d, 0x220bc81a204075c0,
      0xdb028b0a2a241090, 0x1103c40c8fe23cec, 0x4ac92ae45c504641, 0x19a4]))) (.leaf 0xeae3a90785))
      (.fork (.leaf 0x57eca45)
      (.leaf 0x1e7079a5d3e74e1167458503b3f58fd43f2cf3b32d0b8827d08f623b0826))) (.fork (.fork
      (.leaf 0x1293) (.leaf 0x36d0c8828c0904)) (.fork (.leaf 0x1add45f514b) (.leaf
      (words [0x1c20487ce1f30785, 0x90223d88cf20c88, 0x8189fc27d09f2241, 0xc2e10b6c2da8a312,
      0xcc83240c883218c7, 0x88ef53a88db036b8, 0x464505340c0fec3f, 0xb052a938c4a3128a,
      0x971e583951152e94, 0x14176e5d557395c9, 0xd619986561698556, 0xaf06b45ac96af19a,
      0x20be74f9d2a6bc9]))))) (.fork (.fork (.fork (.fork (.leaf 0x3cc4f2f) (.leaf 0xb8f2de8829))
      (.leaf 0x6fc9ac640e8cbb24c8806)) (.fork (.leaf 0x19853734db9) (.leaf 0x496124e3ab09fb)))
      (.fork (.fork (.leaf 0x494c7c9) (.leaf 0xdcc3708d68)) (.fork (.leaf 0x1ad3588d5fd)
      (.leaf 0x118645d10493cc0e052070815))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e8a3828d8a34) (.leaf 0x619526128b48ce)) (.leaf 0x17305810efc3740a4b)) (.fork
      (.leaf 0x1d472eccb81) (.leaf 0x9fa27c09c826f881c20487b81eb875b))) (.fork (.fork
      (.leaf 0x117108d41bd) (.leaf 0x5780a2f)) (.fork (.leaf 0x1d2d4a7d28b)
      (.leaf 0x12464468b3e)))) (.fork (.fork (.fork (.fork (.leaf 0x588d621) (.leaf 0x113f))
      (.leaf 0x1c0a7000ef92de8a4e)) (.fork (.leaf 0x4644fd1)
      (.leaf 0x7e898834a1d03c3cc4f133814df1257c81c))) (.fork (.fork (.leaf 0x12af253c8cd)
      (.leaf 0x83359c062552b94ad12b04aa529a3f5ce0f333ccca27208d3)) (.fork (.leaf 0x1bf5667598b)
      (.leaf 0x383ce0437ecdc9257c95c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x206c819) (.leaf
      (words [0xf0324c9ff243c822, 0xd2914644f2a37f8d, 0xca971254512bc4a7, 0x6664998b65f97305,
      0xe747525c1c703d9a, 0x8331]))) (.leaf 0x491123a3ab08cd)) (.fork (.leaf 0x118f2eccb1d)
      (.leaf 0x79ddd4b626cef4383cdc936c8b6b291495f))) (.fork (.fork (.leaf 0x93d08d4177)
      (.leaf 0x1c046b6104c332ccc232e0cae3240c8631f0c722510818)) (.fork (.leaf 0x16154a4524b)
      (.leaf 0x12a5499126228d89fb23f875c)))) (.fork (.fork (.fork (.fork (.leaf 0x498525f)
      (.leaf 0xc6f)) (.leaf 0x7951d2837b4a6824f0810)) (.fork (.leaf 0x128d3c24eaf)
      (.leaf 0x49850493f58fd43aa0815))) (.fork (.fork (.leaf 0xa3f244c887)
      (.leaf 0x540950053f14fa)) (.fork (.leaf 0x1f915d8d74b) (.leaf 0xf3037ecdc92548833))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x32c4caf) (.leaf 0x414903e32e881c))
      (.leaf 0x666186c40e0f0c2e3c804)) (.fork (.leaf 0x199532c4c93)
      (.leaf 0x6611880414104640f10324090ef82de095825388bb1d6c751))) (.fork (.fork
      (.leaf 0x1e5708dc22d) (.leaf 0x1d303c0cb7e2948926)) (.fork (.leaf 0x15f353154a7)
      (.leaf 0x1d356fd574c583105240f8f133bc8dfa36c8ccf32e8b85257081f)))) (.fork (.fork (.fork
      (.leaf 0x6b55ad1) (.leaf 0x1c1870390272dd0a48)) (.fork (.leaf 0x13dd461510d)
      (.leaf 0x6b259ad53114be4e80f122e3cb3f2914a3b))) (.fork (.fork (.leaf 0xb1b27bc9bd)
      (.leaf 0x20c483098913cace053220a30)) (.fork (.leaf 0x1d35702dbeb) (.leaf 0x3c4cdf0))))))

/-- A part of `db8_116`. -/
def db8_116_209 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90824008f823c) (.leaf
      (words [0x9e065018a062016b, 0x22f089022206c81, 0xdf88071f307c2095, 0x1462515d40fcdf02,
      0x129]))) (.leaf 0x129e45c8dee3308811)) (.fork (.leaf 0x1e6729eca5d)
      (.leaf 0x4638e0a33789c726fc833))) (.fork (.fork (.leaf 0x1aeb)
      (.leaf 0x3830e0237e0dee3740dc636f0db224c09262218750)) (.fork (.leaf 0x1e6d462516b) (.leaf
      (words [0x10243c90c20a081f, 0xcb6a2928a3a28c4a, 0xbd4dfb36f8c862e3, 0x45d5503e3f6cefc3,
      0xc096b79ac9666588, 0x7e65e6c74dd]))))) (.fork (.fork (.fork (.fork (.leaf 0x446d119)
      (.leaf 0x1acd)) (.leaf 0x103840b8d6b22e078c)) (.fork (.leaf 0x7524e0f)
      (.leaf 0x20cc83090493330cc2))) (.fork (.fork (.leaf 0x17371fec7c9)
      (.leaf 0x20cc7e819c02570833)) (.fork (.leaf 0x19995d15717) (.leaf 0x1d3c74e103f3cc4e05)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ddcb75) (.leaf 0x57e4dc83708d5f))
      (.leaf 0xdbe36d0aff)) (.fork (.leaf 0x129b32fcc51) (.leaf 0x65f98523720b6b))) (.fork (.fork
      (.leaf 0x185d08641fd) (.leaf 0x1bfa4108cc524e880e)) (.fork (.leaf 0x174f4f35385)
      (.leaf 0x5ce160c40c0f04)))) (.fork (.fork (.fork (.leaf 0x187261c186e61b186a)
      (.leaf 0x95e25508bb)) (.fork (.leaf 0x705d025) (.leaf 0x4a08fda37088cf))) (.fork (.fork
      (.leaf 0x1737249c8f5) (.leaf
      (words [0x1a2bcc9ee27188cc, 0xcdf835ccccc32e0b, 0x54110341490503f2, 0xa6bbd2b94aa527c4,
      0x7981e5]))) (.fork (.leaf 0x1d2b6b4dac1) (.leaf 0x20c575050353c4ce0f32c4b84)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90b) (.leaf
      (words [0x307dc1a305fc16d, 0x23808d822e08902, 0x57c89120bc814095, 0xf3f88f3b3808df02,
      0x7e519a3412503]))) (.leaf 0x7b81e406c81a8067817f)) (.fork (.leaf 0x17412e24b4d)
      (.leaf 0x7065c116170c89293ca31))) (.fork (.fork (.leaf 0xcdd0944193)
      (.leaf 0x1d4474e9050411903c40c4fec3f88fd83f38caa2df8a52)) (.fork (.leaf 0x198549f5269)
      (.leaf 0x176e5db1768)))) (.fork (.fork (.fork (.fork (.leaf 0x4f4d3d1) (.leaf 0xfe3))
      (.leaf 0xdfa37c0d61)) (.fork (.leaf 0x74acf07) (.leaf 0x3c0ce0c3808dd03718784))) (.fork
      (.fork (.leaf 0xff323ac8b9) (.leaf 0x82620708121f307c21ee07ae07181bc0678194062816d)) (.fork
      (.leaf 0x1d2b61ed867) (.leaf 0x1e5737ecdc92840887207c7fd))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37ecdf9) (.leaf 0x52c94a83fb8a12)) (.leaf 0x11564530fd031248c8)) (.fork
      (.leaf 0xeab35fcd61) (.leaf 0x74d5ac140c8f06374ccc5))) (.fork (.fork (.leaf 0x37c4813)
      (.leaf 0x7e71050412503c40c8fec3f88fd83f38cbe2e48a66)) (.fork (.leaf 0x1d3753ed4e3) (.leaf
      (words [0x7b29c495a224c814, 0xcef43810cc532c4b, 0x12503c40d4f313c4, 0xd6fd5add6b450524,
      0x20c579ade5]))))) (.fork (.fork (.fork (.leaf 0x752dd49)
      (.leaf 0x1ae66b49abe61495fa4e8914a)) (.fork (.leaf 0x175945f512d)
      (.leaf 0x1ad14a8129e3f5893b2308890))) (.fork (.fork (.leaf 0x115129249ef)
      (.leaf 0xfdb3f30fca)) (.fork (.leaf 0x21f57065c0f) (.leaf 0x7000cc52050233085416b))))))

/-- A part of `db8_116`. -/
def db8_116_210 : Bank ℕ :=
  .fork db8_116_208 db8_116_209

/-- A part of `db8_116`. -/
def db8_116_211 : Bank ℕ :=
  .fork db8_116_207 db8_116_210

/-- A part of `db8_116`. -/
def db8_116_212 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6dc1b1)
      (.leaf 0x666115d40fcfd03f28e9e3808df0324ca342428908081820406ec1b3))
      (.leaf 0x7101ba06701920620171)) (.fork (.leaf 0x14c728eca13)
      (.leaf 0x5d0116144b4f313814cb02e1095e))) (.fork (.fork (.leaf 0x114f)
      (.leaf 0x6c81a80678194062818005d816c)) (.fork (.leaf 0x1abf458514b) (.leaf
      (words [0xb236c0cc23230b4f, 0xcf133830e0236f0d, 0xa7925a49610483f6, 0x55d2d73c5ce92a94,
      0xad16b2599961e586, 0x1fa374b5]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c24f03)
      (.leaf 0x1ac9)) (.leaf 0x6fa9abe40c8cab)) (.fork (.leaf 0x185f374cdb5) (.leaf 0x1717)))
      (.fork (.fork (.leaf 0x45647fb) (.leaf 0x79bce0c)) (.fork (.leaf 0x1993583d5f3) (.leaf
      (words [0xf823b488820507c5, 0xc946243890c24088, 0x928a4428c0a10257, 0xe3330c8231d0b712,
      0xdd33738dc636e8cc, 0x3904f41250353838, 0x57ed5ec57a54b04e, 0x9266258796171604,
      0x1d327049bea66b59, 0x20c37e5])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2824a05)
      (.leaf 0x105240fceae37c0ccc32ecb8506c4195)) (.leaf 0x5c415e44020edc36c0a31)) (.fork
      (.leaf 0x1aed2ec4b6b) (.leaf 0x8282090822))) (.fork (.fork (.leaf 0x92c1b7)
      (.leaf 0x5378f0232a8929)) (.fork (.leaf 0x1c094aa5281)
      (.leaf 0xccc3308cae3240c8631f0c72085020a06c019905d016a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57cd5ed) (.leaf 0xb4f)) (.leaf 0x19ae6690ee528d890a)) (.fork (.leaf 0x11354024fcd)
      (.leaf 0x7b41ea8782))) (.fork (.fork (.leaf 0x125323dc8d3) (.leaf 0x66918784110810)) (.fork
      (.leaf 0x1ad366a597f) (.leaf 0xef437ecdc936c8a30)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1fa07e6) (.leaf
      (words [0x424088cf1f5475b, 0xea237c0cbb2e209, 0x98903a3ce0f2e3bf, 0x261c186f4a452644,
      0x1e5c6b1987]))) (.leaf 0x2838a042720889)) (.fork (.leaf 0x3f94b33)
      (.leaf 0x79a9e687079bf72de8a5f290094f201c753))) (.fork (.fork (.leaf 0x8bb06cc177)
      (.leaf 0xef83bb8e9432e0cae3240c8631f0c7230d4782)) (.fork (.leaf 0x14e94a45241)
      (.leaf 0x6b2503f3cc4efc3bd4db5324cb84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1192464118e463118a) (.leaf 0xf13)) (.leaf 0x1ac26ae0dc7)) (.fork (.leaf 0x45b4ea1)
      (.leaf 0x2d48b48))) (.fork (.fork (.leaf 0x1e5b207c807) (.leaf 0x4df137a4de1374)) (.fork
      (.leaf 0x1d3d5d85739) (.leaf
      (words [0x3227fc9f51e3875b, 0x8eae31f0c722cf0b, 0x6cfec3f6cef43bc, 0x453e9118443904d4,
      0x830dc056b4551])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c83)
      (.leaf 0x12584938eac3a88c7227f09f523247c2)) (.leaf 0x662985e3bf8b77)) (.fork
      (.leaf 0x187332ecc89) (.leaf 0x123a4438b321ed87b4))) (.fork (.fork (.leaf 0x1bf708b4219)
      (.leaf 0x53d0ebd2ce8a0e)) (.fork (.leaf 0x1e6b4f653bf) (.leaf 0x19a44148dfb36c8b8f2e1481e))))
      (.fork (.fork (.fork (.leaf 0x66f59b9) (.leaf 0x189a62410093220a30)) (.fork
      (.leaf 0x138544b5111) (.leaf 0x1ac93c24efe3bd4b8f2dc09ff))) (.fork (.fork
      (.leaf 0x1d2924f4929) (.leaf 0x1fa07959bfe5d394f64108815)) (.fork (.leaf 0x1fa36bbdacd)
      (.leaf 0x1f9658fd0483c4cdf02d38b48))))))

/-- A part of `db8_116`. -/
def db8_116_213 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x890222088021e) (.leaf
      (words [0x19065018a05dc16b, 0xc242090023808d82, 0xbc8141f307c21d6, 0xb2df8a48233c8912,
      0xfe23f6ce0237c0cb, 0x45282457504940fc, 0x7e51acb6b112a54a]))) (.leaf 0x12864568caa2df87fb))
      (.fork (.leaf 0x1ae529f4a41) (.leaf 0x79c1e6b32ecb8f))) (.fork (.fork (.leaf 0x1877)
      (.leaf 0x49111182cf0830209881c20487cc1f087b7)) (.fork (.leaf 0x1d494645161)
      (.leaf 0x4ac91863808828)))) (.fork (.fork (.fork (.fork (.leaf 0x4125043)
      (.leaf 0x186535a0b7a)) (.leaf 0xb8e2e10aff)) (.fork (.leaf 0x1c13380cdd3)
      (.leaf 0x66118584090ef82e30b822decb6e2d18b3c2cc87f0))) (.fork (.fork (.leaf 0x14f520447b7)
      (.leaf 0x831)) (.fork (.leaf 0x18555ca5715)
      (.leaf 0x6b01abd614984c462514940fcfd13bfcea537eccae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cfcb3d) (.leaf 0x6b0597e3fb0fe23bc8dc932ecb7b2cc8a4f)) (.leaf 0x90a24008ba224c752))
      (.fork (.leaf 0x113f323cc49) (.leaf 0x13a83f787aa))) (.fork (.fork (.leaf 0x160d08841e5)
      (.leaf 0x4ea0fde31747aa)) (.fork (.leaf 0x20c54ad52ab)
      (.leaf 0x7e89e596b050533cc4df132eccae2e14954)))) (.fork (.fork (.fork (.leaf 0x5dbd769)
      (.leaf 0x94824806cc1940628180)) (.fork (.leaf 0x186540c5009)
      (.leaf 0x61e52874124f3137ecccf20cc828))) (.fork (.fork (.leaf 0x160124748eb)
      (.leaf 0x7e752b94aa51924124fcb3cc4af527208d2)) (.fork (.leaf 0x20c366ed9b3)
      (.leaf 0x44fcfca323cc82)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f5)
      (.leaf
      (words [0xb206c019505fc16a, 0x222081820407e81, 0x90814090422e089, 0x728b090423fc8cf2,
      0xeae37c0db532eca3, 0x45264498503a3cac, 0x664987961c985d4a, 0x3d7025acb668d994,
      0x20c3798dd]))) (.leaf 0x14f24f18dea32f893d)) (.fork (.leaf 0x16192e3cb47)
      (.leaf 0x6ac50251f9c753))) (.fork (.fork (.leaf 0xc4706ec193)
      (.leaf 0x8331fa03cdcf103c18efc3bc8eac3a8895c)) (.fork (.leaf 0x18714a5d263)
      (.leaf 0x13824de0fe03ad0d882930a422840a0927f09f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x139a4e613964e51392) (.leaf 0x1f98)) (.leaf 0x90823806b418e061017a)) (.fork
      (.leaf 0x1bf13c34ef9) (.leaf 0x1aca6af8f0e3c30ef532eca42))) (.fork (.fork (.leaf 0x380c955)
      (.leaf 0x74d9d3474c9d30)) (.fork (.leaf 0x1bff61ed85d)
      (.leaf 0x20c570152b345f0e0425549472308828))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3748dd03738dcc) (.leaf 0xea3)) (.leaf 0x3730dc235a0c29)) (.fork
      (.leaf 0x1d47337ccad) (.leaf 0x74d1d2d3c4ccc5))) (.fork (.fork (.leaf 0xa69204475d)
      (.leaf 0x6b1903a3330cc232eccae3240c8631f0c7224c8806)) (.fork (.leaf 0x1be7537d4d5)
      (.leaf 0x1e5d414904940f10353328cba29cc814)))) (.fork (.fork (.fork
      (.leaf 0x1d3674d1d3274c1d2e) (.leaf 0x95024f0928245090023b08c4)) (.fork (.leaf 0x1641464d123)
      (.leaf 0x1767))) (.fork (.fork (.leaf 0x111128249f5)
      (.leaf 0x176f4621187458512d32c0cad2e109c825789552308828)) (.fork (.leaf 0x1f9d7065bfb) (.leaf
      (words [0x9c0650192063816a, 0x81c006f81b306b41, 0x890222086821807d, 0x41d6c24c092822c0,
      0xa2c2308891209081, 0x80e9e3808df032ec, 0x457504940fcfe23a, 0xa866999946649171,
      0x7e51d3d703d9])))))))

/-- A part of `db8_116`. -/
def db8_116_214 : Bank ℕ :=
  .fork db8_116_212 db8_116_213

/-- A part of `db8_116`. -/
def db8_116_215 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7c41ed)
      (.leaf 0x7001be64a44df02ddca48203c23808d821a08601bb05dc16b)) (.leaf 0x123e44487b9)) (.fork
      (.leaf 0x5cfca5d) (.leaf 0x44b48c7))) (.fork (.fork (.leaf 0x14af)
      (.leaf 0x20c082620708121f307c21ee07ae07181bc06781940628171)) (.fork (.leaf 0x1bf14595151)
      (.leaf 0x119146209f4)))) (.fork (.fork (.fork (.fork (.leaf 0x3f84fdf) (.leaf 0x104f))
      (.leaf 0x1c086b71050332c81c)) (.fork (.leaf 0x19c53834dbf)
      (.leaf 0x833a0c4413503c40c8fec3f88cce))) (.fork (.fork (.leaf 0x4a8c81f)
      (.leaf 0x174040e90383c4ca5d)) (.fork (.leaf 0x1d29588560d) (.leaf 0x6648cbb324cb8f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf 0xb482d10b42))
      (.leaf 0x174c588104437b0a69)) (.fork (.leaf 0xd7f314cc2b)
      (.leaf 0x125844b0c7c2d4081c20487c91ee07ae))) (.fork (.fork (.leaf 0x126507ec1c9)
      (.leaf 0x58f8f363828a85)) (.fork (.leaf 0x1e574a7d297) (.leaf 0x1bfd2ddc93b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5c55713) (.leaf 0xfcd)) (.leaf 0x74c9d283c24b802950928)) (.fork
      (.leaf 0x4af4fdb) (.leaf 0x3cc4f09381481e))) (.fork (.fork (.leaf 0x4e74915)
      (.leaf 0x8321f9f7e712b94aa4f373aaccc42bd49c725608cc)) (.fork (.leaf 0x1d2b66a5993)
      (.leaf 0x66c99a86690f36322095520b8824)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20c482f) (.leaf
      (words [0x94063c18a060016a, 0x1ad06a019f06641, 0x8101fc07dc1b206c, 0x6095021008382060,
      0xc8e23fc82f209025, 0x78e0e3830df036f8, 0x668cfd63cecef53a, 0x7041aed])))
      (.leaf 0x52b93823b48da631e88fb)) (.fork (.leaf 0x13ab2ddcb31)
      (.leaf 0x79dde5a795d88d4af52a84a892913cc4e0f32ec829))) (.fork (.fork (.leaf 0xa3f082c17f)
      (.leaf 0x1e5c74c0e0c3808dfb37b8dd03718dbc36c8a702510818)) (.fork (.leaf 0x17374a1d255)
      (.leaf 0x1852324cb6b)))) (.fork (.fork (.fork (.fork (.leaf 0x4a25287) (.leaf 0xefe))
      (.leaf 0x7999d3a37fca7a2538822)) (.fork (.leaf 0x16033becec9) (.leaf 0x197f40fcf133338b8f)))
      (.fork (.fork (.leaf 0xb4323ac891) (.leaf 0x5d197445d0173e)) (.fork (.leaf 0x19ad6205845)
      (.leaf 0x117c4124f313814ccc330881c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x333ccc9)
      (.leaf 0x1be86b059946154f0832c4b842de0b3c24a0905221c75d)) (.leaf 0x19b66228f2a2ea4822))
      (.fork (.leaf 0x6b24cb9) (.leaf 0x20c579add2c6200f3124c482e1d70751))) (.fork (.fork
      (.leaf 0x8891d74753) (.leaf 0x4f60fe3)) (.fork (.leaf 0x1763542d4b1) (.leaf
      (words [0x862e28b762dd081a, 0x8ccc32e8c923240c, 0xbf0eac3a88dc9333, 0x940f903c40d4f133,
      0xe5d7951c0f6b2d04, 0x79c5]))))) (.fork (.fork (.fork (.leaf 0x6bcdaef)
      (.leaf 0x1e7479a903932e0b8c)) (.fork (.leaf 0x14e14575117) (.leaf 0x5cf161040d0f08))) (.fork
      (.fork (.leaf 0xbb32a1c9bf) (.leaf 0x4a3116032c0b84)) (.fork (.leaf 0x1e536fedbf1)
      (.leaf 0x7051c127038b772244822))))))

/-- A part of `db8_116`. -/
def db8_116_216 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x95c251)
      (.leaf 0x6b790443bd4a44090824008501b3065417f05dc16a)) (.leaf 0x4ac11843800cd42ea0825)) (.fork
      (.leaf 0xcad2e04af5) (.leaf 0x1e716b71aca65f93bf40c8ef03bb8dd332c0b8f2db0b6a))) (.fork (.fork
      (.leaf 0x1f9b) (.leaf 0x171057910083b70db02930a4228e0a312840a0627f09f2)) (.fork
      (.leaf 0x1fa1464d173) (.leaf 0x19934960dbe36f0c7c28e89f5243c8c92070812)))) (.fork (.fork
      (.fork (.fork (.leaf 0x452d149) (.leaf 0x6b29291464cc92)) (.leaf 0x13bc4ec8d8928087aa))
      (.fork (.leaf 0x1f9d3824deb) (.leaf 0x831104940c8f3b3abce0e37ec9f2232481f))) (.fork (.fork
      (.leaf 0x187920447d5) (.leaf 0x3248c88)) (.fork (.leaf 0x1ae55d85725)
      (.leaf 0x6fd9ade49e1157412503f3cc4eff3a90dfb3748cc232c4b84))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e3cb8b) (.leaf 0xded)) (.leaf 0x139a4e40fe42cc47b0)) (.fork
      (.leaf 0x161b32ecc75) (.leaf 0x53514ca3fa07b4))) (.fork (.fork (.leaf 0x198b0864205)
      (.leaf 0x5850d9b23a87be)) (.fork (.leaf 0x19a54f25397)
      (.leaf 0x6b4504224288b920508121fec751)))) (.fork (.fork (.fork (.leaf 0x6265895)
      (.leaf 0x46311823f44c462c689ee)) (.fork (.leaf 0x79ad03d) (.leaf 0x12874124f3137ecccf)))
      (.fork (.fork (.leaf 0x189b257c905) (.leaf 0x1fa27e610484118cc4)) (.fork
      (.leaf 0x1d496bcdabf) (.leaf 0x1c0240fcf1337c0dd33338cb1)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x254c94f) (.leaf 0x414903f3ab8df03330cbb2e14237))
      (.leaf 0x2d38b442bf89bd)) (.fork (.leaf 0x6184b85) (.leaf 0x1852613024b083c1fb))) (.fork
      (.fork (.leaf 0xdfb090c1a3) (.leaf 0x4978dae32087d5)) (.fork (.leaf 0x19c74afd26f)
      (.leaf 0x12464911240)))) (.fork (.fork (.fork (.fork (.leaf 0x14d053394cc53294c8)
      (.leaf 0xa3b)) (.leaf 0x12a84a78ea927f08d0)) (.fork (.leaf 0x796cf0f)
      (.leaf 0x20c27e59e6c79a9741585d0353ca8952))) (.fork (.fork (.leaf 0x44648c9)
      (.leaf 0x49d11483710b6c209881c20487e71f307c21ee07ae)) (.fork (.leaf 0x1e5d620586d)
      (.leaf 0x197f3bd4dfb3724a4e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a94e9f)
      (.leaf 0x40f8cba)) (.leaf 0x14d65330fea319c7b6)) (.fork (.leaf 0x1027373cd6b)
      (.leaf 0x79594f34f24f133314cbb))) (.fork (.fork (.leaf 0xeef1f9c783) (.leaf 0x18963cd882e))
      (.fork (.leaf 0x1f99542d4f7) (.leaf 0x4124f3b20cc815)))) (.fork (.fork (.fork
      (.leaf 0x79b5e69) (.leaf 0x9582510930247090823d08cc)) (.fork (.leaf 0x186f459d135) (.leaf
      (words [0xf623d08f01d70750, 0x8afd2910a2c27f08, 0x240c742de8b492cc, 0x33bd4e0c37ecccc3,
      0x4b04a7d03e40ecf1, 0x6960657cd4c452f9, 0x66658845d5171d58, 0x6b259b066a19a6,
      0x1d3774d1c])))) (.fork (.fork (.leaf 0x126128b49fb) (.leaf 0x74e4e02)) (.fork
      (.leaf 0x20c97515d31) (.leaf
      (words [0xfb06c8199065016a, 0xc237086821808181, 0xdf8a4428dc9541d6, 0x36b8cbb3238b8e2,
      0x3f40c8efc3ab8df, 0x612a54a7d1714125, 0x703d9a666519924e, 0xcf7e65d3d74b5c1c, 0x20])))))))

/-- A part of `db8_116`. -/
def db8_116_217 : Bank ℕ :=
  .fork db8_116_215 db8_116_216

/-- A part of `db8_116`. -/
def db8_116_218 : Bank ℕ :=
  .fork db8_116_214 db8_116_217

/-- A part of `db8_116`. -/
def db8_116_219 : Bank ℕ :=
  .fork db8_116_211 db8_116_218

/-- A part of `db8_116`. -/
def db8_116_220 : Bank ℕ :=
  .fork db8_116_204 db8_116_219

/-- A part of `db8_116`. -/
def db8_116_221 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5ec177) (.leaf
      (words [0xc406fc192062016d, 0x482f08e023607ec1, 0xf88f3b3808df0224, 0x44a69171412503f3,
      0x7e519a]))) (.leaf 0x1fa379d5e57)) (.fork (.leaf 0x4deca09) (.leaf 0x1f387c4))) (.fork
      (.fork (.leaf 0x7e85f9d) (.leaf 0x151454014ec53614c452c1244)) (.fork (.leaf 0x197f452d141)
      (.leaf
      (words [0xf823c48b9201c751, 0x8a10243090a24088, 0xe10b6c2d20b46292, 0xe3bd4ccc3220c862,
      0x60d57e95f457c903, 0x99860617974b58a5, 0x6b25ac1669988461, 0x74b1bfa]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x3b4ced1) (.leaf 0x1e6f)) (.leaf 0x5cb97243ff8c7f23d87ca)) (.fork
      (.leaf 0x126936e4d7d) (.leaf 0x19886170efc3bc8b7a))) (.fork (.fork (.leaf 0x10131f7c78f)
      (.leaf 0x13d237d8cca)) (.fork (.leaf 0x185157e55e5)
      (.leaf 0x19a44649185414903c40d4fdb3814dfb3720cba2e149f5254094e20c881e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf
      (words [0xf706dc194062816d, 0x8222083820507e81, 0xbc7cc1d6c25408d, 0xb2e38b7e23488912,
      0x3f3ab8df03330cb, 0xa95144e612914645, 0x6b19992662d7305c, 0x833de7174f5c0f])))
      (.leaf 0x112c4488fce3a889f1)) (.fork (.leaf 0x660cb7b) (.leaf 0x90823806b018e061017a)))
      (.fork (.fork (.leaf 0xf0f08ac1a9) (.leaf 0x129a37a8cbe2e48811)) (.fork (.leaf 0x1add4aa5279)
      (.leaf 0x6fa1abc40c0ccc3308cb13240c8631f0c7224a07fc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14ee53b14ea53a14e6) (.leaf 0x1733)) (.leaf 0x13d64f30eb52cd0a08)) (.fork
      (.leaf 0x1e6f3cdcf13) (.leaf 0x65f98523bc8b7b))) (.fork (.fork (.leaf 0x115d24a48c5)
      (.leaf 0x1fa27e819a3625d8793cd082c)) (.fork (.leaf 0x1f956235879) (.leaf
      (words [0x3c2554828207c782, 0x4f043a88e0432b0b, 0x38d4b04460fec3cc, 0xd74ddc056fb56055,
      0x1d3]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eb47ab) (.leaf
      (words [0x95062818805f816a, 0x81c806cc1ad06981, 0x908240089022207e, 0x4254890420682550,
      0xc8e3220a2a27fc95, 0xc8fd637c0db532ec, 0x4a7d264411103f40, 0xcb621988461752a5,
      0x1e7174f5c1c703da]))) (.leaf 0x4ae118c3820cdc2ec0833)) (.fork (.leaf 0xd7f2c9caff)
      (.leaf 0x6b291614534b6c2da8a44))) (.fork (.fork (.leaf 0x7cf07cc171)
      (.leaf 0x57c15e62e30b822de0b6e2d0cb3c2cc87c2)) (.fork (.leaf 0x20cf464d17f)
      (.leaf 0x1ac93bf0ef52e10a31)))) (.fork (.fork (.fork (.fork (.leaf 0x116a45a11664591162)
      (.leaf 0x113c3248c8f)) (.leaf 0x17425ce0da723d87ca)) (.fork (.leaf 0xfd73aace97)
      (.leaf 0x20c5703d2a845f0df820a481c))) (.fork (.fork (.leaf 0x1ac7201c7e9)
      (.leaf 0x45591544549150)) (.fork (.leaf 0x1bf55d15731) (.leaf 0x171e57c8dbe))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x30d4c33) (.leaf 0x103e3f44f3b3c20eaf3814cba27fc8d3))
      (.leaf 0x5c717122d347cc)) (.fork (.leaf 0x173732acc79) (.leaf 0x188161e54bc52e8b3f2838a0c)))
      (.fork (.fork (.leaf 0x19bb092c205) (.leaf 0x1e5237b4a6624e880e)) (.fork
      (.leaf 0x1ae54f753a1) (.leaf 0x1997)))) (.fork (.fork (.fork (.leaf 0x662d985)
      (.leaf 0x13e84f78fdf2cc8a06)) (.fork (.leaf 0x7e8d047) (.leaf 0x46411863f409f2))) (.fork
      (.fork (.leaf 0x19c5257490f) (.leaf 0x233c890)) (.fork (.leaf 0x1e6b6b9dac9)
      (.leaf 0x105237c0ccf))))))

/-- A part of `db8_116`. -/
def db8_116_222 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x80c201) (.leaf
      (words [0x2e08901c907001b3, 0x88cf092c24208e02, 0xcb8eae3808954254, 0x24a0126c4960fdb3,
      0x2bc4ac92a84a5128, 0x703d]))) (.leaf 0x125e44c8dae32087d3)) (.fork (.leaf 0x187929a4a2d)
      (.leaf 0x7521aca65f927640d10323714dc232c0b84))) (.fork (.fork (.leaf 0x15f7)
      (.leaf 0x256093024208e021a084020607f019d)) (.fork (.leaf 0x1d2b45cd15f)
      (.leaf 0x6f9902e32c4929222475b)))) (.fork (.fork (.fork (.fork (.leaf 0x4021006)
      (.leaf 0x199961c58654a952643aa8ea828c0a2a23f88ce)) (.leaf 0x1c1e6bc8cdd2578832)) (.fork
      (.leaf 0x1add37ecdc7) (.leaf 0x14b05298fec2930a4228b8a0f27f09f2))) (.fork (.fork
      (.leaf 0x13851f347b1) (.leaf 0x6fa52883738cac2e00b76)) (.fork (.leaf 0x1e59588d619)
      (.leaf 0x20c07e51d3c3cc4f103c18efc3bc8eac3a88e042e2ca7c2554824))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29f0a7a) (.leaf 0x1d46383ce0237b8dc636c8a86256882e))
      (.leaf 0x176858f0f343820a85)) (.fork (.leaf 0xf0532b4c35)
      (.leaf 0x83220be413d04640f10323fb0fe23f60cc82e70a70))) (.fork (.fork (.leaf 0x1287087c1c5)
      (.leaf 0x197a4068eee2dc47e6)) (.fork (.leaf 0x1e6b4acd297)
      (.leaf 0x1d364a79172414cea237e8df8333ccbb)))) (.fork (.fork (.fork (.fork (.leaf 0x5ced737)
      (.leaf 0x12a9)) (.leaf 0x8311f983cac954)) (.fork (.leaf 0x14b94024feb)
      (.leaf 0x74d14fd4f4cf09333ccb1))) (.fork (.fork (.leaf 0x52ac8fb)
      (.leaf 0x20cd4aa4f37383c9c8234c833)) (.fork (.leaf 0x1e57669d99d) (.leaf 0x10493838dc9))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c3)
      (.leaf 0x830de637525abf3cecef5331424b08d822c088c21a086020607f0194))
      (.leaf 0x14ca4e78eee3708915)) (.fork (.leaf 0x52fcb3b) (.leaf 0x128c40c8e0432c0b84))) (.fork
      (.fork (.leaf 0xaff067c18b) (.leaf 0x12a84a78f383cb8f103c18efc3bc8ea927f08d0)) (.fork
      (.leaf 0x17594aa525b) (.leaf 0x198a6178efe3bc8b7a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a8529f) (.leaf 0x197d)) (.leaf 0x79c9d463824a86256882e)) (.fork
      (.leaf 0x1ac53c34eef) (.leaf 0x65fd03f3c4ccce))) (.fork (.fork (.leaf 0xb9f251c893)
      (.leaf 0x660197e65f197a)) (.fork (.leaf 0x1ad561e584d) (.leaf 0x1e692e2ca5f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3648d90)
      (.leaf 0x1bf758f162c586124e414d03e3f68f083a90ccf32c4b8f23c481e))
      (.leaf 0x86821006d819305e8170)) (.fork (.leaf 0x6fbccb7) (.leaf 0x79d1e6a40f903c32e0b8c)))
      (.fork (.fork (.leaf 0x9271fec751) (.leaf 0x70410272dd8a4a)) (.fork (.leaf 0x198b53654c5)
      (.leaf
      (words [0xc9221c822207c75b, 0x9f227189bf26f08, 0x7eccce3308b8a27e, 0x841490323f58eff3,
      0x870617119145b116, 0x59bf56fa9ad16b21, 0x20c47e65e6a79]))))) (.fork (.fork (.fork
      (.leaf 0x6ffdbfd) (.leaf 0x7e89f98410ccc4)) (.fork (.leaf 0x1515464d119)
      (.leaf 0x1ac96b0597e5cc172a3bd4b842deca2a))) (.fork (.fork (.leaf 0xcdd2a149c7)
      (.leaf 0x20cc7e80f2c3ca895c)) (.fork (.leaf 0x1e617025bf7) (.leaf
      (words [0x9c065019205d016a, 0x81c006f81b306981, 0x92023608b822c07d, 0x220908141d6c2520,
      0xfe23314cb628b08c, 0x4104940f10323fb0, 0x7e519a8669917141])))))))

/-- A part of `db8_116`. -/
def db8_116_223 : Bank ℕ :=
  .fork db8_116_221 db8_116_222

/-- A part of `db8_116`. -/
def db8_116_224 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x72c1c7)
      (.leaf 0x1bf06b1103832ec933222475b)) (.leaf 0x9fe27d075d)) (.fork (.leaf 0x57c4a3b)
      (.leaf 0x1d3d40f0cbb32a8a7b))) (.fork (.fork (.leaf 0x126b) (.leaf 0x3f68eae27f88d2)) (.fork
      (.leaf 0x1ad545cd14b) (.leaf
      (words [0x7e2d48a2a24987fb, 0x8f033320b842e08b, 0xce505340c8fec3f8, 0x882f9d3066b57555,
      0x20c]))))) (.fork (.fork (.fork (.fork (.leaf 0x3cbcf2b)
      (.leaf 0x6b2904640d0fe23c24ef2374ccc23248b7a)) (.leaf 0x6fd1ac840f0cb7)) (.fork
      (.leaf 0x197b370cdb9) (.leaf 0x664186440c0f042e30b852de0b6e2d18b3c2cc87fc))) (.fork (.fork
      (.leaf 0x4644833) (.leaf 0x831d050)) (.fork (.leaf 0x1ac958655fb)
      (.leaf 0x6b710493bf4dfb374cccc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c4a2b)
      (.leaf 0x105240fceae37c0ccc32ecb85)) (.leaf 0x172057d0a43)) (.fork (.leaf 0x1c112ea4b77)
      (.leaf 0x125444a0da431e0b4c20708121f2c7c21ee07ae))) (.fork (.fork (.leaf 0x1153085c1bd)
      (.leaf 0x44709f3)) (.fork (.leaf 0x1d1d4a45287) (.leaf 0x1e7479a903e40f0b8c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5865617) (.leaf 0x126844f0fd1)) (.leaf 0x1ad66b30ef3)) (.fork
      (.leaf 0x4604fcd) (.leaf 0x4a1d15d36fccb1324cc90))) (.fork (.fork (.leaf 0x128924a48cf)
      (.leaf 0x1aec57e92b04a2527c494cfd73bc8b2527e88cc)) (.fork (.leaf 0x1bf5667d983)
      (.leaf 0x3ce8dfb3724832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x204c811)
      (.leaf 0x105240fceae37c0ccc32ecb8506cc17f)) (.leaf 0x446110e3a888c5)) (.fork
      (.leaf 0x115d2e04b1d) (.leaf 0x79dde6a40c8e0432c0b842dec95e))) (.fork (.fork
      (.leaf 0x91f085c177) (.leaf 0x1be86af10303330cc232e0cb13240c8631f0c7224a07fc)) (.fork
      (.leaf 0x15f349bd251) (.leaf 0x1994664928749a4f083c18ee73ab8eac3234c35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x493d24d) (.leaf 0xccb)) (.leaf 0x7949d2637aca6624e880e)) (.fork
      (.leaf 0x12793bd4eaf) (.leaf 0x1d2c662997f412503f))) (.fork (.fork (.leaf 0x9bd2244887)
      (.leaf 0x53414ce53314ca)) (.fork (.leaf 0x1e6b5d8d747)
      (.leaf 0x8315e5840fcf3b3c10f0237ecccc3308cb132b8b82))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32bccab) (.leaf 0x103e3cece05)) (.leaf 0x663986240b8f022e147fa)) (.fork
      (.leaf 0x662cc91) (.leaf 0x1c046b69ad8413904c3338ccc2068818))) (.fork (.fork
      (.leaf 0x1d3d0924221) (.leaf 0x6b30ef3)) (.fork (.leaf 0x20c34f7d3d7)
      (.leaf 0x7989052412503537ec815)))) (.fork (.fork (.fork (.leaf 0x6b2dac7)
      (.leaf 0x1af26ba101d2dc0a44)) (.fork (.leaf 0x13cb45cd10f) (.leaf 0x662997e6178efe3bc8c92)))
      (.fork (.fork (.leaf 0x1f8b251c93d) (.leaf 0xfda27f48d2)) (.fork (.leaf 0x1d296ff5be9)
      (.leaf 0x40f0f1337c0cba))))))

/-- A part of `db8_116`. -/
def db8_116_225 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8dc233) (.leaf
      (words [0x1b06c81a8063c16b, 0xc8141d6c23808d82, 0x4108cf230889120b, 0xe2df8b3c293ca372,
      0xe0237f8df032ecb8, 0x2503f3f88fdb3ab8, 0x4a7d26445c510e41, 0xc6668d98b54512bf,
      0x1f9479c5c0f6bb5a]))) (.leaf 0x4a6916e37a8cbe2e4880f)) (.fork (.leaf 0x1d3d29f4a55)
      (.leaf 0x49a113c36e0c8c))) (.fork (.fork (.leaf 0x1ac3)
      (.leaf 0x4ac9186380882520708121f307c21ee07ae)) (.fork (.leaf 0x1e6345fd16b)
      (.leaf 0x31f0a11)))) (.fork (.fork (.fork (.fork (.leaf 0x444510d) (.leaf 0x1983))
      (.leaf 0xf123c20d61)) (.fork (.leaf 0x74e4e05) (.leaf 0x491cb3c284c8c9))) (.fork (.fork
      (.leaf 0x163d20b47bf) (.leaf 0x67019b63230a34)) (.fork (.leaf 0x19895cc571f)
      (.leaf 0x1d2c412503f3cec833))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2dc4b6b)
      (.leaf 0xfec3f88fd13a90b3c27d495f25548c8)) (.leaf 0x3238c8430d0af5)) (.fork
      (.leaf 0x125f320cc51) (.leaf 0x19c466099803248b7b293c822))) (.fork (.fork
      (.leaf 0x176d09541f3) (.leaf 0x1ac640e8cb524c8806)) (.fork (.leaf 0x16214f25379)
      (.leaf 0x1aef661197a4040f2c3be8c8f2420783)))) (.fork (.fork (.fork
      (.leaf 0x186861998646189860) (.leaf 0x95a25408b92248888)) (.fork (.leaf 0x1ad9413501b)
      (.leaf 0x19c64af118844e0f3a3cc4e0c3224832))) (.fork (.fork (.leaf 0x171f243c8fb)
      (.leaf 0x459915c27c08c4)) (.fork (.leaf 0x1d1f6b1dabd) (.leaf
      (words [0x3c28c09ff271c905, 0xceae37c4dea36d0b, 0x7a15144a7904e3f6, 0x7e5de566ff99a65,
      0x1fa]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x242c909)
      (.leaf 0x795ce052e14b71257c8c908dc22208681ca063c17b)) (.leaf 0x15144fa0f38383095b)) (.fork
      (.leaf 0x17332decb53) (.leaf 0x48fc890))) (.fork (.fork (.leaf 0xcc508e4199)
      (.leaf 0x15165431050411903c40c8fe93f60fce2cf8a12)) (.fork (.leaf 0x18994af5263)
      (.leaf 0x150a4f78f2e380894f243090223e08ee)))) (.fork (.fork (.fork (.fork (.leaf 0x4f053bf)
      (.leaf 0xf2d)) (.leaf 0x37d8dec357cafe)) (.fork (.leaf 0x1c113cb4efb) (.leaf 0x7b61eb0784)))
      (.fork (.fork (.leaf 0x3ce495d) (.leaf 0x79d1d48382c95c)) (.fork (.leaf 0x1d2961f5861)
      (.leaf 0x1e574ac8dfb372481f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37e8df837d8df4)
      (.leaf 0x103e3abccba)) (.leaf 0x11524520fcc311c8c4)) (.fork (.leaf 0x21f7337ccd5)
      (.leaf 0x173823d87ca))) (.fork (.fork (.leaf 0x330c815)
      (.leaf 0x7950f383cb8f133c18efc3bc8eac3a88b8a2978932)) (.fork (.leaf 0x1c1954454d5) (.leaf
      (words [0x5a224c887207c812, 0xccb129c49c625709, 0x975e5974b10353c4, 0xe8315e7479b9e6c7,
      0x20c]))))) (.fork (.fork (.fork (.leaf 0x7525d45) (.leaf 0x1636588960e57e95e64de9122))
      (.fork (.leaf 0x173f459d12d) (.leaf 0x160d44709f523c48c9))) (.fork (.fork
      (.leaf 0x114328ec9f5) (.leaf
      (words [0xff27189be25788c2, 0xe0232c0bb32e109, 0xd4fe23f40f08383, 0x74fa93b84e1115c4,
      0x1d4]))) (.fork (.leaf 0x20cd7075c09) (.leaf 0x37d8235067c18b))))))

/-- A part of `db8_116`. -/
def db8_116_226 : Bank ℕ :=
  .fork db8_116_224 db8_116_225

/-- A part of `db8_116`. -/
def db8_116_227 : Bank ℕ :=
  .fork db8_116_223 db8_116_226

/-- A part of `db8_116`. -/
def db8_116_228 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6b41a7) (.leaf
      (words [0x5407e8195062416b, 0x482f20688141d702, 0x568954243c8c4224, 0xb324ca4a2920a3a2,
      0xea53814e0237c0cb, 0x7910e412503f3f40, 0x4a7d258461917145, 0x8b61552bc4ac92a8,
      0x7e65c0f66499]))) (.leaf 0x1c806f816b)) (.fork (.leaf 0x52c4a11)
      (.leaf 0x176f458512d40d0cb02e108c8))) (.fork (.fork (.leaf 0x1127)
      (.leaf 0x20cc7981c0866c175854012a8)) (.fork (.leaf 0x1ab3454d149)
      (.leaf 0x36f8c9328e89fd243c8f4)))) (.fork (.fork (.fork (.fork (.leaf 0x3bfcefb)
      (.leaf 0x32e8829)) (.leaf 0x661197a4040c9324207dc)) (.fork (.leaf 0x172d3734da5)
      (.leaf 0x4a7917237b8cc22050812))) (.fork (.fork (.leaf 0x44c47d3) (.leaf 0x40e903022e878e))
      (.fork (.leaf 0x198157f55f3) (.leaf 0x830d04c41250353330cba2dec954))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2814a03) (.leaf
      (words [0x95062017e05b416a, 0x236088821006c41, 0xf40df032ec90f095, 0xf462515d40fcfe23,
      0xacb667598b617529, 0x20c379c5]))) (.leaf 0x5c515e836d0a2b)) (.fork (.leaf 0x1acb2e3cb71)
      (.leaf 0x79a9d3e37fc952))) (.fork (.fork (.leaf 0x103108841b3) (.leaf 0x5328eee3708915))
      (.fork (.leaf 0x1bff4a7d281) (.leaf 0x198461610243be0b8c2e08b7b2d18b3c2cc87f0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x57a55e5) (.leaf 0x7cd)) (.leaf 0x188061d8edd28a88fe)) (.fork
      (.leaf 0x8334f3b) (.leaf 0x66018543bd0b7b))) (.fork (.fork (.leaf 0x491c8d1)
      (.leaf 0x1c195da52b94a0d2584948c7f)) (.fork (.leaf 0x1ac9667d97f)
      (.leaf 0x6fb186937eccae323cb7b28d890f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f3c7cd) (.leaf 0x6fb5abf088c195)) (.leaf 0x2830a022718887)) (.fork
      (.leaf 0x3c24b83) (.leaf 0x208c75c))) (.fork (.fork (.leaf 0x88705fc175)
      (.leaf 0x199461a10343c20b812de0b6e2d40b462cf0b32)) (.fork (.leaf 0x14bb498d245)
      (.leaf 0x700cefc)))) (.fork (.fork (.fork (.fork (.leaf 0x118846191844609180) (.leaf 0xb3d))
      (.leaf 0x6b21abe370ca42)) (.fork (.leaf 0x11653c34e9f) (.leaf 0x280c9c8))) (.fork (.fork
      (.leaf 0x1d3d20947fd) (.leaf 0x4a8129e4a7129a)) (.fork (.leaf 0x1d315d55737)
      (.leaf 0x6b2103e3cc0f0937ecccc3308812))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31fcc7d) (.leaf 0x49a4eab3208c32)) (.leaf 0x662185c3bf0b75)) (.fork
      (.leaf 0x186132acc89) (.leaf 0x79a1d3c3810a7c2554824))) (.fork (.fork (.leaf 0x1ae9092c20f)
      (.leaf 0x129c3aacb2627e88ce)) (.fork (.leaf 0x1d474f9d3b5) (.leaf 0x32eccb1)))) (.fork (.fork
      (.fork (.leaf 0x66e59b7) (.leaf 0x189662310073210a2c)) (.fork (.leaf 0x12b14615103)
      (.leaf 0x45f91743a90ea227d08c8))) (.fork (.fork (.leaf 0x1c0f253c91d) (.leaf 0x1ab34074915))
      (.fork (.leaf 0x1f976b9dad5) (.leaf 0x6bb50483c4cdf0))))))

/-- A part of `db8_116`. -/
def db8_116_229 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x86c215)
      (.leaf 0x6afd9a345c515d32eca3708e023608bc2180818204071819c065018a05d816b))
      (.leaf 0x12824558dd22de87f1)) (.fork (.leaf 0x1ac7297ca41)
      (.leaf 0x1273458512d3f50e043708d6a32c0b84))) (.fork (.fork (.leaf 0x184f)
      (.leaf 0xeae3a908302098783)) (.fork (.leaf 0x1d414625161) (.leaf
      (words [0x35257088720cc818, 0xdb22e20b6a293ca, 0x7ecdf637d0dee36f, 0xa3ce0f133830e023,
      0x9994ad12803f68f3, 0xc1d2c7065ac966b5, 0x20ce79d1e5274]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x40fd03d) (.leaf 0x3724b7a)) (.leaf 0xb8a2e00afd26f8892)) (.fork
      (.leaf 0x1c0337e4dd3) (.leaf 0x20c882f904f411903c40c8fec3f88cc82e70a70))) (.fork (.fork
      (.leaf 0x14c11f747b5) (.leaf 0x10333c20b84)) (.fork (.leaf 0x20c958f5629)
      (.leaf 0x1fa17e5588d4618f313a94815))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf8b3c2ce8b38) (.leaf 0x5810efc31fca4e)) (.leaf 0x90823f88b82244750)) (.fork
      (.leaf 0x112b31ecc49) (.leaf 0x1985543c822))) (.fork (.fork (.leaf 0x15f1081c1e7)
      (.leaf 0x4540fca31248c2)) (.fork (.leaf 0x1fa34afd2a1) (.leaf 0x174f4138dea2d388ea)))) (.fork
      (.fork (.fork (.leaf 0x5d8d75f) (.leaf 0x8339fa23cec95e)) (.fork (.leaf 0x174b410cffd)
      (.leaf 0x18794a1d0493cc4eae37ecccf20cc828))) (.fork (.fork (.leaf 0x15e924148f1)
      (.leaf 0x20cd7e712a93cdccca2bd49c72348833)) (.fork (.leaf 0x1f9d67059a3)
      (.leaf 0x57d4a42)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ed)
      (.leaf 0x795dacb6174f3b3bd424c090822208181ad067c195)) (.leaf 0x14ea4ef8f0e32d8933)) (.fork
      (.leaf 0x160d2e04b45) (.leaf 0x52fc90c))) (.fork (.fork (.leaf 0xba9092418b)
      (.leaf 0x7989e583ce0f2e3c4cefc3bc8eac3a88b8e)) (.fork (.leaf 0x18654a25261)
      (.leaf 0x8c823108c2)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d383) (.leaf 0x1fa0))
      (.leaf 0x24008d81a9)) (.fork (.leaf 0x1be73c0cef9) (.leaf 0x5784a34))) (.fork (.fork
      (.leaf 0x36d4903) (.leaf 0x7029c087011c02)) (.fork (.leaf 0x1bed61a585f)
      (.leaf 0x1c056b44b762938a4c2244889))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x371cdc3)
      (.leaf
      (words [0x5e23ec8c31f387be, 0xcb322914a3b27d49, 0xab0cb131c8b8f2da, 0xc3f28f083bf0ef23,
      0x11c413904840f8fc, 0x2517245c515e4575, 0x6fd9aef6b4dacb46, 0x1e7174b5c19])))
      (.leaf 0xb7a2dc0af3)) (.fork (.leaf 0x1d353334cb1) (.leaf 0x947224c889))) (.fork (.fork
      (.leaf 0xa551ff475d) (.leaf 0x61690263be8b8c2e08b7b2db8b502d18b3c2cc87f2)) (.fork
      (.leaf 0x1ae554254cd) (.leaf 0x7975052412503c40d4cce32e8a732308814)))) (.fork (.fork (.fork
      (.leaf 0x1d2c74a9d287499d24) (.leaf 0x918232087820a07d81e207381ba)) (.fork
      (.leaf 0x16374625123) (.leaf 0x6648dbe2e3c90c))) (.fork (.fork (.leaf 0x3f6c9fd)
      (.leaf 0x7959d4a75114e946391874584f2c3ca8f0e32c0cad2e109c726fc95520cc7ce)) (.fork
      (.leaf 0x1f897015bfb) (.leaf
      (words [0xb3069c189061417b, 0x420608001c006f81, 0x3088912068234085, 0x13a80df636f890f2,
      0x9a3664997e61e517, 0x830d9b06699])))))))

/-- A part of `db8_116`. -/
def db8_116_230 : Bank ℕ :=
  .fork db8_116_228 db8_116_229

/-- A part of `db8_116`. -/
def db8_116_231 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7941e3) (.leaf
      (words [0x8f062017e05d816b, 0x81c806dc1b206541, 0x8d822208681fc07e, 0xc1d7024209002380,
      0xc93206881820507c, 0xfcea537c0ccc32ec, 0x4a9525845c505240, 0x6bb599261e5514])))
      (.leaf 0x49111182cf07b5)) (.fork (.leaf 0x5caca49) (.leaf 0x1e6a40e8e0d32e0b8f))) (.fork
      (.fork (.leaf 0x13cf) (.leaf 0x20c082620708121f307c21ee07ae07101ba0670192062016b)) (.fork
      (.leaf 0x1be94575153) (.leaf
      (words [0xf2324891207c785, 0x8a4a28e89fc25489, 0x24cb842e08b772da, 0x33830dfb36f8cb13,
      0x28c41490303f50f0, 0x117555cc17124af1, 0x7001abc66b599962, 0x5674f9d3874ddd2b,
      0x7e61e607969e]))))) (.fork (.fork (.fork (.fork (.leaf 0x3f5cfd5) (.leaf 0x1e583c2481c))
      (.leaf 0x1c086b71050332481c)) (.fork (.leaf 0x19ad37d4db9) (.leaf 0xb522d38b4c))) (.fork
      (.fork (.leaf 0x4a7c815) (.leaf 0x18943208a2a)) (.fork (.leaf 0x1c01588d605)
      (.leaf 0x6b04dc832eccae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a43)
      (.leaf 0xdbe36e8db8)) (.leaf 0x174a587904237a8a67)) (.fork (.leaf 0xd5f30ccc29)
      (.leaf 0x5909638414104640f10323fccfec3f88fd831d0b48))) (.fork (.fork (.leaf 0x124707741c9)
      (.leaf 0x58a904e37d8a71)) (.fork (.leaf 0x1d494af528b) (.leaf 0x4afd1903f4495f20b882c))))
      (.fork (.fork (.fork (.fork (.leaf 0x590d63f) (.leaf 0x1101)) (.leaf 0x74d1d2a3c14b82))
      (.fork (.leaf 0x12a14124fdb) (.leaf 0x12873cc4e0520cc81f))) (.fork (.fork (.leaf 0x4e24905)
      (.leaf 0x7021adc4140cce333081c)) (.fork (.leaf 0x1c196705985) (.leaf 0xf133724cc5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c883020b882c)
      (.leaf 0x6bb4fd63a78e0e3830dcc323882f094c1f806c81a8067c18f)) (.leaf 0x52c938631f88f5)) (.fork
      (.leaf 0x4e3cb35) (.leaf 0x1e707961d487505aca58693c2458503f40c8f0932ecb8f))) (.fork (.fork
      (.leaf 0x79c185) (.leaf 0x6b21abe3830e0237e0dee370cdbc36c8a42)) (.fork (.leaf 0x172d49f5255)
      (.leaf 0x20c44ad52a13cb88d3)))) (.fork (.fork (.fork (.fork (.leaf 0x12824a0127e49f127a)
      (.leaf 0xdd3)) (.leaf 0x1e5a74b8df9)) (.fork (.leaf 0x13dd3cb4eb5) (.leaf 0x8c7))) (.fork
      (.fork (.leaf 0xa7d2544889) (.leaf 0x5c7971c5c61716)) (.fork (.leaf 0x21f55da575f)
      (.leaf 0x3cc0dfb3724887))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3314cc3) (.leaf
      (words [0xc92daca4e29148fb, 0x911c414103e3bd0d, 0x8916054625171448, 0x36b2dac1590963c5,
      0xc1e7075c146bbdad, 0x1]))) (.leaf 0x19b262190522e7c81e)) (.fork (.leaf 0x19c13374c8d)
      (.leaf 0x1add2da87e71d6c751))) (.fork (.fork (.leaf 0x20c30934241)
      (.leaf 0x12b03f54c522c989fa)) (.fork (.leaf 0x1737537d4ad)
      (.leaf 0x7965d487039052412503c37eccba2e3895c20a481f)))) (.fork (.fork (.fork
      (.leaf 0x6bbdaed) (.leaf 0x7519d3c40d4cac2e00a54)) (.fork (.leaf 0x14cf452d119)
      (.leaf 0x2cd4a312824905))) (.fork (.fork (.leaf 0xb9f29cc9bf) (.leaf 0x162a4138df6)) (.fork
      (.leaf 0x1d497075beb) (.leaf 0x7e555144f612bf4ad529f461510e411903c40c8fdb3ceceae27fc955))))))

/-- A part of `db8_116`. -/
def db8_116_232 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x93424b)
      (.leaf 0x8321aed668d98065f8f3b2910a4228dc95820b025107dc189)) (.leaf 0x4ac11843800cd42ea0823))
      (.fork (.leaf 0xc512c94af3) (.leaf 0x374ccbb2e3cb7b))) (.fork (.fork (.leaf 0x1e5f)
      (.leaf 0x13824de0fe03ad0d882930a4228e0a2e2840a0927f09f2)) (.fork (.leaf 0x1f99461d173) (.leaf
      (words [0x5a243c8c9208881f, 0xa4428e8a3127fc9, 0x218b8f2db0b6a29c, 0x237ecdbe3338c933,
      0x523f6cef53830e0, 0x513e84a5128c4619, 0x6fc1ac9666575554, 0x3274c1c147049c00,
      0x20c47e65d]))))) (.fork (.fork (.fork (.fork (.leaf 0x450513d)
      (.leaf 0x1aca620d193459d13d4444ef03248c8f29248c3)) (.leaf 0x12904a18d7f27e08cc)) (.fork
      (.leaf 0x79d4e0d) (.leaf 0x41250353814df1))) (.fork (.fork (.leaf 0x18471f7c7d5)
      (.leaf 0x7079c142de8a4e)) (.fork (.leaf 0x1ac95d15727)
      (.leaf 0x12bc46491564524f3b2554832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e38b8c2e28b88) (.leaf 0x103e3cecdf0)) (.leaf 0x126e4990fda3ab8b27)) (.fork
      (.leaf 0x5814c75) (.leaf 0x49f12413f50fca3bb88cc))) (.fork (.fork (.leaf 0x1891092c1fb)
      (.leaf 0x4ef0d8728087aa)) (.fork (.leaf 0x18834f4d38d)
      (.leaf 0x18656168efa2e30b822decb462cf0b32292c90a1fec752)))) (.fork (.fork (.fork
      (.leaf 0x623d88d) (.leaf 0x46491883f2c9f4)) (.fork (.leaf 0x1e59412503f)
      (.leaf 0x185e61718543220c862410902))) (.fork (.fork (.leaf 0x188f2554903)
      (.leaf 0xbb12a14959)) (.fork (.leaf 0x1d3f6b9dac1) (.leaf 0x3c4ceff374cccf)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944)
      (.leaf 0x105240fceae37c0ccc32ecb8508dc205)) (.leaf 0x23d08ea22e0889)) (.fork
      (.leaf 0x614cb71) (.leaf 0x624188e461513844d8c89))) (.fork (.fork (.leaf 0x88c1a3)
      (.leaf 0x112a3698c7a2d387c9)) (.fork (.leaf 0x19b74abd269)
      (.leaf 0x61690263be8b8c2e08b7b2d18b3c2cc87f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52f54bb) (.leaf 0x1173)) (.leaf 0x45e116e3a94b1a27b88c2)) (.fork
      (.leaf 0x1d4b3cecf09) (.leaf 0x1eac784))) (.fork (.fork (.leaf 0x44248c3)
      (.leaf 0x496112c31f0b50209881c20487c91ee07ae)) (.fork (.leaf 0x1e5561e586f)
      (.leaf 0x199965fcef237ecdc932d8a36243890c1d74753))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x383ce0d) (.leaf 0x1d3d5d917625cb494e23d87c9)) (.leaf 0x13ae4e90fe431747b0)) (.fork
      (.leaf 0xfff369cd6b) (.leaf 0x1c087001bfe53cd3c93738dcc2de0a4c))) (.fork (.fork
      (.leaf 0xedb1f4c783) (.leaf 0x20c4824208878d)) (.fork (.leaf 0x1e7554454e7)
      (.leaf 0x830d04940d4eff3724cba25548ea20a4814)))) (.fork (.fork (.fork (.leaf 0x79a5e67)
      (.leaf 0x95024008b021808101f007701c8)) (.fork (.leaf 0x1855452d137) (.leaf
      (words [0xf022e081f1d70750, 0x8afd29289fc23d08, 0x240c742dc4b492cc, 0xe3bd4e0c37ecccc3,
      0x60652c14a84a7d03, 0x1e6374ddd346b25])))) (.fork (.fork (.leaf 0x494c9fb)
      (.leaf 0x1aee6bb1ac64af51523f68e0f32ecb8f2974a4c27fc8d2)) (.fork (.leaf 0x1fa3752dd2d) (.leaf
      (words [0x94063818905b016a, 0x1bd06c81ac06641, 0x8181f807d81ca072, 0xa08b022208682180,
      0x95825508cf224424, 0xecb7e2910a372568, 0x40c8efc3a94df032, 0x914625134412503f,
      0x199254513984a692, 0x71c0f6bb99a6665, 0x20cf7e51e717])))))))

/-- A part of `db8_116`. -/
def db8_116_233 : Bank ℕ :=
  .fork db8_116_231 db8_116_232

/-- A part of `db8_116`. -/
def db8_116_234 : Bank ℕ :=
  .fork db8_116_230 db8_116_233

/-- A part of `db8_116`. -/
def db8_116_235 : Bank ℕ :=
  .fork db8_116_227 db8_116_234

/-- A part of `db8_116`. -/
def db8_116_236 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x63c18b)
      (.leaf 0x3a948c208541f807d81be06f01b206b418b05b016a)) (.leaf 0x20c779c5e61)) (.fork
      (.leaf 0x13ab292ca05)
      (.leaf 0x7e89fa07e61e5674a9d24625d2b9461517e458512d3cb4ea437b0dea2320815))) (.fork (.fork
      (.leaf 0x20ce83320ca83220c6) (.leaf 0x1c1c7021bf466217305361280)) (.fork
      (.leaf 0x19b145f5141) (.leaf 0x1c095d6572d4148cce3308833207c7cf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3bccef1) (.leaf 0x32c4c892e3cb7a20a481f)) (.leaf 0x616184e4018c8923f87d2))
      (.fork (.leaf 0x14d53734d91) (.leaf 0x45a91684590cb7271c8c2))) (.fork (.fork
      (.leaf 0x103b201c78f) (.leaf 0x128632a8b7e)) (.fork (.leaf 0x186f585d5e5)
      (.leaf 0x29c4a67251c887))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49f3)
      (.leaf 0x457503440c8fd037c0cad2df87cc1f0822408881b106701950620171)) (.leaf 0x4e1937c3f90a05))
      (.fork (.leaf 0x66acb9f) (.leaf 0x373820d06cc19f))) (.fork (.fork (.leaf 0xfdb072c1b7)
      (.leaf 0x118e3828cde2ec8833)) (.fork (.leaf 0x1beb4a35281)
      (.leaf 0x199861b10383c30b8b2e08b782d18b3c2cc8804)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53f54fb) (.leaf 0x90b)) (.leaf 0x162e5890ec92d208f0)) (.fork (.leaf 0x7e64f2f)
      (.leaf 0x1f986b952bf4a8128845f0f303cb8eac37e0ccc2dd894f20a481c))) (.fork (.fork
      (.leaf 0x118925548c9) (.leaf 0x1c1e7051aec4ac92a94a0d27c4124af3233c833)) (.fork
      (.leaf 0x20c5623d885) (.leaf 0x66b59a25c70f3137eccc228ac95c243c815)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1f147bf)
      (.leaf 0x199d457503f3f40e9e3808df0324ca342428908088820407001be06cc19f))
      (.leaf 0x7601ce069819c064817b)) (.fork (.leaf 0xdff2e9cafd)
      (.leaf 0x1e7145850323810cb02e10a5f293891f201c7f3))) (.fork (.fork (.leaf 0x7fb087c16b)
      (.leaf 0x197c614101c3bc0b8c2e08b782db4b502d18b3c2cc87e8)) (.fork (.leaf 0x13cb4a7d23d)
      (.leaf 0x1e565d05617412503f2e0881f)))) (.fork (.fork (.fork (.fork (.leaf 0x45cd171)
      (.leaf 0xc8d)) (.leaf 0x666198e36e4a3424207dc)) (.fork (.leaf 0x101b3bbce95)
      (.leaf 0x578475c))) (.fork (.fork (.leaf 0x1bfd20447f3) (.leaf 0x494124e493124a)) (.fork
      (.leaf 0x1c055d5572d) (.leaf
      (words [0x3428309081f707b4, 0xcc933230b7028e8a, 0x9a524440d10323f5, 0x453054b04a3128a4,
      0x51453c94d8532d4c, 0x1c196b9598f65e9])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31c4c6f) (.leaf 0x103e3ceceaf3814cba)) (.leaf 0x66018543bd0b6b)) (.fork
      (.leaf 0x614cc87) (.leaf 0x129e4988fdb27fc8d3))) (.fork (.fork (.leaf 0x1abf088c211)
      (.leaf 0x74e0e03)) (.fork (.leaf 0x1d1f4efd3b5)
      (.leaf 0x5909638414104640f10323fb0fe231d0b48)))) (.fork (.fork (.fork (.leaf 0x667d99d)
      (.leaf 0x163c58c8ff531b8b42)) (.fork (.leaf 0x831d053) (.leaf 0x4ea93a03f807ac))) (.fork
      (.fork (.leaf 0x1adb251c915) (.leaf 0x311cb1d2bfcaf5)) (.fork (.leaf 0x1e756bcdac9)
      (.leaf 0x1aed58f10483c4cdf0366caff))))))

/-- A part of `db8_116`. -/
def db8_116_237 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x83c20b)
      (.leaf 0x117137ac23808d81c60674194062816b)) (.leaf 0x12724518dc22da87e7)) (.fork
      (.leaf 0x19912954a37) (.leaf 0x7065aee6b9528a49cd161454512d3f50e0f32c0b842dc0b6c29288cc)))
      (.fork (.fork (.leaf 0x171b) (.leaf 0x414104640f10323fb0fe23f60fce094824806c41940628180))
      (.fork (.leaf 0x1d3745fd161) (.leaf 0x7e61ac93bf0ef52e10a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40cd02f) (.leaf 0x1fa366b55f144b0fda3cece0e31c890f20a481e1f107c2))
      (.leaf 0x8a021e067c17e05d016a)) (.fork (.leaf 0x6fd4dd1)
      (.leaf 0x414104640f10323fb0fe2094024606cc192062017e))) (.fork (.fork (.leaf 0x13d3206c7ad)
      (.leaf 0x65f8ef23248b762dd0af5)) (.fork (.leaf 0x1f9558d5621)
      (.leaf 0x1ac94148eff37ecdd332c4814))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c74b1b)
      (.leaf 0x199e6650dbe28e890e)) (.leaf 0x20407e8189)) (.fork (.leaf 0x411ccc3)
      (.leaf 0x20708121f307c21ee07ae07101ba0670192062016b))) (.fork (.fork (.leaf 0x13bf08ac1d1)
      (.leaf 0x66890422e5480e)) (.fork (.leaf 0x1f894a9529b)
      (.leaf 0x1bf76b4d0483c48f103308cbb2e38814)))) (.fork (.fork (.fork (.leaf 0x5d4574b)
      (.leaf 0x8331fa03cd495c)) (.fork (.leaf 0x542cfef) (.leaf 0x4a8117437c0cc42050812))) (.fork
      (.fork (.leaf 0x534c91d) (.leaf 0x49f11503730b74)) (.fork (.leaf 0x1e6766dd999)
      (.leaf 0x7e8d980414cfec3cecef43bc8e0e3310b7b2cf095520c881e)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x23448cf) (.leaf 0x414903f3ab8df03330cbb2e14223))
      (.leaf 0x14e44ee0f0832c0927)) (.fork (.leaf 0x14e92e24b39) (.leaf 0xa3428a875a))) (.fork
      (.fork (.leaf 0x81418f) (.leaf 0x1c046fe8f383cb8f103c18efb3bc8eac3a88b74292091c)) (.fork
      (.leaf 0x176d4afd259) (.leaf 0x129145f512c4488c722d189ff234c7c2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4ad52b1) (.leaf 0x1871)) (.leaf 0x79c9d46383ca86256882e)) (.fork
      (.leaf 0x6b34ef5) (.leaf 0x197f40f8fd13c4ccc532ecb85))) (.fork (.fork (.leaf 0x31f48fb)
      (.leaf 0x6b29ac86b19ac4)) (.fork (.leaf 0x1add621d853) (.leaf 0x1e71795cdfb372481f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36d4db3) (.leaf 0x129131cc8d3))
      (.leaf 0xa4828f89c7221875a)) (.fork (.leaf 0x700cccf) (.leaf 0x662584c3724c8928d890e)))
      (.fork (.fork (.leaf 0x94f208c751) (.leaf 0x7e41047)) (.fork (.leaf 0x19c154454c1)
      (.leaf 0x462504940f10323fb0fe227c88c92308833)))) (.fork (.fork (.fork (.leaf 0x704dc0f)
      (.leaf 0x83320c24134ccc)) (.fork (.leaf 0x1605454d11d)
      (.leaf 0x5ce97305c9971244b0b4e23ec7cc))) (.fork (.fork (.leaf 0x3a949f3)
      (.leaf 0x53a13bc3c30cb4)) (.fork (.leaf 0x1e717065bf1) (.leaf
      (words [0xf07ec1c006cc16a, 0x824c090824008902, 0x93c9ff256881a095, 0x23cd8df032ecb7a2,
      0x5040f10323fb0fe, 0x7025bed6199])))))))

/-- A part of `db8_116`. -/
def db8_116_238 : Bank ℕ :=
  .fork db8_116_236 db8_116_237

/-- A part of `db8_116`. -/
def db8_116_239 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7781dc07681d8) (.leaf
      (words [0x424088cf20107d4, 0xcb3c2928a2c24c49, 0xe0efb37c0c832e2, 0x4a4526449850444,
      0xbe86661878616985, 0x1]))) (.leaf 0x3f50fca35a078f)) (.fork (.leaf 0x5874a67)
      (.leaf 0x799dd3d5d0518945850353c20eae32c0b8f297c9ff25488fb23b0889))) (.fork (.fork
      (.leaf 0x12bb) (.leaf 0x3bf8dd22de8a4e)) (.fork (.leaf 0x1ae54625145)
      (.leaf 0x7e54c7a2d388f6)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf37) (.leaf 0x2e3cb7a))
      (.leaf 0x1c006b5104832fc814)) (.fork (.leaf 0x665cdb9)
      (.leaf 0x664986640c8f062dfcb782db8b462cf0b32))) (.fork (.fork (.leaf 0x49647cf)
      (.leaf 0x79b1d403810e022550828)) (.fork (.leaf 0x1aed58fd5f5) (.leaf 0x4eb93a43f907b0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e4a37) (.leaf 0x1e6a74f8dff37b8dc636c8952))
      (.leaf 0x173c58410343c20a53)) (.fork (.leaf 0x1e692ea4b8b)
      (.leaf 0x4a68dea32f8b9220708151f307c21ee07ae))) (.fork (.fork (.leaf 0x1189092c1bf)
      (.leaf 0x57d0a43)) (.fork (.leaf 0x1d394ad5287) (.leaf 0x171357a0db4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x58b562b) (.leaf 0x49a0fd1)) (.leaf 0x1c026fe0efd)) (.fork
      (.leaf 0x12694044fd5) (.leaf 0x4124f313814df1))) (.fork (.fork (.leaf 0x4dd48eb)
      (.leaf 0x8321f9c4ae4f373aaccca314caf527e89c825608ce)) (.fork (.leaf 0x1bff66a5989) (.leaf
      (words [0x5524109022324828, 0x8c8330d4a3e28c49, 0xbc8eac3810dc2321, 0x83cc4f103c18efc3,
      0x3ea41250353fbcf3, 0x20c56195]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x207c81b) (.leaf 0x414903f3ab8df03330cbb2e141b3)) (.leaf 0x491923c3ab88cf)) (.fork
      (.leaf 0x12912e24b25) (.leaf 0x1aca6b21867614984c4a451673cd8b71256882e))) (.fork (.fork
      (.leaf 0x9510924177) (.leaf 0xf123c20e0c3808dd03718d5f)) (.fork (.leaf 0x1713498d259)
      (.leaf 0x1fa2668d8793cec833)))) (.fork (.fork (.fork (.fork (.leaf 0x126e49b126a49a1266)
      (.leaf 0x1605)) (.leaf 0x7949d2637c4a6624e880e)) (.fork (.leaf 0x4aa4ead)
      (.leaf 0x1c0a6b7997f414903f3338c7f31c881e))) (.fork (.fork (.leaf 0xa5524a4889)
      (.leaf 0x57c95f057b95ec)) (.fork (.leaf 0x1fa35db574f)
      (.leaf 0x6b04ef42e14b7b2954a4528d875c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb7) (.leaf 0x4574b7f2338892)) (.leaf 0x19a261d90422e5480e)) (.fork
      (.leaf 0x199f32ecc93) (.leaf 0x91d244c751))) (.fork (.fork (.leaf 0x1e69092422b)
      (.leaf 0x1e543c4cb8a2978932)) (.fork (.leaf 0x1605536d4a7)
      (.leaf 0x796503e40f0efc3bc8e0f37ecdf036c8cba2e14b7a)))) (.fork (.fork (.fork
      (.leaf 0x6b7dad9) (.leaf 0x1d4874f902f32b8b82)) (.fork (.leaf 0x13e9464d10f)
      (.leaf 0x6b24f093bd4cc5))) (.fork (.fork (.leaf 0xb77292c9bf)
      (.leaf 0x414cdfb324ca30207c75a)) (.fork (.leaf 0x1d3d7045be9)
      (.leaf 0x150a4f78fec3f88fd13a90b3c2cc89f5257c8c8))))))

/-- A part of `db8_116`. -/
def db8_116_240 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x90c23f)
      (.leaf 0x414903f3ab8df03330cbb2e1416b)) (.leaf 0x4a7117037b0cc02e50815)) (.fork
      (.leaf 0x1f8b29cca69) (.leaf 0x12823f28dd23738b7a))) (.fork (.fork (.leaf 0x1c07)
      (.leaf 0x11164430ea035d0c482570952243090223e08ee23408c3)) (.fork (.leaf 0x1e6f464d167)
      (.leaf 0x5450fec3f8cfdb3ab8b3c2840952)))) (.fork (.fork (.fork (.fork (.leaf 0x44b5129)
      (.leaf 0x374c828)) (.leaf 0x11664570d7327c08c4)) (.fork (.leaf 0x7984df9)
      (.leaf 0x7521d2a412503c3814ded3314814))) (.fork (.fork (.leaf 0x175120547cf)
      (.leaf 0x11503f288c2)) (.fork (.leaf 0x19ad5d55719)
      (.leaf 0x830917c4124f313330cc22070815))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2decb77) (.leaf 0x6afd8706154efe3bf0df02de8a45)) (.leaf 0x113c44c8fca3a78b1d))
      (.fork (.leaf 0x13d3332cc5d) (.leaf 0x4904eee3708b6a))) (.fork (.fork (.leaf 0x187108bc1fb)
      (.leaf 0x7038cd32538822)) (.fork (.leaf 0x18514e8538d) (.leaf 0x1d476194ef124a482e)))) (.fork
      (.fork (.fork (.leaf 0x18866211882620187e) (.leaf 0x3cd0f2a3a54c32)) (.fork
      (.leaf 0x1d354145035) (.leaf 0x1ad337ecdc9333cb7127d48c42308812))) (.fork (.fork
      (.leaf 0x176125448f7) (.leaf 0x83352a92bcc833)) (.fork (.leaf 0x1d376b75abf)
      (.leaf 0x4148f083810b8f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247891c)
      (.leaf
      (words [0xb2067819405fc16a, 0x820608101fa07d81, 0x95025208d8224088, 0x23cb0db528dc8240,
      0x798dd3d665199]))) (.leaf 0x1f00798181)) (.fork (.leaf 0x174d2e54b4f)
      (.leaf 0x614424b083c1fb))) (.fork (.fork (.leaf 0xd7306ec19d)
      (.leaf 0x1f9e7e51050412503c40c8fec3f88fd83f38cc02e50a68)) (.fork (.leaf 0x198f4a1d269)
      (.leaf 0xa3028b0a2a)))) (.fork (.fork (.fork (.fork (.leaf 0x13e04f793dc4f693d8)
      (.leaf 0x12bd)) (.leaf 0x41310423a5c8b8)) (.fork (.leaf 0x74d4f07) (.leaf 0x65f8c892914a31)))
      (.fork (.fork (.leaf 0x101d24548bb) (.leaf 0x27e89f027209be209881c20487b81eb875b)) (.fork
      (.leaf 0x1d35620d861) (.leaf 0x795cdfb3724a10207c75c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x380ce01) (.leaf 0x4ac125549012363f6cea82d08b252930a4228189fa27c88cf))
      (.leaf 0x127c49c8fd4314c8cc)) (.fork (.leaf 0xee736ecd61) (.leaf 0x6184b82))) (.fork (.fork
      (.leaf 0x380c829) (.leaf 0x1e607958f123c40b8c)) (.fork (.leaf 0x1d4554454df)
      (.leaf 0x1d3d221c82e1ff4753)))) (.fork (.fork (.fork (.leaf 0x795de55)
      (.leaf 0x1e6a7959ac861c16184f01168)) (.fork (.leaf 0x1767464d12d)
      (.leaf 0x7e65d2d40d482220547fd))) (.fork (.fork (.leaf 0x116529749ef) (.leaf
      (words [0x4827fc8d2221c828, 0xccb032b8b8f2930a, 0xc8fda3f30f093ab, 0x4462115645490344,
      0x1ae]))) (.fork (.leaf 0x1f977505d2b)
      (.leaf 0x7e5129a412503f40c8f3b3838df037a8bb12244889))))))

/-- A part of `db8_116`. -/
def db8_116_241 : Bank ℕ :=
  .fork db8_116_239 db8_116_240

/-- A part of `db8_116`. -/
def db8_116_242 : Bank ℕ :=
  .fork db8_116_238 db8_116_241

/-- A part of `db8_116`. -/
def db8_116_243 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x6fc1bb) (.leaf 0x61c987023fc22b07e4177))
      (.leaf 0x8d22320751)) (.fork (.leaf 0x14db293ca13) (.leaf 0x5db916144b4f313814cb02e1095e)))
      (.fork (.fork (.leaf 0x1177) (.leaf 0x27189bc221875a)) (.fork (.leaf 0x1ac7459d149)
      (.leaf 0x6b257543bf0ef52e10a31)))) (.fork (.fork (.fork (.fork (.leaf 0x3c48f103c38f0c)
      (.leaf 0x1861)) (.leaf 0x1be46ae0caf)) (.fork (.leaf 0x619cdb5)
      (.leaf 0x160257e0ff423b07c5))) (.fork (.fork (.leaf 0x45b4815) (.leaf 0x7079af22578832))
      (.fork (.leaf 0x19b358b55f1) (.leaf 0x20c341250353330cbb))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2844a0d) (.leaf
      (words [0xb206b41a8067c17e, 0x821008101fa07d81, 0x95024c0908236088, 0xf2910a31209075b0,
      0x8793cecef52da8a4, 0x5daf06b2d9a36675, 0x79]))) (.leaf 0x5c615ec4040ee436e0a37)) (.fork
      (.leaf 0x1beb2e0cb7b) (.leaf 0x1890623988c))) (.fork (.fork (.leaf 0x113707f41bf)
      (.leaf 0x53c8dea32f893d)) (.fork (.leaf 0x1c0b4aad283)
      (.leaf 0x2e30b822de0b462cf0b3208001f606c01a6063c16a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57ed5f9) (.leaf 0x185b)) (.leaf 0x19b266a0ee728e890e)) (.fork (.leaf 0x116140d4fd1)
      (.leaf 0x6b2d97f3bd0dc936c8cb12decb49293c95c))) (.fork (.fork (.leaf 0x125f23fc8cd)
      (.leaf 0x23488c8)) (.fork (.leaf 0x1ae566e597d) (.leaf 0x28eca31)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1ff07fa) (.leaf 0xdbe28e8a37081417f))
      (.leaf 0xb382cb8afc2bc8893)) (.fork (.leaf 0x40d4b83)
      (.leaf 0x79c4fdb3abce0f32ecb8f297c75c))) (.fork (.fork (.leaf 0x77417b)
      (.leaf 0x17325ca0ccc3308cb832b8c903218c7923e87ce)) (.fork (.leaf 0x15014aa5245)
      (.leaf 0x5c515e836d0a30)))) (.fork (.fork (.fork (.fork (.leaf 0x464d18f) (.leaf 0x1e58))
      (.leaf 0x6fd1bea3734a4c)) (.fork (.leaf 0x45f4ea5) (.leaf 0x1bf66b28f1332ecb8f))) (.fork
      (.fork (.leaf 0x1f9920a4815) (.leaf 0x4ee13b64ed13b0)) (.fork (.leaf 0x1e535d2d741)
      (.leaf 0x7041bf5414903e3cc0dfb3724b84))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3248c903238c8c) (.leaf 0x4648e0d27c88c9)) (.leaf 0x662985e3bf8b7b)) (.fork
      (.leaf 0x1883332cc85) (.leaf 0xa4b222475d))) (.fork (.fork (.leaf 0x1c090904219)
      (.leaf 0x5d30ed12d388f6)) (.fork (.leaf 0x1f994f7d3cb) (.leaf 0x798905241250353ceccbb))))
      (.fork (.fork (.fork (.leaf 0x671d9c5) (.leaf 0x19c066d90133230a34)) (.fork
      (.leaf 0x1399450510f) (.leaf 0x79d1d4a75217375834f363cd095c))) (.fork (.fork
      (.leaf 0x1d452564927) (.leaf 0xb4f2bf09bf)) (.fork (.leaf 0x20c36ba5add)
      (.leaf 0x10483c4cdf0))))))

/-- A part of `db8_116`. -/
def db8_116_244 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x894223)
      (.leaf 0x7025c0033148140904218085818805f816b)) (.leaf 0x12884570cac2e007fd)) (.fork
      (.leaf 0x1bef2974a4f) (.leaf 0x1e6a458512d3f50fcb3810dcd32c0b84))) (.fork (.fork
      (.leaf 0x1979) (.leaf 0x126e4508dbe3248830209881c20487dd1f307c21ee07ae)) (.fork
      (.leaf 0x1e5945b5167) (.leaf 0x175552a129a3fb8ccb3314b3f29cca0426fc891)))) (.fork (.fork
      (.fork (.fork (.leaf 0x413d04d) (.leaf 0x19ac45f5141)) (.leaf 0x32d0caa30ac9c6)) (.fork
      (.leaf 0x7494df1) (.leaf 0x414104640f10323fb0fe2094824806c41940628180))) (.fork (.fork
      (.leaf 0x150f20b47bb) (.leaf 0x4a44cb532b09fb)) (.fork (.leaf 0x186d5d0570f)
      (.leaf 0x74f103f40d4f31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d24b45)
      (.leaf 0x15f257a0b822de0b3c2cc87c4)) (.leaf 0xa3a28c09bd)) (.fork (.leaf 0x116732dcc49)
      (.leaf 0xfd9))) (.fork (.fork (.leaf 0x171d08141f1) (.leaf 0x5ca8c7d)) (.fork
      (.leaf 0x20cf4afd2ab) (.leaf 0x1ac165f8fec3f88ef23724dbc32ecb7b2cc8a4f)))) (.fork (.fork
      (.fork (.leaf 0x6155851) (.leaf 0x94824806dc1940628180)) (.fork (.leaf 0x198f40bd011) (.leaf
      (words [0x3122e48322050812, 0xdfb3724ccf2e08a, 0x14d2a04125046383, 0xd8305f9966b588d6,
      0x20c])))) (.fork (.fork (.leaf 0x162124f48ed) (.leaf 0x83352a92720833)) (.fork
      (.leaf 0x20cd66fd9b3) (.leaf 0x414d03c3bd4dc9207881c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x23ec8f9) (.leaf 0x105240fceae37c0ccc32ecb85065417f))
      (.leaf 0x14fc4f40df43320947)) (.fork (.leaf 0x163d2ec4b43) (.leaf 0x1025406c753))) (.fork
      (.fork (.leaf 0xc8307dc193) (.leaf 0x4641186414104640f10323fb0fe23f2c9f2)) (.fork
      (.leaf 0x187d4a7d263) (.leaf 0x1aee3374ccc3308cae3240c8631f0c72256882e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ead3a9) (.leaf 0x1999)) (.leaf 0x81e2050785)) (.fork
      (.leaf 0x7004efd) (.leaf 0x667187040f0f102e38b8c))) (.fork (.fork (.leaf 0x383c95d)
      (.leaf 0x7989e607971e5a)) (.fork (.leaf 0x1c09621585d)
      (.leaf 0x1c056b45042244c8142048751))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x374cdd1)
      (.leaf 0x105240f8cba)) (.leaf 0x3738dc435a8c2b)) (.fork (.leaf 0x1e5d3324cb5)
      (.leaf 0x6fed04324ec8bb))) (.fork (.fork (.leaf 0x2ccc7b1)
      (.leaf 0x74c8e0c3808dfb37b8dd03718dbc36c8a72251881a)) (.fork (.leaf 0x1bf553b54d9)
      (.leaf 0x6b79ad44124f103c18ef43ab0ea22dc0a44)))) (.fork (.fork (.fork (.leaf 0x74ddd35)
      (.leaf 0x2e10b702d20b34)) (.fork (.leaf 0x171f450512d)
      (.leaf 0x664d7305c7571244b0dbe324cb4e28e890f))) (.fork (.fork (.leaf 0x44749f1)
      (.leaf 0x20c279a97624ac8f2a2554822)) (.fork (.leaf 0x20c3703dc03)
      (.leaf 0x1f9e7e5104940fcfe23cece0237c0b94224480e))))))

/-- A part of `db8_116`. -/
def db8_116_245 : Bank ℕ :=
  .fork db8_116_243 db8_116_244

/-- A part of `db8_116`. -/
def db8_116_246 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7f01fa07e01f6)
      (.leaf 0x1ac661c98704a45264498903a32ec9322410902233c7d5)) (.leaf 0x124e4488c722d187c1))
      (.fork (.leaf 0x18512904a2d) (.leaf 0x127c40fcd6a32ecb8f2deca5c27bc9312224822))) (.fork
      (.fork (.leaf 0x14d7) (.leaf 0x2e30b822de0b6e2d40b462cf0b3208181fc06d81ac0624170)) (.fork
      (.leaf 0x1c114605151) (.leaf
      (words [0xf2324891207c785, 0x8b772da8a4a28e89, 0x330cb1324cb842e0, 0x33bd4e0c37ecdbe3,
      0x5241190303f6cf0, 0xc1712579928c48e9, 0x6af199962117555c, 0x3e74e1d3774adc00,
      0x1f987981e5a7959d]))))) (.fork (.fork (.fork (.fork (.leaf 0x3f94fe1) (.leaf 0x20c7))
      (.leaf 0x1c0e6b88cd32538822)) (.fork (.leaf 0x6afcdc7)
      (.leaf 0x13e84f79050411903c40c8fe12cc8a06))) (.fork (.fork (.leaf 0x4acc829)
      (.leaf 0x20ce83110524140cce)) (.fork (.leaf 0x1d3358ad60d)
      (.leaf 0x61c4f3b3c24e043720ccc3308cbb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2950a52) (.leaf 0x1bf06f98e0c3808dee374cdc636c8a4824707f0))
      (.leaf 0x175a58b905237e8a71)) (.fork (.leaf 0xe9f311cc33)
      (.leaf 0x48e910e2cc881c20487cc1f087ab))) (.fork (.fork (.leaf 0x126f08141c9)
      (.leaf 0x4980fd63aa8b25)) (.fork (.leaf 0x1e634a8d291) (.leaf 0xef22decb71)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17285c997245c89720) (.leaf 0x12b5)) (.leaf 0x7971e523c3cb882970930))
      (.fork (.leaf 0x13c94114fe1) (.leaf 0x20cc83110493cc4df637d0cc2))) (.fork (.fork
      (.leaf 0x4f6494f) (.leaf 0x127c374cb7b)) (.fork (.leaf 0x1d3766cd995)
      (.leaf 0x20c94124f2b3838dc9324c81f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2224887) (.leaf
      (words [0x9d065018f062817f, 0x1c006c81b106a01, 0x95023808d8206081, 0x36b88c2224482f0,
      0xf3b3ab8e0237f8df, 0xc504940fcfe23f50, 0x668d29a4a4518945, 0x1f946bb59a4])))
      (.leaf 0x14ba4e38db23218901)) (.fork (.leaf 0x13d12e74b2f) (.leaf
      (words [0xa23314cb02e3c80e, 0xf383cb8f093ab0e, 0x131048411904240d, 0x674fdd3762352a04,
      0x7e89f957985e5])))) (.fork (.fork (.leaf 0xa550884181)
      (.leaf 0x1e6a74f8dff37e0dee3740dc636f0db22548826)) (.fork (.leaf 0x174b4a6d255)
      (.leaf 0x129e464d1903f6cf3b3aa89ff)))) (.fork (.fork (.fork (.fork (.leaf 0x4a35289)
      (.leaf 0x187d)) (.leaf 0x7999d3a3804a7a2538822)) (.fork (.leaf 0x18653c14edd)
      (.leaf 0x45c913540fcfd13c4ccc53224b8e))) (.fork (.fork (.leaf 0xb77247c893)
      (.leaf 0x6151852614184c)) (.fork (.leaf 0x1ab9619d855)
      (.leaf 0x1e71795d03f3cc4e043808dee3308cb628f895f25548282050812))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3350cd2)
      (.leaf 0x7e85e716fd9bf55db17625cc57264e1125a464d12c374881c1f387cc))
      (.leaf 0x19c26258f362ec482e)) (.fork (.leaf 0x6b34cc5) (.leaf 0x74d1d2a3c4cb82))) (.fork
      (.fork (.leaf 0x8ff1f4c751) (.leaf 0x5d80fff31e8b4e)) (.fork (.leaf 0x185f53654bb)
      (.leaf 0x8315e5d6bb5287412503c40d4dfb32e8b8f2decb6a20a0814)))) (.fork (.fork (.fork
      (.leaf 0x6fb5be9) (.leaf 0x1e7479a903b32e0b8c)) (.fork (.leaf 0x14f745cd119)
      (.leaf 0x6b24f063bf0ef52e10b712914a31))) (.fork (.fork (.leaf 0xc8328ac9c7)
      (.leaf 0xbb32ea49c7)) (.fork (.leaf 0x1e597005bf7) (.leaf 0x46441fb06fc1b3))))))

/-- A part of `db8_116`. -/
def db8_116_247 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d48750)
      (.leaf 0x62198844110a2a2410902090824007f01fa06cc177)) (.leaf 0x4ab918237f8cd22e98829)) (.fork
      (.leaf 0xccb2e7caf5) (.leaf 0x1e7140c8cb02e3cb7b))) (.fork (.fork (.leaf 0x75305dc16d)
      (.leaf 0xdc836f8db42de0afd)) (.fork (.leaf 0x20c3461d17d) (.leaf
      (words [0x5a2560947243c824, 0xcb7a2d08a3a26fc9, 0x6f8dbc36c8c882e4, 0x23838e0c3808df83,
      0x17144b50423cecef, 0x585e5d557124645, 0x6ff9af26bc1ac96b, 0x8321c00]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x4555151) (.leaf 0x1aca452113c3248b6b)) (.leaf 0x14ea5380d9328387b6))
      (.fork (.leaf 0x20bf37fcdf5) (.leaf 0x58b96242d208f0))) (.fork (.fork (.leaf 0x198f1fec7dd)
      (.leaf 0x83220b882c)) (.fork (.leaf 0x1be75cdd72d) (.leaf 0x414103f3bd4dfb3724cb1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e78b9c) (.leaf 0x1d2b)) (.leaf 0x14c652f0fee2cec7ba))
      (.fork (.leaf 0x17113214c7b) (.leaf 0x10251fa4753))) (.fork (.fork (.leaf 0x199d08b4205)
      (.leaf 0x6180db3)) (.fork (.leaf 0x1ac74efd3a1)
      (.leaf 0x6b04fec3bd0ef23724dbc32eccb02e30b822cc8a4f)))) (.fork (.fork (.fork
      (.leaf 0x198065f997c65e9978) (.leaf 0x4af12b23f549fc)) (.fork (.leaf 0x79bd03f)
      (.leaf 0x20c26b719b362115e64f50dfb207c7c2))) (.fork (.fork (.leaf 0x199724c490b)
      (.leaf 0x4a091563748b7a)) (.fork (.leaf 0x1e576b55ac9) (.leaf 0x103f3c4cdd33338cb1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x257895c2568958) (.leaf
      (words [0xb2065018b05f816a, 0x821a086020507dc1, 0xd702540918236088, 0xf224482f20688141,
      0xe0237c0c832ddc8f, 0x2503f3f88fd03cec, 0x668d99d462515d41, 0x7e51e7170019b0])))
      (.leaf 0xb522d209bf)) (.fork (.leaf 0x61d4b95) (.leaf 0x44fce9f323cc82))) (.fork (.fork
      (.leaf 0xea507041ad) (.leaf 0x49c8dc22da87e9)) (.fork (.leaf 0x1abf4a35277)
      (.leaf 0x6fd9aca40f8cba)))) (.fork (.fork (.fork (.fork (.leaf 0x53454cd) (.leaf 0x1730))
      (.leaf 0x12a84a78eab27f08d0)) (.fork (.leaf 0x7984f13) (.leaf 0x414d03f3cecf13))) (.fork
      (.fork (.leaf 0x112d23ec8c7) (.leaf 0x117a37d8cca2e7882620648121f307c21ee07ae)) (.fork
      (.leaf 0x1e69623586f) (.leaf 0x1d3d5d8573c5ce8ba92dfcb52))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3aacea9) (.leaf 0x40f8cc5)) (.leaf 0x58095f83fd0c7123b07c0)) (.fork
      (.leaf 0x110135f4d73) (.leaf 0x2de8a4d))) (.fork (.fork (.leaf 0xf0f201c785)
      (.leaf 0x1bec6b0103432c0cae)) (.fork (.leaf 0x20c3542d503)
      (.leaf 0x20c479d9e596b9503e40f0f2e3814db232e8b852dc4829)))) (.fork (.fork (.fork
      (.leaf 0x79dde71) (.leaf 0x3338cba3248c7e)) (.fork (.leaf 0x188d4615135)
      (.leaf 0x15143fb0fe03f78fdb3ab8b3c2840955))) (.fork (.fork (.leaf 0x126f28ec9ff)
      (.leaf 0x464919044b4fcd)) (.fork (.leaf 0x20cf752dd37) (.leaf
      (words [0x92063818905d016a, 0x81c806f41b206501, 0x8b821a08601f807d, 0x4233c829207c2360,
      0xc932ddca3727fc95, 0x451713bf8efc37c0, 0x668d7305ca929a4a, 0x833e0c3703dc00])))))))

/-- A part of `db8_116`. -/
def db8_116_248 : Bank ℕ :=
  .fork db8_116_246 db8_116_247

/-- A part of `db8_116`. -/
def db8_116_249 : Bank ℕ :=
  .fork db8_116_245 db8_116_248

/-- A part of `db8_116`. -/
def db8_116_250 : Bank ℕ :=
  .fork db8_116_242 db8_116_249

/-- A part of `db8_116`. -/
def db8_116_251 : Bank ℕ :=
  .fork db8_116_235 db8_116_250

/-- A part of `db8_116`. -/
def db8_116_252 : Bank ℕ :=
  .fork db8_116_220 db8_116_251

/-- A part of `db8_116`. -/
def db8_116_253 : Bank ℕ :=
  .fork db8_116_189 db8_116_252

/-- A part of `db8_116`. -/
def db8_116_254 : Bank ℕ :=
  .fork db8_116_126 db8_116_253

/-- The clauses of the refutation of the board 8_116. -/
def db8_116 : Bank ℕ :=
  db8_116_254

end RACatalog.S4N0.RA2997
