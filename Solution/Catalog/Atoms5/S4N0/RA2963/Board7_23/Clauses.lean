/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 7_23 of $2963_{3013}$

The board of the chart 23 of the far graphs on 7 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db7_23.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 7_23. -/
def board7_23 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc6318c6318c6318d, 0x828318c6318c6318, 0x7bd6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7bd6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7bd6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7bd6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7bd6,
        0xd0f7bdef7bdef7bd, 0x11244902906d6b5a, 0x784420bdef7bde42, 0xb5ad0f7bc2213def,
        0x8f7bc8922420cad6, 0x4420bdef7bdef210, 0xad6b5ad01109ef78, 0x7bdef7bc844a4110,
        0x20bdef7bdef79084, 0x2922d6b5ad021044, 0xdef7bde110921483, 0xbdef7bdef7908423,
        0x65244ad6b5ad0f7, 0xf7bdef0884f7bc29, 0xf7bdef7908423de, 0x420c848922d6b5ad,
        0xbdef784427bde210, 0x5ad0f7bc8423def7, 0xf7bc110a4844ad6b, 0xef7bdef788411082,
        0xdef7bc64211ef7bd, 0xfff2083e1789ef23, 0xffffffffffffffff, 0xf23def7bc6ffffff,
        0xffffff1045e2789e, 0xffffffffffffffff, 0x85ef23def7bc6fff, 0xfffffffff0889e27,
        0xffffffffffffffff, 0x2f13de47bdef7bc6, 0xffffffff9041fffe, 0xbc6fffffffffffff,
        0xffe4f13de47bdef7, 0xfffffffffff8822f, 0xef7bc6ffffffffff, 0x44fffe4f0bde47bd,
        0xffffffffffffff84, 0x7bdef7bc6fffffff, 0xfffffffe227bc8f, 0xfffffffffffffc82,
        0xc8f7bdef7bc6ffff, 0xc4117ffffffe427b, 0xffffffffffffffff, 0x17bc8f7bdef7bc6f,
        0xfffc2227ffffffe4, 0xc6ffffffffffffff, 0xffef791ef0bdef7b, 0xfc84107fffffffff,
        0xf7bc6fffffffffff, 0xfffffef791ef13de, 0xffffc8208bffffff, 0x3def7bc6ffffffff,
        0xffffffffef791ef1, 0xfffffffc41113fff, 0xef0bdef7bc6fffff, 0xfffffffffffef791,
        0xffffffffffc22213, 0x23de17bdef7bc6ff, 0xffffffffffffffef, 0x6fffffffc84107ff,
        0xfef23de27bdef7bc, 0xbfffffffffffffff, 0x7bc6fffffffc8208, 0xffffef23de27bdef,
        0x1113ffffffffffff, 0xdef7bc6fffffffc4, 0xfffffffef23de17b, 0xfc22213fffffffff,
        0xf13def7bc6ffffff, 0xffffffffffe47bc2, 0xe4107fffffffffff, 0xbc4f13def7bc6fff,
        0xfffffffffffffe47, 0xfffe208bffffffff, 0xe47bc4f0bdef7bc6, 0xffffffffffffffff,
        0xbc6fffe1113fffff, 0xffe8f7bc227bdef7, 0xffffffffffffffff, 0xef7bc62083ffffff,
        0xfffffe8f7bc427bd, 0xffffffffffffffff, 0x7bdef7bc61045fff, 0xffffffffe8f7bc41,
        0xffffffffffffffff, 0x889]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xea00000000000, 0x0, 0x0, 0x71400000000, 0x0, 0x0, 0x381800000, 0x0, 0x0,
        0x3c00040, 0x0, 0x800000000000000, 0x3c000, 0x0, 0x1400000000000, 0x1c0, 0x0,
        0xe000001800000000])⟩

/-- A part of `db7_23`. -/
def db7_23_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x15f057995dc45f0bdb))
      (.fork (.leaf 0x1d6537b4d75) (.leaf 0x14fe37f8d61343cba324d88f1058414f02e40a30264087)))
      (.fork (.fork (.leaf 0x5774937) (.leaf 0x2b924ea938d48a50df3dd8e9b235c085))
      (.leaf 0x1a1351bd467))) (.fork (.fork (.fork (.leaf 0x6fb5be7) (.leaf 0xcc)) (.fork
      (.leaf 0x45e516f) (.leaf 0x577147535c8d6a35a493424c08f1))) (.fork (.fork (.leaf 0xd632fecba3)
      (.leaf 0x51d4a9e24d00c10264085)) (.leaf 0x6a55929)))) (.fork (.fork (.fork (.fork
      (.leaf 0x437d0db) (.leaf 0xed7)) (.fork (.leaf 0x1d593d24edb)
      (.leaf 0x147651d11722f38bc62f10ba3))) (.fork (.fork (.leaf 0x13092a64a5d)
      (.leaf 0x3d4cbad25288ea04c40d7)) (.leaf 0x1ab559fd5d3))) (.fork (.fork (.fork
      (.leaf 0x18ab030c0af)
      (.leaf 0x75f5d667591bfb59755f251b546a4e9d30c45c90d23b50be92f44aa5271c933)) (.fork
      (.leaf 0x192d4e452fb) (.leaf
      (words [0xc82c40aad28d40d5, 0x91683b98edb3a50b, 0xc593054be12f24bb, 0xa4e493914e093204,
      0x6fc975])))) (.fork (.fork (.leaf 0x1d6b) (.leaf
      (words [0x4a247016103540c3, 0x4bec2a6ca9829209, 0xc353054be4f7035a, 0x45f817545d117424,
      0x7061a2]))) (.leaf 0x2cf57b95ec3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fbcbed)
      (.leaf 0x3820dfe37d0d292e70a34)) (.fork (.leaf 0x3aa4e9f)
      (.leaf 0x147451b930e4c30f553b4ceaa2c24a9f29988d7))) (.fork (.fork (.leaf 0x1c1b274c933)
      (.leaf 0xae2d6735921646)) (.leaf 0x2e5f54454f5))) (.fork (.fork (.fork (.leaf 0x3814159)
      (.leaf 0x1d7c75e9d76)) (.fork (.leaf 0xb945227) (.leaf 0xb3f2cf2b3a121b))) (.fork (.fork
      (.leaf 0x15c72fbcbdb) (.leaf 0x51a93034bd4bed2fa4a6223c40a30264085)) (.leaf 0x1ed16a5da29))))
      (.fork (.fork (.fork (.fork (.leaf 0x15d457495d057395cc) (.leaf
      (words [0xc42c80b1023c0091, 0xe9a37c0de62f1cb, 0xde13774871166431, 0x2b3a166059593824,
      0x2e51b3fecf]))) (.fork (.leaf 0x17e3436d01d) (.leaf 0x12242e8ca3523c40b7))) (.fork (.fork
      (.leaf 0x17cb) (.leaf 0x1d43)) (.leaf 0x64a57c9))) (.fork (.fork (.fork (.leaf 0x27348bf)
      (.leaf 0x15d64868d7635b0bde2f68bca2a78a9b28ec8f0)) (.fork (.leaf 0x2cf54e8d385)
      (.leaf 0x2e5cb96ae56))) (.fork (.fork (.leaf 0x598cdfb) (.leaf 0xbed2f78ba324d88f1028c099))
      (.leaf 0x59894fa4e489c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a48)
      (.leaf 0x37c0de63770ba2)) (.fork (.leaf 0x3a94e87) (.leaf 0x3aacdf7343cba32a7c8f1028c099)))
      (.fork (.fork (.leaf 0x249c91d) (.leaf 0x53ec14d)) (.leaf 0x522d479))) (.fork (.fork (.fork
      (.leaf 0x272c9caa7289c9a724) (.leaf 0x3800dfe)) (.fork (.leaf 0x5ebd20f) (.leaf 0x131)))
      (.fork (.fork (.leaf 0x4c3cbc9) (.leaf 0x1c1470393a04e7939c4c34f693b4ce9b))
      (.leaf 0x64a5925)))) (.fork (.fork (.fork (.fork (.leaf 0x4e8539f) (.leaf 0x15e05758bdd))
      (.fork (.leaf 0x3dc4f67) (.leaf 0x6a497b0486d2103d60f5237c08f12374143))) (.fork (.fork
      (.leaf 0x56e4a71) (.leaf
      (words [0xdd05840c1028c099, 0xcd762eb4a9e29d88, 0x98964857b0eac382, 0xe6fe967659996645,
      0x7b29d6]))) (.leaf 0x1ee559d55ef))) (.fork (.fork (.fork (.leaf 0x1e8d041c0d7)
      (.leaf 0x2e577b0cdfa35fcd6c2f6ca6628ec8f0)) (.fork (.leaf 0x1c154e8d30d)
      (.leaf 0x2b90706dbe9))) (.fork (.fork (.leaf 0x122937b4d29)
      (.leaf 0x167a437ceaa2f788f10584099)) (.leaf 0x2f78bd42f28ba2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3a6ce95) (.leaf 0x2e64b96ae504894b1e)) (.fork (.leaf 0x5eb4f45)
      (.leaf 0x1a923b4cbe92e8ca3b249c8f123740a3))) (.fork (.fork (.leaf 0x353ca3b)
      (.leaf 0x1ee9701d0de436cdf1275c161)) (.leaf 0x18ad577d5c9))) (.fork (.fork (.fork
      (.leaf 0x14fb0534091) (.leaf 0x59d150c4e909c9)) (.fork (.leaf 0x59fd3a7)
      (.leaf 0x1eda75c9c0a))) (.fork (.fork (.leaf 0x5f14be5)
      (.leaf 0x51a92f52fb4be92f64a3b23c4099)) (.leaf 0x2b93706dbe9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f657d7) (.leaf 0x1ab04070df53540bec2e8ca49271c92c24a00b7)) (.fork (.leaf 0x75bd0c7)
      (.leaf 0x5d617443600d512f8893424c88f1030c0a3))) (.fork (.fork (.leaf 0x7054a9f)
      (.leaf 0x17c2596938a4bfce9b28ec8f1235c0a30264085)) (.leaf 0x1d6d5f3574b))) (.fork (.fork
      (.fork (.leaf 0x27548f1) (.leaf 0x1a9324a0143)) (.fork (.leaf 0x174751bd457) (.leaf 0x932)))
      (.fork (.fork (.leaf 0x1a1135a4d5f) (.leaf 0x6f41bc63b54a9b))
      (.leaf 0x1a2863017583ba0aad))))))

/-- A part of `db7_23`. -/
def db7_23_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c)
      (.leaf 0x7b41d687001228)) (.fork (.leaf 0x2b8d3804ddd) (.leaf 0x343cba324d88f10288099)))
      (.fork (.fork (.leaf 0x174b24ec913) (.leaf
      (words [0xde2f60a71293c91c, 0xdfa37c4bf02fb0b, 0x3610ce4090f523d0, 0x2592522948492104,
      0xaa86a019245f617c, 0x2e67b3e6cf5ae2d]))) (.leaf 0x1a9d53ed469))) (.fork (.fork (.fork
      (.leaf 0x75bdd6d) (.leaf 0x7ba9ee87b51c114310f773b98e0935bcba32a88a4f24e80c1)) (.fork
      (.leaf 0x575517f) (.leaf 0x1a1a5d3d47f3a508f1))) (.fork (.fork (.leaf 0x407cbe9)
      (.leaf 0x6a4192864510324074de02c28a49)) (.leaf 0x1d7364e58b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4bed2f9) (.leaf 0x167254293a243489c9)) (.fork (.leaf 0x1eef3dcceeb)
      (.leaf 0xbd92e8c8f123580c1))) (.fork (.fork (.leaf 0x4e84a5f)
      (.leaf 0x4df0f583d48f443a6cbca)) (.leaf 0x1c1359d55dd))) (.fork (.fork (.fork
      (.leaf 0x1a9f053c0b9) (.leaf 0x4e593943838bdb29d89d4271c8eb053008e)) (.fork
      (.leaf 0x1a854de5305) (.leaf 0x7b8194859b139c4310ed32fe4bac))) (.fork (.fork
      (.leaf 0xedb35ccd0f) (.leaf 0x7b09a8e6a31a846a09a804850eab37c0bf72eb4a9f02e4087))
      (.leaf 0xae26b7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35b4d6b)
      (.leaf 0x653994464e8bf2)) (.fork (.leaf 0x15d73b54eab) (.leaf 0xeeb2a7c92923c48d605840a3)))
      (.fork (.fork (.leaf 0xadec9c1) (.leaf 0x2e527b5dec74314f5f3d60eeb)) (.leaf 0x1751579d5bf)))
      (.fork (.fork (.fork (.leaf 0x134d041c087) (.leaf 0x5d340a5)) (.fork (.leaf 0x54453a9)
      (.leaf 0x2c48b10))) (.fork (.fork (.leaf 0x59b4bd9) (.leaf 0x7aac0d7))
      (.leaf 0x2cff6acda8f)))) (.fork (.fork (.fork (.fork (.leaf 0x59ad669) (.leaf
      (words [0xc7297ca4f2374087, 0x137745990d03798b, 0x9593924e453874de, 0x5ed967659896605,
      0xe67b976b90ae297c, 0x2]))) (.fork (.leaf 0x6885035) (.leaf 0x1a1462b17442a708f1))) (.fork
      (.fork (.leaf 0x1a5f) (.leaf 0x4e288f104bc0c102dc0a30264085)) (.leaf 0x5d6d747))) (.fork
      (.fork (.fork (.leaf 0x26148dd) (.leaf 0xb3f939c486d218459d0d0383cbc42c44085)) (.fork
      (.leaf 0x4ea539f) (.leaf 0x1d827545c0b57813923d80edd28d49bf24d8933))) (.fork (.fork
      (.leaf 0x17c737bcd51) (.leaf 0xd502f78ba324d88f1028c099))
      (.leaf 0x4c112fa4bc116a3a68a5f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c84b1b) (.leaf 0x7001bf66fb0936)) (.fork (.leaf 0x130f3b4ce9b)
      (.leaf 0x40c901e3d54ee53b78ed435a8d602f94b092a6493724648f1))) (.fork (.fork
      (.leaf 0x1a67260c92d) (.leaf 0x701cd6e35a0b9d2a78a98)) (.leaf 0x1ee5542d489))) (.fork (.fork
      (.fork (.leaf 0xb99ee61) (.leaf 0x59596545949650)) (.fork (.leaf 0x7545211) (.leaf 0x2185)))
      (.fork (.fork (.leaf 0x14572fa4bd3) (.leaf 0x2fa4bd123c40a30264085)) (.leaf 0x1c0b6a8da13))))
      (.fork (.fork (.fork (.fork (.leaf 0x522d489) (.leaf 0xae5ab8cae09211)) (.fork
      (.leaf 0x545d0df) (.leaf 0x1ecd7af53864df13784dd931e4c68bca))) (.fork (.fork
      (.leaf 0x16612c84a73) (.leaf 0x146c5189458)) (.leaf 0x2cfd59f5657))) (.fork (.fork (.fork
      (.leaf 0x2b7b053c12f) (.leaf 0x7bb95044e9139c4c8cab227509c0252c8eb)) (.fork
      (.leaf 0x1ee34e8d323) (.leaf 0x3b9c936))) (.fork (.fork (.leaf 0x51bcd6f)
      (.leaf 0x43790d83dd8e0e2f7c161)) (.leaf 0x15de51d930e35b8931))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d8cf5d) (.leaf 0x2a74935)) (.fork (.leaf 0x688cee7) (.leaf
      (words [0xc42e8c93b23c48d6, 0x4d5e2fe4be92f44b, 0x1e947651593033d6, 0x262c15f0577148a5,
      0x7595a2a68618b])))) (.fork (.fork (.leaf 0x407ca4f) (.leaf 0x2e6048910de43290c643109d7))
      (.leaf 0x194359cd5c9))) (.fork (.fork (.fork (.leaf 0x1667053c09b) (.leaf 0x4338f6637f89c6))
      (.fork (.leaf 0x17d94e852ed) (.leaf 0x2acca3b))) (.fork (.fork (.leaf 0x6884bfb)
      (.leaf 0x4bd4be923c4099)) (.leaf 0x2ce575b5d59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x653d94b) (.leaf
      (words [0x7629989c723c4091, 0xbd82c78b1b2c24a, 0x7a8dd62fc0bde2f7, 0x943150283d14e963,
      0x38a4dd9224483d17, 0x295be53e14e04e91, 0xae2daa3653993659, 0x2e67b96ace9]))) (.fork
      (.leaf 0xb96d0d3) (.leaf 0x5d1cbe52a6891223c48d704bc0c3))) (.fork (.fork (.leaf 0x2a1d)
      (.leaf
      (words [0xd704bc0a30264085, 0xcbcb2a78a6223c48, 0x770d512fbcbe32f6, 0xb4e29178431901e3,
      0x5cf57255c151e146, 0x617c25d6965a5761, 0x7b09ebd75b9a8668, 0x2b83])))
      (.leaf 0x2b935f9d7ad))) (.fork (.fork (.fork (.leaf 0x516c91f)
      (.leaf 0x167659b1662543939c4e491682f78bdc2f48bc827508eb053c084)) (.leaf 0x519d45d)) (.fork
      (.fork (.leaf 0x1ab7383cd61) (.leaf 0xeab3578bde2e8c93623c4099)) (.leaf 0x6ac994a5f88f72))))))

/-- A part of `db7_23`. -/
def db7_23_2 : Bank ℕ :=
  .fork db7_23_0 db7_23_1

/-- A part of `db7_23`. -/
def db7_23_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x1a246869a1040b8bf7))
      (.fork (.leaf 0x1ed137c4d7f) (.leaf 0xd5e24d88f105840b9028c099))) (.fork (.fork
      (.leaf 0x59dc9d1) (.leaf 0x592550e4eb1229436cbd12e889d004bc085)) (.leaf 0x1a29522546d)))
      (.fork (.fork (.fork (.leaf 0x7055c0f) (.leaf 0xb3d921d3804de2)) (.fork (.leaf 0x5405173)
      (.leaf 0x7af5c104e0937848a521243690d238388f1))) (.fork (.fork (.leaf 0xead2f74bad)
      (.leaf 0x574946a4c09032358892c)) (.leaf 0x1c1365158ad)))) (.fork (.fork (.fork (.fork
      (.leaf 0x485520f) (.leaf 0x15ba51492ea3528915)) (.fork (.leaf 0x1ec73d2ceeb)
      (.leaf 0x4890f532e8ca6229748f1))) (.fork (.fork (.leaf 0x4db4a5d) (.leaf 0x3a7ce983a588d7))
      (.leaf 0x1bfb59755d7))) (.fork (.fork (.fork (.leaf 0x1a2503540b7)
      (.leaf 0xdfa343cba327548f0)) (.fork (.leaf 0x1a214c5d303) (.leaf 0x3b6cd722ab4aa52a6c93a)))
      (.fork (.fork (.leaf 0xa8acc67) (.leaf 0x5758bee2fa4bde2f3893623c4099)) (.leaf 0xb3aeb7b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3534d4b) (.leaf 0x544950853f91712f40a68)) (.fork
      (.leaf 0x14fd3d74e9f) (.leaf 0x15bc56ed5b851514504ba0eaa3530be82f98bdf2e74914235c099)))
      (.fork (.fork (.leaf 0x1ed726fc947) (.leaf 0xb93ece8ae01ee875b9bf248a52192f2c131))
      (.leaf 0x57155bb))) (.fork (.fork (.fork (.leaf 0x487c13b) (.leaf 0xb972e5ab95ae54)) (.fork
      (.leaf 0x51c5309) (.leaf 0xae32b86))) (.fork (.fork (.leaf 0x5784bdb)
      (.leaf 0x1a2462e95c951b946b514d0282fb0bd02f38b9c29cc099)) (.leaf 0x6a65a85)))) (.fork (.fork
      (.fork (.fork (.leaf 0x57c55ef) (.leaf
      (words [0xb2297ca4e050c087, 0xd5f3560bc72c2ca, 0x5990df40c8f773ab, 0xc5f017b64e453774,
      0xe67ae4da986a41a7, 0x2]))) (.fork (.leaf 0x649d029)
      (.leaf 0x2e5db942b9659f14f548490c82f708f1))) (.fork (.fork (.leaf 0x6494b15)
      (.leaf 0x7b09eb66a197c2596964656e94564e28ee53770ba229888ea235c12f028c085))
      (.leaf 0x6a1d7b9))) (.fork (.fork (.fork (.leaf 0x23ac8d7)
      (.leaf 0x598922948610d84338f443ab0dfe35fca9e28ec9c12454085)) (.fork (.leaf 0x2e5f4ead38f)
      (.leaf 0x7594f58))) (.fork (.fork (.leaf 0x175135d4d51)
      (.leaf 0x18ae62a95d8573d5be45f0eac3550bec29c4a4f24c4099))
      (.leaf 0x249891c24488ea23588bf)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2aa0aa62a90aa2) (.leaf 0x5f117ba5ec101d2f90914)) (.fork (.leaf 0x45bce9f) (.leaf
      (words [0xd627509d124648d7, 0xb092a90a7229249, 0x55cbe62f8cbde2f7, 0x148410db3d00eda3,
      0x74459195f1571d5c, 0x7191462e98b25f9d, 0x7551a906a01a7c64, 0xae59ebd])))) (.fork (.fork
      (.leaf 0x1949274491d) (.leaf 0x165a538138a2f60bc42c6ca35)) (.leaf 0x1d7b542d481))) (.fork
      (.fork (.fork (.leaf 0xb3a6ce5) (.leaf 0x4c3930c4c29308)) (.fork (.leaf 0x64a5227)
      (.leaf 0xb08))) (.fork (.fork (.leaf 0x4e4cbc7)
      (.leaf 0x68917425cf95ba51f946b515d2ea45c90242f90bd12470918)) (.leaf 0x652d937)))) (.fork
      (.fork (.fork (.fork (.leaf 0x146c51a94685199464) (.leaf 0x192e649191a409cbf0)) (.fork
      (.leaf 0x4e9d0df) (.leaf 0x4e0137d29788f1))) (.fork (.fork (.leaf 0x15ed2ab4a71) (.leaf
      (words [0x3524b091802dc0a3, 0x4d5e3530be82f38a, 0xba917245b8ea2377, 0x469f95ce56e92fe4,
      0x1a8]))) (.leaf 0x2b8b59cd64d))) (.fork (.fork (.fork (.leaf 0x3fc0eb)
      (.leaf 0xb3f6a2da7f93ad4e0d36c4da92194821167)) (.fork (.leaf 0x1eb74de531b)
      (.leaf 0x5394dd6))) (.fork (.fork (.leaf 0x4e0cde3)
      (.leaf 0x15d740c90294074ba32a7c8f1028c099)) (.leaf 0x57214604be1028356091d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b7cedd) (.leaf 0xeea3608ab225280d5)) (.fork (.leaf 0x62eceeb)
      (.leaf 0x7541c006fa16484e313184c38eea3b98e9b2f20ba32ac8a35251893623c4131))) (.fork (.fork
      (.leaf 0xdf12c74a3b) (.leaf 0x1ed64c790c63d88dfa2f780c3)) (.leaf 0x18c357bd5cb))) (.fork
      (.fork (.fork (.leaf 0x15d7030409b) (.leaf 0xdf03770ba2)) (.fork (.leaf 0x17594c8d2ef)
      (.leaf 0xb93ace6431c9be))) (.fork (.fork (.leaf 0x18f13124bef)
      (.leaf 0x51a92f52fb4be923c4099)) (.leaf 0x7addd4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x646d917) (.leaf 0x2e67ae4d0d927509d0)) (.fork (.leaf 0xae550dd)
      (.leaf 0x5d1973e579c93d24cc8f1235c0d5))) (.fork (.fork (.leaf 0x1ec32c4caaf)
      (.leaf 0x64b992c64a102437c4d583550bec)) (.leaf 0x2a2f5f9d7a7))) (.fork (.fork (.fork
      (.leaf 0x1389) (.leaf 0x1ec2594932337b0de235fcbc828d4946)) (.leaf 0x17bd53bd457)) (.fork
      (.fork (.leaf 0x1a893784d5f) (.leaf 0x1a9e6a7166b51a103037ecd6035788f1))
      (.leaf 0x6a319245ef121c3d30b13))))))

/-- A part of `db7_23`. -/
def db7_23_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c947) (.leaf 0x24548bb21848070ddb))
      (.fork (.leaf 0x2cff383cde3) (.leaf 0x70617e05d1d67b570491923c4099))) (.fork (.fork
      (.leaf 0x5edc913) (.leaf 0x16764ead2292e88a7704bc085)) (.leaf 0x1beb5395475))) (.fork (.fork
      (.fork (.leaf 0x7b1dec3) (.leaf 0x9ca27209c6)) (.fork (.leaf 0x165d48a517f)
      (.leaf 0x5d388f1))) (.fork (.fork (.leaf 0x12ef2fa4bc9) (.leaf 0x17ac2fa0be62e8cb0b24600a3))
      (.leaf 0x64ad915)))) (.fork (.fork (.fork (.fork (.leaf 0x4de5377) (.leaf 0x5cf8a9d)) (.fork
      (.leaf 0x2ce53d74f49) (.leaf 0x3d4cba323c48d6050c0c1))) (.fork (.fork (.leaf 0x14792a8ca69)
      (.leaf 0x6a79a9c59ad5ce4c092fe40c8dfb3588d5e2e8c92c24a40b7)) (.leaf 0x1d7b59cd5e7))) (.fork
      (.fork (.fork (.leaf 0x1c1105640c3) (.leaf 0x15d635a8935)) (.fork (.leaf 0x4c4d309)
      (.leaf 0x3758a34))) (.fork (.fork (.leaf 0xd7d) (.leaf 0x19365f810284074bee2fb0bad2a7c161))
      (.leaf 0xb3f6ced))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37b4deb)
      (.leaf 0x2b96ae32b82483cb0c)) (.fork (.leaf 0x16633d8ceab)
      (.leaf 0x75b9c006fa16483dc0ee63540ba72e8ca9c28ec936247091323c416104c40a3))) (.fork (.fork
      (.leaf 0xb97c9d5) (.leaf 0x1eda76090de4328ba22ab0a98)) (.leaf 0x17c959755c1))) (.fork (.fork
      (.fork (.leaf 0x13a90584085) (.leaf 0x6fcc0c3)) (.fork (.leaf 0x593537d) (.leaf 0x7adc0d5)))
      (.fork (.fork (.leaf 0x5d14be9) (.leaf 0x79e40d5)) (.leaf 0x7b0dbf3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x594964853c8dea2f38b9c2c6ca5d)) (.fork
      (.leaf 0x6a65033) (.leaf 0x54595143dc4bd22f388f1))) (.fork (.fork (.leaf 0x2abca9b)
      (.leaf 0x1ee87061a2465257544094aae2a60a4825280d5)) (.leaf 0x1c0b5f3d747))) (.fork (.fork
      (.fork (.leaf 0x43749d5) (.leaf 0x1382486cdf03770bc42eb4ab229248f12374085)) (.fork
      (.leaf 0x598d503) (.leaf 0xba6))) (.fork (.fork (.leaf 0x1917375cd55) (.leaf
      (words [0x3424708f10584099, 0x4bad2e8ca62293ca, 0x7e8d54343cbde2f6, 0x84eb12f44338eab3,
      0x194e571546]))) (.leaf 0x57515ca570117e3ab8a73)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f4cbd1) (.leaf 0x2e56b3bab8643449c6)) (.fork (.leaf 0x13833d2ce97)
      (.leaf 0xee53584bde2e8ca3b23c4099))) (.fork (.fork (.leaf 0x24ec931)
      (.leaf 0xae0dec359252293d54ba204bc085)) (.leaf 0x2b9554554e5))) (.fork (.fork (.fork
      (.leaf 0x2f2c087) (.leaf 0x6881a1e6869a18)) (.fork (.leaf 0xae05215) (.leaf 0x2b97))) (.fork
      (.fork (.leaf 0x537cbcf) (.leaf 0x56e946b4c512f545c90342ff0bd12eb4a6228d492c0264085))
      (.leaf 0x1d656a65a21)))) (.fork (.fork (.fork (.fork (.leaf 0x543550b)
      (.leaf 0x4850f44377012f)) (.fork (.leaf 0x59fd0df) (.leaf 0x5f60ba329c88f1))) (.fork (.fork
      (.leaf 0x5d3caa7) (.leaf 0x13023ab0e983a58d4c28d48d7050c0eb02dc0a30264085))
      (.leaf 0x59ed667))) (.fork (.fork (.fork (.leaf 0x29848bf) (.leaf 0x6fcd3834c3930c)) (.fork
      (.leaf 0x2b7b4e5537d) (.leaf 0x1c193824b9c2a70a34))) (.fork (.fork (.leaf 0x544ce0b)
      (.leaf 0x6454ed3355cba22ac8a4924c88f1)) (.leaf 0x15f052213203600947))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x40d502f) (.leaf 0xd83)) (.fork (.leaf 0x1be93d04ed3)
      (.leaf 0x1bfe5f817c24e312ea3b48d5e2fa4ba32988a3523c48dd050c0c1))) (.fork (.fork
      (.leaf 0x489cb1f) (.leaf 0x2e54b942b9648510d3431c9c0)) (.leaf 0x1a8959455cf))) (.fork (.fork
      (.fork (.leaf 0x177103d40a3) (.leaf 0x2e5f3d4c9bf252c0c1)) (.fork (.leaf 0x18b74c5d2f9)
      (.leaf 0x68557474c352f845a0a62))) (.fork (.fork (.leaf 0x6a44bfd)
      (.leaf 0x146a2fa4a4e23c4099)) (.leaf 0x2e67761dd65)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a3da8d) (.leaf 0xb982cf8ae410de43709d0)) (.fork (.leaf 0x4c7d167)
      (.leaf 0x62b55dd57592fa4be08f1))) (.fork (.fork (.leaf 0xb984b1b)
      (.leaf 0x12fe3a68a3b24648f1235c0a30264085)) (.leaf 0x2e675f957c7))) (.fork (.fork (.fork
      (.leaf 0x54149c7) (.leaf
      (words [0xce2c24a9a235c0c3, 0xdfa2f78bda2f60b, 0x8a520f45b901d3ab, 0x159715d753cd4ef4,
      0x700566]))) (.leaf 0x18c15225461)) (.fork (.fork (.leaf 0x1c0b37dcd6f)
      (.leaf 0x6a799364328f5d37e80a5)) (.leaf 0x13224c6130e45a8bc5))))))

/-- A part of `db7_23`. -/
def db7_23_5 : Bank ℕ :=
  .fork db7_23_3 db7_23_4

/-- A part of `db7_23`. -/
def db7_23_6 : Bank ℕ :=
  .fork db7_23_2 db7_23_5

/-- A part of `db7_23`. -/
def db7_23_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x175a5d417464080be5))
      (.fork (.leaf 0x1d83382cd75) (.leaf 0x64d97d95750ea8383cd4c2eb4b9d28ec93623c4161028c099)))
      (.fork (.fork (.leaf 0x1659) (.leaf 0x48a50de37dcde3293812f)) (.leaf 0x1a2151fd46b))) (.fork
      (.fork (.fork (.leaf 0x7005bfb) (.leaf 0x686cd5f2a8893a)) (.fork (.leaf 0x521d171)
      (.leaf 0x7ad9d5c4e0d30948388f1))) (.fork (.fork (.leaf 0xe952f14ba7)
      (.leaf 0x522147e51e11722f40a9e24d00c10264085)) (.leaf 0x1bed64558a9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45f917c45e9178) (.leaf 0x434cf6b)) (.fork (.leaf 0x1d833dccedd)
      (.leaf 0x10243b4cbe82f10ba323c48dd03040a3))) (.fork (.fork (.leaf 0x13232acca5f)
      (.leaf 0x537d16e3cfca66)) (.leaf 0x1be759255d7))) (.fork (.fork (.fork (.leaf 0x1937053c0af)
      (.leaf 0xb99deee7ba1d5070790de3ddcee6382cd72)) (.fork (.leaf 0x194b4ebd2fb)
      (.leaf 0x1eb970015d9538146e4c48de335c8d6c24f8936))) (.fork (.fork (.leaf 0x1ee7)
      (.leaf 0x57715c8570946b4e092f43a68bed2fa4bd92f38a9f298893624d08f1)) (.leaf 0x2e677bbdecd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bfb) (.leaf 0x4ea93a04e591672f18a5e)) (.fork
      (.leaf 0x148b3bacea1) (.leaf 0x2f2ca9f23c4099))) (.fork (.fork (.leaf 0x1d6f26fc93d)
      (.leaf 0x12294344dfe37c4ba2)) (.leaf 0x5415503))) (.fork (.fork (.fork (.leaf 0x3db4159)
      (.leaf 0xa8baa2ca8aaa26)) (.fork (.leaf 0xb97d229) (.leaf 0x3d00f3e))) (.fork (.fork
      (.leaf 0x15d12ff4bdf) (.leaf 0x167854413a84360e0827509d2)) (.leaf 0x69dda63)))) (.fork (.fork
      (.fork (.fork (.leaf 0x577d5d9) (.leaf 0xb202c68a4f)) (.fork (.leaf 0x62ed027)
      (.leaf 0x4e1cf452e8c8f1))) (.fork (.fork (.leaf 0x62ecaad) (.leaf 0xe9)) (.leaf 0x688d759)))
      (.fork (.fork (.fork (.leaf 0x358c92d) (.leaf 0xb9513834338dfe3788a9e2970a3b23c0085)) (.fork
      (.leaf 0x2e5d4e7538b) (.leaf 0xb9d))) (.fork (.fork (.leaf 0x3584d4d)
      (.leaf 0x576136a4d30e9635a0bd92a64a662920a3424c48d7)) (.leaf 0x59f15144eb10dc38309d1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0x4e413864df0bca))
      (.fork (.leaf 0x3d5ce87) (.leaf
      (words [0x49275891923c48d7, 0x8bd92abcaa429dca, 0x780d572f98be32f7, 0xb3d00eea3ba0eda3,
      0x5c2570521043790d, 0xd975a5d115f15719, 0x69f191c64517e75e, 0xae59ebd7591d62])))) (.fork
      (.fork (.leaf 0x636491d) (.leaf 0x16524e08de2)) (.leaf 0x1d6553cd479))) (.fork (.fork (.fork
      (.leaf 0xae2eb89) (.leaf 0xf583d50f52)) (.fork (.leaf 0x18bf) (.leaf 0x2b8b))) (.fork (.fork
      (.leaf 0x4c84bcb) (.leaf 0xa3423c40a30264085)) (.leaf 0x2cf9653d91f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x145851594545149450) (.leaf 0x22ec8610ddb)) (.fork (.leaf 0x131d)
      (.leaf 0x486cea12e8ca3523c48d6))) (.fork (.fork (.leaf 0x574ca77) (.leaf 0x15ca51892fa))
      (.leaf 0x598564d))) (.fork (.fork (.fork (.leaf 0x1ed7053c0d7)
      (.leaf 0x68617e6383cd7f357cd582fe0ba2)) (.fork (.leaf 0x1d694e35319) (.leaf 0x59dca70)))
      (.fork (.fork (.leaf 0x4c04d61) (.leaf 0x575901e2f78ba32a7c93623c4099))
      (.leaf 0x57014584bc10203540913))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ab8eac3aa8ea8) (.leaf 0x117e3ab8bde29d8099)) (.fork (.leaf 0x5f4cf63)
      (.leaf 0x1ecc7af1be8537d2102abc93624d08f1))) (.fork (.fork (.leaf 0xd772a9ca3b)
      (.leaf 0x75452143770aa5)) (.leaf 0x18b757a55c9))) (.fork (.fork (.fork (.leaf 0x15bb028c099)
      (.leaf 0x3500c0)) (.fork (.leaf 0x17474c352ef) (.leaf 0x1a206879a1a))) (.fork (.fork
      (.leaf 0x62b4bf1) (.leaf 0x64797be4e452f545a103240bd01e3a60bfa2f98b1e2c70b142988a49))
      (.leaf 0x2e4f701dbfd)))) (.fork (.fork (.fork (.fork (.leaf 0x62bd8ad)
      (.leaf 0x2e67ae4d0db27509d0)) (.fork (.leaf 0xaded0c5)
      (.leaf 0x1ab364d98c05221474518cbce24f493323c48d7))) (.fork (.fork (.leaf 0x1d692c84aa5)
      (.leaf 0x4be10243a6ca3424648f1235c0a30264085)) (.leaf 0x1ebb5ecd759))) (.fork (.fork (.fork
      (.leaf 0x4c6493f) (.leaf 0x4e7138a4df137648a4bca2978a3b)) (.fork (.leaf 0x174f51fd459)
      (.leaf 0x1d6f))) (.fork (.fork (.leaf 0x1a233604d61)
      (.leaf 0xeab3578bde2eb0ba324d88f10304099)) (.leaf 0x69f99165eb920e3cf8b09))))))

/-- A part of `db7_23`. -/
def db7_23_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc935) (.leaf 0x7ba9d8270690da))
      (.fork (.leaf 0x2ce737dcde3) (.leaf 0xed335fcd152a78a3b2528936))) (.fork (.fork
      (.leaf 0x5d74915) (.leaf 0xae5ab8cae09229)) (.leaf 0x1ab5545546b))) (.fork (.fork (.fork
      (.leaf 0x761dd83) (.leaf 0x7b8139d35b0d682f70bca2f20a762988933030408e)) (.fork
      (.leaf 0x57cd17f) (.leaf 0x174e51fd46d35c88f1))) (.fork (.fork (.leaf 0x45f4bdd)
      (.leaf 0x51acbd12f2ca3423c40a30264085)) (.leaf 0x1ebd64658c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13184c593144c49310) (.leaf 0x13044be92f03a68a5f)) (.fork (.leaf 0x2b833d8cf41)
      (.leaf 0x6889a20686148951e946b))) (.fork (.fork (.leaf 0x5144a69)
      (.leaf 0x1ee87060eda382493a)) (.leaf 0x1d4f591d5e3))) (.fork (.fork (.fork
      (.leaf 0x1bc7044c0c1) (.leaf 0x167e59d950e4338dfa3578bdb2e70a9e27509d223ac161053c08e)) (.fork
      (.leaf 0x1a954e45305) (.leaf 0x37dcdd6))) (.fork (.fork (.leaf 0xf5d37d4d0f)
      (.leaf 0x1ab6437d0274074f76)) (.leaf 0xb96eced))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3604d7f) (.leaf 0x7619d7c75c8aa8)) (.fork (.leaf 0x16493d04eab)
      (.leaf 0x2a7c91823c40a3))) (.fork (.fork (.leaf 0xb3dc9d1)
      (.leaf 0xb99ae5eb972cfeae59ed77b41d6e7041c0648a10dc37c4161)) (.leaf 0x17bd59555bf))) (.fork
      (.fork (.fork (.leaf 0x138d0514087) (.leaf 0x645412f)) (.fork (.leaf 0x575d30d)
      (.leaf 0x5f197bc5ec8be6))) (.fork (.fork (.leaf 0x2fb4be3) (.leaf 0x18d86338d59))
      (.leaf 0x2e676ad5a97)))) (.fork (.fork (.fork (.fork (.leaf 0x5d1d745)
      (.leaf 0x59893924bd92ec4598f763a68bc72e8caac297c8f0)) (.fork (.leaf 0x69f5035)
      (.leaf 0x1a245740bfd2f688f1))) (.fork (.fork (.leaf 0x6a44b1b)
      (.leaf 0xba228ec8f1235c14302dc0a30264085)) (.leaf 0x1bf75eed747))) (.fork (.fork (.fork
      (.leaf 0xf7127448d7) (.leaf 0x1ebc486d2144848f583d2ceeb37c0ba32c74b0b2ac8aac25288dd)) (.fork
      (.leaf 0x575d477) (.leaf 0x1d6e35d4aa328d0936))) (.fork (.fork (.leaf 0x17e3383cd51)
      (.leaf 0x2f78ba328ec93623c4161028c099)) (.leaf 0x51b146251611743a90a69)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f1cbc5) (.leaf 0x2e52b3aab8243149c2)) (.fork
      (.leaf 0x13233b9ce9b) (.leaf 0x15ce4078f553b94ede2f8cbde2c24aa229d891923c4099))) (.fork
      (.fork (.leaf 0x6a44929) (.leaf 0x594922948712184378ba229388d7)) (.leaf 0x2b8154054e5)))
      (.fork (.fork (.fork (.leaf 0x275c163) (.leaf 0x62b98ac62a98a8)) (.fork (.leaf 0x2a014865205)
      (.leaf 0x12e9))) (.fork (.fork (.leaf 0x51bcbd1)
      (.leaf 0x15ce51a93024be12f54090e963530be82f38bad28d48f1028c099)) (.leaf 0x688da1f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x53e54f3) (.leaf 0xbd429b008f)) (.fork (.leaf 0x598d0c5)
      (.leaf 0x489121c48692112e8c8f1))) (.fork (.fork (.leaf 0x59e4a71)
      (.leaf 0x7541a7c5eb14e03d10ddc28d08f1050c10703540c102dc0a30264085)) (.leaf 0x2e6559f565f)))
      (.fork (.fork (.fork (.leaf 0x2e4f053c145) (.leaf 0x7b0d5d74e98bda2e888f0)) (.fork
      (.leaf 0x2a2f4eb5371) (.leaf 0x2abc936))) (.fork (.fork (.leaf 0x53e4df1)
      (.leaf 0x4078a9f24d88f1028c099)) (.leaf 0x15e251e931235c893d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x408101e407101a) (.leaf 0x9c3)) (.fork (.leaf 0x6a24f49)
      (.leaf 0x1bf26fa130e3d60f443a6cbc82eb0ba328d48f1035c0c1))) (.fork (.fork (.leaf 0x2c7ca4f)
      (.leaf 0xb99deee701922943490ca43210284074f76383cd612f10a3b275c93604c4085))
      (.leaf 0x1a15577d5d3))) (.fork (.fork (.fork (.leaf 0x173f030c0a3) (.leaf 0x7b3cf593b98edb))
      (.fork (.leaf 0x4bfd2f5) (.leaf 0x24b091d))) (.fork (.fork (.leaf 0x69fcbf7)
      (.leaf 0x1c016fa0f443b4c932)) (.leaf 0x2e5775ddd63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6885a1f) (.leaf
      (words [0x283aa0bf029c4099, 0x95ba45e103240c10, 0x9855ca57195c4570, 0xe652992459fd6755,
      0xae2d94]))) (.fork (.leaf 0x436d0c7) (.leaf 0xa9b23c40c1))) (.fork (.fork (.leaf 0xb3b4b15)
      (.leaf 0x6891a22522546b)) (.leaf 0x2ced5f657bd))) (.fork (.fork (.fork (.leaf 0x5224949)
      (.leaf 0x48a4bdc2e888f0)) (.leaf 0x18b75205461)) (.fork (.fork (.leaf 0x1bf7378cd6f) (.leaf
      (words [0xf1053c0c002dc0a5, 0x8a9e2a60a3b25208, 0x7c4d61343cbde2e9, 0x6ac1a9c3dd8df73,
      0x1ed]))) (.leaf 0x2ac8aa82a78a4e))))))

/-- A part of `db7_23`. -/
def db7_23_9 : Bank ℕ :=
  .fork db7_23_7 db7_23_8

/-- A part of `db7_23`. -/
def db7_23_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88b8) (.leaf 0x7ad9d4e6f9920e))
      (.fork (.leaf 0x3784dd7) (.leaf
      (words [0x71293c8f1235c161, 0x8d612f88bdf2e98a, 0xdd8f663d54e0a37e, 0xb59b15ba56e10353,
      0xa926a419365f8167, 0x6ac1a9e6a61])))) (.fork (.fork (.leaf 0x173f24cc913) (.leaf
      (words [0xa22c4ca4f275c085, 0x50da4314f452f44b, 0x4454ef4eb137d48a, 0x6b3bab9564516495,
      0x2cf]))) (.leaf 0x1a8d53b546b))) (.fork (.fork (.fork (.leaf 0x7555d4f)
      (.leaf 0x3ba0ee63b6cba7)) (.fork (.leaf 0x56ed179) (.leaf 0x5d38ee43604d6d35448f1))) (.fork
      (.fork (.leaf 0x3154bad) (.leaf
      (words [0x9e2a7093424c08dd, 0x103235b0bf92f1ca, 0xc8130c4bf92fc45a, 0x862a974257714744,
      0x1a2]))) (.leaf 0x1d6964b58b1)))) (.fork (.fork (.fork (.fork (.leaf 0x4895223)
      (.leaf 0x57a14804c6093b)) (.fork (.leaf 0x1edb3d7ceeb) (.leaf 0x1ec553a1489))) (.fork (.fork
      (.leaf 0x138d2c74a5f) (.leaf 0x3a7cd5e2e88a6228ec8d7050c12f044c0d503040b70264085))
      (.leaf 0x1bff597d5df))) (.fork (.fork (.fork (.leaf 0x1a7f04bc0b7)
      (.leaf 0x17d853e8dfa343cbdb2eb0ba323c014d)) (.fork (.leaf 0x1a2b4c85303)
      (.leaf 0x686975a2fb0be82eb0a99))) (.fork (.fork (.leaf 0x2e4b)
      (.leaf 0x3ddce0e37acd7f35d8d6c2e9cb9c2a78a342528948050c0c0)) (.leaf 0xb94eb83))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3564d57) (.leaf 0x59e166e599117b2f60a70)) (.fork
      (.leaf 0x15113dc4e9f) (.leaf 0x2e8ca9f23c48d6))) (.fork (.fork (.leaf 0x1eed275494b)
      (.leaf 0xb9390c9)) (.leaf 0x1745577d5bf))) (.fork (.fork (.fork (.leaf 0x12fd02e4085)
      (.leaf 0x53ac091)) (.fork (.leaf 0x53ed393) (.leaf 0xae4ab90))) (.fork (.fork
      (.leaf 0x591cbd9) (.leaf 0x6f1c0c1)) (.leaf 0x2ce96a85a8d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x595d653) (.leaf 0x16624e48f633a848dd)) (.fork (.leaf 0x19494365025)
      (.leaf 0x146a2fdcbcf23c40b7))) (.fork (.fork (.leaf 0x6864aa9)
      (.leaf 0xa3b23c48dd04bc0b70264085)) (.leaf 0x6a657c9))) (.fork (.fork (.fork
      (.leaf 0xed524d48dd) (.leaf 0x1392383cd0f28ec8f02374085)) (.fork (.leaf 0x4e7539b)
      (.leaf 0x7609c0b3b70edb3b4caac2a60a3526fc933))) (.fork (.fork (.leaf 0x17ad3764d51)
      (.leaf 0x355cd542f78ba328ec93624648f105840c1028c099)) (.leaf 0x40c10264070a49)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c30b0a2c20b06) (.leaf 0x64a191e6451029)) (.fork
      (.leaf 0x4bb4e97) (.leaf 0x1a7c3584d503538bf82e8caa224c091c244c8f1235c0b7))) (.fork (.fork
      (.leaf 0x1a1924ec929) (.leaf 0x594538d48a4f442e88a4e0264085)) (.leaf 0x1ec353bd48b))) (.fork
      (.fork (.fork (.leaf 0xb3fecfd) (.leaf 0x52294885219484)) (.fork (.leaf 0x6a05211)
      (.leaf 0xa77))) (.fork (.fork (.leaf 0x4e9cbc5)
      (.leaf 0x1a1862b15f057815cf572547f51ad4634c390283600bef2f1494a)) (.leaf 0x1beb6a0da15))))
      (.fork (.fork (.fork (.fork (.leaf 0x51dd471) (.leaf 0x2e5eb3d90dd)) (.fork (.leaf 0x1483)
      (.leaf 0x12293d4cba323c48d6))) (.fork (.fork (.leaf 0x58eca73) (.leaf
      (words [0x4a24508d703540a3, 0xbe82f38b9d29989, 0xd10ea137c4d4e353, 0xc53cd45640c8f583,
      0xbfa6fc99285f097a, 0x7b29d506ff1]))) (.leaf 0x2cf359cd655))) (.fork (.fork (.fork
      (.leaf 0x25ef058c107) (.leaf 0x2e56b3b14fb53813ad4e0cde23770bc82f18b1427208f0)) (.fork
      (.leaf 0x1ed14e3d31b) (.leaf 0x2e5f3d4c9bf24d80c1))) (.fork (.fork (.leaf 0x4e9ce09)
      (.leaf 0x40cd01d2f78ba32a7c93623c4099)) (.leaf 0x574946a4c090323588927))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d14f41) (.leaf 0x8be)) (.fork (.leaf 0x64b4f55)
      (.leaf 0x51d94714c693164c153024bd4eda3530bfc2fe4bdc2e8cab328d493e24708f1))) (.fork (.fork
      (.leaf 0x3ba4ab1) (.leaf 0x7b7daa8688950b522546b)) (.leaf 0x192f597d5c9))) (.fork (.fork
      (.fork (.leaf 0x164704bc099) (.leaf 0x10de4328a4e)) (.fork (.leaf 0x17bd4e152ef)
      (.leaf 0x117a45c1166))) (.fork (.fork (.leaf 0x64a4bed) (.leaf 0x4bd4bed2fa4a3423c4099))
      (.leaf 0x2b7b75cdd4f)))) (.fork (.fork (.fork (.fork (.leaf 0x193a64e193664d1932)
      (.leaf 0x2b836a797b25eb97ac4328f5e3d04dfa)) (.fork (.leaf 0xb3d50d3)
      (.leaf 0x5d155dd56e08f1))) (.fork (.fork (.leaf 0x7b84aaf) (.leaf
      (words [0xf1235c0a30264085, 0x4be32f2ca4f28ec8, 0x34901e3dc0f45354, 0x25ecd75a51ad20e4,
      0xae5ab7a7b097d]))) (.leaf 0x2b835f3d7ad))) (.fork (.fork (.fork (.leaf 0x4e9c9d1)
      (.leaf 0x4e4d2292eb08f0)) (.leaf 0x17d35405457)) (.fork (.fork (.leaf 0x1a9d37d4d5f)
      (.leaf 0x6ac17d84344dfe37ecd61343cba323c40b7)) (.leaf 0x6a419285f00b1f))))))

/-- A part of `db7_23`. -/
def db7_23_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x272c9c9) (.leaf 0x1eaa7a81e967a30ee9))
      (.fork (.leaf 0x2e5f383cded) (.leaf 0xd0f2e8ca9f23c4161028c099))) (.fork (.fork
      (.leaf 0x17d326fc919) (.leaf 0x51940b7)) (.leaf 0x1c13542d475))) (.fork (.fork (.fork
      (.leaf 0x7b6ded7) (.leaf 0xc4c3128c48)) (.fork (.leaf 0x59cd17f) (.leaf 0x1214))) (.fork
      (.fork (.leaf 0x13012fe4bc7) (.leaf 0x2e88a3423c40a30264085)) (.leaf 0x2b8364e591b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x1a9664b97c64898b1b)) (.fork
      (.leaf 0x2e5f3dccf53) (.leaf 0x1ec359714f43d54f443cfcdd62e8ca98298c93a23c40c1))) (.fork
      (.fork (.leaf 0x14f52c74a69) (.leaf 0x4e092144848ea82f78ba228ec8dd050c12f))
      (.leaf 0x1ec159455ed))) (.fork (.fork (.fork (.leaf 0x1d5104c40cd) (.leaf 0x1509)) (.fork
      (.leaf 0x1bf74e1d30b) (.leaf 0x16533d20ea8))) (.fork (.fork (.leaf 0x35e4d29)
      (.leaf 0xbde2f64a9f24d893123c4099)) (.leaf 0xb99ee55))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3804dff) (.leaf 0x2cf8b3bace4486cb10)) (.fork (.leaf 0x167d3dd4ead)
      (.leaf 0x5f812f53ba4ed23560bf92fa4ba32ac8a6228d092923c48dd))) (.fork (.fork (.leaf 0x2f64a71)
      (.leaf 0x1ee94378df12f789d724ec9320584099)) (.leaf 0x17e559fd5bf))) (.fork (.fork (.fork
      (.leaf 0x146902e4091) (.leaf 0x75bc14f)) (.fork (.leaf 0x59b539f) (.leaf 0x5758935))) (.fork
      (.fork (.leaf 0x5eb4be5) (.leaf 0x6e540c3)) (.leaf 0x7bbdc1f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ef57bb) (.leaf 0x923)) (.fork (.leaf 0x1ab3436d031)
      (.leaf 0x68695c94be08f1235c0b7))) (.fork (.fork (.leaf 0x1bf72c4ca9f)
      (.leaf 0x15ce56e92fa4be11783aa0d58293c8f1)) (.leaf 0x1d535ecd74f))) (.fork (.fork (.fork
      (.leaf 0x24c48eb) (.leaf 0x122248612144848f583d10df03780bad2924087)) (.fork (.leaf 0x59ed50f)
      (.leaf 0x150f))) (.fork (.fork (.leaf 0x192d37b4d57) (.leaf
      (words [0x3424708f10304099, 0x8bd92a78a5e293c9, 0xa88e98382ce08357, 0x551d8f773b50eab3,
      0x685173e57395c]))) (.leaf 0x1a1a62c974a3b68aa3)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2fa0be62f90be2) (.leaf 0x2e64b3f2b94436c9d4)) (.fork (.leaf 0x13993d84e99)
      (.leaf 0x3584be62f94ba323c4099))) (.fork (.fork (.leaf 0x6fdc937) (.leaf 0x59e917f437c161))
      (.leaf 0x2e4f53ed4f3))) (.fork (.fork (.fork (.leaf 0x318411d) (.leaf 0x7001bfe6ff1bfa))
      (.fork (.leaf 0xb3ad21d) (.leaf 0x37dcddd))) (.fork (.fork (.leaf 0x15bb2f8cbd9)
      (.leaf 0x2fb4bd123c40a30264085)) (.leaf 0x1eb96a15a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57055bb) (.leaf 0x10d5)) (.fork (.leaf 0x5ef501f)
      (.leaf 0x2cf648910da409cf713d7cba328d48f1))) (.fork (.fork (.leaf 0x5edcb13) (.leaf 0x109))
      (.leaf 0x62c5751))) (.fork (.fork (.fork (.leaf 0xa9f24cc8bf)
      (.leaf 0x1bf34c3921a37e8bdf2eb0a9e2a6493723c0085)) (.fork (.leaf 0x2ce94e65385)
      (.leaf 0x2e9c160))) (.fork (.fork (.leaf 0x575cd6d) (.leaf 0x3aacd0f2eb4ba329cca4f2358087))
      (.leaf 0x59594ee4e18de6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x432d0c7)
      (.leaf 0xdf9)) (.fork (.leaf 0x1c113da4ed3) (.leaf 0x5f810243838e013584d0f2fdcbe424708f1)))
      (.fork (.fork (.leaf 0x4bbca63) (.leaf 0x56e92ea3528be32f3c918)) (.leaf 0x1a99597d5d3)))
      (.fork (.fork (.fork (.leaf 0x17c3050c0a3) (.leaf 0x2e607bbdecd48989d5)) (.fork
      (.leaf 0x19154ded2f5) (.leaf 0x1ecc68896484e0937c4c4d1713b6cbda2c40a9b2988a5e))) (.fork
      (.fork (.leaf 0x1bef) (.leaf 0x1bed577d4e04de0d6f)) (.leaf 0x2b8d7b85ebd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6aa5aa7) (.leaf 0x14865210949)) (.fork (.leaf 0x1391489d169)
      (.leaf 0x35fc94524f493323c40c0))) (.fork (.fork (.leaf 0xd4b2f8cb9d)
      (.leaf 0x12fe28d08f1235c0a30264085)) (.leaf 0x688d8c1))) (.fork (.fork (.fork
      (.leaf 0x56e4913) (.leaf 0x1a7c6450f492ff0b0b)) (.leaf 0x192d53e5463)) (.fork (.fork
      (.leaf 0x1c1f382cd6f) (.leaf 0x3584d0f2f7893623c4099)) (.leaf 0x148451e947045b8bd1))))))

/-- A part of `db7_23`. -/
def db7_23_12 : Bank ℕ :=
  .fork db7_23_10 db7_23_11

/-- A part of `db7_23`. -/
def db7_23_13 : Bank ℕ :=
  .fork db7_23_9 db7_23_12

/-- A part of `db7_23`. -/
def db7_23_14 : Bank ℕ :=
  .fork db7_23_6 db7_23_13

/-- A part of `db7_23`. -/
def db7_23_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x17585d397444078be3))
      (.fork (.leaf 0x1d6f37dcd75) (.leaf 0x167b577d0d0383cdf735bca9e28ec9bf))) (.fork (.fork
      (.leaf 0x57c4949) (.leaf 0x6aa13a94e0537d48a50ca431901d3dc0df12e88085))
      (.leaf 0x1a1551d546d))) (.fork (.fork (.fork (.leaf 0x6fddbf1) (.leaf 0x1d5b)) (.fork
      (.leaf 0x51c516f) (.leaf 0x7b4548051d48f1))) (.fork (.fork (.leaf 0x375cb9d)
      (.leaf 0x596938a45f8f443aace9b2f38bca2e70b1e2c50b0929d8a6223c4099)) (.leaf 0x62cd8a9))))
      (.fork (.fork (.fork (.fork (.leaf 0x45d117245c116e) (.leaf 0xf57)) (.fork
      (.leaf 0x1d6f3d7cedd) (.leaf 0x3b4cbe82e8ca6223c48dd03040a3))) (.fork (.fork
      (.leaf 0x13192a94a63) (.leaf 0x7bb9eb668a52f84328f533cfcdf12fe8bf82ac8a5d02dc0a3))
      (.leaf 0x57b55d7))) (.fork (.fork (.fork (.leaf 0x190504740af) (.leaf
      (words [0xef2fa4ba72c4caae, 0xdfe35c8d5e2ff0b, 0x86d0273d64ee63b9, 0x253a13a74e292264,
      0xd6e5f0975459215f, 0xf1ecc7b29d7675c9, 0xb99ee54b3]))) (.fork (.leaf 0x193b4e5d2fb) (.leaf
      (words [0x132ab493a050c0d5, 0x8ee42f20bc42eb0b, 0xbf92fc48711683ba, 0x254394e84eb13174,
      0xbf268699245d6965, 0xb95deca7561])))) (.fork (.fork (.leaf 0x1ebf) (.leaf 0x51a8be923c4099))
      (.leaf 0x2e4d7b55ecb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fe4bf7)
      (.leaf 0x43610ce4310a48)) (.fork (.leaf 0x14793b74e9f) (.leaf 0x3584ba323c4099))) (.fork
      (.fork (.leaf 0x741c93b) (.leaf 0xb3f2b9448a50de)) (.leaf 0x54154fb))) (.fork (.fork (.fork
      (.leaf 0x3d14131) (.leaf 0x7b41ece7b31eca)) (.fork (.leaf 0xb955229)
      (.leaf 0x10ce37f8d5e28ec9c6))) (.fork (.fork (.leaf 0x15cf2fdcbd9)
      (.leaf 0x1a1662a95d357395ba518530c4be8ea835b0d6a2a78a7624d80b90264085))
      (.leaf 0x1edf6a9da25)))) (.fork (.fork (.fork (.fork (.leaf 0x574d5d1) (.leaf
      (words [0xf2eb4a5f2460087, 0xeac3a88e983588d, 0xde13774bd91663d1, 0x659816564e453874,
      0x5f017b]))) (.fork (.leaf 0x62ad027) (.leaf 0x4890ba328d48f1))) (.fork (.fork
      (.leaf 0x62b4a9f) (.leaf 0xe1)) (.leaf 0x685573f))) (.fork (.fork (.fork (.leaf 0x2fdc927)
      (.leaf 0x15d64868ed335d8d6c2f78bda2f28a9e28ec8f0)) (.fork (.leaf 0x2cff4e9d381)
      (.leaf 0x4890b1a))) (.fork (.fork (.leaf 0x59dce0b) (.leaf 0x57495c856f917c3ab0a76))
      (.leaf 0x59d150c4e910d438109c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x298ca5d) (.leaf 0x12244869210)) (.fork (.leaf 0x3b5ce87)
      (.leaf 0x13134c3930c45a0bc7))) (.fork (.fork (.leaf 0x18b124fc91f) (.leaf 0x260084))
      (.leaf 0x1d515395481))) (.fork (.fork (.fork (.leaf 0xae0eb7f) (.leaf 0x3b50ed2)) (.fork
      (.leaf 0x5f05229) (.leaf 0x191d))) (.fork (.fork (.leaf 0x4c5cbcb)
      (.leaf 0x1a18573d3174c0d3004bf92fc35c8a6724f893a)) (.leaf 0x2ce964e5927)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13ae4eb13aa4ea13a6) (.leaf 0x63098b862b8bed)) (.fork (.leaf 0x4bd5025)
      (.leaf 0x1d65597138c4e29222459cdf037a8d75))) (.fork (.fork (.leaf 0x570ca71)
      (.leaf 0x1d6e6a11a7e69f1a246840e0b35d8d722ff0bf624b00b7)) (.leaf 0x1eef59fd5ef))) (.fork
      (.fork (.fork (.leaf 0x1ec304ec0d7) (.leaf 0x5d115e756f95ba51593234078d4e2f94915)) (.fork
      (.leaf 0x4c6d319) (.leaf 0x2b8675f5d51))) (.fork (.fork (.leaf 0x4bb4d4d)
      (.leaf 0x4378be82e8ca9f271891823c4161)) (.leaf 0x45e917045988eb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0x2eb0ba2)) (.fork (.leaf 0x5f04f53)
      (.leaf 0x7541a923d64ed237f8d61343cbe92e8cab2249c8f1237414303000a3))) (.fork (.fork
      (.leaf 0xd6b2a7ca3b) (.leaf 0x7ae1d816ff1bec59490de436cedd3aa0df129389d705840d7))
      (.leaf 0x18b1579d5c5))) (.fork (.fork (.fork (.leaf 0x1511058408f)
      (.leaf 0x1a8a5ee921a3d28b13)) (.fork (.leaf 0x173f4c2d2eb) (.leaf 0x4bc12ee4bb12ea))) (.fork
      (.fork (.leaf 0x5f64be5) (.leaf 0x573d46a51a12fa40c8be92f60bd023c4099))
      (.leaf 0x2ce97025bf7)))) (.fork (.fork (.fork (.fork (.leaf 0x5f8d7e1)
      (.leaf 0x2e67ae4d7ce4871214483cba32c2c9c7)) (.fork (.leaf 0x761d0df)
      (.leaf 0x6ec9b9435b4931))) (.fork (.fork (.leaf 0x74e4aa3) (.leaf 0x4c092f84bb91683a60a62))
      (.leaf 0x1d7d5f6d74f))) (.fork (.fork (.fork (.leaf 0x4bf4929)
      (.leaf 0x59252183d04de02c248f0050c131)) (.fork (.leaf 0x175151e5453) (.leaf 0x1d51))) (.fork
      (.fork (.leaf 0x1a1b35ccd5f) (.leaf 0x3aacdfa3578bde2eb0ba324d88f10304099))
      (.leaf 0x1a2a630975a3ba8aaf))))))

/-- A part of `db7_23`. -/
def db7_23_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931) (.leaf 0x7b79d7670390ce))
      (.fork (.leaf 0x2b93383cddd) (.leaf 0x1c104888f5f3838d612f7cba2293c94a05840d5))) (.fork
      (.fork (.leaf 0x1757251c915) (.leaf 0x2cf6ae4167d59253ac48a50de4360f703a64e0f2e889d104bc085))
      (.leaf 0x1aa7541d467))) (.fork (.fork (.fork (.leaf 0x75f5d77)
      (.leaf 0x1eea7ba0e0935c8a4f252c0c1)) (.fork (.leaf 0x575d17f) (.leaf 0x147e2f388f1))) (.fork
      (.fork (.leaf 0x40ccbfd) (.leaf 0x485101f2f2cb082924a3b23740a3)) (.leaf 0x1d83653d8b1))))
      (.fork (.fork (.fork (.fork (.leaf 0x4c15303) (.leaf 0xd5e3550d4a3438a3b)) (.fork
      (.leaf 0x3d24f3f) (.leaf 0x3d4ce9f2e8c8f123580c1))) (.fork (.fork (.leaf 0x4e9ca5f)
      (.leaf 0x6a197c2596964656e94564e293764ba8e9e2fa0ba229988ea04bc0a3)) (.leaf 0x1c1b59fd5df)))
      (.fork (.fork (.fork (.leaf 0x32c0c1) (.leaf 0x5438dfa3578bdb2e8ca9e29989d4252c8eb053008e))
      (.fork (.leaf 0x1a8d4e15305) (.leaf 0x35c8937))) (.fork (.fork (.leaf 0xf453764d15)
      (.leaf 0x6fb1a8764718c262e975848510274078f583ba0df02fc0be32abca9f2474143))
      (.leaf 0xae56b7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35d4d73)
      (.leaf 0x7061c0e7010a98)) (.fork (.leaf 0x15ef3b9ceab) (.leaf 0x2a7c8f123580a3))) (.fork
      (.fork (.leaf 0xae5c9d7) (.leaf 0x2e607b5debd48a521237dcdf1)) (.leaf 0x17b3592d5bf))) (.fork
      (.fork (.fork (.leaf 0x137704bc085) (.leaf 0x62ec0d5)) (.fork (.leaf 0x57052f1)
      (.leaf 0x16485381378))) (.fork (.fork (.leaf 0x59ecbdb) (.leaf 0x6f440c1))
      (.leaf 0x2e5b6aada97)))) (.fork (.fork (.fork (.fork (.leaf 0x59d5673)
      (.leaf 0x17b04de121440c901e3d04eac3768dd83538d4c2c2ca492488091)) (.fork (.leaf 0x688d035)
      (.leaf 0x167a57515bf2ff4a7124508f1))) (.fork (.fork (.leaf 0x6a1cb11)
      (.leaf 0x23c40c102dc0a30264085)) (.leaf 0x1bf55ef5745))) (.fork (.fork (.fork
      (.leaf 0x3d4c8d7) (.leaf 0x4c78bde2a78a4e)) (.fork (.leaf 0x56ed453)
      (.leaf 0x1d6e3b4ce0b35c893d))) (.fork (.fork (.leaf 0x17d737fcd4b)
      (.leaf 0x3aacbde2e8ca3b24d891823c4161028c099)) (.leaf 0x51b146251611743a90a67)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e8cb9d) (.leaf 0x7b29ec07ad8944)) (.fork
      (.leaf 0x131b3b94e9b)
      (.leaf 0x18c263017d257615ca57090243dd8e0e343cbec2fa0a4f28ec9bf24dc91c))) (.fork (.fork
      (.leaf 0x6a1c927) (.leaf 0xb985229)) (.leaf 0x2b7b540d4df))) (.fork (.fork (.fork
      (.leaf 0x24b40b9) (.leaf 0x5d697585d59754)) (.fork (.leaf 0x7ae5211) (.leaf 0x914))) (.fork
      (.fork (.leaf 0x14692fe4bd1) (.leaf 0x15c656e946a4c092f545e8d4c2fb4bce28d49bf24b0099))
      (.leaf 0x1c196ac5a11)))) (.fork (.fork (.fork (.fork (.leaf 0x14ee53b14ea53a14e6)
      (.leaf 0xb3facf4b3a921b)) (.fork (.leaf 0x5755035)
      (.leaf 0x7b29d624e0d224488921137b0d692e8c8f1))) (.fork (.fork (.leaf 0x59b4a71)
      (.leaf 0x51dceda35b0d6a2a70a6925180c1)) (.leaf 0x2e5b59b565d))) (.fork (.fork (.fork
      (.leaf 0x2b93058c131) (.leaf 0xdfa2f6ca6728d48f0)) (.fork (.leaf 0x1eed4eb5323)
      (.leaf 0x3b48935))) (.fork (.fork (.leaf 0x521cd7f)
      (.leaf 0x6a017c259815df56fd5ba56e10334074d612fe0ba22a7c93624b0099))
      (.leaf 0x575946e4c18935))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dd8f743dc8f70)
      (.leaf 0x2acc947)) (.fork (.leaf 0x69f4f41) (.leaf 0x592138a3d4cee93a6cd0f2f28bc429988f1)))
      (.fork (.fork (.leaf 0x2aa4a4f) (.leaf 0x7b290c53d4cdf1275c0a3)) (.leaf 0x194d59fd5c9)))
      (.fork (.fork (.fork (.leaf 0x16790584099) (.leaf 0x2a78a4e28ec944)) (.fork
      (.leaf 0x17e74ebd2ed) (.leaf 0x18c26300bed2fa0be4))) (.fork (.fork (.leaf 0x688cbf9)
      (.leaf 0x2fa4bd929d8a3b23c4099)) (.leaf 0x2cff760dd5f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6855a13) (.leaf
      (words [0x3424c88f103340c1, 0xcaa22a789c724f89, 0xa0e0f3600bef2f6, 0x65725463436d0ce4,
      0x15f057a15e]))) (.fork (.leaf 0xb97d0df) (.leaf 0x5d18be32a688f1235c0d5))) (.fork (.fork
      (.leaf 0xae24b09) (.leaf
      (words [0xd703040a30264085, 0xcbcb28ec91923c48, 0xd14e9f2fdcbef2f8, 0xb43790c6409cf703,
      0xab66ac1a7e5f8146, 0xb2b96ae42b7a7b09, 0x2e60b3]))) (.leaf 0x5f057bd))) (.fork (.fork (.fork
      (.leaf 0x51d4937) (.leaf 0x48a50d027508f00304099)) (.leaf 0x18ad51d5463)) (.fork (.fork
      (.leaf 0x1be93764d6b) (.leaf 0x1c0b68598c062e975a5d610ce3d98f5e35fcba62a6c8f1058c0a5))
      (.leaf 0x94624f0932))))))

/-- A part of `db7_23`. -/
def db7_23_17 : Bank ℕ :=
  .fork db7_23_15 db7_23_16

/-- A part of `db7_23`. -/
def db7_23_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x1a286879a1440c8bf9))
      (.fork (.leaf 0x1ee13804d7f) (.leaf 0xd5e2e8c93623c4161028c099))) (.fork (.fork
      (.leaf 0x59f49d7) (.leaf
      (words [0xce2e88a4f275c929, 0xcf743d78f52383cb, 0x44550348a50c5409, 0x6aa5a9e64917d85,
      0x2b95ae2dab]))) (.leaf 0x1a85538546d))) (.fork (.fork (.fork (.leaf 0x707dc19)
      (.leaf 0x1c0b3d8c9bf)) (.fork (.leaf 0x5435173)
      (.leaf 0x57bd5e751dd3194c24d8135d4bdc2f6cbcf24e893323c40c0))) (.fork (.fork (.leaf 0x3b54bad)
      (.leaf
      (words [0x3423c48dd0584099, 0xb9c2c24a9e29a4a, 0x5fcd7635b0bfc2f4, 0x43a6ce0e37c0deb3,
      0x45c4ea117f409d02, 0x1d6e5d095cf51a9]))) (.leaf 0x62f58b3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x486d219) (.leaf 0x57294624be891f)) (.fork (.leaf 0x1ecd3d64eeb)
      (.leaf 0xbd82f10ba323c40c1))) (.fork (.fork (.leaf 0x13812c44a5d)
      (.leaf 0x6a197c25eb965a59194564e293763a78d4c2fa0ba22c28a662924a3b23a80a3))
      (.leaf 0x1bff59755d7))) (.fork (.fork (.fork (.leaf 0x1a4103d40b7)
      (.leaf 0x1aa85f614fa4314dfa343cbdb2eb0ba323c014d)) (.fork (.leaf 0x1a234c8d303)
      (.leaf 0x1ecb2ab40d5))) (.fork (.fork (.leaf 0x2b8f) (.leaf 0x15d729d8099))
      (.leaf 0xb3e6b91))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4f)
      (.leaf 0x59e166e59911792f60a70)) (.fork (.leaf 0x15053da4e9f) (.leaf 0x23c4099))) (.fork
      (.fork (.leaf 0x1ee5272494b) (.leaf 0x1a2462f17543bacaae)) (.leaf 0x1747575d5bb))) (.fork
      (.fork (.fork (.leaf 0x12eb028c085) (.leaf 0x4e0c087)) (.fork (.leaf 0x522531b)
      (.leaf 0x489121a))) (.fork (.fork (.leaf 0x579cbdf) (.leaf 0xbe923c40a30264085))
      (.leaf 0x2b8b6aada83)))) (.fork (.fork (.fork (.fork (.leaf 0x5935649)
      (.leaf 0x2e67b3e6b935ed93914ddd166437cf773580bc7297ca4923c0087)) (.fork (.leaf 0x19354315025)
      (.leaf 0x15d148a4e9e29cc9d723c48d702dc0a3))) (.fork (.fork (.leaf 0x193d) (.leaf
      (words [0xf1235c0b7028c085, 0xbfa2f70ba229888, 0x88d2183d20f3f377, 0xa57394e04e293824,
      0x165]))) (.leaf 0x6a357b7))) (.fork (.fork (.fork (.leaf 0x24648dd)
      (.leaf 0xeac2f28ba22988085)) (.fork (.leaf 0x4e85393) (.leaf
      (words [0xe12c6c9bf24d8933, 0x138a48951674338d, 0x9d94f44e9939c4e3, 0x67b91d517065c0b5,
      0x2b8])))) (.fork (.fork (.leaf 0x17af375cd4b) (.leaf 0x166a59a16622f64a76))
      (.leaf 0x3580d563530a35)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2abcaad)
      (.leaf 0x64b992464690252fc0920)) (.fork (.leaf 0x4864f49)
      (.leaf 0x1ee05f60ed337f89ca2718929))) (.fork (.fork (.leaf 0x1a1724dc929)
      (.leaf 0x7b0930e459cde1343cbc82eb0b1428d40c1)) (.leaf 0x1ebd538d489))) (.fork (.fork (.fork
      (.leaf 0xb3d6cf3) (.leaf 0x4e193844e09380)) (.fork (.leaf 0x1a1d) (.leaf 0xead))) (.fork
      (.fork (.leaf 0x4e84bc7) (.leaf
      (words [0x6328d492c2460099, 0x8e9b3530be42f38a, 0x5e917240d0ea83a8, 0xa51a92fe4ba917c4,
      0x1a1664d95b]))) (.leaf 0x6865a13)))) (.fork (.fork (.fork (.fork (.leaf 0x51b5469)
      (.leaf 0xade90c9)) (.fork (.leaf 0x5195033) (.leaf 0x484cf582e8c8f12358142))) (.fork (.fork
      (.leaf 0x15f32abca77) (.leaf 0x1eb6753dbe63d20e0b375cd7f35d8b1b292093d24d08f0))
      (.leaf 0x2b9559f564d))) (.fork (.fork (.fork (.leaf 0x246905140fd) (.leaf
      (words [0xd3272c9c123ac0a3, 0x8b142c4caa529749, 0xfc0bec2f88bcb2e9, 0xe31a0c5e3150c4a2,
      0x3ad4e0d21c4864ed, 0xd99345f9d7bc5d39, 0x7539a9e6a01a7c64, 0xfe9ca272475cdd50,
      0x2cf2a89a9]))) (.fork (.leaf 0x1ebd4de5323) (.leaf 0x1eed2754936))) (.fork (.fork
      (.leaf 0x4e4cdfb) (.leaf 0x575d01f2e8ca9f24d88f10584099)) (.leaf 0x57214604be1028356091f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bacee7) (.leaf 0x12283d60df02c80143)) (.fork
      (.leaf 0x6464f41) (.leaf 0x68a9a165f8174e4090f7035ccd4b2fe491c23c4161))) (.fork (.fork
      (.leaf 0x3ab4a77) (.leaf 0x7619d7675b9d6c545147f45c4bd2)) (.leaf 0x191559255cb))) (.fork
      (.fork (.fork (.leaf 0x161d041c09b) (.leaf 0x1d64754093c)) (.fork (.leaf 0x17b74e1d2eb)
      (.leaf 0x382cdfa2e8c9d5))) (.fork (.fork (.leaf 0x6454bef)
      (.leaf 0x1a2456e947e51ad4524ba91724090be92f4491c)) (.leaf 0x7ba5d81)))) (.fork (.fork (.fork
      (.fork (.leaf 0x193064b992c64a9928) (.leaf 0x1ab7436ce0f275c92c)) (.fork (.leaf 0xb3ad0c9)
      (.leaf 0x5d1973e577093d24cc8f1235c0d5))) (.fork (.fork (.leaf 0x1ed12c84aaf)
      (.leaf 0xb982b7b48910de43289d7)) (.leaf 0x5f0d7ad))) (.fork (.fork (.fork (.leaf 0x4e749c7)
      (.leaf 0x139248a4a35252c8f0)) (.leaf 0x17c753e5457)) (.fork (.fork (.leaf 0x1a9337acd5f)
      (.leaf 0x3aacd0f2f78ba324d88f10304099)) (.leaf 0x6a5192c5f112243d50b1b))))))

/-- A part of `db7_23`. -/
def db7_23_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bf) (.leaf 0x163a58c16265870ead))
      (.fork (.leaf 0x2e5337dcdf1) (.leaf 0xb982e56b9312284898f5837c0143))) (.fork (.fork
      (.leaf 0x5f0c913) (.leaf 0x5189460517145a)) (.leaf 0x1c0153d5477))) (.fork (.fork (.fork
      (.leaf 0x7b45ecd) (.leaf 0xaa62a90aa2)) (.fork (.leaf 0x59a517f) (.leaf 0x8ea))) (.fork
      (.fork (.leaf 0x12f92fc4bc9) (.leaf 0x51aca3423c40a30264085)) (.leaf 0x64b5919)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e0d381) (.leaf 0x1a2262e8ab1)) (.fork (.leaf 0x2cff3ddcf4b)
      (.leaf
      (words [0xa12f44a98249c8f1, 0x521943790dc3bace, 0xf6165051d94744c1, 0xe7079ab66ac9a2b5,
      0xce8ae41eda7b0dd6, 0x2e60b3aa])))) (.fork (.fork (.leaf 0x5324a67)
      (.leaf 0x14d050c12f041c0eb03540c102dc0a30264085)) (.leaf 0x1d8359fd5e9))) (.fork (.fork
      (.fork (.leaf 0x1cfd037c0cd) (.leaf 0x7b0d66c53a8dfa35b8d6c3578bdb2e889c6252c8eb)) (.fork
      (.leaf 0x4c8d30f) (.leaf 0x28d0937))) (.fork (.fork (.leaf 0x45acd29)
      (.leaf 0x2fa0ba32a7c93123c4160)) (.leaf 0xb97ee51))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37dcdf5) (.leaf 0x2b96ae32b824854b0c)) (.fork (.leaf 0x166f3d9cea9)
      (.leaf 0x1ed47078eda3804d7635bcd512fa4a3b244c8f1))) (.fork (.fork (.leaf 0x27449c7)
      (.leaf 0x57c15ec576146e45fd17c2f78bd824c8930)) (.leaf 0x17d959d55c1))) (.fork (.fork (.fork
      (.leaf 0x1451028c091) (.leaf 0x7494107)) (.fork (.leaf 0x598d393) (.leaf 0x1bfa6fc1be6)))
      (.fork (.fork (.leaf 0x5d64be7) (.leaf 0x79bc0d5)) (.leaf 0x7b5dc07)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5ed57b3) (.leaf 0xae5551553814de)) (.fork (.leaf 0x1aa3431d035)
      (.leaf 0x686d5c92fbc8f1235c0b7))) (.fork (.fork (.leaf 0x1be92c24a9b)
      (.leaf 0x15ce4bf8f452e88a3b23c48d7050c0a30264085)) (.leaf 0x1c1d5f95747))) (.fork (.fork
      (.fork (.leaf 0x45cc8f1) (.leaf 0x1382486cdf02eb4a9f29248f12374085)) (.fork (.leaf 0x59b550d)
      (.leaf 0xf63))) (.fork (.fork (.leaf 0x191b3774d59) (.leaf 0xeab2f78ba328ec93623c4099))
      (.leaf 0x1a1262a97423b48a9b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbd9)
      (.leaf 0x2e60b3e2b9043649d0)) (.fork (.leaf 0x13913d64e97) (.leaf 0x2f78ba323c4099))) (.fork
      (.fork (.leaf 0x6ea4931) (.leaf 0x164948a50de2e88085)) (.leaf 0x2ced542d4ef))) (.fork (.fork
      (.fork (.leaf 0x2fcc0af) (.leaf 0x6ab1aaa6aa1aa6)) (.fork (.leaf 0xae55213)
      (.leaf 0x29c8a70))) (.fork (.fork (.leaf 0x53ecbd3) (.leaf 0x4090d4c2fb0be828d492c24600a3))
      (.leaf 0x1d816ac5a1b)))) (.fork (.fork (.fork (.fork (.leaf 0x545d513) (.leaf 0x157)) (.fork
      (.leaf 0x5eb501d) (.leaf 0x4ea92f82f14a3523c48d702dc0a5))) (.fork (.fork (.leaf 0x5eb4b09)
      (.leaf 0x56e92fe4ba91723aa0ea23a6cd5e3530bef298ca3524b091802dc099)) (.leaf 0x59dd671)))
      (.fork (.fork (.fork (.leaf 0x24848bf)
      (.leaf 0x1bf34e713864e0930b4868dfa2f7cba72a78a9924dc8f0)) (.fork (.leaf 0x2b8b4e8d37b)
      (.leaf 0x3dd8ba7))) (.fork (.fork (.leaf 0x5714d55)
      (.leaf 0x19485f810da409d01d3dd8f723824d0f)) (.leaf 0x59214e04de0dd8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x431d0c5) (.leaf 0x4874de5)) (.fork (.leaf 0x1c013d64ed3) (.leaf
      (words [0xc82a68a6323c48dd, 0x8be92f90bd92f28b, 0xc312ea3b74e9b357, 0x57795be51d94744,
      0x1a1868517e])))) (.fork (.fork (.leaf 0x29cca5f)
      (.leaf 0x1ed67ad922943790c63d4cf3f37c4b142a7894605300a3)) (.leaf 0x1a8d59555d3))) (.fork
      (.fork (.fork (.leaf 0x17af04bc0a3) (.leaf 0xae2d678599164853953a245f10d229c09c9)) (.fork
      (.leaf 0x18bb4c8d2f9) (.leaf
      (words [0x132a6ca62050c085, 0x121c3a50bc72eb0b, 0xe453144c293084bf, 0x17561a9068899304,
      0x1ed])))) (.fork (.fork (.leaf 0x6ab4bfd) (.leaf 0x630531e4c692f9)) (.leaf 0x7b45ebd))))
      (.fork (.fork (.fork (.fork (.leaf 0x1aa26a81a9e6a71a9a) (.leaf 0x51a946051591723a88a6c))
      (.fork (.leaf 0x1383486d167) (.leaf 0x15dc23c40c1))) (.fork (.fork (.leaf 0xd0f2e9cb9d)
      (.leaf 0x7b91ed759fd4864c78df72ac8945)) (.leaf 0x68658b9))) (.fork (.fork (.fork
      (.leaf 0x543c9d7) (.leaf 0x12292f74085)) (.leaf 0x191b5395461)) (.fork (.fork
      (.leaf 0x1c193824d69) (.leaf 0xb981a9e64d922443790ca3dc4f5c37e8d5424708f105340b7))
      (.leaf 0x4c693104c18bc9))))))

/-- A part of `db7_23`. -/
def db7_23_20 : Bank ℕ :=
  .fork db7_23_18 db7_23_19

/-- A part of `db7_23`. -/
def db7_23_21 : Bank ℕ :=
  .fork db7_23_17 db7_23_20

/-- A part of `db7_23`. -/
def db7_23_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x18bc62c98a84090bef))
      (.fork (.leaf 0x1ebd3774d7f) (.leaf 0x64d8d4c343cb9d2ac8a3b24d88f105840b9028c099))) (.fork
      (.fork (.leaf 0x59b49c7) (.leaf
      (words [0xf02f78bd829c4a4f, 0xcf5237e8df13554b, 0x8a521243610ce409, 0x45f617c25ec96494,
      0xcf9b3d6b8b6aa192, 0xb99e]))) (.leaf 0x1a29522546b))) (.fork (.fork (.fork (.leaf 0x702dc05)
      (.leaf 0x2b9543690d8)) (.fork (.leaf 0x14e9486516f) (.leaf 0x5770d6c24d08f1))) (.fork (.fork
      (.leaf 0xe9f2f3cba7) (.leaf
      (words [0xdd058412e0264085, 0x8a6928d094a24708, 0xff0bd02e70b092a7, 0xe37c0d7f35d8d6c2,
      0x168409d0243a6ce0, 0x2146b4bbd17f45c9, 0x5f097c05d095cf52, 0x75b9a18])))
      (.leaf 0x1bf7647d8a9)))) (.fork (.fork (.fork (.fork (.leaf 0x48292084819204)
      (.leaf 0xa702998a5c2920a34)) (.fork (.leaf 0x1eb93d14eeb)
      (.leaf 0x4894f583a6cbdc2e8ca7223c48dd))) (.fork (.fork (.leaf 0x13232abca63)
      (.leaf 0x2e88a3b237414d04bc085)) (.leaf 0x1bf1595d5d7))) (.fork (.fork (.fork
      (.leaf 0x1a13030c0b9) (.leaf 0x4e9cdfa)) (.fork (.leaf 0x1a154c35305) (.leaf
      (words [0xad2a6ca62297893d, 0x4e9635c8bac2c4ca, 0x5c11684348f773d6, 0x84df13764c4921c4,
      0xed17561a9459815d, 0x7ba9])))) (.fork (.fork (.leaf 0x316cc51) (.leaf
      (words [0xed2f9094a2520087, 0xd3914bc10323600b, 0x47191a64615f051a, 0xe685193064b99286,
      0x1a1]))) (.leaf 0x7ba5edf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a8c683198c64)
      (.leaf 0x544150653f116f2f38a66)) (.fork (.leaf 0x14e93d24e9f) (.leaf 0xbde23c4099))) (.fork
      (.fork (.leaf 0x7ae4947) (.leaf 0x7ba1ede432c0d5)) (.leaf 0x545d4fb))) (.fork (.fork (.fork
      (.leaf 0x4354159) (.leaf 0xb3aace8b39ace4)) (.fork (.leaf 0x5195305) (.leaf 0x3774a3b)))
      (.fork (.fork (.leaf 0x5774bdd) (.leaf
      (words [0x9e2a70a762998099, 0xbce2f10ba72e70a, 0x8a11683d64e962f4, 0x657114f552213054,
      0x1c005d115c]))) (.leaf 0x6a25a7f)))) (.fork (.fork (.fork (.fork (.leaf 0x57a55e3) (.leaf
      (words [0x112c2c9d123ac161, 0x13773dc0d612eb0b, 0x9e1676598165a515, 0x7ae4d7e65f2167e5,
      0x2e6]))) (.fork (.leaf 0x646d029) (.leaf 0xe962e8c8f1))) (.fork (.fork (.leaf 0x6454b09)
      (.leaf 0x18e3)) (.leaf 0x69f57b5))) (.fork (.fork (.fork (.leaf 0x3604949)
      (.leaf 0x12292f10a63293ca35)) (.fork (.leaf 0x2e554e7d391) (.leaf 0xd77))) (.fork (.fork
      (.leaf 0x174535b4d51) (.leaf 0x57a15e057611722f3cbca2f18a9e24d00c1))
      (.leaf 0x59e15104ea10d838209d7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a6ca99) (.leaf 0x59696505918bd8)) (.fork (.leaf 0x10d33dace87)
      (.leaf 0x6a419145d317423780d502fa0be62c28a4924b091824500d7))) (.fork (.fork (.leaf 0x64ac91d)
      (.leaf 0x545950c540916f)) (.leaf 0x1d7353ed47f))) (.fork (.fork (.fork (.leaf 0xae4eb91)
      (.leaf 0x10d243410ce)) (.fork (.leaf 0x6475215) (.leaf 0x1487))) (.fork (.fork
      (.leaf 0x4e1cbcb) (.leaf 0x15e851d0bd124ec93624d08f1)) (.leaf 0x2e5f652d92f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1462518145e517145a) (.leaf 0xf523d20f3e2e988d6)) (.fork
      (.leaf 0x4e750d1) (.leaf 0x598122937c08f1))) (.fork (.fork (.leaf 0x15e12a94a71)
      (.leaf 0x17c053d12283d60df037b8dda2c80a6204bc10702dc0a30264085)) (.leaf 0x2b8d59b5649)))
      (.fork (.fork (.fork (.leaf 0x3a40df) (.leaf 0x5f814fb51612f04bb901e37fcd503538d4c2f88915))
      (.fork (.leaf 0x1d7d4e85319) (.leaf 0x4e0c084))) (.fork (.fork (.leaf 0x4c6cd81) (.leaf
      (words [0xaf2a7c8f10584087, 0xbe32f68bc52e8ca, 0xd14d4c2fc0bec2fa, 0xa5f817d2597101e3,
      0x7ae1a8763098b]))) (.leaf 0x57014584bc10203540915))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b54ed3) (.leaf 0x10343590bfc24b00b7)) (.fork (.leaf 0x62aced3)
      (.leaf 0x3d64ed33a6cbe92e8cab22988a3523c48dd03040a3))) (.fork (.fork (.leaf 0xddd2c24a3b)
      (.leaf 0xb99deee43789d704c40c3)) (.leaf 0x18c157c55c9))) (.fork (.fork (.fork
      (.leaf 0x15cf02dc099) (.leaf 0x1ec67579bf6)) (.fork (.leaf 0x174f4c652ef) (.leaf 0x4ddc085)))
      (.fork (.fork (.leaf 0x62dcbf1)
      (.leaf 0x75b8f773838deb35fcd7635b0ba72e70b092a78a342528948050c0c0)) (.leaf 0x2e67706dc01))))
      (.fork (.fork (.fork (.fork (.leaf 0x63058bd)
      (.leaf 0x2cf9b3d592664917e65ef97bc5ed8bad275c9bf24b0919)) (.fork (.leaf 0xae0d0c9)
      (.leaf 0x5cf8d6d2f8c93323c48d7))) (.fork (.fork (.leaf 0x7a84aad)
      (.leaf 0xe982e88a3b24648f1235c0a30264085)) (.leaf 0x1ed75f3d757))) (.fork (.fork (.fork
      (.leaf 0x4c84949) (.leaf 0x1229483c8f0)) (.fork (.leaf 0x17595225459) (.leaf 0x1d82))) (.fork
      (.fork (.leaf 0x1a813764d61) (.leaf 0x1a9e6a7166b51a930240c8dfb358492c))
      (.leaf 0x69f19145eb0b0b))))))

/-- A part of `db7_23`. -/
def db7_23_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0x1a4a6901a3668b0d63))
      (.fork (.leaf 0x2cf53804de7) (.leaf 0xb982e5e59f565f))) (.fork (.fork (.leaf 0x5eb4913)
      (.leaf 0xb94ab8048a50ca431d01d3d14dfa)) (.leaf 0x51ed471))) (.fork (.fork (.fork
      (.leaf 0x7af5eb9) (.leaf 0x92c24a0926)) (.fork (.leaf 0x1653486d17b)
      (.leaf 0x5d3947f35c88f1))) (.fork (.fork (.leaf 0x2f6cbc7) (.leaf
      (words [0x62292492c2470085, 0x8be42f44bca2e70a, 0xc901d3a60df02f9, 0xa51b12ea45a10344,
      0x7b257195c256f15b, 0x1]))) (.leaf 0x1edf64fd8bd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13224c8131e4c7131a) (.leaf 0x15d457295c045f8a71)) (.fork (.leaf 0x2b913dc4f3f)
      (.leaf 0x1a993d4cba323c48d6050c0c1))) (.fork (.fork (.leaf 0x14712a64a67) (.leaf
      (words [0x2f03040a30264085, 0x8a76237414d050c1, 0x82cdf035d8bad2a7, 0xe51511683ab0e9e3,
      0x676599964857b150, 0x1eca59e1]))) (.leaf 0x1d6959755e9))) (.fork (.fork (.fork
      (.leaf 0x1bf304ec0c3) (.leaf 0x59b0bdb2e70a6727508eb)) (.fork (.leaf 0x1aad4e85305)
      (.leaf 0xb942ce843149bf))) (.fork (.fork (.leaf 0xf77382cd15)
      (.leaf 0x2cf6459d032407cf583aacbe82e70a9f24700a3)) (.leaf 0xb99ecf7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3774dd9) (.leaf 0x2a2ca88aa184814c68)) (.fork (.leaf 0x16533d2ceab)
      (.leaf 0x7001be859214e03ba4e9b2f28bc42ac893623c4131))) (.fork (.fork (.leaf 0xb9549c9)
      (.leaf 0x1c1e7044df72a789bf)) (.leaf 0x17c559755bd))) (.fork (.fork (.fork
      (.leaf 0x1397053c087) (.leaf 0x68640b7)) (.fork (.leaf 0x57c531b) (.leaf 0xe9a3a58e94)))
      (.fork (.fork (.leaf 0x5cfcbe5) (.leaf 0x6ecc0c3)) (.leaf 0x75b5c05)))) (.fork (.fork (.fork
      (.fork (.leaf 0x175a5d617565d51752) (.leaf 0xde7)) (.fork (.leaf 0x6a3d033)
      (.leaf 0x193e64d9934545146145c4bd2))) (.fork (.fork (.leaf 0x1a9b)
      (.leaf 0xba228ec8f102dc0a30264085)) (.leaf 0x1bff5f1d747))) (.fork (.fork (.fork
      (.leaf 0x40cc92d) (.leaf 0x3b4ca9f24d88f0)) (.fork (.leaf 0x57a5479) (.leaf 0x3b4cd72)))
      (.fork (.fork (.leaf 0x18af35bcd57) (.leaf 0x64b192859695c953d54634e4138a37c0d55))
      (.leaf 0x57515ca570117e3ab8a71)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f2cbc9) (.leaf 0xb92ace2ade90c9)) (.fork (.leaf 0x137b3d14e99)
      (.leaf 0x1ab66ac173f43610ca4074f763dc0e0e37e8d61343cba62a9016103040a3))) (.fork (.fork
      (.leaf 0x1aa92724929) (.leaf 0x13a848a50de433d0c82f10085)) (.leaf 0x2b8754154e5))) (.fork
      (.fork (.fork (.leaf 0x2a7c0c3) (.leaf 0x64e993864d9934)) (.fork (.leaf 0x48a5215)
      (.leaf 0x1455))) (.fork (.fork (.leaf 0x51e4bd1) (.leaf 0x51a92f52f44a6223c40a30264085))
      (.leaf 0x1d5f6a1da1b)))) (.fork (.fork (.fork (.fork (.leaf 0x54054fd)
      (.leaf 0x40d0bfc24b00b7)) (.fork (.leaf 0x59b50d3) (.leaf 0x5f614e04e09378488cba32c448f1)))
      (.fork (.fork (.leaf 0x5cfca9f) (.leaf
      (words [0x9b2e70a6226fc143, 0x11673d60f543d10e, 0x7b15d8538138a4df, 0xa7541c186fe965a5,
      0x7ba1ec]))) (.leaf 0x59c5663))) (.fork (.fork (.fork (.leaf 0x55c14d)
      (.leaf 0x4e193833a68e942f288dd)) (.fork (.leaf 0x4e4537d) (.leaf 0x4890def))) (.fork (.fork
      (.leaf 0x540cdfb) (.leaf 0x6acd5d157295c02f7ca71)) (.leaf 0x15ee521931e35f8945))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x40a5025) (.leaf 0x1175)) (.fork (.leaf 0x6a74f5d)
      (.leaf 0x6fc9be83d60edf3b68be92e8ca6328d493623c48dd03040a3))) (.fork (.fork (.leaf 0x45f4a77)
      (.leaf 0x10cb3b68df12f789d7)) (.leaf 0x1a2b57c55d3))) (.fork (.fork (.fork
      (.leaf 0x175503540a3) (.leaf 0xb9453994e3138a)) (.fork (.leaf 0x18af4c2d2fb)
      (.leaf 0x3aacd0f2eb4ba329cc087))) (.fork (.fork (.leaf 0x6a1cbfd)
      (.leaf 0x15e851c1457382cbe92f38a9e24f893624d08f1)) (.leaf 0x2e5f760dd63)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a846a09a8069f9a7c) (.leaf 0xb99ee5db3e6cf548410d8383c8f1)) (.fork
      (.leaf 0x4ba5167) (.leaf 0x174f57715b8354494523c40c1))) (.fork (.fork (.leaf 0xb94cb21)
      (.leaf 0x14634c150243d14e9f2f2ca3b24648f1235c0a30264085)) (.leaf 0x2e575f657c1))) (.fork
      (.fork (.fork (.leaf 0x14e7) (.leaf 0x59252292f748dd)) (.leaf 0x18b351e5463)) (.fork (.fork
      (.leaf 0x1c0137b4d6f) (.leaf 0x2a78a9828ec93603040a5)) (.leaf 0x3ba0ede3b50ba7))))))

/-- A part of `db7_23`. -/
def db7_23_24 : Bank ℕ :=
  .fork db7_23_22 db7_23_23

/-- A part of `db7_23`. -/
def db7_23_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48eb) (.leaf 0x7b09d5a6fc921a))
      (.fork (.leaf 0x2b8337ecdd9) (.leaf 0xd7f3454a9e252894824d88d7))) (.fork (.fork
      (.leaf 0x174724dc915) (.leaf 0x2e524e0937848a4f723d54f4537f8df12f2c9c6))
      (.leaf 0x1a9553d5469))) (.fork (.fork (.fork (.leaf 0x7595d63)
      (.leaf 0x7bad0df3ddce09293c94b)) (.fork (.leaf 0x572d17f) (.leaf 0x15dc24d08f1))) (.fork
      (.fork (.leaf 0x3d64bad) (.leaf
      (words [0x9e2a7093e24d08dd, 0x8d6c2fe4bcf2f1ca, 0xbf117245a103235d, 0xe51d146d4c0d2fe4,
      0x8aa5d095e6577147, 0x6891]))) (.leaf 0x1d6f64d58b1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12f04bb92ec4ba92e8) (.leaf 0x57c948a4c88947)) (.fork (.leaf 0x1ee53da4eeb) (.leaf
      (words [0xad298c8f12358131, 0xbfc2f48bad2e8ca, 0xe513764840f53376, 0x459194f853a14894,
      0x1bf26a1166])))) (.fork (.fork (.leaf 0x4e5ca5f) (.leaf 0x165a4e28f533a7cd0f))
      (.leaf 0x1c0b59a55dd))) (.fork (.fork (.fork (.leaf 0x1a9105140b7)
      (.leaf 0x17d953e8dfa35fcbdb2eb4a69275094b23ac14d)) (.fork (.leaf 0x1a7d4df5303)
      (.leaf 0x7b19d58687d75a3ba8ee42fd8be92c40aad28ec0d5))) (.fork (.fork (.leaf 0x3aa4d0f)
      (.leaf 0x12142fa0ba72e8ca9f)) (.leaf 0xb97eb91))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x358cd61) (.leaf 0x5f897d85f38be4)) (.fork (.leaf 0x56e4ead)
      (.leaf 0x2f90a9f23c48d6))) (.fork (.fork (.leaf 0x2455) (.leaf 0x10de43710ca4320e0a37e8df6))
      (.leaf 0x1745575d5c1))) (.fork (.fork (.fork (.leaf 0x130b030c087) (.leaf 0x5784099)) (.fork
      (.leaf 0x54153a3) (.leaf 0x19306499027))) (.fork (.fork (.leaf 0x5984bdf) (.leaf 0x97bc163))
      (.leaf 0x2cf36ab5a8d)))) (.fork (.fork (.fork (.fork (.leaf 0x598565b) (.leaf 0x29c8a35))
      (.fork (.leaf 0x685d035) (.leaf 0x1a9c574946a5198f5e3a68e942fe0bf62f3ca5d24a48f1))) (.fork
      (.fork (.leaf 0x688caaf) (.leaf 0x7079c182a7893723c48dd)) (.leaf 0x5d3d73f))) (.fork (.fork
      (.fork (.leaf 0xee525148d7) (.leaf 0xb3f50cf4328b112740161)) (.fork (.leaf 0x4e9d395)
      (.leaf 0xae1d4f453913a44e713914e310db4314f662c6cb1027509bf))) (.fork (.fork
      (.leaf 0x17bb378cd4d) (.leaf 0x3540bde2e8c93623c4161028c099))
      (.leaf 0x4c112fa4bc116a3a68a5d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c54b11) (.leaf 0x6a61a8e6a1102f2ff092c)) (.fork (.leaf 0x4bfce95)
      (.leaf 0x1a2462f17543bacee4))) (.fork (.fork (.leaf 0x68b4929)
      (.leaf 0xb949eee7b352293d7cf553bacab2)) (.leaf 0x1edb53ed485))) (.fork (.fork (.fork
      (.leaf 0xb96ee57) (.leaf 0x57795dc57615d6)) (.fork (.leaf 0x6a45229) (.leaf 0xb15))) (.fork
      (.fork (.leaf 0x4ebcbcb) (.leaf 0x62b174e57c147f51ad4634c390283600bef2f14aa6298c94a))
      (.leaf 0x1bf56a35a15)))) (.fork (.fork (.fork (.fork (.leaf 0x520547b)
      (.leaf 0x1514542950045c4bd2)) (.fork (.leaf 0x540d0cb) (.leaf 0x484cba323c48d6))) (.fork
      (.fork (.leaf 0x16512c44a71) (.leaf 0x1d4f4ddd3164c50f3f3b78e9b)) (.leaf 0x2cf759ed651)))
      (.fork (.fork (.fork (.leaf 0x28ab053411d) (.leaf 0x1c107018e0f35bca3b)) (.fork
      (.leaf 0x1ed14e35323) (.leaf 0x5f1cb1a))) (.fork (.fork (.leaf 0x5164d51)
      (.leaf 0xbde2a7c93623c4099)) (.leaf 0x574946a4c090323588929))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d54f53) (.leaf 0x917)) (.fork (.leaf 0x653cf77)
      (.leaf 0xf593b4cbe92e8ca3523c48dd03040a3))) (.fork (.fork (.leaf 0x3d64b1f) (.leaf
      (words [0x14050c0c1028c099, 0xa9e299893424c89, 0x88d1723bacdea2fa, 0xa51e138a4c212ea4,
      0xa1a6861514538147, 0x51d8675d9d6e75b1, 0x7b81ed67b]))) (.leaf 0x193959ad5c9))) (.fork (.fork
      (.fork (.leaf 0x165d051409b) (.leaf 0x1d8675f1d72)) (.fork (.leaf 0x17c74e3d2ef)
      (.leaf 0x3b54935))) (.fork (.fork (.leaf 0x6854bfd)
      (.leaf 0x51ad2fa4be12ea45c90243aa0e9e2fa4bd92998a352470099)) (.leaf 0x2b93760dd51)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1944650994064f993c) (.leaf 0x594cbde2f60a76)) (.fork
      (.leaf 0xb9450c9) (.leaf 0x17b45d115be4de13762f9891823c48d7))) (.fork (.fork
      (.leaf 0x9ca4b09) (.leaf 0x2cfeaded51653bd4df486d1712f48b14)) (.leaf 0x2b8b5f6d7b3))) (.fork
      (.fork (.fork (.leaf 0x4eb49d7) (.leaf 0x122937fc8f0)) (.leaf 0x17d95435459)) (.fork (.fork
      (.leaf 0x1aa737fcd5f) (.leaf 0x4bfce9629780b7)) (.leaf 0x6a9993e5f58f66))))))

/-- A part of `db7_23`. -/
def db7_23_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d3) (.leaf 0x2c70b122c20a49))
      (.fork (.leaf 0x382cdf7)
      (.leaf 0x7609a7c5f9d7d95eb10cb4074ee83b98bec2f98a49274493e24e893023c48d7))) (.fork (.fork
      (.leaf 0x17e12744913) (.leaf 0x52d4107)) (.leaf 0x1c19543d475))) (.fork (.fork (.fork
      (.leaf 0x7b95ee1) (.leaf 0xd7635d0d72)) (.fork (.leaf 0x1741) (.leaf 0x1223))) (.fork (.fork
      (.leaf 0x13052fecbc9) (.leaf 0x40c8a3423c40a30264085)) (.leaf 0x2b95653591b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e65397) (.leaf 0x4c68bc9)) (.fork (.leaf 0x2e673ddcf55)
      (.leaf 0x3d48ea137acba328d493a23c48d6))) (.fork (.fork (.leaf 0x5414a67)
      (.leaf 0x7ba0dda2988a34237414c050c12f03040a30264085)) (.leaf 0x1ed1597d5f1))) (.fork (.fork
      (.fork (.leaf 0x1d7905640cd) (.leaf 0x2e5759b0dfe3770d7f28ec9332454085)) (.fork
      (.leaf 0x1c114e75309) (.leaf 0x2e5eb951224))) (.fork (.fork (.leaf 0x12153764d29)
      (.leaf 0x1bfa57190292fa0bde2f60bce2f18a9f24e891c23c4161)) (.leaf 0x980238084))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a18e80) (.leaf 0x2e60b95ae4c488cb1a)) (.fork
      (.leaf 0x5d34edd) (.leaf 0x7ba1ed462a8eda3b48df52fa4ba32a8893624d092923c40c1))) (.fork (.fork
      (.leaf 0x2924a35) (.leaf 0x146e45b8edd2f4ca66)) (.leaf 0x17e759ed5c1))) (.fork (.fork (.fork
      (.leaf 0x14d30494091) (.leaf 0xb3dc161)) (.fork (.leaf 0x59dd3a7) (.leaf 0x7b6cdfb))) (.fork
      (.fork (.leaf 0x5eecbe5) (.leaf 0x15ce56e92fa4be10243aa0bd928d4099)) (.leaf 0x2b837025beb))))
      (.fork (.fork (.fork (.fork (.leaf 0x5f3d7cd) (.leaf 0x2e67b976cf5ae29213)) (.fork
      (.leaf 0x701d0c7) (.leaf 0x23c48d702dc0a5))) (.fork (.fork (.leaf 0x1c012c74a9f)
      (.leaf 0x15ce4bf8a3b23c48d7050c0a30264085)) (.leaf 0x1d5f5ef574f))) (.fork (.fork (.fork
      (.leaf 0x48548f1) (.leaf 0x48a520f2c2c8dd)) (.fork (.leaf 0x173f51d5453) (.leaf 0xd73)))
      (.fork (.fork (.leaf 0x193f37fcd55)
      (.leaf 0x75b95c95710ed43a58dfe3578d4a2f94bde2eb0ba3271893623c40c10264085))
      (.leaf 0x1a1e62d974e3b78aa5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f9cbe5)
      (.leaf 0x160055814c)) (.fork (.leaf 0x13a53da4e9b) (.leaf 0x3584be22e8ca3b23c4099))) (.fork
      (.fork (.leaf 0x1c0f271c931) (.leaf 0x167059b165b5921646521922948650df3d4cbde2e889c60584131))
      (.leaf 0x2e57541d4f3))) (.fork (.fork (.fork (.leaf 0x3774131) (.leaf 0x7551d527541d4e))
      (.fork (.leaf 0xb3dd219) (.leaf 0x9d427289c0))) (.fork (.fork (.leaf 0x15b92f94bdf)
      (.leaf 0x18b0573d46a4bd4be923c40a30264085)) (.leaf 0x1ec16a1da29)))) (.fork (.fork (.fork
      (.fork (.leaf 0x57255c5) (.leaf
      (words [0xc42c80b1023c0091, 0x8e9a37c0de62f1cb, 0x8a121e48711663d8, 0x59593824de13774,
      0xcffb3f2cf2b3a166, 0x2]))) (.fork (.leaf 0x5f2501f) (.leaf 0x3588a3524b091d))) (.fork (.fork
      (.leaf 0x5f04b1d) (.leaf 0x14b5)) (.leaf 0x647d7bf))) (.fork (.fork (.fork (.leaf 0x261c8bf)
      (.leaf 0x15d64868dfa2f7c8f0)) (.fork (.leaf 0x2ced4e7d383) (.leaf 0xb979224))) (.fork (.fork
      (.leaf 0x578cd73) (.leaf 0x2fb4bde2e8c93624608f1028c099)) (.leaf 0x59914fc4e510c437d09bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x43790dc43690d8) (.leaf 0xea5)) (.fork
      (.leaf 0x3b94edb) (.leaf
      (words [0x9924d88f1053c0c1, 0xbfc2fd8bec2f8ca, 0xbe0ed43a6cd6c356, 0xf51613964e513034,
      0x7ce5d3974757115b, 0x7051a1864d9])))) (.fork (.fork (.leaf 0x4bf4a5d)
      (.leaf 0x68a9a222fe094524f4927)) (.leaf 0x1aad59d55d1))) (.fork (.fork (.fork
      (.leaf 0x17d905640a5) (.leaf 0x59754f54e9d225)) (.fork (.leaf 0x19154ddd2fb)
      (.leaf 0x1bf2594d5f257c0de02c400d5))) (.fork (.fork (.leaf 0x1c17)
      (.leaf 0x146a2fa4a3423c4099)) (.leaf 0x2ceb7b6dec3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6addab1) (.leaf 0x7014e0b37d4d6c35a8a9e)) (.fork (.leaf 0x4e8d169)
      (.leaf 0x17585d397443b908f1))) (.fork (.fork (.leaf 0xd572fccba3)
      (.leaf 0xbcb293ca3423c40a30264085)) (.leaf 0x6a1d91f))) (.fork (.fork (.fork
      (.leaf 0x575c931) (.leaf 0x594d2292e8c085)) (.leaf 0x1943542d461)) (.fork (.fork
      (.leaf 0x1d593784d73) (.leaf 0x15f257c0a9e2938099)) (.leaf 0x15ec57895d845e0bd9))))))

/-- A part of `db7_23`. -/
def db7_23_27 : Bank ℕ :=
  .fork db7_23_25 db7_23_26

/-- A part of `db7_23`. -/
def db7_23_28 : Bank ℕ :=
  .fork db7_23_24 db7_23_27

/-- A part of `db7_23`. -/
def db7_23_29 : Bank ℕ :=
  .fork db7_23_21 db7_23_28

/-- A part of `db7_23`. -/
def db7_23_30 : Bank ℕ :=
  .fork db7_23_14 db7_23_29

/-- A part of `db7_23`. -/
def db7_23_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x57a95e05758bdd)) (.fork
      (.leaf 0x1d6737c4d77) (.leaf 0x53f8dfa3584d0f2e8c93623c416102e40a30264087))) (.fork (.fork
      (.leaf 0x579c93f) (.leaf 0x167a53d13aa4364e0a29889d1)) (.leaf 0x1a1551dd46b))) (.fork (.fork
      (.fork (.leaf 0x1bf66fd1bf26fc1bee) (.leaf 0xaa9)) (.fork (.leaf 0x5145171)
      (.leaf 0x15dc35b0d6a24d08f1))) (.fork (.fork (.leaf 0x35dcba3)
      (.leaf 0x68518ac5d68d752ff0be82f98be42a78a9c24600a3)) (.leaf 0x6a65929)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45a91684599164) (.leaf 0xf43)) (.fork (.leaf 0x1d653d54edd)
      (.leaf 0x51d94744bd52ea3528bf62fa0be42f18bc42e98ba324608f1))) (.fork (.fork
      (.leaf 0x130f2a7ca5f) (.leaf 0x4bfd03240c0085)) (.leaf 0x57a55d7))) (.fork (.fork (.fork
      (.leaf 0x18c5037c0af) (.leaf 0x6a354ea53a146b)) (.fork (.leaf 0x19394e652f9)
      (.leaf 0x1383486cb13))) (.fork (.fork (.leaf 0x1d7f)
      (.leaf 0x652d7e059e146c51a94644ea0f70382cd4c293ca3523c4161)) (.leaf 0x2cf97ba5ec1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fc4bef) (.leaf 0xf723da0f5e)) (.fork (.leaf 0x519ce9f)
      (.leaf 0x3b90bad2e8caa2293ca3b23c4099))) (.fork (.fork (.leaf 0x1c1b275c937)
      (.leaf 0x16695949650592164648a50c5)) (.leaf 0x2e67545d4f5))) (.fork (.fork (.fork
      (.leaf 0x3a6c087) (.leaf 0x7af1eba7ae1eb6)) (.fork (.leaf 0xb96d227) (.leaf 0x10d843390c4)))
      (.fork (.fork (.leaf 0x15c92fc4bdf) (.leaf 0x1c1e2fa4a9e24dc8f1)) (.leaf 0x1ed76a75a23))))
      (.fork (.fork (.fork (.fork (.leaf 0x574d5cf) (.leaf
      (words [0xc72f10a5f23c0087, 0x91664310df03798b, 0xe1d3824de1377486, 0x5b3a2b8a59816564,
      0xb99ee5db3fecf]))) (.fork (.leaf 0x17e5437d01f) (.leaf 0x17e62fa09c926fc919))) (.fork (.fork
      (.leaf 0x17df) (.leaf 0x14d3)) (.leaf 0x64fd7d7))) (.fork (.fork (.fork (.leaf 0x2f8c913)
      (.leaf 0x4868f412f28a62293c93624d08f0)) (.fork (.leaf 0x2cf74ead381) (.leaf 0x1224382cdeb)))
      (.fork (.fork (.leaf 0x59b4e01) (.leaf 0x194b5f80f763838d57343ca4f))
      (.leaf 0x59d150c4e910d438109c7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2988a602978a5c) (.leaf 0x3d50f4a3d00e87)) (.fork (.leaf 0x4084e87)
      (.leaf 0xae59a876a017e75f197be5ed921043790db4074f402f98b0927589d427448d7))) (.fork (.fork
      (.leaf 0x18af24dc91f) (.leaf 0x543c161)) (.leaf 0x1d51537d479))) (.fork (.fork (.fork
      (.leaf 0x2a2ea8b2a2aa8a2a26) (.leaf 0xea23a80e9e)) (.fork (.leaf 0x5ee5219) (.leaf 0xdd9)))
      (.fork (.fork (.leaf 0x4c5cbc9) (.leaf 0x68798b65d38aa3)) (.leaf 0x2ce964e5925)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e8d3a1) (.leaf 0x5d697505d18be5)) (.fork (.leaf 0x101b)
      (.leaf 0x59814f35380f53382cba32c8493a23c48d6))) (.fork (.fork (.leaf 0x56e4a77)
      (.leaf 0x6a11a7e4090ddd3580d5e3530bec28d492c)) (.leaf 0x1ee559cd5f1))) (.fork (.fork (.fork
      (.leaf 0x1eb704bc0d5) (.leaf 0x15e251e931235c893e)) (.fork (.leaf 0x1c1f4ebd30b)
      (.leaf 0x2514936))) (.fork (.fork (.leaf 0x380cd29) (.leaf 0x103324b00b7))
      (.leaf 0x3ab0ea23a608d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a6ce97)
      (.leaf 0xb97ae54b929227)) (.fork (.leaf 0x5ed4f45)
      (.leaf 0x7541c006ff9bfa59214e03d04ee73a6cd6f2f28bc424d88f1))) (.fork (.fork (.leaf 0x358ca3b)
      (.leaf 0x75bcd6a2e74aa226fc932)) (.leaf 0x18ad575d5cb))) (.fork (.fork (.fork
      (.leaf 0x1505056408f) (.leaf 0xbfc2fa0bac)) (.fork (.leaf 0x4bd52eb) (.leaf 0x7544aa5)))
      (.fork (.fork (.leaf 0x5f24be9) (.leaf 0x13044be8e9a2fa4bc42988a4e)) (.leaf 0x6fedbf1))))
      (.fork (.fork (.fork (.fork (.leaf 0x5f757d9) (.leaf 0x10dc4360e0e2754161)) (.fork
      (.leaf 0x75e50d1) (.leaf 0x23c48d703040b7))) (.fork (.fork (.leaf 0x2ab4aa3)
      (.leaf 0x515917c45a0a3b24a48d705080b9028c085)) (.leaf 0x1d775f5d74b))) (.fork (.fork (.fork
      (.leaf 0x4bbc919) (.leaf 0x1229483ced337748f0)) (.fork (.leaf 0x174551d5459) (.leaf 0x15d7)))
      (.fork (.fork (.leaf 0x1a1735bcd61) (.leaf
      (words [0x9928d493624d091c, 0xcd6f35b0d602a78a, 0x1712f04ba1024382, 0xa57195c457094745,
      0x9365d0973e57755c, 0x6859]))) (.leaf 0x1a2462f17543b90aaf))))))

/-- A part of `db7_23`. -/
def db7_23_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927) (.leaf 0x7b59d6e70190c6))
      (.fork (.leaf 0x2b97383cdd9) (.leaf 0xba324d88f10584099))) (.fork (.fork
      (.leaf 0x175124f4919) (.leaf 0x2ce964d991c4e652fa4bc92294315025)) (.leaf 0x1aa1540d46b)))
      (.fork (.fork (.fork (.leaf 0x75cdd6f)
      (.leaf 0x166c54114fe43610d043290c64310f623d70eab3838df623ac161)) (.fork (.leaf 0x575d17b)
      (.leaf 0x51f946a2f388f1))) (.fork (.fork (.leaf 0x40a4bf3)
      (.leaf 0x68615c64bd903440c901d2ff0bf82eb4b0b2ac8a49252891c23a88d6)) (.leaf 0x1d8365258b1))))
      (.fork (.fork (.fork (.fork (.leaf 0x4c0d2ff) (.leaf 0x167c54513ac43709d3)) (.fork
      (.leaf 0xa7fcf4b) (.leaf 0xba32a648f123580c1))) (.fork (.fork (.leaf 0x4e94a63)
      (.leaf 0x54394fa4ba91683ab0e9e2eb4a7624608eb028c099)) (.leaf 0x1c1d59f55dd))) (.fork (.fork
      (.fork (.leaf 0x1ab105840b7) (.leaf 0x6aa10ce4074dfe2718915)) (.fork (.leaf 0x1a874e05303)
      (.leaf 0xee63b70ed2))) (.fork (.fork (.leaf 0xf3f375cd0f)
      (.leaf 0x6fb1a8764718c262e97585d3d214409d01d3d60ee837c0bf02abca9f2474143))
      (.leaf 0xae36b7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd6d)
      (.leaf 0x6ac9aa86a78bf8)) (.fork (.leaf 0x15e33b6cea9)
      (.leaf 0x1ee06a799365f817d83d98ed33838e0a37e8d0f2e989ca24a4913))) (.fork (.fork
      (.leaf 0xae249c9) (.leaf 0x1ed77b35ec74328f4837dcdf1)) (.leaf 0x175957c55bf))) (.fork (.fork
      (.fork (.leaf 0x13610474085) (.leaf 0x5f640a5)) (.fork (.leaf 0x545d3a7) (.leaf 0x3770dd6)))
      (.fork (.fork (.leaf 0x59d4bdf) (.leaf 0x4d84085)) (.leaf 0x2e516a8da97)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59c566f) (.leaf
      (words [0x5f29249c823c0087, 0xdf03798bc72f10a, 0xde13774855166436, 0x84e493914e1d37c4,
      0x66259816564e6939, 0x42b8c5ed967659b9, 0x2e67ae]))) (.fork (.leaf 0x688d031)
      (.leaf 0x6879a16685175a5d14be323c48d7))) (.fork (.fork (.leaf 0x6a0cb0b)
      (.leaf 0x6a65a8c6a29a866a09a134844f4435bca3524d88f1)) (.leaf 0x1beb5ecd747))) (.fork (.fork
      (.fork (.leaf 0x3d148dd) (.leaf 0x13923dd8bac)) (.fork (.leaf 0x4e9d3a3)
      (.leaf 0x3b4cdfb35c8a35))) (.fork (.fork (.leaf 0x17d337ecd4d)
      (.leaf 0xb3facf67b0967f594917f3d10de02eb4a71)) (.leaf 0x519945c514916e3a78a67)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1f) (.leaf 0x7591d5a754093c)) (.fork
      (.leaf 0x13173b7ce9b) (.leaf 0x17cc43290c840bcdfa2fb8160))) (.fork (.fork (.leaf 0x6a04929)
      (.leaf 0xb99eb8c7b69ed07b29ec359d566157c95ec4344e0f37c4ab2)) (.leaf 0x1eef5455489))) (.fork
      (.fork (.fork (.leaf 0x24640a5) (.leaf 0x5d197445d0973e)) (.fork (.leaf 0x7595225)
      (.leaf 0x2b7f))) (.fork (.fork (.leaf 0x14632fc4bd3) (.leaf 0x57a14804c6093e))
      (.leaf 0x1c116aa5a13)))) (.fork (.fork (.fork (.fork (.leaf 0x53854df)
      (.leaf 0xae5ab8cae09215)) (.fork (.leaf 0x571d027)
      (.leaf 0x6fed3864e012244888e9637b0d692f18ba324e88f1))) (.fork (.fork (.leaf 0x599ca73) (.leaf
      (words [0xca2e70a6226fc143, 0x8e9b3838df035d8b, 0xd60f543d10eda3a7, 0x8538138a4df12283,
      0xc186fe965a57b15d, 0x7ba1eca7541]))) (.leaf 0x2e5759bd65b))) (.fork (.fork (.fork
      (.leaf 0x2b890564131) (.leaf 0xd7f3540bac2a88a9e28ec93723ac0c1)) (.fork (.leaf 0x1eef4e9d321)
      (.leaf 0x2b90760dd51))) (.fork (.fork (.leaf 0x51e4d73) (.leaf 0x4078ba32a7c93623c4099))
      (.leaf 0x15dc51d130c35b0933))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3db0f6a3da0f66)
      (.leaf 0x2a9c93f)) (.fork (.leaf 0x688ceeb) (.leaf 0xed42e9cab32a60a48))) (.fork (.fork
      (.leaf 0x40cca4f) (.leaf 0x4314f533b6cdf12f789d7)) (.leaf 0x194559cd5c9))) (.fork (.fork
      (.fork (.leaf 0x1671056409b) (.leaf 0x649991e647191448a0df02c80143)) (.fork
      (.leaf 0x17dd4e8d2ef) (.leaf 0x7025beb))) (.fork (.fork (.leaf 0x687cbfd)
      (.leaf 0x15ca57195c24bd90324078bd929dc91c)) (.leaf 0x2ced75f5d59)))) (.fork (.fork (.fork
      (.fork (.leaf 0x684da11) (.leaf 0x6ff1bfa5f1d745)) (.fork (.leaf 0xb97d0d9)
      (.leaf 0x23c48d703540c3))) (.fork (.fork (.leaf 0x2c74b09) (.leaf
      (words [0xd703040a30264085, 0xcbcb28ec91923c48, 0xdc0f453a7cbef2f8, 0x248410de43190273,
      0xab05f817d851ad21, 0x41ed47b09c106ad9, 0x2e60b3b2b96ae]))) (.leaf 0x5f1d7b7))) (.fork (.fork
      (.fork (.leaf 0x51bc933) (.leaf 0x48a516723c0084)) (.leaf 0x18ad51d5461)) (.fork (.fork
      (.leaf 0x35fcd6b) (.leaf 0x3aacbde2e8c93623c4099)) (.leaf 0xd403280c0))))))

/-- A part of `db7_23`. -/
def db7_23_33 : Bank ℕ :=
  .fork db7_23_31 db7_23_32

/-- A part of `db7_23`. -/
def db7_23_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x1a2a6881a1640d0bf7))
      (.fork (.leaf 0x1ed737dcd7f) (.leaf 0x3578ba328ec93623c4161028c099))) (.fork (.fork
      (.leaf 0x59dc9d7) (.leaf
      (words [0x5e2f38ba22c4ca66, 0x10d940c90304094f, 0x44550353bd454487, 0x66ac1a9e64c191c5,
      0x1ab]))) (.leaf 0x1a83538d46b))) (.fork (.fork (.fork (.leaf 0x1c1e7071c1a7061c16)
      (.leaf 0x598165e45fcddc2f78ba2)) (.fork (.leaf 0x541516f) (.leaf 0x2ce954054e8))) (.fork
      (.fork (.leaf 0x2fccbad) (.leaf
      (words [0xd12ac8a73252814f, 0x117240a0d762fb4b, 0x15d3034c012fe4bf, 0x573d5c951d14635,
      0x74c59ed5f257a15e, 0x81a2468618ac5d39, 0x7b]))) (.leaf 0x1c1b653d8af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4855211) (.leaf 0x15ba51492ea3528919)) (.fork (.leaf 0x1ed13d64ee7)
      (.leaf 0x2f70ba32988a5f23c48d6))) (.fork (.fork (.leaf 0x13792c24a5f)
      (.leaf 0x3a5cbad2988085)) (.leaf 0x1bfb59855d7))) (.fork (.fork (.fork (.leaf 0x1a2d037c0b9)
      (.leaf 0x2e545f650ce4074915)) (.fork (.leaf 0x1a2b4c6d2ff) (.leaf 0xb112a640c1))) (.fork
      (.fork (.leaf 0x2b7d) (.leaf 0x15d62fa4bde2f3893623c4099)) (.leaf 0xb3b6b8d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0x545950c54091712f50a6c)) (.fork
      (.leaf 0x14fb3d8cea1)
      (.leaf 0x1ece5d3d65d57c95f057995e056fcf553ba0ee63b78b092a8893023a88d7))) (.fork (.fork
      (.leaf 0x1edb26fc94b) (.leaf 0xb96ae54704101d37f8df135fcd61)) (.leaf 0x57555c1))) (.fork
      (.fork (.fork (.leaf 0x23c085) (.leaf 0x4bcc085)) (.fork (.leaf 0x51e5319)
      (.leaf 0x3a80e9e))) (.fork (.fork (.leaf 0x57a4bdd) (.leaf 0x4bd4be923c40a30264085))
      (.leaf 0x2b836a85a83)))) (.fork (.fork (.fork (.fork (.leaf 0x5925647)
      (.leaf 0x69f103324a0143)) (.fork (.leaf 0x64bd029) (.leaf 0x15d151ad30435788f1))) (.fork
      (.fork (.leaf 0x64bcb21) (.leaf 0x3d14a6228ec8f1235c0c102dc0a30264085)) (.leaf 0x6a1d7bf)))
      (.fork (.fork (.fork (.leaf 0x3a8c8dd) (.leaf 0x1c1a59892293828dfe37e8a9e28ec9c123c0085))
      (.fork (.leaf 0x2e654eb5391) (.leaf 0x703dbe7))) (.fork (.fork (.leaf 0x17593604d51)
      (.leaf 0x3aacd573550bde2e8ca3b24d891923c4161028c099)) (.leaf 0xbf82fb8be4)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a9caa5) (.leaf 0x5f217be5ed101d2fa0918)) (.fork
      (.leaf 0xed1) (.leaf
      (words [0xd624648f10264087, 0x8ba62c24aa42a7c9, 0x780d72355cbe42f7, 0x869f191c3ba8e0e3,
      0x1aa])))) (.fork (.fork (.leaf 0x194f275c91f) (.leaf 0x146a518145645c8ea2))
      (.leaf 0x1d85545d47f))) (.fork (.fork (.fork (.leaf 0x2cf4b3cacf0b3bacec)
      (.leaf 0x4c893204c7931a)) (.fork (.leaf 0x64c5229) (.leaf 0xe99))) (.fork (.fork
      (.leaf 0x4e4cbcb) (.leaf 0xbe92f44a6223c40a30264085)) (.leaf 0x652593f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x51ad467) (.leaf 0xb94aceaae090c5)) (.fork (.leaf 0x515501d)
      (.leaf 0xf583d48ba323c48d6))) (.fork (.fork (.leaf 0x15f32acca73)
      (.leaf 0x1392357cd4c28d40a3)) (.leaf 0x2b9559f564b))) (.fork (.fork (.fork (.leaf 0x3f40f3)
      (.leaf 0xb3a5aa364ed7bc4870b13)) (.fork (.leaf 0x1ebd4ded321) (.leaf 0xb956b86))) (.fork
      (.fork (.leaf 0x4e44df1) (.leaf 0x101e2f78a9f24d88f10584099))
      (.leaf 0x571145c4bd1024355091f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bacee5)
      (.leaf 0x121e3d38de62c58139)) (.fork (.leaf 0x6454f3f)
      (.leaf 0x1a2968618b05d3947451854582f448f1))) (.fork (.fork (.leaf 0x3824a35)
      (.leaf 0x7b41eca7541bfa57c95e04e28dea3770d6c2f78ba224f093a24c88ea)) (.leaf 0x191559355c5)))
      (.fork (.fork (.fork (.leaf 0x15ed0354099) (.leaf 0x64c19266471025)) (.fork
      (.leaf 0x17b34ded2ef) (.leaf 0x1ab14364161))) (.fork (.fork (.leaf 0x190f319cbef)
      (.leaf 0x13044bd4bed2fa4a3b23c4099)) (.leaf 0x7b2dd63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19266491922648191e) (.leaf 0xb99ecfeae490df)) (.fork (.leaf 0xb3a50c9)
      (.leaf 0x18c2630175a354093d24cc91c23c40b6))) (.fork (.fork (.leaf 0x1ecb2c6caad)
      (.leaf 0x6fb1a7f68612143d14ede2ff0bf8)) (.leaf 0x5ee57af))) (.fork (.fork (.fork
      (.leaf 0x4e649c1) (.leaf 0x4e492292c6ca35252c8f0)) (.leaf 0x17c153d5453)) (.fork (.fork
      (.leaf 0x1a8d3794d63) (.leaf 0x59f94763aacd0f2f78bad2e8ca9e29cca66293c1610304099))
      (.leaf 0x6a1991e5ed8b15))))))

/-- A part of `db7_23`. -/
def db7_23_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26689982658994)
      (.leaf 0x136a4d813564d30e99)) (.fork (.leaf 0x2e4f37dcded)
      (.leaf 0x6ad97e65f817d23dd8f703d98be8275c9c7))) (.fork (.fork (.leaf 0x5edc919)
      (.leaf 0x29a0a66)) (.leaf 0x1bf753b5475))) (.fork (.fork (.fork (.leaf 0x7b35ecb)
      (.leaf 0xa6c29a0a66)) (.fork (.leaf 0x59ad17d) (.leaf 0x2a8c8f1))) (.fork (.fork
      (.leaf 0x12f12f94bcb) (.leaf 0x6a099265ef97b24e453804be116840bd01d3a60bfa2f98b132988a5f))
      (.leaf 0x64c5915)))) (.fork (.fork (.fork (.fork (.leaf 0x4df5379) (.leaf 0x68818b85d40aa5))
      (.fork (.leaf 0x2cef3d9cf49) (.leaf 0x1d636a5cf532e8c8f123580c1))) (.fork (.fork
      (.leaf 0x148b2acca69) (.leaf 0x596965259216464e30f553aacea13758b9c)) (.leaf 0x1d8559fd5e7)))
      (.fork (.fork (.fork (.leaf 0x1c1b058c0c3) (.leaf 0xf583d24f44)) (.fork (.leaf 0x4c6d30d)
      (.leaf 0x37c4b9c))) (.fork (.fork (.leaf 0x433cdff) (.leaf 0x7b81c0f6aa101d37f8931))
      (.leaf 0xb95ee4d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4ded)
      (.leaf 0x2b96ae32b824844b0c)) (.fork (.leaf 0x166b3d8ceab)
      (.leaf 0x7001be8592138c3ba8ee63b7cbca2ac8a6228d093623c4131))) (.fork (.fork (.leaf 0xb9849d1)
      (.leaf 0x1ee87b5d0de436cdf1275c161)) (.leaf 0x17d759b55bf))) (.fork (.fork (.fork
      (.leaf 0x13ab058c087) (.leaf 0x73f40df)) (.fork (.leaf 0x597538d) (.leaf 0x2528936))) (.fork
      (.fork (.leaf 0x5d44be7) (.leaf 0x5d9c0a3)) (.leaf 0x7b35bfd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ecd7af) (.leaf 0x13904e18a63)) (.fork (.leaf 0x6a5d035) (.leaf 0x652c8f1235c0b7)))
      (.fork (.fork (.leaf 0x6ef4a9b) (.leaf 0x15c851812f840a0d58)) (.leaf 0x1c135f6d747))) (.fork
      (.fork (.fork (.leaf 0x437c9d5) (.leaf 0x13863d60e9b3780ddd2f28b9c)) (.fork (.leaf 0x59b5505)
      (.leaf 0x935))) (.fork (.fork (.leaf 0x19153774d57)
      (.leaf 0x6ab193643790dc43290353d98f5e3824dfa343cbfc2e980a5))
      (.leaf 0x1a1462b17443b50a99)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f6cbd9)
      (.leaf 0x2e5cb3d2b8c43449cc)) (.fork (.leaf 0x138b3d4ce95)
      (.leaf 0x18ae62b175440c903040a0ee83b98ee42fa0be42f88ba6))) (.fork (.fork (.leaf 0x252c937)
      (.leaf 0x164948a521943790d22e88085)) (.leaf 0x2ce954054ed))) (.fork (.fork (.fork
      (.leaf 0x2f7c09b) (.leaf 0x6999a646989a60)) (.fork (.leaf 0xae35213) (.leaf 0x6f9c0c1)))
      (.fork (.fork (.leaf 0x53f4bcf) (.leaf
      (words [0xbf24b00b9028c099, 0x8bd12e8ca7627509, 0x5c90282fb4be82f7, 0xc56e146b518d2ea4,
      0x67e59d95cf57255b, 0x1a246861]))) (.leaf 0x1d716a8da1f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5455511) (.leaf 0x4328f6237e814d)) (.fork (.leaf 0x5d0d01d)
      (.leaf 0x12244344bcf2e8c8f1))) (.fork (.fork (.leaf 0x5d64ab1)
      (.leaf 0x4bf92ea45c903240c0eac3a88d5e2eb4ba329cc92c24600b7028c099)) (.leaf 0x59ed66d)))
      (.fork (.fork (.fork (.leaf 0x29d48bf) (.leaf 0x53e93864e0916e37e8bdf2f38ba72e8ca9e29988f0))
      (.fork (.leaf 0x2b874e75379) (.leaf 0x1383486cb10))) (.fork (.fork (.leaf 0x56e4d51)
      (.leaf 0x2a7c93623c4099)) (.leaf 0x57a94824c68949))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40d5033) (.leaf 0x484cddb)) (.fork (.leaf 0x1bf33d2ced3)
      (.leaf 0x3b48be92e8ca6228d48f123740a3))) (.fork (.fork (.leaf 0x48a4b1f) (.leaf
      (words [0xb228ec9c924d8085, 0xd01d383cdfa2f10a, 0xea122943790ca431, 0x4ae59eee6a797e24,
      0x2e5]))) (.leaf 0x1a87595d5d1))) (.fork (.fork (.fork (.leaf 0x17a504940a3)
      (.leaf 0xb3facf4b3a921c)) (.fork (.leaf 0x18c14c6d2f5) (.leaf 0x1eb959255f257c0aad))) (.fork
      (.fork (.leaf 0x6a74bf7) (.leaf 0x51a8be92f38a3423c4099)) (.leaf 0x7605d77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6a5da95) (.leaf 0xd6d2a780c1)) (.fork (.leaf 0x13794845167)
      (.leaf 0x15dd23c48d7))) (.fork (.fork (.leaf 0xb97cb1f) (.leaf
      (words [0x10293c8f1235c0c3, 0x8df12f78bd22e88b, 0x378f663d14ea837e, 0xf537d382486d1714,
      0xb90ae31ed054594e, 0x2e60b3facf6ae5a]))) (.leaf 0x5f8d7cf))) (.fork (.fork (.fork
      (.leaf 0x542c9cb) (.leaf 0x165248a4dfa2f74085)) (.leaf 0x18c15225463)) (.fork (.fork
      (.leaf 0x1c113804d6b) (.leaf 0x18c262e92f4459cd542fc0bec2f2c91c))
      (.leaf 0x13204c5930c45a0bc7))))))

/-- A part of `db7_23`. -/
def db7_23_36 : Bank ℕ :=
  .fork db7_23_34 db7_23_35

/-- A part of `db7_23`. -/
def db7_23_37 : Bank ℕ :=
  .fork db7_23_33 db7_23_36

/-- A part of `db7_23`. -/
def db7_23_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0x18c062d98ac40a0bed))
      (.fork (.leaf 0x1d85383cd77) (.leaf 0x1ee168918ae62b175440a0bef2ac894a))) (.fork (.fork
      (.leaf 0x59a49c1) (.leaf 0x164953d13aa48a4ba204bc085)) (.leaf 0x1a2b522d469))) (.fork (.fork
      (.fork (.leaf 0x1c0a7021c067011c02) (.leaf 0x578917c45e8eac2f7cbad)) (.fork
      (.leaf 0x14e14845171) (.leaf 0x1eee59e94814c650da4310dff35ac93d24cc8f1))) (.fork (.fork
      (.leaf 0xe992f24bad) (.leaf 0x5f217c25f0174753d54794e452ef45a0f593a6cbc72e9ca69))
      (.leaf 0x1bf164858a9)))) (.fork (.fork (.fork (.fork (.leaf 0x45fd17b) (.leaf 0x4374f75))
      (.fork (.leaf 0x1eb73cfcee5) (.leaf 0x2fa0ba323c48dd03040a3))) (.fork (.fork
      (.leaf 0x131b2abca63) (.leaf 0x4328f5437c40a3)) (.leaf 0x1bed59255d7))) (.fork (.fork (.fork
      (.leaf 0x194b058c0af) (.leaf 0xb9796484598f54343cbda2e70a5d23ac145)) (.fork
      (.leaf 0x1a154c35303) (.leaf
      (words [0xc72c4ca662978143, 0x8bf62f48bce2f28b, 0xbf117045b8e962fe, 0x46a4137c4dd93004,
      0x1a9])))) (.fork (.fork (.leaf 0x319cc49) (.leaf 0x2fa4bd92f38a9f24d893423c4099))
      (.leaf 0x7b7ded5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50)
      (.leaf 0x4eb93a44e691672f28a62)) (.fork (.leaf 0x14df3cfce9f)
      (.leaf 0x15be56f15b851514504ba0eaa3540d4c2fa0be62f7cb9d24508d7))) (.fork (.fork
      (.leaf 0x7994947) (.leaf 0x59193a848a521945e50de3770ba22724085)) (.leaf 0x54454fb))) (.fork
      (.fork (.fork (.leaf 0x40d40b9) (.leaf 0xae32b8aae22b86)) (.fork (.leaf 0x514d2eb)
      (.leaf 0xf6237e814d))) (.fork (.fork (.leaf 0x575cbd9) (.leaf
      (words [0xd4274891c23a88d6, 0xd7f2fb4bd229a49, 0xbd01d3dc0e9e382, 0x4ba917c45e91724,
      0x46851714504ea12f, 0xe950d53d546e51a9, 0x59c166c599966256, 0xe05f7173e59e1674,
      0x6a59a9464d97]))) (.leaf 0x272d6a0da65)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15e857995e457895e0) (.leaf 0xae4da7c4ddd3004598f773a58e0e357cd582c2ca5f0584087))
      (.fork (.leaf 0x6455025) (.leaf 0xf453a54bc92e8c8f1))) (.fork (.fork (.leaf 0x62ecab3)
      (.leaf 0xff)) (.leaf 0x69f57af))) (.fork (.fork (.fork (.leaf 0x35b4937)
      (.leaf 0x166c4e610ca4320dfa298c9d426fc8eb)) (.fork (.leaf 0x2e5d4e9538d) (.leaf 0xdf1)))
      (.fork (.fork (.leaf 0x174535bcd4f) (.leaf 0x57395ba4bd51783aa0d58293c8f1))
      (.leaf 0x59f15144eb10dc38309d3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29dca73) (.leaf 0x53d14ea5380bd0)) (.fork (.leaf 0x10c93d84e87)
      (.leaf 0xd0f2f78ba32a7c8f1028c099))) (.fork (.fork (.leaf 0x646491f) (.leaf 0x14f45380bd0))
      (.leaf 0x1d6553e5481))) (.fork (.fork (.fork (.leaf 0xae36b8b) (.leaf 0x407901c)) (.fork
      (.leaf 0x6455213) (.leaf 0x8dc))) (.fork (.fork (.leaf 0x4ddcbc5) (.leaf
      (words [0xa72a7894a24f4936, 0x8edb35d8d592fb4b, 0xc012fe4bf10283b9, 0x863015c951f93034,
      0x1a1]))) (.leaf 0x2e5764fd92b)))) (.fork (.fork (.fork (.fork (.leaf 0x5165453)
      (.leaf 0x28aa9d08f61)) (.fork (.leaf 0x4e4d0c9) (.leaf 0x121b3d4cba323c48d6))) (.fork (.fork
      (.leaf 0x15d92a64a71) (.leaf 0x3d60f443aace9b2e8ca3b23c412f)) (.leaf 0x2b8159a564b))) (.fork
      (.fork (.fork (.leaf 0x1ee905840d5) (.leaf 0x6a61a926a41a185f9903240c0e0f35fcd502e88a3b))
      (.fork (.leaf 0x1d7b4e8d317) (.leaf 0x760c160))) (.fork (.fork (.leaf 0x4c3cd6f)
      (.leaf 0x15d62f78ba32a7c93623c4099)) (.leaf 0x56f14544bb101c3530915))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3ab4eab) (.leaf 0x102a3568bf224880ad)) (.fork (.leaf 0x5f8cf73)
      (.leaf 0x6fa12102abcaa62a708f1))) (.fork (.fork (.leaf 0xd812ac4a3b)
      (.leaf 0x7b590c6053c0c3)) (.leaf 0x18b1578d5cb))) (.fork (.fork (.fork (.leaf 0x15c302bc099)
      (.leaf 0xab22a78a4e)) (.fork (.leaf 0x174b4c4d2eb) (.leaf 0x17705d98d4f))) (.fork (.fork
      (.leaf 0x62c4bed) (.leaf 0x62a98a851d5461)) (.leaf 0x2e5f707dbfd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x62e58b7) (.leaf 0x2e5dae0d7e05ed97ae5eb101f3cf8e0f26fc0a3)) (.fork
      (.leaf 0xaded0cb) (.leaf 0x174457715d651d146a514d2f02fdcbce2a708f1235c0d5))) (.fork (.fork
      (.leaf 0x7604aa3) (.leaf 0x4bf8e9b28d08f1235c0a30264085)) (.leaf 0x1ed15f25757))) (.fork
      (.fork (.fork (.leaf 0x4c6c947) (.leaf 0x1eb948a520f37708f0)) (.fork (.leaf 0x17595225457)
      (.leaf 0x93a))) (.fork (.fork (.leaf 0x1a7d3774d5f)
      (.leaf 0x3dd8f6237e8bde2e8ca6724d88f10304099)) (.leaf 0x6a0991a5ec92123d08b09))))))

/-- A part of `db7_23`. -/
def db7_23_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b) (.leaf 0x177a5dc17665d70d4f))
      (.fork (.leaf 0x2ced3804de1) (.leaf 0x24d88f10584099))) (.fork (.fork (.leaf 0x5dc4913)
      (.leaf 0xb3d9649545150e4eb12292f44ba204bc085)) (.leaf 0x1ab7545546b))) (.fork (.fork (.fork
      (.leaf 0x7ae5eb7) (.leaf 0x9182450912)) (.fork (.leaf 0x164d484517f)
      (.leaf 0x174e51fd46b35c88f1))) (.fork (.fork (.leaf 0x45fcbdd) (.leaf 0x191457192f640a491c))
      (.leaf 0x1ec564958c1)))) (.fork (.fork (.fork (.fork (.leaf 0x4c5d313)
      (.leaf 0x51b14625160a67)) (.fork (.leaf 0x2b873d9cf3f) (.leaf 0xf533d10dea2eb4b9c23c40d7)))
      (.fork (.fork (.leaf 0x5194a69) (.leaf 0xa62058414d050c12f041c0eb03540c102dc0a30264085))
      (.leaf 0x1d5d595d5e7))) (.fork (.fork (.fork (.leaf 0x1be704bc0c1)
      (.leaf 0x5438dfa343cbdb2e70a9e29988f0053008e)) (.fork (.leaf 0x1aa34e5d305)
      (.leaf 0x9d427289bf))) (.fork (.fork (.leaf 0xf6737fcd0f)
      (.leaf 0x57195c14c110324078bde2f64a9f23c4099)) (.leaf 0xb97ecfd))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3764dd7) (.leaf 0x7ba9ee07b58aae)) (.fork (.leaf 0x164b3d14ead)
      (.leaf 0xa9f23c40a3))) (.fork (.fork (.leaf 0xb3dc9d7) (.leaf 0x2e67707dbf26fa09d7))
      (.leaf 0x17bb595d5c1))) (.fork (.fork (.fork (.leaf 0x13950534085) (.leaf 0x64dc14f)) (.fork
      (.leaf 0x57a5319) (.leaf 0x4de4a5f))) (.fork (.fork (.leaf 0x2ff4be9) (.leaf 0x5dec0a5))
      (.leaf 0x6ac5aa7)))) (.fork (.fork (.fork (.fork (.leaf 0x5d3d74b) (.leaf
      (words [0xac297c9c823c0099, 0xde62f1cbc42c28a, 0x5990d84340e9a37c, 0x24df13784bd92ec4,
      0x660595939a4e6139, 0x32b8a59d966e5989, 0xb99eb90ae]))) (.fork (.leaf 0x6a1d02f)
      (.leaf 0x6ad8bed2f388f1235c0b7))) (.fork (.fork (.leaf 0x6a44b21)
      (.leaf 0xa3b23c48d702dc0a30264085)) (.leaf 0x1c015f1d745))) (.fork (.fork (.fork
      (.leaf 0xf77274c8dd) (.leaf 0xae32b88adf9382486cf4b37c0bc42eb4b122c2cab229248f12374085))
      (.fork (.leaf 0x578d47b) (.leaf 0x1d8275b893c))) (.fork (.fork (.leaf 0x357cd55)
      (.leaf 0x1a15577146b4c14d6c24d8934)) (.leaf 0x57415c656f117a3aa8a71)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc5) (.leaf 0x2e50b3a2b80431c9c0)) (.fork
      (.leaf 0x13773cfce95) (.leaf 0x194b5f48f763838d0f2fa0a4f28ec0a3))) (.fork (.fork
      (.leaf 0x1aa1270492d) (.leaf 0xae352294344dfe2e889c6)) (.leaf 0x2b8754154e1))) (.fork (.fork
      (.fork (.leaf 0x29b4091) (.leaf 0x63098c062f18ba)) (.fork (.leaf 0x486520f) (.leaf 0x175d)))
      (.fork (.fork (.leaf 0x51dcbd3)
      (.leaf 0x15ce56e94684e993004bed17c4090ea82eb4a3526fc92c0264085)) (.leaf 0x1d536a0da1f))))
      (.fork (.fork (.fork (.fork (.leaf 0x53e54f5) (.leaf 0x3540be824600a3)) (.fork
      (.leaf 0x59ad0cb) (.leaf 0x17d8488cdeb2e8cb1a29c88f1))) (.fork (.fork (.leaf 0x5cfca99)
      (.leaf
      (words [0x43041c0eb02dc0a3, 0xcba3298892c235c1, 0xd592fe4ba8f443a6, 0xc57395ba51b93604,
      0x1a7]))) (.leaf 0x2e5f59e5661))) (.fork (.fork (.fork (.leaf 0x2e5f058c143)
      (.leaf 0x13a64868bda2e888f0)) (.fork (.leaf 0x4e05377) (.leaf 0x4c84936))) (.fork (.fork
      (.leaf 0x53ecdfb) (.leaf 0x6ac5a9e2fe0161)) (.leaf 0x15e8520131835e093d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x40a90284099024) (.leaf 0xd28)) (.fork (.leaf 0x6a44f59) (.leaf
      (words [0x4824f88f123740d5, 0xcd762fa4bce2ac89, 0x90f4b3ba0eda382, 0x5d5147651d12ea4,
      0x1a1862c17e])))) (.fork (.fork (.leaf 0x4364a49) (.leaf
      (words [0xd724d81310354085, 0x8d612f78bc428ec9, 0x74f763d88e0a37e, 0x943490c843110284,
      0xed6701967a4c7922, 0x2e677bb9]))) (.leaf 0x1a1f579d5d3))) (.fork (.fork (.fork
      (.leaf 0x174b032c0a3) (.leaf 0x13a74e6122645990d94338f5237d4be92e70a5d28d49bf252c0c1)) (.fork
      (.leaf 0x18ad4c352f9) (.leaf 0x148851e0bd3))) (.fork (.fork (.leaf 0x6a1cbf7)
      (.leaf 0x146a2fa4a772938a3b23c4099)) (.leaf 0x2e5b75f5d67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x68ada29) (.leaf 0xb99ee5db3e6cf565392104360e0f293c8f1)) (.fork (.leaf 0x43650cf)
      (.leaf 0x5d455dc24f48f1235c0d5))) (.fork (.fork (.leaf 0xb3dcb13)
      (.leaf 0x57614754c20a9e24d00c1)) (.leaf 0x2cfd5f9d7bd))) (.fork (.fork (.fork
      (.leaf 0x522c949) (.leaf 0x48a48f0)) (.leaf 0x18b951fd461)) (.fork (.fork
      (.leaf 0x1c0137c4d6b) (.leaf 0x7b95a2b5f60eeb)) (.leaf 0x3600d7635b0b9d))))))

/-- A part of `db7_23`. -/
def db7_23_40 : Bank ℕ :=
  .fork db7_23_38 db7_23_39

/-- A part of `db7_23`. -/
def db7_23_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23748d7) (.leaf 0x7af1d546fb1214))
      (.fork (.leaf 0x37c4ddd) (.leaf 0x1936357893623c4161028c099))) (.fork (.fork
      (.leaf 0x173f24dc915) (.leaf 0xb3d964954393ac48a4bd12e889d004bc085)) (.leaf 0x1a8753a546d)))
      (.fork (.fork (.fork (.leaf 0x1d5e7571d5a7561d56) (.leaf 0x7ba1d803824d69)) (.fork
      (.leaf 0x570d179) (.leaf 0x18c262e975a5d14d723550bfa2fd8bcf24e88f1))) (.fork (.fork
      (.leaf 0x31a4bad) (.leaf
      (words [0xf123741610264085, 0xb092a78a7628d08, 0xfe4bd02f28b1e2c5, 0xc40c90274090bfc2,
      0x46a51a145c4bf92f, 0xb9a185d31742573d, 0x75]))) (.leaf 0x1d6964a58b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x489d225) (.leaf 0x15e051e093f)) (.fork (.leaf 0x1ee33dacee9) (.leaf
      (words [0xd22e8cab2298c8f1, 0x4ddc3760dd62ff0b, 0x19d3944dd921040d, 0x4599164653e14895,
      0x2cf67b0da8])))) (.fork (.fork (.leaf 0x138d2c84a63)
      (.leaf 0x64a13924e193764090f603a6cde02f10a3523c48dd058414d04bc0b7028c099))
      (.leaf 0x1c0759a55d7))) (.fork (.fork (.fork (.leaf 0x1a8704ec0b7)
      (.leaf 0xf683d98dfa2e989d423ac14d)) (.fork (.leaf 0x1a294c85305)
      (.leaf 0x6854d6c3560d4e2a64a35))) (.fork (.fork (.leaf 0x2e63)
      (.leaf 0x17e559e8f772fa4bde29d8099)) (.leaf 0xb956b8d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3584d5f) (.leaf 0x59e166e599117f2f60a70)) (.fork (.leaf 0x15173ddcea1)
      (.leaf 0xba32a7c8f1))) (.fork (.fork (.leaf 0x2199) (.leaf 0x175b2ff4bad))
      (.leaf 0x174757755bf))) (.fork (.fork (.fork (.leaf 0x130102e4087) (.leaf 0x570c099)) (.fork
      (.leaf 0x53ed399) (.leaf 0x37e8d0f2e8c9d5))) (.fork (.fork (.leaf 0x595cbdf)
      (.leaf 0x4d34087)) (.leaf 0x2ce96a85a8f)))) (.fork (.fork (.fork (.fork (.leaf 0x597565b)
      (.leaf 0x5f117c05ed901f)) (.fork (.leaf 0x194f437d027) (.leaf 0x5744e9e29cc8f1235c0b7)))
      (.fork (.fork (.leaf 0x687caa9) (.leaf 0x51b14624be90324078d4e3530bef2470099))
      (.leaf 0x6aa57d9))) (.fork (.fork (.fork (.leaf 0xedd25048dd) (.leaf 0x1eb8483cf443b74ed3))
      (.fork (.leaf 0x4ea5393) (.leaf 0x3b70ed337ecd7228d493d))) (.fork (.fork
      (.leaf 0x17b53764d51) (.leaf 0x594cf583aacbde29cca4f)) (.leaf 0x4bf92f44ba91643a50a5d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c58b142c48b10)
      (.leaf 0x6a51a8a6a0102f2fe0928)) (.fork (.leaf 0x4bcce9b)
      (.leaf 0x4328f763838d612f94a9e275893723c48d7))) (.fork (.fork (.leaf 0x1a252514927)
      (.leaf 0x1d583794d77)) (.leaf 0x1ed153d548b))) (.fork (.fork (.fork
      (.leaf 0x2e5cb96ae58b95ae54) (.leaf 0x53b94ec53a94e8)) (.fork (.leaf 0x6a1d219)
      (.leaf 0x1029))) (.fork (.fork (.leaf 0x4e9cbc9) (.leaf
      (words [0x3525280b90264085, 0xbe42f44bc52a70a, 0x5f917c45e91722fb, 0xf572546b518d30e4,
      0x5d115c]))) (.leaf 0x1bf36a2da13)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148051f947c51e9478) (.leaf 0x13ac4e89398459cbc8)) (.fork (.leaf 0x53ed0c9)
      (.leaf 0x12123d60ba323c48d6))) (.fork (.fork (.leaf 0x164b2c2ca77) (.leaf
      (words [0xd503040b7028c085, 0x4a3b23c48d7041c0, 0xd10df12f38ba22c2, 0xc57395ba53cd0323,
      0xd506fe99285f097a, 0x7b29]))) (.leaf 0x2cf359cd657))) (.fork (.fork (.fork
      (.leaf 0x27430534113) (.leaf 0xb95acec7bb94e04eb53a44e853234348de23770bdb2c50ab2252c8f0))
      (.fork (.leaf 0x1ecd4e45323) (.leaf 0x75bc14c))) (.fork (.fork (.leaf 0x4eace0b)
      (.leaf 0x4078bde2a7c93623c4099)) (.leaf 0x57394664bf902e3578929))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d2cf49) (.leaf 0xa6b)) (.fork (.leaf 0x64dcf5f)
      (.leaf 0x3d64ed32fa4ba32988a3523c48dd03040a3))) (.fork (.fork (.leaf 0x3bacab1)
      (.leaf 0x7b81d766869a18542d489520547a51e145645c8eeb3a88a69)) (.leaf 0x192d59855cb))) (.fork
      (.fork (.fork (.leaf 0x165304ec09b) (.leaf 0x194e651193a)) (.fork (.leaf 0x17c94e452ed)
      (.leaf 0x3b9c94b))) (.fork (.fork (.leaf 0x64d4bed) (.leaf 0x4c112fa4bc0087))
      (.leaf 0x2b8d75f5d51)))) (.fork (.fork (.fork (.fork (.leaf 0x64ed935)
      (.leaf 0x2b8b65399375f317b243290c540c903037e8b09)) (.fork (.leaf 0xb3f50df)
      (.leaf 0x174623c48d703540c3))) (.fork (.fork (.leaf 0x7ba4aad) (.leaf
      (words [0xd703040a30264085, 0xcbd12e88a6223c48, 0xc8f453770bf72f6, 0xf51ad38a48391784,
      0xa2468617c259695c, 0x7b09a866a0d]))) (.leaf 0x2b835f3d7b5))) (.fork (.fork (.fork
      (.leaf 0x4e9c9d7) (.leaf 0x139348a48f0)) (.leaf 0x17d7541d453)) (.fork (.fork
      (.leaf 0x1aa337ecd61) (.leaf 0x1eea7609c1070117d859f8dfb35a4d0f2f78ba32a60a7623c416102dc099))
      (.leaf 0x6a799365f38f5e))))))

/-- A part of `db7_23`. -/
def db7_23_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d1) (.leaf 0x2a26a2fa75697b8f75))
      (.fork (.leaf 0x2e67382cdf1) (.leaf 0x6aa1a9e69f4bfc24b0163))) (.fork (.fork
      (.leaf 0x17d92724915) (.leaf 0x51bc0c1)) (.leaf 0x1c15542d475))) (.fork (.fork (.fork
      (.leaf 0x7b85edf) (.leaf 0xd583558d54)) (.fork (.leaf 0x59dd17f) (.leaf 0x913))) (.fork
      (.fork (.leaf 0x13032fecbc9)
      (.leaf 0x6a099265ef97b24e3138a4e013034be116840bd01d3a60bfa2f98b132988a5f))
      (.leaf 0x2b8b651591b)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538d)
      (.leaf 0x4c893184c38bc5)) (.fork (.leaf 0x2e5f3ddcf53)
      (.leaf 0x3d48ea137b0bdb2f20ba32c84a5e23c48d6))) (.fork (.fork (.leaf 0x53eca67)
      (.leaf 0x12143d10bad2e8ca3b053012f)) (.leaf 0x1ecd59755ef))) (.fork (.fork (.fork
      (.leaf 0x1d6505140cd) (.leaf 0x145f)) (.fork (.leaf 0x1c014e4530b) (.leaf 0x194b436d024)))
      (.fork (.fork (.leaf 0x12113774d29) (.leaf 0x15c64bd90292f9491c24600a3))
      (.leaf 0xb97ee5b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x382ce09)
      (.leaf 0x2cfeb3d2cea486cb16)) (.fork (.leaf 0x5cfced5)
      (.leaf 0x1eb87541c006ff9bfa6fd9648538116735bc936))) (.fork (.fork (.leaf 0xc65)
      (.leaf 0x7609d8059fceda37c4bde29d89d724e8099)) (.leaf 0x17e359fd5c1))) (.fork (.fork (.fork
      (.leaf 0x1487035c091) (.leaf 0x7b0c0d7)) (.fork (.leaf 0x59b53a5) (.leaf 0x1eca7589bfa)))
      (.fork (.fork (.leaf 0x5eb4be9) (.leaf 0x3a60a6729888d7)) (.leaf 0x6ff5be9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5f257c7) (.leaf 0x1941)) (.fork (.leaf 0x1ab3437d035)
      (.leaf 0x15c923c48d702dc0a3))) (.fork (.fork (.leaf 0x1c012c84a9b) (.leaf
      (words [0x62292492c24a4919, 0xd5e2f18b0a2998a, 0x5a10343a78e983a5, 0xe51594504bf92ea4,
      0x64a17b657515c]))) (.leaf 0x1d555ec5751))) (.fork (.fork (.fork (.leaf 0x252c8f1)
      (.leaf 0x48a520f3d60df03780dd6343ca4e23c48dd)) (.fork (.leaf 0x51b5459)
      (.leaf 0x16764e0d37c26fc0c1))) (.fork (.fork (.leaf 0x193537d4d55) (.leaf
      (words [0x9e28d493624d091c, 0xcd6f35b0d603550a, 0x1712f04ba1024382, 0x25cf95c957114745,
      0x1a1664d974]))) (.leaf 0x1a2062e17503b80aa3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f9cbe3) (.leaf 0xb97acf6ae390dd)) (.fork (.leaf 0x139b3d7ce9b)
      (.leaf 0x40c901e3d54ee83b78ed435fcd60357cbe52c24a9924dc8f1))) (.fork (.fork
      (.leaf 0x1c0726fc933) (.leaf 0x6a49229437ce0f2e88a4f)) (.leaf 0x2e5154054f7))) (.fork (.fork
      (.fork (.leaf 0x35440a5) (.leaf 0x7051c127041c0e)) (.fork (.leaf 0xb3b5219)
      (.leaf 0x54054e3))) (.fork (.fork (.leaf 0x15c12fa4bdb)
      (.leaf 0x51a938a4be8eab3a6cbe92f40bce2e70b1e2c50b0929d8a6223c4099)) (.leaf 0x1ec16a2da23))))
      (.fork (.fork (.fork (.fork (.leaf 0x15ca57215c657115c2)
      (.leaf 0x131e4598ed33ab0e9735d8d6c35a8bc7)) (.fork (.leaf 0x5f0501d)
      (.leaf 0x1ab76528ba323c4161))) (.fork (.fork (.leaf 0x5efcb15) (.leaf 0x1d25))
      (.leaf 0x62f5755))) (.fork (.fork (.fork (.leaf 0xaaf252c8bf)
      (.leaf 0x166253e8e0e3804d6c35a8a9e2a64a6228d4937)) (.fork (.leaf 0x2ced4e8d381)
      (.leaf 0x7074ed2))) (.fork (.fork (.leaf 0x5764d69)
      (.leaf 0x4ea116e437cf713820bde29d88f10584099)) (.leaf 0x59714f44e30dec))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x43450cf) (.leaf 0xe0d)) (.fork (.leaf 0x1c1f3ddced3)
      (.leaf 0x1a155d1d30d4be11683a60a62))) (.fork (.fork (.leaf 0x4bcca63) (.leaf
      (words [0xc6252891523a8131, 0x4d612f18a5e293c9, 0x59d0cf3d7cf5337c, 0xa59b139c4e293234,
      0xb97dec]))) (.leaf 0x1aa159ad5d3))) (.fork (.fork (.fork (.leaf 0x17cd05340a3)
      (.leaf 0x2e545f6165353a94e0489921b45990ce3d64dfe3578bc42e70b1329d88eb)) (.fork
      (.leaf 0x19154ddd2f9)
      (.leaf 0x7b45d5868893864df13164c513084bf121c45a0f593a50bc42c4ca9b2988085))) (.fork (.fork
      (.leaf 0x1c03) (.leaf 0x1c015f217c25f01747598165a577d5bc56e95b8)) (.leaf 0x2b957bbdebb))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ab66ad1ab26ac1aae) (.leaf 0x574946a4c0902f2fa4929))
      (.fork (.leaf 0x4e65169) (.leaf 0xe0e3604d69358493a23c40c0))) (.fork (.fork
      (.leaf 0xd512f94ba3) (.leaf
      (words [0x9d2a780c10264085, 0xbe22f6cbd12e98b, 0xc312f545e117240a, 0xf572546b518d30e4,
      0xa2468615e857595c, 0x1]))) (.leaf 0x6a05915))) (.fork (.fork (.fork (.leaf 0x56e4919)
      (.leaf 0x594d2293ab0085)) (.leaf 0x19395405461)) (.fork (.fork (.leaf 0x1d513764d75)
      (.leaf 0x2f7893623c4099)) (.leaf 0x148a520147645d0bd1))))))

/-- A part of `db7_23`. -/
def db7_23_43 : Bank ℕ :=
  .fork db7_23_41 db7_23_42

/-- A part of `db7_23`. -/
def db7_23_44 : Bank ℕ :=
  .fork db7_23_40 db7_23_43

/-- A part of `db7_23`. -/
def db7_23_45 : Bank ℕ :=
  .fork db7_23_37 db7_23_44

/-- A part of `db7_23`. -/
def db7_23_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x17565d317424070be5))
      (.fork (.leaf 0x1d7737fcd73) (.leaf 0x59ed5dc57590d0383cdf72a78a3b26fc9360304099))) (.fork
      (.fork (.leaf 0x1645) (.leaf 0x6aa13aa4ea13964df516743490ca431901d37f8bc62f109c6))
      (.leaf 0x1a1f51fd46b))) (.fork (.fork (.fork (.leaf 0x1c006ff9bfc6fe9bf8)
      (.leaf 0x19145eb0ddd357ca3b)) (.fork (.leaf 0x51e516f) (.leaf 0x15dc51d531235f8aa324e88f1)))
      (.fork (.fork (.leaf 0x37d4b9d)
      (.leaf 0x64c167857254f84ea13a645fd0274090e9b3838df037acbd02eb491c058412e))
      (.leaf 0x62ed8a9)))) (.fork (.fork (.fork (.fork (.leaf 0x45cd16f) (.leaf 0x4324f61)) (.fork
      (.leaf 0x1d773d9cedb) (.leaf 0xbe82e8ca6223c48dd030c0a3))) (.fork (.fork
      (.leaf 0x131b2ac4a5f) (.leaf
      (words [0x4a252094524b08ea, 0x4a5e293c9c926fc9, 0x7c4d613544bc62ab, 0x245c91674078f533,
      0x3234c81228485121, 0x814de515939c4e29, 0x5f897b4594965057, 0x6e68a1a2264d98c0, 0x7af5d])))
      (.leaf 0x57cd5d7))) (.fork (.fork (.fork (.leaf 0x192304ec0af) (.leaf
      (words [0x4605841430354085, 0x8dfe35c8b132ab89, 0x3a13a74e44f493b9, 0x675d9d7275b99365,
      0xe67b3f1eef7b31eb, 0x2]))) (.fork (.leaf 0x194d4ebd2f9)
      (.leaf 0x1ed17561a9068899304e453144c352fc4870bc72eb0b132a6ca62050c085))) (.fork (.fork
      (.leaf 0x1ed3) (.leaf 0x1915577146c4be52f44090dd63550bed2fa4bd92f38a9f24d8934))
      (.leaf 0x2e5d7b95ecd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fecbf9)
      (.leaf 0x43790d44328a4e)) (.fork (.leaf 0x147b3b6ce9f) (.leaf 0x2e8ca3b23c4099))) (.fork
      (.fork (.leaf 0x754493d) (.leaf 0x596d64648a50de43450ca4320ddc2e88085)) (.leaf 0x54354fb)))
      (.fork (.fork (.fork (.leaf 0x3d64145) (.leaf 0x7b91ee27b81ede)) (.fork (.leaf 0xb97d225)
      (.leaf 0xb992cfc436c9d4))) (.fork (.fork (.leaf 0x15d52ff4bdb)
      (.leaf 0x51a92f52fa4a6223c40a30264085)) (.leaf 0x1ee56aa5a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15de57715da57615d6) (.leaf 0x2b8337e8df03798ba2)) (.fork (.leaf 0x62c5029)
      (.leaf 0xba329888f1))) (.fork (.fork (.leaf 0x62c4aa3) (.leaf 0x18c5)) (.leaf 0x685d747)))
      (.fork (.fork (.fork (.leaf 0x9bd) (.leaf 0x575921a37e88f0)) (.fork (.leaf 0x2e514e6538f)
      (.leaf 0x1d857595224))) (.fork (.fork (.leaf 0x59e4e09)
      (.leaf 0x51a14544bd0eac2fdcbe32f60bce2e70a6629888d7)) (.leaf 0x59e15104ea10d838209d1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66) (.leaf 0x4e293804dd8bc4))
      (.fork (.leaf 0x3d0ce87) (.leaf
      (words [0xa42a7c9d623c4099, 0x8be32f78bd92c28a, 0xba0e0937b4de035a, 0x4078f673d00eea3,
      0x228489521043790d, 0x195c154494784ea9, 0x64517e75ef97b657, 0xbd7065a7c652991c, 0x1e]))))
      (.fork (.fork (.leaf 0x18c3252c91f) (.leaf 0x15c64bd9026355891d)) (.leaf 0x1d5d53bd47f)))
      (.fork (.fork (.fork (.leaf 0x2b8cae2ab88ae1ab84) (.leaf 0xf443d00f3e)) (.fork (.leaf 0x18a7)
      (.leaf 0x2b7b))) (.fork (.fork (.leaf 0x4c6cbc7) (.leaf
      (words [0xbf24f893124b0913, 0x8aaf2a7ca62297c9, 0x5a4d4e2f64bd22f3, 0x837c0d7635b8d6c3,
      0x16840b901e3a6ce9, 0xf92fc4ba917c45c5, 0x516939c4df13784b, 0x60572d4fc53a146d,
      0x57c75d6174e59a56, 0x5b9c0668a1a18645, 0x7b81d867]))) (.leaf 0x2cf5650d925)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4eb53ab) (.leaf 0x18ba62c0bf1)) (.fork (.leaf 0x1307)
      (.leaf 0x121b3d4cf4435a4b9c24ec8f103540c3))) (.fork (.fork (.leaf 0x5734a71)
      (.leaf 0x50c12f041c0eb03540c102dc0a30264085)) (.leaf 0x5945647))) (.fork (.fork (.fork
      (.leaf 0x1ecd05140d7) (.leaf 0x5d115e756f95ba522d3234078d4e2f94915)) (.fork
      (.leaf 0x1d594e05313) (.leaf 0x35dcb9c))) (.fork (.fork (.leaf 0x4bdcd57)
      (.leaf 0x2f78a9f24c48f10580099)) (.leaf 0x56e94524ba901a3528913))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a8ce9f) (.leaf 0x11743a90bd429b008f)) (.fork (.leaf 0x5f24f59)
      (.leaf 0x1a295d1d30d4be11683a60a62))) (.fork (.fork (.leaf 0xd6f2a6ca3b)
      (.leaf 0x2e60b932cfcb3a1aa86a41928488d21b4344f452c50a49)) (.leaf 0x18b157a55c9))) (.fork
      (.fork (.fork (.leaf 0x1513058c091) (.leaf 0x1aa85f60f68)) (.fork (.leaf 0x17474c3d2ed)
      (.leaf 0x63018b662b0bef))) (.fork (.fork (.leaf 0x5f9cbe9)
      (.leaf 0x57393044bd4d582fe4be92f60bc423c4099)) (.leaf 0x2cf97065bf1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5f9d7e3) (.leaf 0x64a19145f0122648490354078be82c80b092924918)) (.fork
      (.leaf 0x7b7d0cf) (.leaf 0x8f1235c0b7))) (.fork (.fork (.leaf 0x1d592c44aa3)
      (.leaf 0x1928645121840c901e3780b1e2c28a49)) (.leaf 0x1d855f9d74f))) (.fork (.fork (.fork
      (.leaf 0x4c34937) (.leaf
      (words [0x9c2978a4f28d4099, 0x9229486cbca2f10b, 0xe713924e2937c4dd, 0xa7b3d64854094fa4,
      0x2ce]))) (.fork (.leaf 0x174f5205457) (.leaf 0xdfb))) (.fork (.fork (.leaf 0x1a2335fcd5f)
      (.leaf
      (words [0x9e2a70a76299ca5e, 0xcd503528bfd2e9ca, 0x59ced43a58dfb35b, 0x84e512fe4bf12f24,
      0x8ac5f394714ea93a, 0x79c18701193864d9, 0x70]))) (.leaf 0x69d190c5e91204))))))

/-- A part of `db7_23`. -/
def db7_23_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4933) (.leaf 0x7b91d7c70510d4))
      (.fork (.leaf 0x37acde1) (.leaf 0xd6124d88f10584099))) (.fork (.fork (.leaf 0x17592524919)
      (.leaf 0xb94ace96a790ca431101d3d14dfa)) (.leaf 0x1aad542d46b))) (.fork (.fork (.fork
      (.leaf 0x760dd81) (.leaf 0x43290c43d8c8dd)) (.fork (.leaf 0x57a517f)
      (.leaf 0x1a185d3974c51fd46d517145a35c893a))) (.fork (.fork (.leaf 0x45a4bcb) (.leaf
      (words [0x4928ec91c02e4085, 0x4bf82f10ba22ac8a, 0xc152f640ccf44358, 0x257215c651813234,
      0x165]))) (.leaf 0x1d8165258b3)))) (.fork (.fork (.fork (.fork (.leaf 0x4c35309)
      (.leaf 0x13044be92f03a68a5d)) (.fork (.leaf 0x3d64f45) (.leaf 0x6891a1a684102e2ff0bfa)))
      (.fork (.fork (.leaf 0x29c4a67) (.leaf
      (words [0xd423c412f0304099, 0xa9e29d8a7329c09, 0xaa0e9e3820d7f2fb, 0x84dd93083d98f443,
      0x5ba545951254393a, 0xd994959e16645739, 0x7a]))) (.leaf 0x1c1f59ed5df))) (.fork (.fork (.fork
      (.leaf 0x1b95037c0c3) (.leaf 0x4338dfe35fcd5e2a78a3b2718915)) (.fork (.leaf 0x1a974e3d303)
      (.leaf 0x1c1d3ddced2))) (.fork (.fork (.leaf 0xf5337acd0f)
      (.leaf 0x7ba1ed675b90d2432d01d3dc0edb3584d0f2e980d5)) (.leaf 0xae46b87))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35dcd75) (.leaf 0x7079c147028a9e)) (.fork (.leaf 0x15f13bacead)
      (.leaf 0x56e92ea2f8cbcf2e74914))) (.fork (.fork (.leaf 0xb3b49c7)
      (.leaf 0xb99acfeae590de43709d6)) (.leaf 0x17b159355c1))) (.fork (.fork (.fork
      (.leaf 0x138304ec087) (.leaf 0x638c0fd)) (.fork (.leaf 0x5755305) (.leaf 0x9d427489c7)))
      (.fork (.fork (.leaf 0x59dcbdf) (.leaf 0x1d3874b8edf)) (.leaf 0x2e676adda95)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59fd67d)
      (.leaf 0x2e67b976cfeae1d7b65989660595939d4e1d2144340de62c2ca4927208f0)) (.fork
      (.leaf 0x6a0d033) (.leaf 0x15d657448f1235c0b7))) (.fork (.fork (.leaf 0x6a34b15)
      (.leaf 0xf4528ec8f1235c14302dc0a30264085)) (.leaf 0x1bf35efd747))) (.fork (.fork (.fork
      (.leaf 0xf67271c8d7) (.leaf 0xb3d6b8b4e8139e4e713824de0bcb)) (.fork (.leaf 0x573d467)
      (.leaf 0x3b6ced335c893d))) (.fork (.fork (.leaf 0x17e13824d4b)
      (.leaf 0x2f78ba328ec93624608f1028c099)) (.leaf 0x51a145e51511703a80a69)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2eb4ba7) (.leaf 0x7b41ec67af094a)) (.fork
      (.leaf 0x131b3ba4e9b) (.leaf 0x3584be32f78ba323c4099))) (.fork (.fork (.leaf 0x6a3c92d)
      (.leaf 0xb972b8c4e8137848a521b4340bcb)) (.leaf 0x2b8154054e3))) (.fork (.fork (.fork
      (.leaf 0x25040cd) (.leaf 0x5f717da5f617d6)) (.fork (.leaf 0x7b35225) (.leaf 0xddb))) (.fork
      (.fork (.leaf 0x146b2ff4bd3) (.leaf 0x573946a4be92f845c90243a58be82f64a35028c099))
      (.leaf 0x1c1f6adda13)))) (.fork (.fork (.fork (.fork (.leaf 0x14f853d94f453c94f0)
      (.leaf 0x2e5eb951227)) (.fork (.leaf 0x15e5) (.leaf 0x1224488921a4844f4b37b0ba323c40c3)))
      (.fork (.fork (.leaf 0x59b4a77) (.leaf
      (words [0x92a78a34251893a, 0xcd7f35d8d6c2e70b, 0x61bfa3b68e0e37a, 0xa7ba1ecc7b29d6e7,
      0xb3d9ee]))) (.leaf 0x2e5f59f565b))) (.fork (.fork (.fork (.leaf 0x2cf7058413b)
      (.leaf 0x36048f0)) (.fork (.leaf 0x2a034e0d36f) (.leaf 0xd6f2a6ca34))) (.fork (.fork
      (.leaf 0x5394ddd) (.leaf 0x64517ac357cba228ec0a3)) (.leaf 0x15e651f931635d893b))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3ddcf71) (.leaf 0xb0d)) (.fork (.leaf 0x69fcf3f)
      (.leaf 0x3d60ee63b50be92e8ca6228d493623c48dd))) (.fork (.fork (.leaf 0x2c2ca4f)
      (.leaf 0x1c064ea122943790d243290c8383cbc428ec9360304085)) (.leaf 0x1a17577d5d1))) (.fork
      (.fork (.fork (.leaf 0x2b40a3) (.leaf 0x37d8b9d)) (.fork (.leaf 0x17e54ebd2ef)
      (.leaf 0x68940d5))) (.fork (.fork (.leaf 0x68a4bfd)
      (.leaf 0x69f17be5ed97ac4e0903335fcbfc2f60b9c2988a3b23c48dd)) (.leaf 0x2e5175c5d67)))) (.fork
      (.fork (.fork (.fork (.leaf 0x687da1b) (.leaf
      (words [0x3424c88f103340c1, 0xcaa22a789c724f89, 0x78e0f3544bef2f6, 0x1518d0db43390284,
      0x5f057a15e657255c, 0x174e5d11]))) (.fork (.leaf 0xb99d0dd) (.leaf 0x1be92f908f1235c0d5)))
      (.fork (.fork (.leaf 0xb39cb13) (.leaf 0x685974c51ad45345c903440c8bf72f9cbd1))
      (.leaf 0x2cf55f657b7))) (.fork (.fork (.fork (.leaf 0x51e493b) (.leaf 0x48a4bca23c0099))
      (.leaf 0x18b15205461)) (.fork (.fork (.leaf 0x1bed3764d6f)
      (.leaf 0x1eda6ad9ab06a717d83d88eeb383cdf735fcbde2ac88f1030c0b7)) (.leaf 0x2ab0aa22a60a48))))))

/-- A part of `db7_23`. -/
def db7_23_48 : Bank ℕ :=
  .fork db7_23_46 db7_23_47

/-- A part of `db7_23`. -/
def db7_23_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x560156) (.leaf 0x6889a186838bfb)) (.fork
      (.leaf 0x1eef383cd7f) (.leaf 0x6a790353dd8e0e3828dfa3584bf82f7c161))) (.fork (.fork
      (.leaf 0x2474913) (.leaf
      (words [0x62293c9d724648d7, 0x8bdc2f60bd12e98a, 0xdd0ea83a58d582f7, 0x948490d14090f763,
      0x50051613a44ba922, 0x817c25ec96495445, 0x6a7994e64d99245f, 0xf5b3bab836ac1aa8, 0x2c])))
      (.leaf 0x1a8753a546b))) (.fork (.fork (.fork (.leaf 0x1d547549d507539d4c)
      (.leaf 0x75b8eda382cd7635c893a)) (.fork (.leaf 0x5455173) (.leaf 0x15dc2f3893d24d08f1)))
      (.fork (.fork (.leaf 0x3ba4bad)
      (.leaf 0x1a185d3974c57995e3573d5cb51b54614c0d3004bf92fc35d893e)) (.leaf 0x1d51646d8b1))))
      (.fork (.fork (.fork (.fork (.leaf 0x487521b) (.leaf 0x15d451b130440d0929)) (.fork
      (.leaf 0x1ed53d74ee5) (.leaf 0x35b8ba32a78a9c28d40c1))) (.fork (.fork (.leaf 0x13872c4ca63)
      (.leaf 0x6a197c25969646515938a4dd8e9e3530be82e88a6628ec8ea04bc0a3)) (.leaf 0x1c0159755d7)))
      (.fork (.fork (.fork (.leaf 0x1a7504940b7) (.leaf 0x3d98f623838dfa2eb09d423ac14d)) (.fork
      (.leaf 0x1a294c8d303) (.leaf 0x1a1a62b0edc2fa0bac2a6494b))) (.fork (.fork (.leaf 0x2cf1)
      (.leaf 0x64d97e0578147851ad03240c0f703600d6c2fb8be42f7c94824d893423c4161))
      (.leaf 0xb946b7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf 0x59f167259a11792f70a74)) (.fork (.leaf 0x15053d9cea1) (.leaf 0xbe92e8ca9f23c48dd)))
      (.fork (.fork (.leaf 0x1eed275c949) (.leaf 0x1ed762f4eeb2fb0b9d02dc0a3))
      (.leaf 0x1747577d5bd))) (.fork (.fork (.fork (.leaf 0x12f302bc085) (.leaf 0x4e84087)) (.fork
      (.leaf 0x537d377) (.leaf 0x4899224))) (.fork (.fork (.leaf 0x57ccbdd) (.leaf 0x4d5c085))
      (.leaf 0x2b936acda81)))) (.fork (.fork (.fork (.fork (.leaf 0x594d651)
      (.leaf 0x2e67b3fab875ed96604e753914e2938743610d03ddce013580b2027208f0)) (.fork
      (.leaf 0x193b432d027) (.leaf 0x3dc08f1235c0a5))) (.fork (.fork (.leaf 0x6854a9f)
      (.leaf 0x29888f1235c0c102dc0a30264085)) (.leaf 0x6a457c3))) (.fork (.fork (.fork
      (.leaf 0x249c8d7) (.leaf 0x2cfd59b54fb4e091672f2cb112998a34)) (.fork (.leaf 0x4e75397)
      (.leaf 0x2b8754114f453913a44e713914e31225436d0c52c6cb1027509bf))) (.fork (.fork
      (.leaf 0x17b33774d4f) (.leaf 0xead29cc099)) (.leaf 0x3578d543528d223438a3b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ac4aaf) (.leaf 0x64b992464690272fc0920)) (.fork
      (.leaf 0x3a7ce95) (.leaf 0xbde2e8ca9f23c4099))) (.fork (.fork (.leaf 0x1a1924f4927)
      (.leaf 0xb3d9ec34e08eab3804d7f)) (.leaf 0x1ec553b5489))) (.fork (.fork (.fork
      (.leaf 0xb3f6cf9) (.leaf 0x51d947451c146e)) (.fork (.leaf 0x69f520f) (.leaf 0xf45))) (.fork
      (.fork (.leaf 0x4e74bcb)
      (.leaf 0x64d95ba51a94684c012fe4ba917c45e917240d0ea82fa4bce298ca3524b0099))
      (.leaf 0x1be96a05a13)))) (.fork (.fork (.fork (.fork (.leaf 0x147651d147251c146e)
      (.leaf 0xb972cf4ae310d1)) (.fork (.leaf 0x1473) (.leaf 0x4848f58382cdd82e8c93a23c48d6)))
      (.fork (.fork (.leaf 0x589ca71) (.leaf 0x167659b14fa4e9939245cd1684074bce2eb09bf23ac14d))
      (.leaf 0x2ce959a5655))) (.fork (.fork (.fork (.leaf 0x474109) (.leaf
      (words [0xd3272c9c123ac143, 0xab22ab8a6929749, 0xf94bcb2c78b1c2c5, 0x6383cd6d3588d4e2,
      0x32348712194078ee, 0x814fb522d3ad4e0d, 0x5d0973e59b565757, 0x506a01a7c5f9d7d8,
      0x1ee87b51eb775b9d, 0x9ca]))) (.fork (.leaf 0x1ec34e1d323) (.leaf 0xb99ae5c4894b1b))) (.fork
      (.fork (.leaf 0x4e74dff) (.leaf
      (words [0xc52c781630534087, 0x12f2459d02837c0b, 0x49991c63098ba4de, 0x4b942cfeb3dab966,
      0xb982e5]))) (.leaf 0x57394664bf902e3578927))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d10f423d00f3e) (.leaf 0x10ce3d98dfe2718159)) (.fork (.leaf 0x647cf49)
      (.leaf 0x68597585d38f593b4ce9b2ff0be22eb0ba32ac8a9c298ca3523c48dd03040a3))) (.fork (.fork
      (.leaf 0x3b54a9f) (.leaf 0x193e542d461)) (.leaf 0x192759555c9))) (.fork (.fork (.fork
      (.leaf 0x16310474099) (.leaf 0x58014c)) (.fork (.leaf 0x17bf4e1d2ed)
      (.leaf 0x15d251a93023588927))) (.fork (.fork (.leaf 0x6454bf3)
      (.leaf 0x4bd4bed2fa4bde2f64a3b23c4099)) (.leaf 0x7595d51)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64c592d) (.leaf 0x1a7c64517b65eb14ea4e092183d60df1357cd4c2f78ba62e74b10)) (.fork
      (.leaf 0xb3b50d1) (.leaf 0x5d1c93323c48d703540c3))) (.fork (.fork (.leaf 0x7b5caaf) (.leaf
      (words [0xd703040a30264085, 0xcbdb2f2ca6223c48, 0x78f453770d512f8, 0x851ad38a48391784,
      0x7b35d6965a573d47, 0x1ec26a19a185f09]))) (.leaf 0x5f257ad))) (.fork (.fork (.fork
      (.leaf 0x4e8c9cb) (.leaf 0x122928d48f0)) (.leaf 0x17cd53ed457)) (.fork (.fork
      (.leaf 0x1a9937c4d61) (.leaf 0x1c1057b15d83aace0b37e8d72343cbde2eb4ba32a78a9829cc8f102dc099))
      (.leaf 0x6a619305f212283d60b1b))))))

/-- A part of `db7_23`. -/
def db7_23_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27249c7) (.leaf 0x1bda6f41bc66ef0ed5))
      (.fork (.leaf 0x2e5d3804df1)
      (.leaf 0x1d827061c044310f5d3d54ee83b98ede3824ddc35ccd0f24c08f1235c161))) (.fork (.fork
      (.leaf 0x5f04919) (.leaf 0x543150a5419504)) (.leaf 0x1c0553ed475))) (.fork (.fork (.fork
      (.leaf 0x7b5ded5) (.leaf 0xb142c48b10)) (.fork (.leaf 0x59cd17d) (.leaf 0xa9f))) (.fork
      (.fork (.leaf 0x12fb2fbcbcb) (.leaf 0x10322e88a3423c40a30264085)) (.leaf 0x64c591d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e1d383) (.leaf 0x1a8c64917bc4870b11)) (.fork
      (.leaf 0x2e573d9cf53) (.leaf 0x6a5cf532e8c8f123580c1))) (.fork (.fork (.leaf 0x14e92c44a67)
      (.leaf 0x7ba1c1845e8dfa3588a662988a3b235c14304bc11303540c102dc0a30264085))
      (.leaf 0x1ebd59355ef))) (.fork (.fork (.fork (.leaf 0x1d25041c0cd) (.leaf 0x90)) (.fork
      (.leaf 0x1be94de530b) (.leaf 0x3b7cba6))) (.fork (.fork (.leaf 0x356cd29)
      (.leaf 0x7061ab665298af5f81747437d01d3dd8be824648f1)) (.leaf 0xb99ee53))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37ecdf7) (.leaf 0x2cfcb3cace84864b14)) (.fork
      (.leaf 0x167b3dcceab) (.leaf 0x3d60f442eb0ba328ec8f1))) (.fork (.fork (.leaf 0x2f14a5d)
      (.leaf 0x59d150c4e909ca)) (.leaf 0x17e759fd5bd))) (.fork (.fork (.fork (.leaf 0x145f02bc091)
      (.leaf 0x7544131)) (.fork (.leaf 0x599d397) (.leaf 0xaac2a88a98))) (.fork (.fork
      (.leaf 0x5d64be9) (.leaf 0x5d740a5)) (.leaf 0x7b95c15)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5eed7b9) (.leaf 0xad)) (.fork (.leaf 0x1aad4345035) (.leaf 0x15c927448f1235c0b7)))
      (.fork (.fork (.leaf 0x1bf12c44a99) (.leaf
      (words [0x662988a4924b0929, 0xd5e2f18b1e2c28a, 0xd101e3a78e983a5, 0x4bf92ee4ba91684,
      0x7b657515ce515945, 0x1]))) (.leaf 0x5d5574b))) (.fork (.fork (.fork (.leaf 0x244c8eb)
      (.leaf 0x1d50538137848892183d10ed33aa0d7f2a7c8dd)) (.fork (.leaf 0x59cd505) (.leaf 0xf3f)))
      (.fork (.fork (.leaf 0x191f3784d57) (.leaf 0x2f78ba328ec93623c4099))
      (.leaf 0x1a1662b97463b58a9b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdb)
      (.leaf 0x2e66b3fab9643649d6)) (.fork (.leaf 0x13913d54e9b)
      (.leaf 0x17d85cf95c056e0d502fe0be62e8ca9f23c4099))) (.fork (.fork (.leaf 0x6fb4937)
      (.leaf 0x164948a4ba204bc085)) (.leaf 0x2cfd54554ed))) (.fork (.fork (.fork (.leaf 0x3134109)
      (.leaf 0x6fb1bea6fa1be6)) (.fork (.leaf 0x488d219) (.leaf 0x117c45c9168))) (.fork (.fork
      (.leaf 0x544cbd1) (.leaf 0x3ab0ea93a60e962fa00a3)) (.leaf 0x1ebd69fda23)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15c056f95bc56e95b8) (.leaf 0xe05)) (.fork (.leaf 0x5ed501f)
      (.leaf 0x48910d12e8c8f1))) (.fork (.fork (.leaf 0x5ed4b0b)
      (.leaf 0x630d8c0520546145c90282fbcbcf)) (.leaf 0x62bd73f))) (.fork (.fork (.fork
      (.leaf 0xa9b24dc8bf) (.leaf 0x13934e1d21a2f28085)) (.fork (.leaf 0x2b8b4e8d37d)
      (.leaf 0x1c1d3b48ba7))) (.fork (.fork (.leaf 0x573cd5f) (.leaf 0x652d7e03dd8e09343ca4f))
      (.leaf 0x59414e84e00de0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x432d0c5)
      (.leaf 0x489cdef)) (.fork (.leaf 0x1c073d7ced3) (.leaf 0x3b48be92e8ca3523c48dd03040a3)))
      (.fork (.fork (.leaf 0x4ba4a5f) (.leaf 0x12294328f5337c40a3)) (.leaf 0x1a8f59555d3))) (.fork
      (.fork (.fork (.leaf 0x17b704ec0a3) (.leaf 0x2cf67b0d4ea4e08eab3804d7f)) (.fork
      (.leaf 0x18c14c8d2f9) (.leaf 0x59214e04e9d3924e091712f68bc42c40a9b))) (.fork (.fork
      (.leaf 0x6adcbfd) (.leaf 0x1a1668519365f810303dc0bf92fb8bec293c161)) (.leaf 0x2b837b6deb9))))
      (.fork (.fork (.fork (.fork (.leaf 0x6a8da9f) (.leaf 0xaa82a78a4e28ec944)) (.fork
      (.leaf 0x138d4895167) (.leaf 0xd7f35a4aa323c40c0))) (.fork (.fork (.leaf 0x2f54ba3)
      (.leaf 0x5384dd60264085)) (.leaf 0x687d8b1))) (.fork (.fork (.fork (.leaf 0x54549d7)
      (.leaf 0x12293aa4bda2f28085)) (.leaf 0x192553bd461)) (.fork (.fork (.leaf 0x1c1d383cd6d)
      (.leaf 0xeab3584bde24d88f10584099)) (.leaf 0x148851f947445c8bcf))))))

/-- A part of `db7_23`. -/
def db7_23_51 : Bank ℕ :=
  .fork db7_23_49 db7_23_50

/-- A part of `db7_23`. -/
def db7_23_52 : Bank ℕ :=
  .fork db7_23_48 db7_23_51

/-- A part of `db7_23`. -/
def db7_23_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x18c262e18ae40a8bef))
      (.fork (.leaf 0x1ec3378cd7f) (.leaf 0xd612ac8a3b24d88f105840b9028c099))) (.fork (.fork
      (.leaf 0x59cc9cb) (.leaf 0xb3e6ce9ae55649544539948a50db4090bd12e889d704bc085))
      (.leaf 0x1a2b522546b))) (.fork (.fork (.fork (.leaf 0x1c147049c107039c0c)
      (.leaf 0x2e52b931ed77b35c0b7001bfa)) (.fork (.leaf 0x14f54895171)
      (.leaf 0x7bb922943790c7383cd613540ab227248f1))) (.fork (.fork (.leaf 0xea92f64ba7)
      (.leaf 0x146b293ca3423c40a30264085)) (.leaf 0x1c0f64fd8a9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x484520f) (.leaf 0x15ba51492ea3528913)) (.fork (.leaf 0x1ec13d24ee5)
      (.leaf 0x5920f53343cbce2e70a6629748f1))) (.fork (.fork (.leaf 0x4d5ca5d)
      (.leaf 0x57b0f6028ec8dd053412f0304085)) (.leaf 0x1bf559555df))) (.fork (.fork (.fork
      (.leaf 0x1a1b032c0b7) (.leaf 0x15d63b4ca9f29a48eb)) (.fork (.leaf 0x1a1f4c5d303)
      (.leaf 0x59c13a84c1517d459cbfa2fd8bc729709c6))) (.fork (.fork (.leaf 0x31acc57)
      (.leaf 0xbe92a7c93623c4099)) (.leaf 0x2cfda8b6a07))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34a0d22) (.leaf 0x545950c540916f2f50a6c)) (.fork (.leaf 0x14f53d54ea1)
      (.leaf 0x15c056f15b82464099))) (.fork (.fork (.leaf 0x7b1c94b) (.leaf 0x35ccd6c35a8b9d))
      (.leaf 0x545d503))) (.fork (.fork (.fork (.leaf 0x45fc09b) (.leaf 0xb3facfcb3e2cf6)) (.fork
      (.leaf 0x51ad2fd) (.leaf 0x5924a73))) (.fork (.fork (.leaf 0x575cbdf)
      (.leaf 0x573d2f52fb4be923c40a30264085)) (.leaf 0x6a45a7f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15f257c15ee57b15ea) (.leaf 0xb99eb936ac1a986a49a906a11a8269f17e65f017b6437d031))
      (.fork (.leaf 0x647d027) (.leaf 0xf553a848f1))) (.fork (.fork (.leaf 0x647cb11) (.leaf 0xf3))
      (.leaf 0x6a157b5))) (.fork (.fork (.fork (.leaf 0x37ec9c1)
      (.leaf 0x1eea4e4cdfa2ab8a6223c0085)) (.fork (.leaf 0x2e5d4e85391) (.leaf 0xee92ab8aac)))
      (.fork (.fork (.leaf 0x174b35ccd4b)
      (.leaf 0x3aacd573550be32f78ba328ec93624648f105840c1028c099))
      (.leaf 0x59f95164eb90de38389d7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a74a9b) (.leaf 0x59816565930bde)) (.fork (.leaf 0x10dd3dd4e87) (.leaf
      (words [0xd624648f10264087, 0xcbe42f78aa42a7c9, 0xba8ee83780d72355, 0x64de1210436cf403,
      0xbe669f191c64515c, 0x2b967af5d647065])))) (.fork (.fork (.leaf 0x193726fc91f)
      (.leaf 0x545950c5409171)) (.leaf 0x1d7b542d47f))) (.fork (.fork (.fork (.leaf 0xae5eb93)
      (.leaf 0x117245c116e)) (.fork (.leaf 0x648d21b) (.leaf 0xa4e))) (.fork (.fork
      (.leaf 0x4e44bcb) (.leaf 0x167b5758bac2a7893723c4099)) (.leaf 0x2e5f6525931)))) (.fork (.fork
      (.fork (.fork (.leaf 0x518d45d) (.leaf 0x17c65ef17b24074be6)) (.fork (.leaf 0x4e9d0db)
      (.leaf 0x7b08ba323c48d6))) (.fork (.fork (.leaf 0x15e72a9ca77)
      (.leaf 0x164657393024bf8eac3a60e963530a3523c48d704bc0eb02dc0a3)) (.leaf 0x2b8b59cd64b)))
      (.fork (.fork (.fork (.leaf 0x3fc0e1) (.leaf 0x1ee87b517db5d3d5e056fd4fb4c58eda383cd51))
      (.fork (.leaf 0x1d874eb5317) (.leaf 0x37ec9be))) (.fork (.fork (.leaf 0x4de4dd9)
      (.leaf 0x15c640c901d2fa0ba32a7c91823c40a3)) (.leaf 0x571145c4bd1024355091d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b74edb) (.leaf 0xee035e0aa825000cb)) (.fork (.leaf 0x62c4edf)
      (.leaf 0xee93a6cab2298c8f1))) (.fork (.fork (.leaf 0xdeb2c6ca35)
      (.leaf 0x2cf94e092183dc4ea82f78ba2)) (.leaf 0x18bb57bd5cb))) (.fork (.fork (.fork
      (.leaf 0x15d7030c099) (.leaf 0x1ee475f1c14)) (.fork (.leaf 0x175b4c8d2ed) (.leaf 0x37b0de2)))
      (.fork (.fork (.leaf 0x62ecbed) (.leaf 0x51a92f52fa4a3423c4099)) (.leaf 0x707dc0b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x643d90d) (.leaf 0x653d0df40a0e0f)) (.fork (.leaf 0xae2d0d5)
      (.leaf 0x35b493323c48d703540c3))) (.fork (.fork (.leaf 0x1ebd2c24ab3)
      (.leaf 0x1a8c6a2991c5f097ae409d01d37c4de03560d4b2e74b132c40912)) (.leaf 0x1eeb5f8d757)))
      (.fork (.fork (.fork (.leaf 0x1375) (.leaf 0x139248a4ddd28d48f0)) (.fork
      (.leaf 0x17ad537d457) (.leaf 0xe09))) (.fork (.fork (.leaf 0x1a833774d63) (.leaf
      (words [0x6103040b70264085, 0xca9e2a6091c23c41, 0x5bcd5e2f98bde2e8, 0x83dd8eab3820dfb3,
      0x66b54413054c092f, 0x5f61]))) (.leaf 0x6a399265ef921e3d38b11))))))

/-- A part of `db7_23`. -/
def db7_23_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945) (.leaf 0x1d1a7441d0673f0d77))
      (.fork (.leaf 0x2cf93824de1) (.leaf 0x2e8c93623c4099))) (.fork (.fork (.leaf 0x5eb4919)
      (.leaf
      (words [0xa229c4a4f274412f, 0x501d378cbce2f2cb, 0x37d3ac4ea138248a, 0x659e964954554f45,
      0x2cf]))) (.leaf 0x521546f))) (.fork (.fork (.fork (.leaf 0x7b0dec1) (.leaf 0x9842608980))
      (.fork (.leaf 0x165b488d179) (.leaf 0xd7f23c40c0))) (.fork (.fork (.leaf 0x12eb2f8cbc5)
      (.leaf
      (words [0x62292492c2470085, 0x8be42f44bca2e70a, 0xc901e3a60df02f9, 0xa51b12ea45a10344,
      0x57195c256f15b]))) (.leaf 0x649d915)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13724dc136e4db136a) (.leaf 0x68598ae5d18a99)) (.fork (.leaf 0x2b953dd4f45)
      (.leaf 0x7591a95684d65c4e2922237a8ba3298c8f1))) (.fork (.fork (.leaf 0x14772a7ca69)
      (.leaf 0xa62235c14d050c12f041c0eb03540c102dc0a30264085)) (.leaf 0x1d7359a55e7))) (.fork
      (.fork (.fork (.leaf 0x1c0505340c1) (.leaf 0xdfa343cbdb2e8c8f0)) (.fork (.leaf 0x1ab34ebd305)
      (.leaf 0xae190d3))) (.fork (.fork (.leaf 0x4094d55)
      (.leaf 0x56f130440c8eab2f78bd92a7c8f10584099)) (.leaf 0xb3dece5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x378cde1) (.leaf 0x2b92ae22b7e483cb08)) (.fork (.leaf 0x165d3d54eab)
      (.leaf 0x7064e092e8ca9e2a70a3b))) (.fork (.fork (.leaf 0xb95c9c7)
      (.leaf 0xb996e607bb5ed7436d0ca37c49d7)) (.leaf 0x17c9597d5bf))) (.fork (.fork (.fork
      (.leaf 0x13a10564087) (.leaf 0x6a2c0b9)) (.fork (.leaf 0x57cd323) (.leaf 0x3bacd15))) (.fork
      (.fork (.leaf 0x5d1cbe7) (.leaf 0x5dc40a3)) (.leaf 0x7ae5be9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d65755) (.leaf 0x2cf55edd67459c9670543150a54213a44e8939c4338eac3a609c6)) (.fork
      (.leaf 0x6a4502f) (.leaf 0x2ff48f1235c0b7))) (.fork (.fork (.leaf 0x1aaf)
      (.leaf 0x29888f102dc0a30264085)) (.leaf 0x1c055f3d73f))) (.fork (.fork (.fork
      (.leaf 0x432c9c1) (.leaf 0xae34ddd28ec8f1)) (.fork (.leaf 0x591d4df) (.leaf 0x3b4cdeb)))
      (.fork (.fork (.leaf 0x18b135ccd57) (.leaf 0x3538d4c343cbec2eb4ba3293ca3524608f1028c099))
      (.leaf 0x57415c656f117a3aa8a73)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f44bcf) (.leaf 0x2e5ab3cab8a433c9ca)) (.fork (.leaf 0x137d3d04e9b)
      (.leaf 0x1a9e5f4973f3dd8e0e3584d0f2fa0be22e98aa4293ca3b26fc16103040a3))) (.fork (.fork
      (.leaf 0x1ab7275c929) (.leaf 0x59252294860de02e888d6)) (.leaf 0x2b9154454df))) (.fork (.fork
      (.fork (.leaf 0x2acc0d7) (.leaf 0x653994c6529948)) (.fork (.leaf 0xaded211) (.leaf 0x1743)))
      (.fork (.fork (.leaf 0x5224bd3) (.leaf 0x12f44ba8a6228d4085)) (.leaf 0x1d5f6a35a1f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x540d501) (.leaf 0xaa825000cb)) (.fork (.leaf 0x59dd0df)
      (.leaf 0x17c2538137848a0de02e8cb1329cc8f1))) (.fork (.fork (.leaf 0x5d14a9f)
      (.leaf 0x194a64c192e4090deb247012e)) (.leaf 0x59b5669))) (.fork (.fork (.fork
      (.leaf 0x584157) (.leaf 0x1ec34868dfa2f7c94b24d08f0)) (.fork (.leaf 0x2b834e4d379)
      (.leaf 0x3aa0d0f2e98b9c29c0084))) (.fork (.fork (.leaf 0x543ce09) (.leaf
      (words [0x1c23c416103040a3, 0xbf82f7cbad29c49, 0x6e90d84090ee63aa, 0xa57515ce57015bc5,
      0x1a9e62b18a]))) (.leaf 0x15f252293223608945))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40d103240c102e) (.leaf 0xd65)) (.fork (.leaf 0x6ac4f71) (.leaf
      (words [0xf62f448f12374161, 0x90243dc0d732ff0b, 0xd3947651d14584ba, 0x86859a1462c17e05,
      0x6891a226879a1])))) (.fork (.fork (.leaf 0x4854b0b) (.leaf 0x167c59e967648a50df37c4161))
      (.leaf 0x1a8559355d1))) (.fork (.fork (.fork (.leaf 0x175d037c0a5)
      (.leaf 0xf5237d4b9c28d49bf252c0c1)) (.fork (.leaf 0x18b14c652f5)
      (.leaf 0x1c193824ba32a70a3b))) (.fork (.fork (.leaf 0x6a44bf7) (.leaf
      (words [0xcf2f10b1c292491c, 0x4eab3a54be62f90b, 0xbe52f64bd103240a, 0xe5ed9656574d38a4,
      0x17b]))) (.leaf 0x2e5f7615d65)))) (.fork (.fork (.fork (.fork (.leaf 0x6a15a83)
      (.leaf 0x2b8b64f991b)) (.fork (.leaf 0x4c05167) (.leaf 0x24dc8f1235c0d5))) (.fork (.fork
      (.leaf 0xb954b21) (.leaf 0x68615ec573d48851ad17845c8bdb2f44a9e24d00c10264085))
      (.leaf 0x2e5d5f5d7c1))) (.fork (.fork (.fork (.leaf 0x53ec9bf)
      (.leaf 0x6fed65248a4dfa2f74085)) (.leaf 0x18b751fd463)) (.fork (.fork (.leaf 0x1c0737dcd6b)
      (.leaf 0x1a243b90d542fdcaad251491c23a88d6)) (.leaf 0x131e4c5130a4598bc5))))))

/-- A part of `db7_23`. -/
def db7_23_55 : Bank ℕ :=
  .fork db7_23_53 db7_23_54

/-- A part of `db7_23`. -/
def db7_23_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913) (.leaf 0x7b29d626fe9222))
      (.fork (.leaf 0x2b7b37dcddd) (.leaf 0x15d051a103035808f1))) (.fork (.fork
      (.leaf 0x173f24cc919) (.leaf 0x2cfeae5ab94ae4167d5949229436d0ca4074e0f29c412f))
      (.leaf 0x1a9953dd46b))) (.fork (.fork (.fork (.leaf 0x75a5d65)
      (.leaf 0x7badd6e3ddce09292094b)) (.fork (.leaf 0x574517b)
      (.leaf 0x7041c065d3948551fce9f383cd8135c8ab223c40d5))) (.fork (.fork (.leaf 0x3ddcbad)
      (.leaf 0x293ca3423c40a30264085)) (.leaf 0x1d7164e58b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4be52f5) (.leaf 0x1668540139843209bf)) (.fork (.leaf 0x1eed3ddcee9)
      (.leaf 0xbd92eb4ba32a608f123580c1))) (.fork (.fork (.leaf 0x4e6ca63)
      (.leaf 0x6a11a7e59695ce537d38a4bf92ea3d10e9f3a60ddd298ca3524b014d02dc0a3))
      (.leaf 0x1c0959a55df))) (.fork (.fork (.fork (.leaf 0x1a91050c0b9)
      (.leaf 0x37e8d0f2f6cba329a48f00534091)) (.fork (.leaf 0x1a834df5303)
      (.leaf 0x6aa0f523b4cdfa37d8ba328d49d2252c0c1))) (.fork (.fork (.leaf 0x357cd0f)
      (.leaf 0xb3d9ec240cceab2fa0b9c2a7c93623c48dd)) (.leaf 0xb97eb97))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35b4d69) (.leaf 0x652193e64d0bec)) (.fork (.leaf 0x573cea9)
      (.leaf 0x4078a9f23c48d6))) (.fork (.fork (.leaf 0x2a23272c99b)
      (.leaf 0x167a3dd8f723aa0bdf2eb49d42748161)) (.leaf 0x174f579d5bf))) (.fork (.fork (.fork
      (.leaf 0x131b035c085) (.leaf 0x59b4099)) (.fork (.leaf 0x541d39f) (.leaf 0x2c80b1a))) (.fork
      (.fork (.leaf 0x598cbdb) (.leaf 0x4dac087)) (.leaf 0x2cfd6ac5a87)))) (.fork (.fork (.fork
      (.fork (.leaf 0x166a59a16665991662) (.leaf 0x2b96ae32b824851212)) (.fork (.leaf 0x6865033)
      (.leaf 0x15d6574902f3a7cbf82f70bcf29748f1235c0b7))) (.fork (.fork (.leaf 0x68a4ab3)
      (.leaf 0x2988a3b23c40c102dc0a30264085)) (.leaf 0x5d5573f))) (.fork (.fork (.fork
      (.leaf 0xee925248dd) (.leaf 0xb3f921b486116743490d02f10b1127509ca0584085)) (.fork
      (.leaf 0x4e9d39b) (.leaf 0x1c197041c0e702d4e44e4937c436d0c53d98de135b8b1029c09bf24d8933)))
      (.fork (.fork (.leaf 0x17c137c4d4b) (.leaf
      (words [0x3124648f1050c099, 0x8b9c29c4a62293c9, 0xff0bec2f8cbd82f3, 0x83aacea83560d542,
      0x8aa57615ba51a117, 0x1a9862b9]))) (.leaf 0x4c012f64bb11663a58a5f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c80b1e2c70b1a) (.leaf 0x6fe9bf06f98930)) (.fork
      (.leaf 0x130b3b4ce97) (.leaf 0x3584d0f2f94be22f78ba323c4099))) (.fork (.fork
      (.leaf 0x6904927) (.leaf 0xb99deb675b9bf259455e348a520e3cfceeb37c4ba22ac8aa2293c93a))
      (.leaf 0x1edb5405489))) (.fork (.fork (.fork (.leaf 0xb976e5b) (.leaf 0x57c95f057b95ec))
      (.fork (.leaf 0x6a65229) (.leaf 0x10cb))) (.fork (.fork (.leaf 0x14532f8cbcf)
      (.leaf 0xe9b2fa4bd123c40a30264085)) (.leaf 0x1bfd6a55a13)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148a52214865211482) (.leaf 0xa899209)) (.fork (.leaf 0x54250d1)
      (.leaf 0xae59c1048450d03764ba3))) (.fork (.fork (.leaf 0x16572c4ca77) (.leaf
      (words [0xc102dc0a30264085, 0x8a3b23c410703540, 0x38138a3d10ddc2e8, 0xc64a17c25eb165a5,
      0x7b29d506fe9a7]))) (.leaf 0x2cfd59f5655))) (.fork (.fork (.fork (.leaf 0x4e412f) (.leaf
      (words [0xdb2a609332454085, 0xcd6e35a8d513538b, 0x5f10de4078e0f37f, 0xc56e94fb4c8d30c4,
      0x7d85f3967d57c15d, 0x7bb9]))) (.fork (.leaf 0x1ed74e6d323) (.leaf 0xb97cb1a))) (.fork (.fork
      (.leaf 0x51bcd69) (.leaf 0x10334074ba32a7c93623c4099)) (.leaf 0x15d851c130835a0931)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d88f603d78f5c) (.leaf 0x92b)) (.fork
      (.leaf 0x6864edf) (.leaf
      (words [0x3624cc8f123580a3, 0xbe92f18aa524ec9, 0xbb90243b68d6e35b, 0x851d145c4c3930c4,
      0xa1863018b262c148, 0x68a5])))) (.fork (.fork (.leaf 0x29b4a4f) (.leaf 0xa9e24d40c1))
      (.leaf 0x193b599d5cb))) (.fork (.fork (.fork (.leaf 0x16650534099) (.leaf 0x3b68d722a8893a))
      (.fork (.leaf 0x17cf4e4d2ef) (.leaf 0x5d6c94b))) (.fork (.fork (.leaf 0x6864bf9)
      (.leaf 0x1a1f57995e051e146b4bf9167)) (.leaf 0x2b93761dd55)))) (.fork (.fork (.fork (.fork
      (.leaf 0x652d949) (.leaf 0x5f817cc271c913)) (.fork (.leaf 0xb94d0c9)
      (.leaf 0x62c98b051fd461))) (.fork (.fork (.leaf 0x28bf) (.leaf
      (words [0x4303040a30264085, 0x893424648f1235c1, 0xf6cbcb2c28a9e298, 0xf3770d512fc0be32,
      0xde409cf5d3d14e9, 0xad3a8484921045e1, 0x5f817d85ecd5cf51, 0x86686194964b97e7,
      0x9eb875b9c106ac1a, 0x3b2b96ae41ed47b0, 0x2e60b]))) (.leaf 0x2b935f857ad))) (.fork (.fork
      (.fork (.leaf 0x5144919) (.leaf 0x59b14e04e4939045a10ca37e8df02f7cb9c29d8a6223ac084))
      (.leaf 0x17e3545d459)) (.fork (.fork (.leaf 0x1ab13824d5f)
      (.leaf 0x3aacd5e343cbde2e8c93623c4099)) (.leaf 0x6ab19445f70f6c))))))

/-- A part of `db7_23`. -/
def db7_23_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e8a34) (.leaf 0x37a8de03758b9c))
      (.fork (.leaf 0x3824dff) (.leaf 0x1c196f99a9069f19145f817b657192f62f90a9f27449372464143)))
      (.fork (.fork (.leaf 0x17e7275c915) (.leaf 0x5384131)) (.leaf 0x1c1b545d477))) (.fork (.fork
      (.fork (.leaf 0x7badee9) (.leaf 0xde43788de0)) (.fork (.leaf 0x1753) (.leaf 0x120f))) (.fork
      (.fork (.leaf 0x13052fe4bcb) (.leaf 0x75b9d6c59a55e7)) (.leaf 0x64a591f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e6d399) (.leaf 0x522948051d8bd1)) (.fork (.leaf 0x3dccf5f)
      (.leaf 0x13032ff4bca2f18a5e))) (.fork (.fork (.leaf 0x5444a67)
      (.leaf 0x192c64a13864090e9b3780ddd2fb0a35)) (.leaf 0x1ed959a55f1))) (.fork (.fork (.fork
      (.leaf 0x1e6f03ac0d5) (.leaf 0x2e577b0d66c37e8d7f35b0bdb2998a3b252c8eb)) (.fork
      (.leaf 0x1c114e7530d) (.leaf 0x29c0a5f))) (.fork (.fork (.leaf 0x122537c4d29)
      (.leaf 0x1032407ceab2fa0ba32a7c93a23c4161)) (.leaf 0x2f60bce2f10b9c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a5ce95) (.leaf 0x2e66b972e52488cb20)) (.fork (.leaf 0x5d6ceeb)
      (.leaf 0xbe92e8ca3b24a48f123580a3))) (.fork (.fork (.leaf 0x29b4a3b)
      (.leaf 0x1ee07b79d8557995dc54093a24c5917c45c50d235d8bdb272493d)) (.leaf 0x18af577d5c7)))
      (.fork (.fork (.fork (.leaf 0x14eb04ec091) (.leaf 0x165653b9386)) (.fork (.leaf 0x59ed3ab)
      (.leaf 0x6888bfb))) (.fork (.fork (.leaf 0x5efcbe9) (.leaf 0x56f15ba56e13044be8e9a29dca62))
      (.leaf 0x2b87703dbe7)))) (.fork (.fork (.fork (.fork (.leaf 0x5f4d7cf)
      (.leaf 0x1914487120f3774ba32e70b0b)) (.fork (.leaf 0x706d0db) (.leaf 0x3ba88f1235c0d5)))
      (.fork (.fork (.leaf 0x702ca9f) (.leaf 0x17c45f092ff3d14e9e2fa0bc6299892923c40a30264085))
      (.leaf 0x1d695f1d74f))) (.fork (.fork (.fork (.leaf 0x27048f1) (.leaf 0x1be8485121037648f0))
      (.fork (.leaf 0x174751bd453) (.leaf 0xd74))) (.fork (.fork (.leaf 0x194b382cd57)
      (.leaf 0x1ab0545151253f94644ebd3004bf92fc45c4f773a88bfd29d8a67))
      (.leaf 0x68618b05d20aa7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be7)
      (.leaf 0x27509ca27008eb)) (.fork (.leaf 0x13ab3ddce9b) (.leaf 0x2f88ba323c4099))) (.fork
      (.fork (.leaf 0x1c152724937) (.leaf 0x167a59c1648591922948650df2f78ba20584131))
      (.leaf 0x2e55541d4f5))) (.fork (.fork (.fork (.leaf 0x37c4145) (.leaf 0x75a1d667591d62))
      (.fork (.leaf 0xb3f521d) (.leaf 0x15d63b54dfa2e8ca35))) (.fork (.fork (.leaf 0x15c12f94bdf)
      (.leaf
      (words [0x9e29a493e24708ea, 0x8bed2fa4bd02f3ca, 0x5a103235d8d6c35a, 0xc4bc12ea45f11724,
      0x45c515d3034bf92f, 0x3174256e94f551b5, 0x6a41a2468618aa5d, 0x6a59a94])))
      (.leaf 0x1ecd6a4da23)))) (.fork (.fork (.fork (.fork (.leaf 0x572d5c7) (.leaf 0x13a)) (.fork
      (.leaf 0x17d3432d01d) (.leaf 0x2e8ca3523c416102dc0a3))) (.fork (.fork (.leaf 0x5f1cb1f)
      (.leaf 0x127)) (.leaf 0x64957b7))) (.fork (.fork (.fork (.leaf 0x2c5c8bf)
      (.leaf 0x15d654393a63b54e0137d4ba32a78a9928d48f0)) (.fork (.leaf 0x2cf54e75383)
      (.leaf 0x5f650ce))) (.fork (.fork (.leaf 0x5944de1) (.leaf 0x5cfc93624d0919))
      (.leaf 0x59a15004e610c837e09bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x437d0d9)
      (.leaf 0x1021)) (.fork (.leaf 0x1d513d04edd) (.leaf 0x6864a4f))) (.fork (.fork
      (.leaf 0x4bf4a63) (.leaf 0x689503240c00d5)) (.leaf 0x1ab359dd5cf))) (.fork (.fork (.fork
      (.leaf 0x17e3058c0a5)
      (.leaf 0xb99ee547b31eca75c9d6e75417d848a50ce3d64ee63b90e0b37f8d722ff0bf6)) (.fork
      (.leaf 0x19214e052f5) (.leaf 0x75619245d693204c5930548711683ba8ee42f1cbac2c4caad050c0d5)))
      (.fork (.fork (.leaf 0x1d57) (.leaf 0x70015dc57594e04e093782a789360304099))
      (.leaf 0x2ced7b7dec3)))) (.fork (.fork (.fork (.fork (.leaf 0x1bec6fa9be86f99be4)
      (.leaf 0x1a9e382ce013584bf8)) (.fork (.leaf 0x4e9d167)
      (.leaf 0x174e51d4eeb383cd8135d4d72358493a23c40c0))) (.fork (.fork (.leaf 0xd5f2fdcb9d)
      (.leaf 0x68615e857815cf572547f51ad463)) (.leaf 0x6a1d927))) (.fork (.fork (.fork
      (.leaf 0x575c937) (.leaf 0xa76299ca62)) (.leaf 0x194d5455461)) (.fork (.fork
      (.leaf 0x1d5f3794d77)
      (.leaf 0x7b81c1870519365f655df56e901d3aa0be82f7cbad2e8ca9e2a688f105840a3))
      (.leaf 0x15f257a15de45f8bd9))))))

/-- A part of `db7_23`. -/
def db7_23_58 : Bank ℕ :=
  .fork db7_23_56 db7_23_57

/-- A part of `db7_23`. -/
def db7_23_59 : Bank ℕ :=
  .fork db7_23_55 db7_23_58

/-- A part of `db7_23`. -/
def db7_23_60 : Bank ℕ :=
  .fork db7_23_52 db7_23_59

/-- A part of `db7_23`. -/
def db7_23_61 : Bank ℕ :=
  .fork db7_23_45 db7_23_60

/-- A part of `db7_23`. -/
def db7_23_62 : Bank ℕ :=
  .fork db7_23_30 db7_23_61

/-- A part of `db7_23`. -/
def db7_23_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x15f257a15de45f8bdb))
      (.fork (.leaf 0x1d6937c4d75) (.leaf 0x17d95f490c64074f763838be82f7c161))) (.fork (.fork
      (.leaf 0x577c935) (.leaf 0x48a4bdf2e88085)) (.leaf 0x1a1551d546b))) (.fork (.fork (.fork
      (.leaf 0x6fb5be9) (.leaf 0x941)) (.fork (.leaf 0x514d16f) (.leaf 0x15dc4c2cd6c24d08f1)))
      (.fork (.fork (.leaf 0x35b4ba3) (.leaf
      (words [0xc724a491c23a88d6, 0x10d240d0be429889, 0x75147551ad2f845a, 0x15f617425cf96725,
      0x1c106aa1a1]))) (.leaf 0x6a5d929)))) (.fork (.fork (.fork (.fork (.leaf 0x437d0dd)
      (.leaf 0xee1)) (.fork (.leaf 0x1d633d4cedb) (.leaf 0x5d1ced32fa0ba32988a3b23c48dd03040a3)))
      (.fork (.fork (.leaf 0x130b2a6ca5f) (.leaf
      (words [0x92ab4a692514913, 0xea23544d4e2c6cb, 0x5c901e3d60f443ba, 0x34c8122848512124,
      0x65259414de515932, 0xa1a2468898c05ed1, 0x7af5a9868]))) (.leaf 0x579d5d7))) (.fork (.fork
      (.fork (.leaf 0x18bb03540af) (.leaf
      (words [0xd12a94a73271c933, 0x8ed42fe4bef2fa4b, 0xe9d30c45c90d23b7, 0xd57c946a51a14664,
      0xd546a35a28630965, 0x1eca75f5d667591]))) (.fork (.leaf 0x19314e352fb)
      (.leaf 0x7b2caad2a94a9b))) (.fork (.fork (.leaf 0x1d75) (.leaf
      (words [0x3423c40d5030c087, 0xca4828d493e24d89, 0xc90282fa4bcf2a6, 0xa4c692fa4bd12f04,
      0x5ef57995df577146, 0x1]))) (.leaf 0x2cf57b85ec7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fc4bed) (.leaf 0x3dc0f663d70ba6)) (.fork (.leaf 0x5154ea1)
      (.leaf 0x3584ba32a7ca3b23c4099))) (.fork (.fork (.leaf 0x1c1f275c933)
      (.leaf 0xb3a56695949650)) (.leaf 0x2e5f54554f5))) (.fork (.fork (.fork (.leaf 0x383c163)
      (.leaf 0x7619d847609d80)) (.fork (.leaf 0xb945229) (.leaf 0xb992e5ab941225))) (.fork (.fork
      (.leaf 0x15cb2fc4bdd) (.leaf 0x5d0946e519945c515d30c437ce9e35b0be92f68bd82a78a6923c4099))
      (.leaf 0x1ed16a55a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x57455cf)
      (.leaf 0x2e67b976e50b931225)) (.fork (.leaf 0x17e7437d01d)
      (.leaf 0x17e74090d622e8ca3523c40a3))) (.fork (.fork (.leaf 0x17d5) (.leaf 0x11b))
      (.leaf 0x64d57cd))) (.fork (.fork (.fork (.leaf 0x2e9c8d7) (.leaf 0x1ec3594d5f257c00d5))
      (.fork (.leaf 0x2cf54e85387) (.leaf 0x48910db))) (.fork (.fork (.leaf 0x5994df5)
      (.leaf 0xed335fcd152ac8a9e2528936)) (.leaf 0x59c950a4e890d238089c7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf 0x3d48f483cf8e872e988d6)) (.fork
      (.leaf 0x3abce87) (.leaf 0x1d8269f17e75f657ac432d01d3ba0ee62fb0be629249d124e893723c48d7)))
      (.fork (.fork (.leaf 0x18a924c491d) (.leaf 0x53fc14f)) (.leaf 0x521547b))) (.fork (.fork
      (.fork (.leaf 0x2a06a812a02a8029fe) (.leaf 0xe0e3828e08)) (.fork (.leaf 0x5edd21b)
      (.leaf 0xb0b))) (.fork (.fork (.leaf 0x4c34bcb) (.leaf
      (words [0x9f29989bf24f8931, 0x4bd92f48bce2abca, 0xa6cd7635b8d6c35a, 0xe4bf117c45c516e3,
      0x39c4c393034c012f, 0xd146d517145a4e81, 0x59a55cf572d4fc51, 0x1862c17585d3974c,
      0x1d8675b9c0668a1a, 0x7b8]))) (.leaf 0x64a5927)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e8d39f) (.leaf 0x5d697505d18be3)) (.fork (.leaf 0x1165)
      (.leaf 0x486cf523a84ba328d493a23c48d6))) (.fork (.fork (.leaf 0x56e4a73)
      (.leaf 0x2cf648611673d60f543d10eab3804dd6343cb9c)) (.leaf 0x1ee359cd5f1))) (.fork (.fork
      (.fork (.leaf 0x1eab04940d7) (.leaf 0x4e0cdfa2f6ca6628d48f0)) (.fork (.leaf 0x1c1b4ead30b)
      (.leaf 0x1c012c68a9b))) (.fork (.fork (.leaf 0x37e4d29)
      (.leaf 0x703d01d2f78a9f24c48f102d8099)) (.leaf 0x3aa8ea03a588d7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a64e97) (.leaf 0x2e66b972e524894b20)) (.fork (.leaf 0x5ec4f41)
      (.leaf 0x70057c259815be4e3138a4c2d01e37c0d4e2fa4918))) (.fork (.fork (.leaf 0x3564a3b)
      (.leaf 0x7ba50de436cdf1275c161)) (.leaf 0x18af57755c9))) (.fork (.fork (.fork
      (.leaf 0x14ff053c091) (.leaf 0x2d80a2)) (.fork (.leaf 0x59fd3af) (.leaf 0x1eb67539be6)))
      (.fork (.fork (.leaf 0x5f04be9) (.leaf 0x1a9048510332fa4b1c28ec0b9)) (.leaf 0x2b957075bed))))
      (.fork (.fork (.fork (.fork (.leaf 0x5f757d7)
      (.leaf 0x101c37d4d502fb0ba329249d2271c92805840b7)) (.fork (.leaf 0x75cd0cb)
      (.leaf 0x251c8f1235c0b7))) (.fork (.fork (.leaf 0x7064a99)
      (.leaf 0x5738a3b23c48d7050c0a30264085)) (.leaf 0x1d735f3d751))) (.fork (.fork (.fork
      (.leaf 0x4ba4915) (.leaf 0x5921229483ced337708f0)) (.fork (.leaf 0x174751d5457)
      (.leaf 0xedc))) (.fork (.fork (.leaf 0x1a1335acd61) (.leaf 0x51d8a9e2a64a76299c9340304099))
      (.leaf 0x1a2a630975a3ba8aad))))))

/-- A part of `db7_23`. -/
def db7_23_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926)
      (.leaf 0x7b51d6c70110c4)) (.fork (.leaf 0x2b93382cdd9) (.leaf 0x2eb0ba324d88f10288099)))
      (.fork (.fork (.leaf 0x17512504915) (.leaf
      (words [0xd829c4a4f2744914, 0xbf02fb0be82f78b, 0xd00e0f37e8df1356, 0x43610ce4090f523,
      0x7d25f0964948a521, 0x194a64b191c5f61, 0xb3d6b95ae2daa86a, 0x2cf9]))) (.leaf 0x1aa1540546b)))
      (.fork (.fork (.fork (.leaf 0x75cdd6d) (.leaf 0x10ca4310f763d10ba7)) (.fork (.leaf 0x5765179)
      (.leaf 0x174f2f388f1))) (.fork (.fork (.leaf 0x40a4bf1)
      (.leaf 0x146b40c8e952f44bcb2c24a3423c40a30264085)) (.leaf 0x1d81652d8b1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13044c093004bf92fc) (.leaf 0x167c54513ac43709d1)) (.fork
      (.leaf 0x9c94f41) (.leaf 0x14f653c922848891712c84a69))) (.fork (.fork (.leaf 0x4e74a63)
      (.leaf 0x6ac1a9c59b165a4e713924e2937c4328e9f3a58bca27508eb237414d)) (.leaf 0x1c1159d55df)))
      (.fork (.fork (.fork (.leaf 0x1aa905640b9) (.leaf 0x7b81aa859b139c433ced32718915)) (.fork
      (.leaf 0x1a8f4e1d301) (.leaf 0x7540edb2ab4a99252c0d5))) (.fork (.fork (.leaf 0xeeb35fcd15)
      (.leaf 0xf5837c0ded28ec143)) (.leaf 0xae2eb7b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35bcd6b) (.leaf 0x6ac1aa66a70bf6)) (.fork (.leaf 0x15d73b4cead)
      (.leaf 0x17d82a7c92923c4163))) (.fork (.fork (.leaf 0xadfc9bf)
      (.leaf 0x2e52ae0ded77b35ec7459d0ca4314f5f37e8df12e8894a25148ea)) (.leaf 0x174f579d5c1)))
      (.fork (.fork (.fork (.leaf 0x1357044c085) (.leaf 0x5edc0a3)) (.fork (.leaf 0x54553a7)
      (.leaf 0x6a4c143))) (.fork (.fork (.leaf 0x59c4bdb) (.leaf 0xa89c163))
      (.leaf 0x2e4f6a7da95)))) (.fork (.fork (.fork (.fork (.leaf 0x167459c967059b966c)
      (.leaf 0x2e67ae4d67e59e167659813783760bc42e70b0929c4099)) (.fork (.leaf 0x689502f)
      (.leaf 0x15d129cc8f1235c0b7))) (.fork (.fork (.leaf 0x69f4b09) (.leaf 0x146c51a945345c8ea2))
      (.leaf 0x1be95ed5747))) (.fork (.fork (.fork (.leaf 0x26648dd) (.leaf 0x15d73b4ceaa)) (.fork
      (.leaf 0x4e9d3a1) (.leaf 0xed337ecd7228d4933))) (.fork (.fork (.leaf 0x17cd37d4d4b)
      (.leaf 0x51a0eab343cbd92eb4ba32998a4f28d0087)) (.leaf 0x4bf92f44ba91643a50a63)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1d) (.leaf 0x7589d58753893a)) (.fork
      (.leaf 0x13133b6ce95) (.leaf 0x2f98be22f78ba323c4099))) (.fork (.fork (.leaf 0x69f4927)
      (.leaf 0x2e67ae31eda7b35ec34344ab2)) (.leaf 0x1ee1543548b))) (.fork (.fork (.fork
      (.leaf 0xb99ee65) (.leaf 0x598165e597165a)) (.fork (.leaf 0x7555215) (.leaf 0x22ed))) (.fork
      (.fork (.leaf 0x145d2fb4bcf) (.leaf 0x63098c040a0bed2fa0be4)) (.leaf 0x1c0f6a9da11)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14e453894e053794dc) (.leaf 0xade9213)) (.fork (.leaf 0x56f501d)
      (.leaf 0x1ec3758d3784890e962e8c8f1))) (.fork (.fork (.leaf 0x165d2c84a77)
      (.leaf 0x15ba51b146a4ba91723a88be824600a3)) (.leaf 0x2e5159a5661))) (.fork (.fork (.fork
      (.leaf 0x2b7b0534131) (.leaf 0x1ec34868dfa35fcbdb29988f0)) (.fork (.leaf 0x1ee54e85323)
      (.leaf 0x1d513cf8edd))) (.fork (.fork (.leaf 0x51dcd6f) (.leaf
      (words [0x3123c4161028c099, 0xbe62f7cba328ec9, 0x9101d3dd8eaa2fc, 0xc62a974756f10df4,
      0x70618a]))) (.leaf 0x15d851c130835a0933))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d8cf5f) (.leaf 0x2a7c933)) (.fork (.leaf 0x688cee9)
      (.leaf 0xf593b4cbe92e8cab229888f123580a3))) (.fork (.fork (.leaf 0x40a4a4f)
      (.leaf 0xdf134540a3)) (.leaf 0x194359d55c9))) (.fork (.fork (.fork (.leaf 0x166d0564099)
      (.leaf 0xae0cdfa37c0ba2)) (.fork (.leaf 0x17db4e8d2ef) (.leaf 0x7b84e01))) (.fork (.fork
      (.leaf 0x6864bfd) (.leaf 0x146a40ccbe92f64a3b23c4099)) (.leaf 0x2ce975cdd5d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a166851a126841a0e) (.leaf 0x7569d585ef574f)) (.fork (.leaf 0xb9750d3)
      (.leaf 0x7b41eca6ec9b9462c9744570545635b8d6a3544be32f38aa224d893424c88f1))) (.fork (.fork
      (.leaf 0x2a29) (.leaf 0x5d3d5c151f9316354493d)) (.leaf 0x2b955f9d7b3))) (.fork (.fork (.fork
      (.leaf 0x5194929) (.leaf 0x59893924328dfa237414d)) (.leaf 0x18a951c545d)) (.fork (.fork
      (.leaf 0x35ccd69) (.leaf
      (words [0x2c05840d502dc099, 0x8aac2a60a7624cc9, 0xdd8e0e35a4bde2ab, 0x59f90ce43190353,
      0xd807011a9c68ada1, 0x7ba9ed47609]))) (.leaf 0x6ad994e5f98f76))))))

/-- A part of `db7_23`. -/
def db7_23_65 : Bank ℕ :=
  .fork db7_23_63 db7_23_64

/-- A part of `db7_23`. -/
def db7_23_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x1a286879a1440c8bf7))
      (.fork (.leaf 0x1ecf37c4d81) (.leaf 0x103537f8d61343cba328d093623c4161053c0a30264087)))
      (.fork (.fork (.leaf 0x59dc9d3) (.leaf 0xae357d848a4f45)) (.leaf 0x1a7f537d467))) (.fork
      (.fork (.fork (.leaf 0x7055c11) (.leaf 0x2cf67b0d2183804d7f)) (.fork (.leaf 0x540d173)
      (.leaf 0x1ed075a1c0057bd5e7522547b4c24d8135c8bdb2f3c93d24e893323c40c0))) (.fork (.fork
      (.leaf 0x2fa4bad) (.leaf 0x1a1a68613174c0d3004bf92fc)) (.leaf 0x1c1965258a9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x484d211) (.leaf 0x15c051612f03540915)) (.fork (.leaf 0x1ecb3d4cee5)
      (.leaf 0x3d4cbdc2e8ca6223c48dd))) (.fork (.fork (.leaf 0x4daca5f)
      (.leaf 0xe98299ca62235c107)) (.leaf 0x1bfb597d5d7))) (.fork (.fork (.fork
      (.leaf 0x1a2303540b9) (.leaf 0x1aa84338dfe27509d226f88eb)) (.fork (.leaf 0x1a1f4c5d305)
      (.leaf 0x35c8aa22a6093a))) (.fork (.fork (.leaf 0xa8bcc6b)
      (.leaf 0x57a0be92f64bce24d893423c4099)) (.leaf 0xb3b6b8b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x353cd4b) (.leaf 0x545150a54011712f48a6a)) (.fork (.leaf 0x14fb3d74ea1)
      (.leaf 0x1bfc6fe97c25f01747598165f59695df57015bc56e95b8))) (.fork (.fork
      (.leaf 0x1ed9270494b) (.leaf 0xb93deb67041c076fc920e3cfce0f2e74aa22a789bf24e8131))
      (.leaf 0x573d5b9))) (.fork (.fork (.fork (.leaf 0x48a4145) (.leaf 0xb99ae64b982e5e)) (.fork
      (.leaf 0x51e5317) (.leaf 0x51a11703a80a69))) (.fork (.fork (.leaf 0x579cbdd)
      (.leaf 0x1a245d1d67e56e946b4be12ea4090bec2f40a3524709180584099)) (.leaf 0x2b836a8da81))))
      (.fork (.fork (.fork (.fork (.leaf 0x164c59296485919644)
      (.leaf 0x2e67ae4d7b64e4537745990df3ddcd5f3560bc72c2cab2297ca4e23c0087)) (.fork
      (.leaf 0x64a5027) (.leaf 0x15d14c14e9e29cc8f1235c0b7))) (.fork (.fork (.leaf 0x649cb15)
      (.leaf 0x7ad94563770d6229888ea235c14304bc0c102dc0a30264085)) (.leaf 0x6a1d7bd))) (.fork
      (.fork (.fork (.leaf 0x3a648dd) (.leaf 0x1c1a59892294360dfe37e8a9e28ec9c123c0085)) (.fork
      (.leaf 0x2e5f4eb5391) (.leaf 0x4890ee63b70ba6))) (.fork (.fork (.leaf 0x175735fcd4d)
      (.leaf 0xeab3824d573550bde2e8ca3b24d891923c4161028c099)) (.leaf 0x2fd8bec2f88ba6)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a94aa3) (.leaf 0x5f197bc5ec901d2f98916)) (.fork
      (.leaf 0x45e4ea9) (.leaf 0x57c15dc576117c3b94eaa2f64a72))) (.fork (.fork
      (.leaf 0x194b274c91f) (.leaf 0x13824860f483aa0bde2e88b10)) (.leaf 0x1d87544d479))) (.fork
      (.fork (.fork (.leaf 0xb3aece9) (.leaf 0x4c613164c51312)) (.fork (.leaf 0x64a5229)
      (.leaf 0x10c9))) (.fork (.fork (.leaf 0x4e4cbc9)
      (.leaf 0x1a2468615e857595cf572548951ad46340a0be402e4099)) (.leaf 0x653d93b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x51a5467) (.leaf 0x1a966a31a8240bcbfa)) (.fork (.leaf 0x4ea50d9)
      (.leaf 0xb932b8cae29a946a417c448a12264318f5837c08f1235814302dc0a5))) (.fork (.fork
      (.leaf 0x15ef2abca73) (.leaf
      (words [0x6324b091802dc0a3, 0x4d5e2f44bce2f14a, 0xba917245b8ea2377, 0x469f95ce56e92fe4,
      0x1a8]))) (.leaf 0x2b9359ed649))) (.fork (.fork (.fork (.leaf 0x218504bc0eb)
      (.leaf 0x7541d4e6a0da1f)) (.fork (.leaf 0x1ebd4de531b) (.leaf 0x2b8637f8dd6))) (.fork (.fork
      (.leaf 0x4e34ded) (.leaf 0x4078bde2e8ca9f24d88f10584099)) (.leaf 0x57294624be902a356891d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba8ee83b98ee4) (.leaf 0x12143d10ddc2c3012f))
      (.fork (.leaf 0x630ceeb)
      (.leaf 0x5920f593d10eea3b4ce9b2f88bac2e8cab22a70a6328d493e24d88f103040a3))) (.fork (.fork
      (.leaf 0x37eca3b) (.leaf 0x75b1c043d88dfa05340d5)) (.leaf 0x191559255c5))) (.fork (.fork
      (.fork (.leaf 0x15e10334099) (.leaf 0x122848508f0)) (.fork (.leaf 0x17ad4ddd2ed)
      (.leaf 0x5f8d0db))) (.fork (.fork (.leaf 0x18fb314cbef) (.leaf 0x146a4bd4be923c4099))
      (.leaf 0x7b05d59)))) (.fork (.fork (.fork (.fork (.leaf 0x646d919)
      (.leaf 0x2e67b976cf5ae4d20f383c8f1)) (.fork (.leaf 0xae550df)
      (.leaf 0x5cf95dc35ac93d24cc8f1235c0d5))) (.fork (.fork (.leaf 0x1ec72c4cab3)
      (.leaf 0xb3dab964e0537d489121a3d24f453a64bc82c288f1)) (.leaf 0x5edd7ad))) (.fork (.fork
      (.fork (.leaf 0x4e4c9bf) (.leaf 0x138a4e1d3762c4ca5e)) (.leaf 0x17bb53bd459)) (.fork (.fork
      (.leaf 0x1a8b378cd61) (.leaf 0xeab3578bde2e8ca6724d88f10304099))
      (.leaf 0x6a399265ef921e3d38b13))))))

/-- A part of `db7_23`. -/
def db7_23_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26189842608980)
      (.leaf 0x24688c0219880c0def)) (.fork (.leaf 0x2e4d37d4deb)
      (.leaf 0x1ee070617d95f4901d2fa0a9829380c1))) (.fork (.fork (.leaf 0x5eec915)
      (.leaf 0x59254f448a4ba204bc085)) (.leaf 0x1bed538d475))) (.fork (.fork (.fork
      (.leaf 0x1ed07b39ecc7b29ec8) (.leaf 0xa622978a5c)) (.fork (.leaf 0x59a517d)
      (.leaf 0x51f88f1))) (.fork (.fork (.leaf 0x12ef2f9cbcb) (.leaf
      (words [0x2c24600b9028c085, 0xca9f2924a3b24d89, 0xd10e982f44bca2e8, 0xa51b121445a101e3,
      0x57195c256f15b]))) (.leaf 0x64bd915)))) (.fork (.fork (.fork (.fork (.leaf 0x4df5377)
      (.leaf 0x68818b85d40aa3)) (.fork (.leaf 0x2ceb3d8cf4b) (.leaf
      (words [0xa32c80ab224d88f1, 0x921a48610de37b4b, 0xad9a9768ad225488, 0x47b0dd587079c006,
      0x2cf6ae59ee])))) (.fork (.fork (.leaf 0x14852ab4a67)
      (.leaf 0x4c08eac3a60e963530bad29d8a35235c14d050c0eb02dc0a30264085)) (.leaf 0x1d7d59cd5e7)))
      (.fork (.fork (.fork (.leaf 0x1c1905840c1) (.leaf 0x2e5b4891222)) (.fork (.leaf 0x4c6d309)
      (.leaf 0x5384a66))) (.fork (.fork (.leaf 0x4314df5) (.leaf 0x6ac994a437cbe824648f1))
      (.leaf 0xb3e6cef))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4deb)
      (.leaf 0x2b94ae2ab804844b0a)) (.fork (.leaf 0x16673d7ceab)
      (.leaf 0x1c006fa16484e30ee92f28ab2298893623c4131))) (.fork (.fork (.leaf 0xb97c9d7)
      (.leaf 0x59e8bdf275c161)) (.leaf 0x17cf59ad5c1))) (.fork (.fork (.fork (.leaf 0x13a70584087)
      (.leaf 0x70440c3)) (.fork (.leaf 0x595d387) (.leaf 0x6fa4a9b))) (.fork (.fork
      (.leaf 0x5d3cbe7) (.leaf 0x8bb412f)) (.leaf 0x7b1dbf7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ec57af) (.leaf 0x2e5dae1d7b659c139c4338e01272c0af)) (.fork (.leaf 0x6a45035)
      (.leaf 0x7619ab0652d0273b68ab02a889d723c48d7))) (.fork (.fork (.leaf 0x2acca9f)
      (.leaf 0x8f102dc0a30264085)) (.leaf 0x1c0f5f6573f))) (.fork (.fork (.fork (.leaf 0x43749d7)
      (.leaf 0x4e0921b37c0bc42eb4a9f29248f12374085)) (.fork (.leaf 0x59a54fb) (.leaf 0xa9d)))
      (.fork (.fork (.leaf 0x1915375cd57) (.leaf 0x64d966537f8d61343cba62e70a340294099))
      (.leaf 0x1a1262a97423b48a99)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f78bdc2f68bd8) (.leaf 0x2e5ab3cab8a43449ca)) (.fork (.leaf 0x13873d2ce9b)
      (.leaf 0x3b94d612f78ba323c4099))) (.fork (.fork (.leaf 0x251c933)
      (.leaf 0x592522948650de4348f552e88085)) (.leaf 0x53cd4e9))) (.fork (.fork (.fork
      (.leaf 0x2f54091) (.leaf 0x68a9a286891a22)) (.fork (.leaf 0xae2d213) (.leaf 0xae44161)))
      (.fork (.fork (.leaf 0x53d4bd1) (.leaf
      (words [0xa324600b9028c099, 0x90282fa0be22f44b, 0x72546b518d2ea45c, 0x468615e857595cf5,
      0x1a2]))) (.leaf 0x1d6d6a75a1b)))) (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x4878f4e3798139)) (.fork (.leaf 0x40c501d) (.leaf 0x1ec24860de02e8ca7329888f1)))
      (.fork (.fork (.leaf 0x5d44aa7) (.leaf 0x103440c90303550be42e9892c24600b7))
      (.leaf 0x59fd66b))) (.fork (.fork (.fork (.leaf 0x29ac8bf)
      (.leaf 0x14fa4e44e0e37e8bdf2f18a5c28d48f0)) (.fork (.leaf 0x2b814e6537d)
      (.leaf 0x13823784b10))) (.fork (.fork (.leaf 0x545ce0f) (.leaf 0x6451029355091c))
      (.leaf 0x15f252293223608947))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40d5031)
      (.leaf 0x4844ddd)) (.fork (.leaf 0x1bed3d14ed3)
      (.leaf 0x175a5d6174e4bd4f703b48d5e2ff0ba72e8ca9c28d48f1237416103000a3))) (.fork (.fork
      (.leaf 0x489cb21) (.leaf 0x7b41eca37c4ab3293c94a)) (.leaf 0x1a8759455d1))) (.fork (.fork
      (.fork (.leaf 0x177b03f40a5) (.leaf 0xb95ee51542150153d09cb)) (.fork (.leaf 0x18b74c652f9)
      (.leaf 0x7ae55f257c14e02ab4a5f))) (.fork (.fork (.leaf 0x6a64bfd)
      (.leaf 0x146a2fa4bde23c4099)) (.leaf 0x75ddd6d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a986a59a946a49a90) (.leaf 0x1bfc6a21a7e489102f3d54ede2ff0bf82fd8926)) (.fork
      (.leaf 0x136f481d167) (.leaf 0x8f1235c0d5))) (.fork (.fork (.leaf 0xb97cb1d) (.leaf
      (words [0x9e24d00c10264085, 0x11722f6cbd12e74a, 0x18d30e4c312f545e, 0x8573d5c9522146b5,
      0x68615e]))) (.leaf 0x5f5d7cd))) (.fork (.fork (.fork (.leaf 0x54149c9)
      (.leaf 0x7005661595938a48a521837e8ddc2f74bcb2a688d7)) (.leaf 0x18c35225461)) (.fork (.fork
      (.leaf 0x1c0f37fcd69) (.leaf 0x2f78aa224d88f10350099)) (.leaf 0x131e4c5130a4598bc7))))))

/-- A part of `db7_23`. -/
def db7_23_68 : Bank ℕ :=
  .fork db7_23_66 db7_23_67

/-- A part of `db7_23`. -/
def db7_23_69 : Bank ℕ :=
  .fork db7_23_65 db7_23_68

/-- A part of `db7_23`. -/
def db7_23_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x5d497485cf8be7)) (.fork
      (.leaf 0x1d87383cd75) (.leaf 0x1aa86a797e759ed5d156f15ba56e0be82f88bdf))) (.fork (.fork
      (.leaf 0x598c9bf) (.leaf 0x59254f44ea92292e889d104bc085)) (.leaf 0x1a1f51fd46d))) (.fork
      (.fork (.fork (.leaf 0x7005bfd) (.leaf 0x630531e4c692f64bd12f22fbcbcb)) (.fork
      (.leaf 0x14df483d16f) (.leaf 0x1bec6fa164c51d53774c24ddc))) (.fork (.fork
      (.leaf 0xe972f2cbad) (.leaf
      (words [0x482374161050c0c0, 0xb092a78a3425289, 0x5fcd7635b0ba72e7, 0xe3ddcf593838deb3,
      0x1d6]))) (.leaf 0x1bed646d8ad)))) (.fork (.fork (.fork (.fork (.leaf 0x45fd179)
      (.leaf 0x436cf77)) (.fork (.leaf 0x1d873ddcedd) (.leaf 0x4094be828d48f123740a3))) (.fork
      (.fork (.leaf 0x131b2ab4a63) (.leaf 0x117e4328f5437c40a3)) (.leaf 0x1beb59255d7))) (.fork
      (.fork (.fork (.leaf 0x194105640af) (.leaf 0x1eb94e9cdf5058414f)) (.fork
      (.leaf 0x1a134c2d301) (.leaf
      (words [0xc72eb0b132a6ca62, 0x10d23ddcf592f70b, 0xc512fc487116f45a, 0x17561a2259815e34,
      0x1ed])))) (.fork (.fork (.leaf 0x3174c49) (.leaf 0x5718bec2fa4a9f24d88f1))
      (.leaf 0x2e657bb5ed1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3130c4a3120c46)
      (.leaf 0x4eb13a24e611672f20a60)) (.fork (.leaf 0x14893bacea3) (.leaf 0x2a7ca6623c4099)))
      (.fork (.fork (.leaf 0x1d87275c93d) (.leaf 0x59d5651592d22948650de2e8816104c4085))
      (.leaf 0x543d4fb))) (.fork (.fork (.fork (.leaf 0x3ddc163) (.leaf 0xae0ab80adfab7a)) (.fork
      (.leaf 0xb995229) (.leaf 0x24b0926))) (.fork (.fork (.leaf 0x15d52fe4bdf)
      (.leaf 0x193664d1514542946a519945c45c916e3a88e9e2f48a69)) (.leaf 0x272b6a0da65)))) (.fork
      (.fork (.fork (.fork (.leaf 0x577d5dd)
      (.leaf 0xb3feb936a29a886a197e65f017b64e1d301437d0323588087)) (.fork (.leaf 0x62ed029)
      (.leaf 0x3a78bc52e8c8f1))) (.fork (.fork (.leaf 0x62ecaaf) (.leaf 0xea)) (.leaf 0x68ad75b)))
      (.fork (.fork (.fork (.leaf 0x35b4935) (.leaf 0x121a37e88f0)) (.fork (.leaf 0x2e5d4e7538d)
      (.leaf 0xbcb))) (.fork (.fork (.leaf 0x174735bcd4d) (.leaf 0x14685150eab3a60bce29988d7))
      (.leaf 0x59f95164eb90de38389d1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29cca71) (.leaf 0x53c94e85378bce)) (.fork (.leaf 0x10c73d8ce87)
      (.leaf 0x3aacd0f2f78ba32a7c8f1028c099))) (.fork (.fork (.leaf 0x645491d)
      (.leaf 0x146851511703a80a69)) (.leaf 0x1d6953d5479))) (.fork (.fork (.fork (.leaf 0xae36b89)
      (.leaf 0xf6a3da0f66)) (.fork (.leaf 0x645520f) (.leaf 0x2b95))) (.fork (.fork
      (.leaf 0x1373319cbcb) (.leaf 0x1a1862c174e5d3147f51b545c5169457352c93a))
      (.leaf 0x2cf96525921)))) (.fork (.fork (.fork (.fork (.leaf 0x515d453) (.leaf 0x246880c0def))
      (.fork (.leaf 0x4e4d0c7) (.leaf 0x121b3a84ba323c48d6))) (.fork (.fork (.leaf 0x15d72a7ca71)
      (.leaf
      (words [0x62235c10702dc0a3, 0xe983a58d5e2ff0a, 0xd592fe4be92ea3d6, 0xe56e94f451a13604,
      0x1a7e5f015c]))) (.leaf 0x2b8359ad649))) (.fork (.fork (.fork (.leaf 0x1ee105640d7)
      (.leaf 0x5f98f76383cd613540a3b)) (.fork (.leaf 0x1d6d4e55313) (.leaf 0x3ddc160))) (.fork
      (.fork (.leaf 0x4c2cd6b) (.leaf 0x15d64078bde2a7c93623c4099))
      (.leaf 0x56e94524ba901a3528915))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3aacea9)
      (.leaf 0x10203540be824600a3)) (.fork (.leaf 0x5f64f69)
      (.leaf 0x7af1be84e453764840ee93a6cdd62f28bc42ac893623c40c1))) (.fork (.fork
      (.leaf 0xd7f2acca3b) (.leaf 0x7b810de436ceda37c49d705840c1)) (.leaf 0x18b9579d5c9))) (.fork
      (.fork (.fork (.leaf 0x15b9028c09b) (.leaf 0x94a24d88f0)) (.fork (.leaf 0x17474c2d2f1)
      (.leaf 0x148a5221484))) (.fork (.fork (.leaf 0x62bcbf1)
      (.leaf 0x1c1854592ef2fa4bdf2a7893723c4099)) (.leaf 0x2e51702dbff)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18b862d98b462c98b0) (.leaf 0xb3e592864510df4078f762ff4a49)) (.fork
      (.leaf 0xaded0c7) (.leaf 0x1a165f6147451acbf724cc8f1235c0d5))) (.fork (.fork
      (.leaf 0x75bcaa5) (.leaf 0x145345c8be82f3cbc62e8c91824500a3)) (.leaf 0x1ebd5ecd759))) (.fork
      (.fork (.fork (.leaf 0x4c6c945) (.leaf 0x7ae5229483cddc2f108f0)) (.fork (.leaf 0x17555215453)
      (.leaf 0xaa3))) (.fork (.fork (.leaf 0x1a2335fcd63) (.leaf 0x3aacd5e2f78bac2e8c93623c4099))
      (.leaf 0x6a019185ec12103d00b09))))))

/-- A part of `db7_23`. -/
def db7_23_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x7bb9d8670790de)) (.fork (.leaf 0x2ceb37ecde3)
      (.leaf 0x57bd5e33b68ab22ac0a76252894823740d5))) (.fork (.fork (.leaf 0x5d9c913)
      (.leaf 0x2cf659f564954453ac48a4bce2e889d104bc085)) (.leaf 0x1ab5545d46b))) (.fork (.fork
      (.fork (.leaf 0x1ebc7ae9eb87ad9eb4) (.leaf 0x1a8a6a21a8653bd46851994642ff4bd1)) (.fork
      (.leaf 0x1647483d179) (.leaf 0x174e51fd45d35c88f1))) (.fork (.fork (.leaf 0x45f4bdf)
      (.leaf 0x146b2f2ca3423c40a30264085)) (.leaf 0x1ec164858bd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c55313) (.leaf 0x12fe4bd12ea3a50a63)) (.fork (.leaf 0x2b833d7cf45)
      (.leaf 0x1a252eb40b7))) (.fork (.fork (.leaf 0x516ca69)
      (.leaf 0x29888d7058414d050c12f041c0eb03540c102dc0a30264085)) (.leaf 0x1d5959455e3))) (.fork
      (.fork (.fork (.leaf 0x1bd104740c1)
      (.leaf 0x704567e59d966c57715044e993922f6ca7627508eb058408e)) (.fork (.leaf 0x1aa34e65303)
      (.leaf 0x3d8cf3e))) (.fork (.fork (.leaf 0xf6337dcd15)
      (.leaf 0x15d457295c6570903240a501e2f78bd929dc8f1)) (.leaf 0xb976ced))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3770dda3760dd6) (.leaf 0x7ba1ede7b50aac)) (.fork (.leaf 0x164d3d14eab)
      (.leaf 0x2c2ca9f23c40a3))) (.fork (.fork (.leaf 0xb3dc9d5) (.leaf 0xb99dd8775409d7))
      (.leaf 0x17bd595d5bf))) (.fork (.fork (.fork (.leaf 0x1393053c085) (.leaf 0x64a4143)) (.fork
      (.leaf 0x577d30f) (.leaf 0x40d102e))) (.fork (.fork (.leaf 0x2fe4be5) (.leaf 0x14c852f8ea3))
      (.leaf 0x6a9da9d)))) (.fork (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748)
      (.leaf 0x649991e647191448a0df02c80922050c0af)) (.fork (.leaf 0x6a0d035)
      (.leaf 0x1a1e6859a145d695d65748be323c48d7))) (.fork (.fork (.leaf 0x6a44b1d)
      (.leaf 0x28ec8f1235c14302dc0a30264085)) (.leaf 0x1bff5f1d745))) (.fork (.fork (.fork
      (.leaf 0xf73275c8dd) (.leaf 0x4e31382486cf4b37c0bc42eb4ba32c74b0b2ac8aac29888f12374085))
      (.fork (.leaf 0x5765471) (.leaf 0x2b90760ce0924ec936))) (.fork (.fork (.leaf 0x17e7382cd51)
      (.leaf
      (words [0x3124648f1050c099, 0x8b9c29c4a62293c9, 0xff0bec2f8cbd82f3, 0xb3aa0d6f3560d542,
      0x5d856e946845e0ea, 0x1a9862a9]))) (.leaf 0x57395c456e91783aa0a71)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f24bc5) (.leaf 0x2e4eb39ab7e431c9be)) (.fork (.leaf 0x4dace95)
      (.leaf 0xbe32f78ba323c4099))) (.fork (.fork (.leaf 0x1a9f26fc929)
      (.leaf 0x7b81652575922948710de43490d04320e093804df12f78ba2274414d)) (.leaf 0x2b87541d4df)))
      (.fork (.fork (.fork (.leaf 0x298c087) (.leaf 0x62e18b662c98b0)) (.fork (.leaf 0xa8b520b)
      (.leaf 0x929))) (.fork (.fork (.leaf 0x51d4bd3)
      (.leaf 0x15c54ea93a64bed17f3dd8e0e2fb4bde26fc085)) (.leaf 0x688da21)))) (.fork (.fork (.fork
      (.fork (.leaf 0x53dd4f5) (.leaf 0x45f8bde29d8099)) (.fork (.leaf 0x599d0c7)
      (.leaf 0x59696492c448f1))) (.fork (.fork (.leaf 0x59dca73) (.leaf 0x48508f0))
      (.leaf 0x2e6759f565f))) (.fork (.fork (.fork (.leaf 0x2e550564143) (.leaf 0x5758bda2f60bcb))
      (.fork (.leaf 0x2a2d4eb5373) (.leaf 0x4c6c936))) (.fork (.fork (.leaf 0x53ecdf5)
      (.leaf 0x1a9e64d95bc3aa0bf82fb4bdf2eb4a7123c4161)) (.leaf 0x15e651f931635d893d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x407d01d) (.leaf 0x9cd)) (.fork (.leaf 0x6a44f55)
      (.leaf 0x164856e138a3d4cd0f2fa4bcf2e8c93623c40c1))) (.fork (.fork (.leaf 0x432ca4f) (.leaf
      (words [0x3b275c93604c4085, 0x4f763828d612f10a, 0x3290c84311028407, 0xe701967a48a50d24,
      0xb99dee]))) (.leaf 0x1a1b578d5cf))) (.fork (.fork (.fork (.leaf 0x173f03040a5)
      (.leaf 0x1ed775b5c1b702d2293d88f523b6c94b05840c1)) (.fork (.leaf 0x18a94c252f5)
      (.leaf 0x68693174c0d3004bf92fc))) (.fork (.fork (.leaf 0x69f4bf9)
      (.leaf 0x1c005ed95d74c392fb4bd903240a4be62f90b1c2a7ca4924d891c)) (.leaf 0x2e5d75f5d65))))
      (.fork (.fork (.fork (.fork (.leaf 0x1a2a68a1a266891a22)
      (.leaf 0x64c192e64b1928649137d4be92f64bc8d542fc0bec)) (.fork (.leaf 0x437d0cb)
      (.leaf 0x5d188f1235c0d5))) (.fork (.fork (.leaf 0xb3e4b11)
      (.leaf 0x15d851d53082a7893424c80c1)) (.leaf 0x2cff5f9d7bb))) (.fork (.fork (.fork
      (.leaf 0x522494b) (.leaf 0x12292f708f0)) (.leaf 0x18b951e5461)) (.fork (.fork
      (.leaf 0x1bfb37acd69) (.leaf
      (words [0x4823c40c002dc0a5, 0x8ba62a78a9828ec9, 0x7dcdf13584d0f2f7, 0x6ac1a9c4378f763,
      0xb981ed]))) (.leaf 0x35f8d7435a8b9d))))))

/-- A part of `db7_23`. -/
def db7_23_72 : Bank ℕ :=
  .fork db7_23_70 db7_23_71

/-- A part of `db7_23`. -/
def db7_23_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23708d6) (.leaf 0x7ae1d506fa1210))
      (.fork (.leaf 0x37b4dd9) (.leaf 0x1a9e64d95bc3aa0bfd2f88bdf2eb4a7123c4161))) (.fork (.fork
      (.leaf 0x173f24dc913) (.leaf 0x2cf6ae5564954393ac48a4bd12e889d004bc085))
      (.leaf 0x1a8d53bd46b))) (.fork (.fork (.fork (.leaf 0x7555d51)
      (.leaf 0x1eee7bb5ee87078f773b98e0b35c893d)) (.fork (.leaf 0x56e517f)
      (.leaf 0x5d44d722fe8bf62f98be224e88f1))) (.fork (.fork (.leaf 0x317cbad) (.leaf
      (words [0x9e2a7093e24d08dd, 0x8d7635b0bf92f1ca, 0xc0d2fe4bf116840c, 0x6577147e51d13204,
      0x68a18aa5d095e]))) (.leaf 0x1d6764a58b3)))) (.fork (.fork (.fork (.fork (.leaf 0x48a5223)
      (.leaf 0x57a14804c6093d)) (.fork (.leaf 0x1edf3d9cee5)
      (.leaf 0x7b19ec47b09bf23d10bad2ab48f1))) (.fork (.fork (.leaf 0x13912c84a5f)
      (.leaf 0x4d81356299ca62235c107)) (.leaf 0x1c0159755df))) (.fork (.fork (.fork
      (.leaf 0x1a7d04bc0b9) (.leaf 0x53e8dfa343cbdb2eb0ba323c014d)) (.fork (.leaf 0x1a294c6d305)
      (.leaf 0x10243564bec))) (.fork (.fork (.leaf 0x2e59) (.leaf 0x2fa493623c4099))
      (.leaf 0xb956b87))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3590d623580d5e)
      (.leaf 0x59d966c598917d)) (.fork (.leaf 0x150f3ddcea1)
      (.leaf 0x17c45d115e756f15ba56e0be32524914))) (.fork (.fork (.leaf 0x201d)
      (.leaf 0x7b817e25f610c73dc8ed32ff0bfa2fe0bf024b00b7)) (.leaf 0x1747575d5bf))) (.fork (.fork
      (.fork (.leaf 0x12ff02dc085) (.leaf 0x5424091)) (.fork (.leaf 0x53ed397) (.leaf 0x3aa8ea8)))
      (.fork (.fork (.leaf 0x594cbdb) (.leaf 0x9d0c14d)) (.leaf 0x2ce96a8da8d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1660597965c5969658)
      (.leaf 0x59893924598f7637c0de63454bc7293ca3b2374087)) (.fork (.leaf 0x194b436d027)
      (.leaf 0x2fe0bf62f3c9d123c48d7))) (.fork (.fork (.leaf 0x687caa7)
      (.leaf 0x59695ce56e938a2e88a6228ec8f12358131035c0b7028c085)) (.leaf 0x6a7d7cf))) (.fork
      (.fork (.fork (.leaf 0xedb24ec8d7) (.leaf 0x54149ca)) (.fork (.leaf 0x4e9d393)
      (.leaf 0x1d65382cd75))) (.fork (.fork (.leaf 0x17b13774d51)
      (.leaf 0xd502f78ba328ec93623c4161028c099)) (.leaf 0x40c90284078a49)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c2cb09) (.leaf 0x6a49a8869f902f2fd8926)) (.fork
      (.leaf 0x4bc4e9b) (.leaf 0xbde2e8c91823c4099))) (.fork (.fork (.leaf 0x1a2124f492d)
      (.leaf 0x7b0dd58579948a4c58de035bcbd12e7493d)) (.leaf 0x1ecb53cd485))) (.fork (.fork (.fork
      (.leaf 0x2e52b942e4eb932e4a) (.leaf 0x53914e253814de)) (.fork (.leaf 0x6a15215)
      (.leaf 0x101f))) (.fork (.fork (.leaf 0x4eacbc7)
      (.leaf 0x6891a1862b15d6573d5c9522546b518d0282fbcbe402e4099)) (.leaf 0x1bf16a1da13)))) (.fork
      (.fork (.fork (.fork (.leaf 0x51dd475) (.leaf 0xe0837f8df42e70a34)) (.fork (.leaf 0x53ed0c5)
      (.leaf 0x1be84840dd935fcd75))) (.fork (.fork (.leaf 0x16492c24a73) (.leaf 0x5ed97ac53cd455))
      (.leaf 0x2cf359b5657))) (.fork (.fork (.fork (.leaf 0x49c113)
      (.leaf 0x37e8bdb2e8ca6223c0085)) (.fork (.leaf 0x1ecf4e3d321) (.leaf 0x3d64142))) (.fork
      (.fork (.leaf 0x4e9ce0f) (.leaf 0x101e2f78ba32a7c93623c4099))
      (.leaf 0x575146c4c110343590927))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d38f4c3d28f48) (.leaf 0xa61)) (.fork (.leaf 0x64c4f59)
      (.leaf 0x15b84c6cd6c2fa493623c40c1))) (.fork (.fork (.leaf 0x3ba4ab3)
      (.leaf 0x1edf542d4895184eeb)) (.leaf 0x192f59855c9))) (.fork (.fork (.fork
      (.leaf 0x164904c409b) (.leaf 0x194a64d8bee)) (.fork (.leaf 0x17bd4e1d2ef)
      (.leaf 0xb99ae5c4894b20))) (.fork (.fork (.leaf 0x64b4bef) (.leaf 0x6a410332fa4b1c28ec8f1))
      (.leaf 0x2b8775ddd4f)))) (.fork (.fork (.fork (.fork (.leaf 0x64dd935)
      (.leaf 0x1a9e5f897d85f390ca3d78e0f26fc914)) (.fork (.leaf 0xb3f50dd)
      (.leaf 0x5d195be23c48d703540c3))) (.fork (.fork (.leaf 0x7b94ab3) (.leaf
      (words [0x2f03040a30264085, 0x4ba229888f1235c1, 0xc8ddc2fdcbdb2f4, 0xf51ad38a48391784,
      0xa2468617c259695c, 0x1ec27af5a866a0d]))) (.leaf 0x2b815f457b3))) (.fork (.fork (.fork
      (.leaf 0x4e9c9d3) (.leaf 0x57c95f04c791663b4cbc529988eb0354084)) (.leaf 0x17cf540d459))
      (.fork (.fork (.leaf 0x1a9f37dcd61) (.leaf 0x1ab06a710ce37f8927))
      (.leaf 0x6a719345f30f5c))))))

/-- A part of `db7_23`. -/
def db7_23_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27589d427489d0)
      (.leaf 0x2a12a2aa7429768f61)) (.fork (.leaf 0x2e5f3824df1) (.leaf 0x1d503d54ede24ec8d7)))
      (.fork (.fork (.leaf 0x17d7271c913) (.leaf 0x51a40b9)) (.leaf 0x1c135435475))) (.fork (.fork
      (.fork (.leaf 0x1ee47b89ee07b79edc) (.leaf 0xc6a31a0c66)) (.fork (.leaf 0x59dd179)
      (.leaf 0x8d7))) (.fork (.fork (.leaf 0x13052ff4bc7)
      (.leaf 0x2e544df1224459cf773d60f443a6cbca)) (.leaf 0x2b8b650d91b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e4538b) (.leaf 0x1a9664b97c64898b1d)) (.fork (.leaf 0x2e5f3dd4f53)
      (.leaf 0x2e8c8f123580c1))) (.fork (.fork (.leaf 0x14f92c84a69)
      (.leaf 0x4848dda2e88a6228ec8dd050c12f028c085)) (.leaf 0x1ec3594d5ef))) (.fork (.fork (.fork
      (.leaf 0x1d5b04ec0cd) (.leaf 0x14eb)) (.fork (.leaf 0x1bfd4e3530b) (.leaf 0x3d54f3e))) (.fork
      (.fork (.leaf 0x360cd29) (.leaf 0x10333aacbde2a7c93624c48f10584099)) (.leaf 0xb986e57)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3838e0c3828e08) (.leaf 0x2cfcb3cace8486cb14))
      (.fork (.leaf 0x167f3dd4ead) (.leaf
      (words [0x3624d093223c40c1, 0xba32a88a6628d09, 0xa6cd582fa4bdc2f2, 0x856e130c4bd4edd3,
      0x1a1])))) (.fork (.fork (.leaf 0xc47) (.leaf 0x7609d8059fd5e85780eda275c9bf24f493a))
      (.leaf 0x17e759f55bf))) (.fork (.fork (.fork (.leaf 0x146f0304091) (.leaf 0x760c163)) (.fork
      (.leaf 0x59b53a3) (.leaf 0x13224c8131a))) (.fork (.fork (.leaf 0x5eb4be7) (.leaf 0x80c4145))
      (.leaf 0x6fc5be7)))) (.fork (.fork (.fork (.fork (.leaf 0x17c85f197c45f097c0) (.leaf 0xbf3))
      (.fork (.leaf 0x1ab7437d031) (.leaf 0x193723c40b7))) (.fork (.fork (.leaf 0x1bfb2c6ca99)
      (.leaf 0x57395ba4be92f83aa0e9e3560bc62998a4f23c4099)) (.leaf 0x1d555ecd74f))) (.fork (.fork
      (.fork (.leaf 0x25048f1) (.leaf 0x6a5d7ce48a4be424b00a2)) (.fork (.leaf 0x5175453)
      (.leaf 0x2b91))) (.fork (.fork (.leaf 0x193137c4d57) (.leaf
      (words [0x76299ca5e27188f1, 0x8bfd2fd8a9e2a70a, 0x820dfe35bcd50352, 0x84bf92fc4bc8ed43,
      0x8ac59e14714ea93a, 0x6ac193864d9]))) (.leaf 0x1a1e62d974e3b78aa3)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f94be3) (.leaf 0x2e66b3fab96436c9d6)) (.fork
      (.leaf 0x13993d8ce99) (.leaf 0x10303580bdf2eb0a9e23c4099))) (.fork (.fork (.leaf 0x6fec931)
      (.leaf 0x59e5229437cdf12e88a76)) (.leaf 0x2e4d53ed4f5))) (.fork (.fork (.fork
      (.leaf 0x31ac127) (.leaf 0x7029c087019c04)) (.fork (.leaf 0xb3a521f) (.leaf 0x4e4d379)))
      (.fork (.fork (.leaf 0x15b92fa4bdb) (.leaf 0xbd123c40a30264085)) (.leaf 0x1ebd6a05a2b))))
      (.fork (.fork (.fork (.fork (.leaf 0x57055bf) (.leaf 0x2cf8b3bace94870b10)) (.fork
      (.leaf 0x5efd01f) (.leaf 0x4890ba328d48f102dc0a5))) (.fork (.fork (.leaf 0x5ef4b15)
      (.leaf 0x106)) (.leaf 0x62cd74b))) (.fork (.fork (.fork (.leaf 0xaa724fc8bf)
      (.leaf 0xd7f2a78a4e)) (.fork (.leaf 0x2ceb4e65385) (.leaf 0x436cba7))) (.fork (.fork
      (.leaf 0x575cd6f) (.leaf 0x6adcf7123c48d7)) (.leaf 0x59694f24e28dea))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x43510d243410ce) (.leaf 0xe03)) (.fork (.leaf 0x1c1b3dcced3) (.leaf
      (words [0xec24d88f1053c0c1, 0xe9b35b0d582ff0b, 0x7114584e593944be, 0x264d98ad5f397475,
      0x7051ab])))) (.fork (.fork (.leaf 0x4bcca5f)
      (.leaf 0x2e4f7b29d6e7019a9d6a61a926a410c540c903037c4bf826fc94a2520927))
      (.leaf 0x1aa359ad5d1))) (.fork (.fork (.fork (.leaf 0x17c1050c0a5)
      (.leaf 0x1eea7ba138a4e08e013788d0f2f10bac2e70a5d2754161)) (.fork (.leaf 0x19154df52f5)
      (.leaf 0x13834dd8a5d))) (.fork (.fork (.leaf 0x1bf9) (.leaf 0x56e4918))
      (.leaf 0x2b937badeb9)))) (.fork (.fork (.fork (.fork (.leaf 0x6ab5aa9)
      (.leaf 0x1a1f4c5d3004bf92fc)) (.fork (.leaf 0x4e4d167) (.leaf 0x17d95d68d8123c40c0))) (.fork
      (.fork (.leaf 0xd4d2fa4ba3) (.leaf 0x28d08f1235c0a30264085)) (.leaf 0x68958bd))) (.fork
      (.fork (.fork (.leaf 0x56e4915) (.leaf 0x165348a4eac2f78085)) (.leaf 0x193153d5463)) (.fork
      (.fork (.leaf 0x1d4f375cd73) (.leaf 0xd612f7893623c4099)) (.leaf 0x148851f947445c8bd1))))))

/-- A part of `db7_23`. -/
def db7_23_75 : Bank ℕ :=
  .fork db7_23_73 db7_23_74

/-- A part of `db7_23`. -/
def db7_23_76 : Bank ℕ :=
  .fork db7_23_72 db7_23_75

/-- A part of `db7_23`. -/
def db7_23_77 : Bank ℕ :=
  .fork db7_23_69 db7_23_76

/-- A part of `db7_23`. -/
def db7_23_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x175a5d417464080be3))
      (.fork (.leaf 0x1d7337ecd75)
      (.leaf 0x19365f5967a59e15d45150ea83538d4c2f7cbad2e74a7129888f105840a3))) (.fork (.fork
      (.leaf 0x57c494b) (.leaf 0x4ea137d459d0cf43290c62f10a5c)) (.leaf 0x1a1b51e546b))) (.fork
      (.fork (.fork (.leaf 0x6fddbf3) (.leaf 0x7061ab0652d8ba5f810d83ba0ee62fb0161)) (.fork
      (.leaf 0x51bd171) (.leaf 0x174e2ac8ab02ab0a9823c40d5))) (.fork (.fork (.leaf 0x37c4ba3)
      (.leaf 0x51acbd1293ca3423c40a30264085)) (.leaf 0x62c58ad)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45c516f) (.leaf 0x431cf63)) (.fork (.leaf 0x1d733d8cedd)
      (.leaf 0x18aa62a175a51d4d752ff0be82f98be42a708f123740a3))) (.fork (.fork
      (.leaf 0x131b2acca5d) (.leaf 0x1ed045f90ca40d4f5337c40a3)) (.leaf 0x57c55d7))) (.fork (.fork
      (.fork (.leaf 0x191504bc0af) (.leaf
      (words [0x132ab8161050c0d5, 0x4ee637f8d722ff0b, 0x3a13a74e292263d2, 0x675c9d6e64d95f25,
      0xe54b3f1ecc7ad9d7, 0xb99e]))) (.fork (.leaf 0x19454e8d2f9) (.leaf
      (words [0xad2a6ca62297893a, 0x8ee43a58bac2c4ca, 0x89121c45a0f493ba, 0xa594937c4dd93144,
      0x7b45eca7561a1])))) (.fork (.fork (.leaf 0x1ec9) (.leaf
      (words [0x9f298893623c40b9, 0xcbfc2fb4ba72e70a, 0xe092f440cce9a35f, 0xa5ef97b65eb146b4,
      0x6a51a8]))) (.leaf 0x2e4f7b5decd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bf7)
      (.leaf 0x10da43410c6)) (.fork (.leaf 0x14793b7ce9f) (.leaf 0xba32a7ca3b23c4099))) (.fork
      (.fork (.leaf 0x744493b) (.leaf 0x167d5949650592164648a50de)) (.leaf 0x542d4fb))) (.fork
      (.fork (.fork (.leaf 0x3d3c13b) (.leaf 0x7b69ed87b59ed4)) (.fork (.leaf 0xb96d229)
      (.leaf 0x43190c4))) (.fork (.fork (.leaf 0x15d12fe4bdb)
      (.leaf 0x146a4bd4bed2fa4a6223c40a30264085)) (.leaf 0x1ee16ab5a2b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x57555d1) (.leaf 0x4598ed33ab0e972f1cba3)) (.fork (.leaf 0x62c5025)
      (.leaf 0x12242e8c8f1))) (.fork (.fork (.leaf 0x62bca9d) (.leaf 0xde)) (.leaf 0x685d73f)))
      (.fork (.fork (.fork (.leaf 0x3144981) (.leaf 0x15d64868dfa2a788f0)) (.fork
      (.leaf 0x2cfd4eb5385) (.leaf 0x1d817595224))) (.fork (.fork (.leaf 0x59dce0f)
      (.leaf 0x68555d857595d3)) (.leaf 0x59b15044e709cb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x298ca5f) (.leaf 0x48a121e48508f0)) (.fork (.leaf 0x3b84e87) (.leaf
      (words [0xa27589d427448d7, 0xd6f3560bef2f98b, 0xcd01d3d9cf40378, 0x483d0de436d0d04,
      0x5c65709225484921, 0xf97b65ec95e75721, 0x65298ac62a97e75e, 0xbd7065a906a01a7c,
      0x2e54b942b96ae01e])))) (.fork (.fork (.leaf 0x18bd251491d) (.leaf 0xbde2f28ba2))
      (.leaf 0x1d5953a547b))) (.fork (.fork (.fork (.leaf 0xae0eb81) (.leaf 0xede3b70eda)) (.fork
      (.leaf 0x5f0d223) (.leaf 0x1d55))) (.fork (.fork (.leaf 0x4c6cbc5)
      (.leaf 0x75b9c0a701966957c95e745f8bd9)) (.leaf 0x2cf36515925)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ead3a9) (.leaf 0x63098b862b8bef)) (.fork (.leaf 0x4bfd02f)
      (.leaf 0x121b3a84ba328d493a23c48d6))) (.fork (.fork (.leaf 0x5724a77) (.leaf
      (words [0x3523c412f02dc085, 0xd0f2fd8bec2a98a, 0xd10eab3804df5353, 0x64c15212459cf543,
      0xd6e6a49a24684164, 0xb3d9]))) (.leaf 0x1eef59ed5f3))) (.fork (.fork (.fork
      (.leaf 0x1ecb050c0d5) (.leaf 0x17d85f3967d579d5ba4c8d01e383cd6d3544d4e2454085)) (.fork
      (.leaf 0x1d4f4ddd313) (.leaf 0x35b4b9c))) (.fork (.fork (.leaf 0x4bc4d51)
      (.leaf 0x5758bde2f38a9f24d88f10584099)) (.leaf 0x45f117245a08eb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a84e9f) (.leaf 0x116a3a68bca2988085)) (.fork (.leaf 0x5f14f55)
      (.leaf 0x2fa4ba328ec8f123580a3))) (.fork (.fork (.leaf 0xd6d2a74a3b) (.leaf
      (words [0xde2e889d72528932, 0xeeb3b74ea835fcb, 0x94938a4c4d0de3d1, 0x7b41eb87605bfc5,
      0x2e6]))) (.leaf 0x18b1579d5c7))) (.fork (.fork (.fork (.leaf 0x150f0584091)
      (.leaf 0x6a399265ef8b13)) (.fork (.leaf 0x173f4c352ed) (.leaf 0x5d6174e5d10be5))) (.fork
      (.fork (.leaf 0x5f74be9) (.leaf 0x57392f53560bf92fa4bde2f60a4f23c4099))
      (.leaf 0x2ced7045bf1)))) (.fork (.fork (.fork (.fork (.leaf 0x5f9d7e1)
      (.leaf 0x2e67b976cf5483cb08)) (.fork (.leaf 0x7b550c5) (.leaf 0x7b69ab368ad7d83bacab2)))
      (.fork (.fork (.leaf 0x1d512c24aa5) (.leaf 0x4074e9e2f40ba228ec8f1235c0a30264085))
      (.leaf 0x1d7d5f65751))) (.fork (.fork (.fork (.leaf 0x4c0c92d)
      (.leaf 0x48a4e9a3a58bac23c0085)) (.fork (.leaf 0x174f51fd457) (.leaf 0xa35))) (.fork (.fork
      (.leaf 0x1a1935dcd61) (.leaf 0xeab37e8d5e2f78bac2e8c93623c4099)) (.leaf 0x68898ba5d48ab1))))))

/-- A part of `db7_23`. -/
def db7_23_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc931) (.leaf 0x7b81d7870410d0))
      (.fork (.leaf 0x2b97382cddd) (.leaf 0x7bbda2468897e23dc8d542fdcab02ab894824708f123580d5)))
      (.fork (.fork (.leaf 0x175b252c915)
      (.leaf 0xb3facf6ae59ab659f565254454ef48a50d94314f452f38ba229c4a4f2718161))
      (.leaf 0x1aab542d46b))) (.fork (.fork (.fork (.leaf 0x1d867611d827601d7e)
      (.leaf 0x7ba9ee83824a4f252c0c1)) (.fork (.leaf 0x5785179) (.leaf 0x146b2f388f1))) (.fork
      (.fork (.leaf 0x40d4bfb) (.leaf 0x51ad0323a54bd12f2ca3423c40a30264085))
      (.leaf 0x1d87652d8b1)))) (.fork (.fork (.fork (.fork (.leaf 0x130e4c3130a4c21306)
      (.leaf 0x12fe4bd12ea3a50a5d)) (.fork (.leaf 0x3d54f41)
      (.leaf 0x758d48851d94743d4cf443a84dea2f44bad2e8ca9828d48f1))) (.fork (.fork (.leaf 0x4e9ca63)
      (.leaf 0x1ab059b165a59195ce4e28e9f298c9d4237414d04bc0b7028c085)) (.leaf 0x1c1d59f55df)))
      (.fork (.fork (.fork (.leaf 0x35c0c3)
      (.leaf 0x59f950e4e5d39245e5173459d0ce4328dfa2f6cb9c27509d2)) (.fork (.leaf 0x1a914e45303)
      (.leaf 0x754093b24d80c1))) (.fork (.fork (.leaf 0xf493784d0f) (.leaf
      (words [0xaf2a7c91d23c4143, 0xede37c0bf02f8ca, 0xc6901e3d60f453ba, 0x463098ba59714f44,
      0x7ae1bec6a1d91]))) (.leaf 0xae5eb83))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35dcd73) (.leaf 0x7069c107018a9a)) (.fork (.leaf 0x15f33baceab)
      (.leaf 0xa9f23c48d6))) (.fork (.fork (.leaf 0xb39c9bf) (.leaf 0xb982e5eae5cf763764161))
      (.leaf 0x17b359355bf))) (.fork (.fork (.fork (.leaf 0x137904c4087) (.leaf 0x63140df)) (.fork
      (.leaf 0x572d2fb) (.leaf 0x9d227209be))) (.fork (.fork (.leaf 0x59dcbdd) (.leaf 0xa2ac14d))
      (.leaf 0x2e5b6aada99)))) (.fork (.fork (.fork (.fork (.leaf 0x167e59f167a59e1676)
      (.leaf 0x2e67b976cfeae1d7b65989660595939d4e1d2144340de63760a4927208f0)) (.fork
      (.leaf 0x69f502f) (.leaf 0x1a2457595d45748bfd2fe0a7123c48d7))) (.fork (.fork
      (.leaf 0x6a1cb13) (.leaf
      (words [0x2f03540b7028c085, 0x4a9e28ec8f1235c1, 0x6e938a3cf8ba22c2, 0x25f0965a59195ce5,
      0x7b29bf]))) (.leaf 0x1bf75ef5745))) (.fork (.fork (.fork (.leaf 0xf6326fc8dd)
      (.leaf 0xae52b8aae012144848b0a)) (.fork (.leaf 0x571545d) (.leaf 0x3b90ed32ac8aac))) (.fork
      (.fork (.leaf 0x17dd3804d51) (.leaf 0x5f710ca37e8d61343cbe82e98ba324608f105800a3))
      (.leaf 0x519945c514916e3a78a69)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2eb0ba6) (.leaf 0x7b31ec27ae0946)) (.fork (.leaf 0x131b3b9ce9b)
      (.leaf 0x175a57c95ec57615c151b917f45f101e2f8cbde2a90aa22a68a7624c8930))) (.fork (.fork
      (.leaf 0x6a2c929) (.leaf 0xb95eb8c5f010d137f8df12e889c6)) (.leaf 0x2b8353ed4df))) (.fork
      (.fork (.fork (.leaf 0x24dc0c3) (.leaf 0x5f497d05f397cc)) (.fork (.leaf 0x7b0d21b)
      (.leaf 0x101c))) (.fork (.fork (.leaf 0x146d2ff4bd1) (.leaf 0x573d46a51a13024c0103240c092c))
      (.leaf 0x1c1b6acda13)))) (.fork (.fork (.fork (.fork (.leaf 0x53bd4e9) (.leaf 0x2cf6b3b121d))
      (.fork (.leaf 0x15db) (.leaf 0x2cecb39921d))) (.fork (.fork (.leaf 0x59c4a73) (.leaf
      (words [0x1e2c70a622938946, 0xcd7f35d8be92f60b, 0xba0eda3a6ce0e37a, 0xc56e947e4e450323,
      0xc186a5966059695b, 0x2e547ba1]))) (.leaf 0x2e5d59c5661))) (.fork (.fork (.fork
      (.leaf 0x50c139) (.leaf 0x121a37e8d7f2f6c8f0)) (.fork (.leaf 0x1eef4ead323)
      (.leaf 0x24d80d4))) (.fork (.fork (.leaf 0x5384dd9) (.leaf 0x101e2a7c93624608f1028c099))
      (.leaf 0x15e251e931235c893b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dccf71)
      (.leaf 0x987)) (.fork (.leaf 0x69f4f45)
      (.leaf 0x59215b84e28f53343cbe92f10ba3299893623c40c1))) (.fork (.fork (.leaf 0x2ab4a49)
      (.leaf 0x1ecb3d4cbad2528948)) (.leaf 0x194b59fd5cb))) (.fork (.fork (.fork
      (.leaf 0x1677058409b) (.leaf 0x1eea7b68e0837dc94b)) (.fork (.leaf 0x17e54eb52ef)
      (.leaf 0x4bfc085))) (.fork (.fork (.leaf 0x688cbfd) (.leaf 0x51a8be92f64a3b23c4099))
      (.leaf 0x2e4d75b5d63)))) (.fork (.fork (.fork (.fork (.leaf 0x1a206879a1c6869a18)
      (.leaf 0x75b9aa364d58b05f3d74e579d5c93b78aa5)) (.fork (.leaf 0xb9950df)
      (.leaf 0x17543b90be42f888f1))) (.fork (.fork (.leaf 0x2c6cb11)
      (.leaf 0x51ad0243d14e9f2fe0be32f2ca3b24648f1235c0a30264085)) (.leaf 0x2cf35f657b7))) (.fork
      (.fork (.fork (.leaf 0x51dc935) (.leaf 0x12292f288f00304099)) (.leaf 0x18b151fd45d)) (.fork
      (.fork (.leaf 0x1be93774d6f) (.leaf 0xbde2e8c93623c4099)) (.leaf 0x252894024d88f0))))))

/-- A part of `db7_23`. -/
def db7_23_80 : Bank ℕ :=
  .fork db7_23_78 db7_23_79

/-- A part of `db7_23`. -/
def db7_23_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0x1a2a6881a1640d0bf9))
      (.fork (.leaf 0x1eeb382cd7f) (.leaf 0x1a9e64d97e05f655bc56e8ea82fa0be22f7cbad23c4161)))
      (.fork (.fork (.leaf 0x59fc9d5) (.leaf 0x1ab0653d5115150e0f3530bce2998a3b275c914))
      (.leaf 0x1a8753bd467))) (.fork (.fork (.fork (.leaf 0x707dc1b)
      (.leaf 0x167e59e96762f78a760584099)) (.fork (.leaf 0x543d171) (.leaf 0x577131924d08f1)))
      (.fork (.fork (.leaf 0x3b7cbad) (.leaf 0x6869a1862c174e5d3147f51b5461)) (.leaf 0x62ed8b7))))
      (.fork (.fork (.fork (.fork (.leaf 0x4875219) (.leaf 0x15d451b130440d0927)) (.fork
      (.leaf 0x1ed13d54eeb) (.leaf 0xba329888f123580c1))) (.fork (.fork (.leaf 0x13832c4ca5f)
      (.leaf 0x485120e2c2c12f)) (.leaf 0x1c01596d5d7))) (.fork (.fork (.fork (.leaf 0x1a4b03f40b9)
      (.leaf 0x10c43d8c8dd)) (.fork (.leaf 0x1a294c85303)
      (.leaf 0x7b29ec2648191e62dd8af3b6cb102a64145))) (.fork (.fork (.leaf 0x2ce3)
      (.leaf 0xbe92f6cbc42a789360264087)) (.leaf 0xb936b7b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3568d583558d54) (.leaf 0x59e967059991792f68a72)) (.fork (.leaf 0x15073d9ce9f)
      (.leaf 0xb951a7c652d7ac4df12123ddcbca2c20a9f23c48dd))) (.fork (.fork (.leaf 0x1ee92744945)
      (.leaf 0x1ab05f80e093554d0f)) (.leaf 0x1747575d5bd))) (.fork (.fork (.fork
      (.leaf 0x12ed0294087) (.leaf 0x4e74085)) (.fork (.leaf 0x522d31b) (.leaf 0x1eb87541be8)))
      (.fork (.fork (.leaf 0x57c4bdd) (.leaf 0x4bc12ea4ba0d4d2fa00a3)) (.leaf 0x2b8b6ab5a83))))
      (.fork (.fork (.fork (.fork (.leaf 0x16565951652594164e)
      (.leaf 0x6a6566059695d457395cc53d522645988eb)) (.fork (.leaf 0x1937431d027)
      (.leaf 0x57452293a78a73275c8f1235c0b7))) (.fork (.fork (.leaf 0x1947)
      (.leaf 0xa6228ec8f1235c0c102dc0a30264085)) (.leaf 0x6a3d7b7))) (.fork (.fork (.fork
      (.leaf 0x248c8dd) (.leaf 0xb3f567d5949650)) (.fork (.leaf 0x4e7d395)
      (.leaf 0x1eee7b91c197039c0b4e991674338d6e28d49d524d8933))) (.fork (.fork
      (.leaf 0x17ad3774d4d) (.leaf
      (words [0x3423c48d70304099, 0x8ba32a78a992988a, 0xfb0be62f88bde2e9, 0xa3584d57343cbef2,
      0x3823d54ed43aa8df, 0x55ba51d94565141, 0x7051c0e5f8174457]))) (.leaf 0x3588d583538a35))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2accaad) (.leaf 0x64c192664710252fc8922))
      (.fork (.leaf 0x488cf53) (.leaf 0x17473b94dfa35d4d5f2e98aa429389c724648f1235c099))) (.fork
      (.fork (.leaf 0x1a1324dc92d) (.leaf 0x2e57b94550153d09cb)) (.leaf 0x1eb9539548b))) (.fork
      (.fork (.fork (.leaf 0x2cfeb3f2cfab3e2cf6) (.leaf 0x4e4138e4e3138a)) (.fork (.leaf 0x1a27)
      (.leaf 0x919))) (.fork (.fork (.leaf 0x4e74bc9)
      (.leaf 0x573d46a51a13024c0103240c102f2fa492c)) (.leaf 0x68ada17)))) (.fork (.fork (.fork
      (.fork (.leaf 0x51b546b) (.leaf 0xb972cf4ae310cf)) (.fork (.leaf 0x51b5035)
      (.leaf 0xf582e8c8f12358142))) (.fork (.fork (.leaf 0x5874a73)
      (.leaf 0x53e93aa4bb52ea45cd1674320eab2f18bad2e8ca7629789bf2460915028c099))
      (.leaf 0x596d651))) (.fork (.fork (.fork (.leaf 0x444107) (.leaf 0x19362fb49d3)) (.fork
      (.leaf 0x1ec34e0531b) (.leaf 0x358c926))) (.fork (.fork (.leaf 0x4e5cdf7)
      (.leaf 0x2f78a9f24d88f10584099)) (.leaf 0x57294624be902a356891f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3bacee9) (.leaf 0x10ca3d88dfa270814d)) (.fork (.leaf 0x6474f45)
      (.leaf 0x1a296891a2268618b05d3947651d14585158ea22f448f1))) (.fork (.fork (.leaf 0x3b54a9d)
      (.leaf 0x1a1a2ff0bf724b00d503040b7)) (.leaf 0x192159455c5))) (.fork (.fork (.fork
      (.leaf 0x1627044c099) (.leaf 0x1d687579d54)) (.fork (.leaf 0x17b74e1d2ed) (.leaf 0x3b4c937)))
      (.fork (.fork (.leaf 0x6454bf1) (.leaf 0x522148651e0bd3)) (.leaf 0x7565d4f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x64bd92b) (.leaf 0x17e6436ce0f271c8f1)) (.fork (.leaf 0xb3b50cf)
      (.leaf 0x577093323c48d703540c3))) (.fork (.fork (.leaf 0x1ecd2c84ab3) (.leaf
      (words [0x2f03040a30264085, 0xcbcb29888ea235c1, 0x78ddc3544be32f6, 0xb515938a48391784,
      0x75a59695cf51e146, 0xf5a8668617c25ecd, 0x1ec27a]))) (.leaf 0x5f1d7ad))) (.fork (.fork (.fork
      (.leaf 0x4e749c9) (.leaf 0x4e4922928d48f0)) (.leaf 0x17c153cd459)) (.fork (.fork
      (.leaf 0x1a9137c4d61) (.leaf 0x75d9a1a57a15e64eb13aa4e812fe35d8aad2a94a63297893d23c40b7))
      (.leaf 0x6a5992e5f192263d58b1b))))))

/-- A part of `db7_23`. -/
def db7_23_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27309ca27209c6)
      (.leaf 0x643990463e98f0)) (.fork (.leaf 0x2e5737fcdeb)
      (.leaf 0x1ee07b59c186a797e25f810d83dc4ee83b98e013584d0f2fa0be62e8c161))) (.fork (.fork
      (.leaf 0x5f04915) (.leaf 0x14ee53b14e8)) (.leaf 0x1c0b53ed471))) (.fork (.fork (.fork
      (.leaf 0x1eda7b61ed67b51ed2) (.leaf 0x2c28b08)) (.fork (.leaf 0x59b5179) (.leaf 0xd81)))
      (.fork (.fork (.leaf 0x12f92fc4bcb) (.leaf 0x59e1516544951054393a843610ce3d988f1))
      (.leaf 0x64a591b)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d381)
      (.leaf 0x1a8264697b24848b09)) (.fork (.leaf 0x2e4f3d7cf55) (.leaf
      (words [0x3524e892723c40d5, 0x4e0b35d8bce2a60a, 0x3790dc3ba0ee63a8, 0x651d130548652104,
      0xa7e68ad7d8594147, 0x79be86f99ab66a09, 0xae59ec37ad9d6470, 0x2e60])))) (.fork (.fork
      (.leaf 0x14e12c24a69) (.leaf 0x2e88a662988a3b235c14304bc11303540c102dc0a30264085))
      (.leaf 0x1eb959255ef))) (.fork (.fork (.fork (.leaf 0x1d1b03f40cd) (.leaf 0x8f)) (.fork
      (.leaf 0x1be74ddd309) (.leaf 0x3b48ba6))) (.fork (.fork (.leaf 0x45d4d29)
      (.leaf 0x572d0293aacdf02f68bad2ac8a7724708f1)) (.leaf 0xb97ee53))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37ecdf5) (.leaf 0x2cf8b3bace44864b10)) (.fork (.leaf 0x16773ddceab)
      (.leaf 0x3d64ed32fa4ba32ac0a3b244c8f123740a3))) (.fork (.fork (.leaf 0x2e74a35) (.leaf
      (words [0xca26fc0d70304085, 0x8d6a2f78bc42e749, 0x59d0de4318eda35f, 0x44ea13a445f11724,
      0x1ed6760951]))) (.leaf 0x17e359ed5bd))) (.fork (.fork (.fork (.leaf 0x14550294091)
      (.leaf 0x750c125)) (.fork (.leaf 0x598d395) (.leaf 0xd6e35b0d68))) (.fork (.fork
      (.leaf 0x5d6cbe7) (.leaf 0x861412f)) (.leaf 0x7b6dc0b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0xb99ee5db3d6b8aae1cdff)) (.fork (.leaf 0x1aa7433d02f)
      (.leaf 0x6891a1f62c1754572546b3d54edd23c40d5))) (.fork (.fork (.leaf 0x1bed2c24a9f)
      (.leaf 0x57392fe2e88a3b23c48d7050c0a30264085)) (.leaf 0x1c1f5f8d747))) (.fork (.fork (.fork
      (.leaf 0x45f48f1) (.leaf 0x48512123d60f443780ddd2f28bad)) (.fork (.leaf 0x59bd507)
      (.leaf 0x160))) (.fork (.fork (.leaf 0x191f378cd55)
      (.leaf 0x56f10ca3aa8dfa3588d4e343cbde2e8ca7623c40b70294099))
      (.leaf 0x1a1462b17443b50a9b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f74bdb)
      (.leaf 0x2e64b3f2b9443649d4)) (.fork (.leaf 0x138d3d64e9b)
      (.leaf 0x1a9e57015bc56e0f7637e8d613540d4e2fe0be82f98bdf2e8c92c2450161))) (.fork (.fork
      (.leaf 0x6fa4933) (.leaf 0x164948a52182e88085)) (.leaf 0x2cf954454e9))) (.fork (.fork (.fork
      (.leaf 0x2ff40b9) (.leaf 0x6ad9ab46ac9ab0)) (.fork (.leaf 0xae55215) (.leaf 0x117e2f78099)))
      (.fork (.fork (.leaf 0x5414bcf) (.leaf 0x15cf4bd4bd123c40a30264085)) (.leaf 0x1d876acda21))))
      (.fork (.fork (.fork (.fork (.leaf 0x545d515) (.leaf 0x158)) (.fork (.leaf 0x5ecd01f)
      (.leaf 0x57394664bc0ba328d48f102dc0a3))) (.fork (.fork (.leaf 0x5eccb0b) (.leaf
      (words [0x6324b0918028c099, 0x8bc42e70aa629cca, 0x82cd5e2fd8bec2f3, 0x240c10283aa0ea23,
      0x2fe4bd92ea45c903, 0x255ec57615ce5719, 0x7ba1c186891a1065]))) (.leaf 0x62b573f))) (.fork
      (.fork (.fork (.leaf 0x24ac8bf) (.leaf 0x167453ecdfa2eb0ba32a88a9e24dc8f00304085)) (.fork
      (.leaf 0x2b874e7537d) (.leaf 0x4c88936))) (.fork (.fork (.leaf 0x5734d61) (.leaf
      (words [0x3424d88f10264087, 0x4bde2e8ca982988a, 0x820dfe3770d512fb, 0x86aa1a133d60eab3,
      0x1c1]))) (.leaf 0x59314e44df0ddc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x43250c5)
      (.leaf 0x4894df1)) (.fork (.leaf 0x1bff3d64ed5)
      (.leaf 0x51d94743b48e9b3578be92f20ba32a68a6324d88f123740a3))) (.fork (.fork (.leaf 0x29dca63)
      (.leaf 0x48a50de4328f5337c40a3)) (.leaf 0x1a8d595d5d3))) (.fork (.fork (.fork
      (.leaf 0x17b104c40a5) (.leaf 0x4e9cdd62c6ca35)) (.fork (.leaf 0x18c14c852f9)
      (.leaf 0x7b31a2259215ed4df13133b6ca9b2988a5d))) (.fork (.fork (.leaf 0x6accbf9)
      (.leaf 0x18c057995dc51a94634be517240a0bed2fa493e24d8934)) (.leaf 0x2b7b7b6deb9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6a7da9d) (.leaf 0x688948651ed46b518cedb3a88bad)) (.fork
      (.leaf 0x13874875169) (.leaf 0x93b24d08f1))) (.fork (.fork (.leaf 0x2f2cba3)
      (.leaf 0x146b518d4534bf8d0f2f88bcb293ca3b24708f1235c0a30264085)) (.leaf 0x686d8b3))) (.fork
      (.fork (.fork (.leaf 0x54549d5) (.leaf 0x594d2294864eac2f78085)) (.leaf 0x1915537d463))
      (.fork (.fork (.leaf 0x1c1f383cd6b) (.leaf 0x3aacd61343cbde24d88f10584099))
      (.leaf 0x148451e947045b8bcf))))))

/-- A part of `db7_23`. -/
def db7_23_83 : Bank ℕ :=
  .fork db7_23_81 db7_23_82

/-- A part of `db7_23`. -/
def db7_23_84 : Bank ℕ :=
  .fork db7_23_80 db7_23_83

/-- A part of `db7_23`. -/
def db7_23_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x18c062d98ac40a0bef))
      (.fork (.leaf 0x1ebd376cd81) (.leaf 0x3584d0f2ac8a3b24d88f105840b9028c099))) (.fork (.fork
      (.leaf 0x59b49c9) (.leaf
      (words [0x71293c9d724a491c, 0x4d613538bde2f60a, 0x90f763d48dfa37c, 0x4592522943610ce4,
      0xcf9b3a6b95652992, 0x2]))) (.leaf 0x1a29522d46b))) (.fork (.fork (.fork (.leaf 0x702dc07)
      (.leaf 0x1ec253a930e459cde1343cbc82eb0b1428d40c1)) (.fork (.leaf 0x14f3488d16f)
      (.leaf 0x577147b51d931235f8d7224e88f1))) (.fork (.fork (.leaf 0xea32f4cbad) (.leaf
      (words [0xf123741610264085, 0xb092a78a7628d08, 0xfe4bd02f28b1e2c5, 0x440c90274090bfc2,
      0x5cf522146b4be103, 0xb9a185f097c05d09, 0x75]))) (.leaf 0x1bf3649d8af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4851212484120e) (.leaf 0xea83a78e9434388dd)) (.fork
      (.leaf 0x1ebd3d04eeb) (.leaf 0x12253d4cbdc2e8ca6223c48dd))) (.fork (.fork (.leaf 0x4d34a5f)
      (.leaf 0xf6037e8d0f23c48dd053412f)) (.leaf 0x1bf159455d9))) (.fork (.fork (.fork
      (.leaf 0x1a1903340b7) (.leaf 0xe0b37e8ba327548f0)) (.fork (.leaf 0x1a174c2d305)
      (.leaf 0x1eca7540edb35c8b102ab4a9b298893a))) (.fork (.fork (.leaf 0x319cc53)
      (.leaf 0x5758be92a7c93623c4099)) (.leaf 0x2cfda8b6a05))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3450d0e) (.leaf 0x545150a540116f2f48a6a)) (.fork (.leaf 0x14f33d4ce9f)
      (.leaf 0xd7f2f9491823c4099))) (.fork (.fork (.leaf 0x7b0c947)
      (.leaf 0x164648a52192e8816104c4085)) (.leaf 0x543d4fd))) (.fork (.fork (.fork
      (.leaf 0x437c163) (.leaf 0xb3d2cf2b3bacec)) (.fork (.leaf 0x51a52fd) (.leaf 0x5384a69)))
      (.fork (.fork (.leaf 0x577cbdd) (.leaf 0x174451d546b517145a2a70a3524d00b90264085))
      (.leaf 0x6a4da7d)))) (.fork (.fork (.fork (.fork (.leaf 0x57a55e7) (.leaf
      (words [0xc72f10a5f23c0087, 0x90d84310df03798b, 0xe1d3824de1377459, 0xa59d966059593914,
      0xe5db3fecf5ae42b8, 0xb99e]))) (.fork (.leaf 0x6475029) (.leaf 0x2e8c8f1))) (.fork (.fork
      (.leaf 0x646cb0b) (.leaf 0x1d1b)) (.leaf 0x69fd7ad))) (.fork (.fork (.fork (.leaf 0x360494b)
      (.leaf 0x167659b150e53e916829988eb053c084)) (.fork (.leaf 0x2e574e75391) (.leaf 0xe0f)))
      (.fork (.fork (.leaf 0x174735acd51) (.leaf
      (words [0x62293c93124648f1, 0xcbd82f38b9c29c4a, 0xaacd583550bec2f8, 0x656e946845e102f3,
      0x62b98aa57615d]))) (.leaf 0x59e95124ea90da38289d7)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a7ca99) (.leaf 0x59716525920bda)) (.fork (.leaf 0x10db3ddce87) (.leaf
      (words [0xa4292491923c48d7, 0xcbfc2fe8be82f94a, 0x5a4d61355cd54352, 0x63b94ed33838dfe3,
      0xa7c68619145f10f7, 0x7b81])))) (.fork (.fork (.leaf 0x64a491f) (.leaf 0x151253f91712f40a68))
      (.leaf 0x1d73540547f))) (.fork (.fork (.fork (.leaf 0xae56b93) (.leaf 0x45a1166)) (.fork
      (.leaf 0x647d219) (.leaf 0xd6b))) (.fork (.fork (.leaf 0x4e34bc7) (.leaf
      (words [0xd12a7893624d08f1, 0xd6a352cbed2fa4b, 0xa0e9b382cd7635b, 0x351713034bf92fc4,
      0x5e0572547451b546, 0x1a185d315f257a1]))) (.leaf 0x2e67653592f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x518545d) (.leaf 0xf543d28f40)) (.fork (.leaf 0x4e7d0cf)
      (.leaf 0x1ec22e8ca3523c48d6))) (.fork (.fork (.leaf 0x15e32a8ca71)
      (.leaf 0x3588d603530be828d40a3)) (.leaf 0x2b8d59d5649))) (.fork (.fork (.fork
      (.leaf 0x3d40e1) (.leaf 0x5d1d74456f948b51e146e4c8d2ee4078d4e2f94915)) (.fork
      (.leaf 0x1d874e9d313) (.leaf 0x75bd0c4))) (.fork (.fork (.leaf 0x4c7cd7f)
      (.leaf 0x10334078bde2e8ca9f24d88f10584099)) (.leaf 0x56e94524ba901a3528919))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b80ede3b70eda) (.leaf 0xed635b8a9e24d80c1)) (.fork
      (.leaf 0x62c4edb) (.leaf 0xf593b4ce9b2fa4ba32988a3523c48dd03040a3))) (.fork (.fork
      (.leaf 0xde12c44a35) (.leaf 0xb99dd644378f713b68ea8383cdf12f78ab22ac09d705840c3))
      (.leaf 0x18c357c55c9))) (.fork (.fork (.fork (.leaf 0x15d102e409b) (.leaf 0x1ee070410d0))
      (.fork (.leaf 0x17514c5d2ef) (.leaf 0x591c099))) (.fork (.fork (.leaf 0x62e4bf1)
      (.leaf 0x146a4bd4bed2fa4a3423c4099)) (.leaf 0x703dc05)))) (.fork (.fork (.fork (.fork
      (.leaf 0x630d8bd) (.leaf 0xb99ee5db3d6b93483ce0f29248f1)) (.fork (.leaf 0xae2d0d3)
      (.leaf 0x15de35b8d6824cc8f1))) (.fork (.fork (.leaf 0x1eb92c24aaf) (.leaf
      (words [0x582e74b132c40919, 0x12ea409cdf13780d, 0x6e94ef5159452514, 0xc6a2991c5f097ae5,
      0x1a8]))) (.leaf 0x1ee15f65757))) (.fork (.fork (.fork (.leaf 0x4c8494b)
      (.leaf 0x4e490c63d04dfe37acddd35809c623c014d)) (.fork (.leaf 0x17ad537d455) (.leaf 0xe0b)))
      (.fork (.fork (.leaf 0x1a853774d61) (.leaf
      (words [0xd929d891c23c40b7, 0xcd5e2ff0be82f98b, 0xc90283aacdfb35b, 0x74c092fe4be11784,
      0xa105f6166b573951, 0x702d]))) (.leaf 0x6a319245ef121c3d30b11))))))

/-- A part of `db7_23`. -/
def db7_23_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944)
      (.leaf 0x1bb26ea1b9e6e50d6d)) (.fork (.leaf 0x2cf7382cde1) (.leaf 0xd0f2e8c93623c4099)))
      (.fork (.fork (.leaf 0x5ec4915) (.leaf
      (words [0xe32f38bc829c49d1, 0x901d3d14e0f37e8d, 0xeb13a84df5229432, 0xcb3d966a54414f34,
      0x2cf]))) (.leaf 0x51e5475))) (.fork (.fork (.fork (.leaf 0x1ec67b11ec27b01ebe)
      (.leaf 0x93e24f093a)) (.fork (.leaf 0x1657486d17f) (.leaf 0x35cc8f1))) (.fork (.fork
      (.leaf 0x2f7cbcb) (.leaf 0x101f3d10eab3a6cbfc2f98ba328ec91823c40a3)) (.leaf 0x1ee165158c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x4c8d321) (.leaf 0x15d457295c045f8a73)) (.fork
      (.leaf 0x2b973ddcf41) (.leaf 0x1a986a4946a3a88bfc2fa0be62f6cbc5298c91823c40b7))) (.fork
      (.fork (.leaf 0x146f2a7ca69) (.leaf 0x58414d050c12f041c0eb03540c102dc0a30264085))
      (.leaf 0x1d7159a55e7))) (.fork (.fork (.fork (.leaf 0x1bfb050c0c1) (.leaf 0xa6d)) (.fork
      (.leaf 0x1ab54eb5303) (.leaf 0x4df4dd6))) (.fork (.fork (.leaf 0xd23) (.leaf 0xd553540a3b))
      (.leaf 0xb3b6ce9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3798de43788de0)
      (.leaf 0xa89aa1ca849209)) (.fork (.leaf 0x165b3d4cea9)
      (.leaf 0x1ee875b9c186ac58b24360eda3824913))) (.fork (.fork (.leaf 0xb9549cb)
      (.leaf 0x2e677ba1ed743790db37c4aad275c161)) (.leaf 0x17c7597d5bf))) (.fork (.fork (.fork
      (.leaf 0x139d0564085) (.leaf 0x6a1c0b7)) (.fork (.leaf 0x57cd31b) (.leaf 0xed324d0932)))
      (.fork (.fork (.leaf 0x5d14be7) (.leaf 0x91a4145)) (.leaf 0x75ddc0f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5d5d755) (.leaf 0xf4f)) (.fork (.leaf 0x6a35035)
      (.leaf 0x651593664d13ac4be48f1))) (.fork (.fork (.leaf 0x1aa5)
      (.leaf 0x28ec8f102dc0a30264085)) (.leaf 0x1c015f15747))) (.fork (.fork (.fork
      (.leaf 0x43249c1) (.leaf 0x1382486cdf03770bc42eb4b202c44ab229248f12374085)) (.fork
      (.leaf 0x57b5485) (.leaf 0x3b4caad))) (.fork (.fork (.leaf 0x18ad35bcd59)
      (.leaf 0xbde2e8ca3b24d88f1028c099)) (.leaf 0x57395c456e91783aa0a73)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f50bd22f40bce) (.leaf 0x2e56b3bab86433c9c6)) (.fork
      (.leaf 0x13793d14e9b) (.leaf 0x1ee05cfced337f8a9e24dc92923c4160))) (.fork (.fork
      (.leaf 0x1ab12744927) (.leaf 0xae3564948a50de2e88085)) (.leaf 0x2b8b542d4e5))) (.fork (.fork
      (.fork (.leaf 0x2aa40cd) (.leaf 0x1944650993e)) (.fork (.leaf 0xaded20f) (.leaf 0x1031)))
      (.fork (.fork (.leaf 0x5204bd3) (.leaf 0x146a4bd4bd123c40a30264085)) (.leaf 0x1d5d6a35a1f))))
      (.fork (.fork (.fork (.fork (.leaf 0x540d4fd) (.leaf 0x35b8a9e24d80c1)) (.fork
      (.leaf 0x59c50d1) (.leaf 0x5f08ba32c84b1329cc8f1))) (.fork (.fork (.leaf 0x5d14a9d)
      (.leaf 0x57395ba4be92f84090ea82f64a35037c099)) (.leaf 0x59bd665))) (.fork (.fork (.fork
      (.leaf 0x58c14f) (.leaf 0x14fa4e450ca3838dfa2f7cbc6298c8f0)) (.fork (.leaf 0x2b7b4e65379)
      (.leaf 0x7b08de02e98b10))) (.fork (.fork (.leaf 0x5414dff)
      (.leaf 0x6859a1462b18aa577d5c74070a49)) (.leaf 0x15f052213203600945))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x40a5027) (.leaf 0xd5b)) (.fork (.leaf 0x6a9cf67)
      (.leaf 0x3b4cbe92e8c8f123580a3))) (.fork (.fork (.leaf 0x484cb0b) (.leaf 0x2b9648a50c9))
      (.leaf 0x1a2b57bd5d5))) (.fork (.fork (.fork (.leaf 0x1757035c0a5) (.leaf
      (words [0xfa2fd8a5e26fc94b, 0x101d3a58dfe37e8b, 0x5f116843490ca432, 0x854394fa4ea939a4,
      0x1c0b6869a1]))) (.fork (.leaf 0x18b14c5d2f5) (.leaf 0x59a96685988bd9))) (.fork (.fork
      (.leaf 0x6a3cbfd) (.leaf 0x146a2fa4bd923c4099)) (.leaf 0x2e5f7605d65)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6a15a7f) (.leaf 0x6ac50d9293c161)) (.fork (.leaf 0x4bdd167)
      (.leaf 0xaa624dc8f1235c0d5))) (.fork (.fork (.leaf 0xb954b1b)
      (.leaf 0x2e60b951ab36a31a8a6a195cf53a121b485117f459cf442f2ca5d27288d7))
      (.leaf 0x2e5b5f5d7c1))) (.fork (.fork (.fork (.leaf 0x14f1)
      (.leaf 0x7b0d5e653bd4764c58de335a8bd12e74932)) (.leaf 0x18b751e5463)) (.fork (.fork
      (.leaf 0x1c0537d4d69) (.leaf 0x4eb93a84e9932343789d724f4933)) (.leaf 0x3b98edc3b48bad))))))

/-- A part of `db7_23`. -/
def db7_23_87 : Bank ℕ :=
  .fork db7_23_85 db7_23_86

/-- A part of `db7_23`. -/
def db7_23_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912)
      (.leaf 0x7b19d5e6fd921e)) (.fork (.leaf 0x2b8137ecddb) (.leaf 0x93623c4161028c099))) (.fork
      (.fork (.leaf 0x173f24c4919) (.leaf 0x2e52645167d592538248a50df3dc0f3e378cbcb2e889c6))
      (.leaf 0x1a9153d546b))) (.fork (.fork (.fork (.leaf 0x75a5d63)
      (.leaf 0x1eb8484120e2a7894b04bc0c1)) (.fork (.leaf 0x5735179) (.leaf 0x57708f1))) (.fork
      (.fork (.leaf 0x3d74ba7) (.leaf 0x1a1862c174e5d3147f51b5461)) (.leaf 0x1d6d64d58b3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x12fa4be12f64bd12f2) (.leaf 0x4c68949)) (.fork
      (.leaf 0x1ee93dc4ee5) (.leaf 0x1bf26a114894840dea3760bfc2f64bad2e8caad25148f123580c1)))
      (.fork (.fork (.leaf 0x4e4ca63) (.leaf 0x57394664bf902e357892c)) (.leaf 0x1c0759ad5df)))
      (.fork (.fork (.fork (.leaf 0x1a93050c0b7) (.leaf 0xa9e2938944)) (.fork (.leaf 0x1a834ded303)
      (.leaf 0x1d503b6cbec2ab4a99252c0d5))) (.fork (.fork (.leaf 0x3544d15)
      (.leaf 0x40ccbed2fa0be6)) (.leaf 0xb97eb95))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35b8d6c35a8d68) (.leaf 0x5f997dc5f48be8)) (.fork (.leaf 0x571ceab)
      (.leaf 0x3d50a9f23c48d6))) (.fork (.fork (.leaf 0x2a19270499b) (.leaf 0x1ed048a0b212a94a9b))
      (.leaf 0x174557755c1))) (.fork (.fork (.fork (.leaf 0x13150334087) (.leaf 0x594c09b)) (.fork
      (.leaf 0x54153a5) (.leaf 0x5ebc0a3))) (.fork (.fork (.leaf 0x5994bd9) (.leaf 0x587409b))
      (.leaf 0x2cf56aa5a8f)))) (.fork (.fork (.fork (.fork (.leaf 0x598565d) (.leaf
      (words [0xc7297ca4f2374087, 0xd1663dd8df03798b, 0xe493914e1d3784dd, 0x5ed966259816564,
      0x17c]))) (.fork (.leaf 0x686502f) (.leaf 0x2f8cbcf24508f1))) (.fork (.fork (.leaf 0x688cab3)
      (.leaf 0x15ba51492ea3528918)) (.leaf 0x5d4573f))) (.fork (.fork (.fork (.leaf 0xee7252c8dd)
      (.leaf 0x4ea139e459d0cb2f10085)) (.fork (.leaf 0x4e9d399)
      (.leaf 0x1c197041c0e702d6764e9916735b89d524d8933))) (.fork (.fork (.leaf 0x17bf378cd51)
      (.leaf 0x1a995f117c25f00f5837c0143)) (.leaf 0x4bf92f44ba91643a50a5f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c54b13) (.leaf 0x6a41a8669f1033)) (.fork
      (.leaf 0x4bf4e9b) (.leaf 0x68898c24090d542ff0bf824dc91c))) (.fork (.fork (.leaf 0x68dc927)
      (.leaf 0x1a9e431cf5e37e8a4f)) (.leaf 0x1ed95405489))) (.fork (.fork (.fork (.leaf 0xb976e57)
      (.leaf 0x57a15e657895e0)) (.fork (.leaf 0x6a55225) (.leaf 0xb1f))) (.fork (.fork
      (.leaf 0x2f64bcf) (.leaf
      (words [0xef2e9c9bf24f892c, 0xd46340a0e0b35d8b, 0x7995e0572548951a, 0x26aa1a2468618ac5,
      0x1ab]))) (.leaf 0x1bf76a35a15)))) (.fork (.fork (.fork (.fork (.leaf 0x520547f)
      (.leaf 0x167c59c966845e4bdc)) (.fork (.leaf 0x54150cf) (.leaf 0x4894ba323c48d6))) (.fork
      (.fork (.leaf 0x16532c4ca73) (.leaf
      (words [0x612fe8bf82f6093d, 0xcede3a6cddc3758d, 0xc5931445fd02f3cf, 0x6578d4de51ad3864,
      0xa80684d65a594964, 0xd9d506ff1bf26a31, 0x1eb87a]))) (.leaf 0x2cf959e5651))) (.fork (.fork
      (.fork (.leaf 0x2a27058c125) (.leaf
      (words [0x6628ec9c9252c8eb, 0xcdfa35fcbdb2e88a, 0xf3966853ed3a337f, 0x37041c066a61a905,
      0x1ec]))) (.fork (.leaf 0x1ed74e4d323) (.leaf 0xb974b1a))) (.fork (.fork (.leaf 0x51a4d61)
      (.leaf 0x40cd01d2fa0ba32a7c93624608f1)) (.leaf 0x575146c4c110343590929))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d64f53) (.leaf 0x921)) (.fork (.leaf 0x6864edd)
      (.leaf 0x62c947f51dd4603b68be92a9493b24cc92923c48d6))) (.fork (.fork (.leaf 0x2974a49) (.leaf
      (words [0x32245014303040a3, 0x8be82a78a6624d09, 0x5f117a45c8eeb37a, 0x84e293084ba92234,
      0xa1854514e051e947, 0x19d7675b9d6c6869, 0x1ee07b59ed476]))) (.leaf 0x193b59a55c9))) (.fork
      (.fork (.fork (.leaf 0x1663053c099) (.leaf 0x4090d542fb091c)) (.fork (.leaf 0x17c74e452ef)
      (.leaf 0x5cfc937))) (.fork (.fork (.leaf 0x6864bf7) (.leaf 0x57c14884c80d802528948))
      (.leaf 0x2b95761dd53)))) (.fork (.fork (.fork (.fork (.leaf 0x194e653194a6521946)
      (.leaf 0x59e96705970bde2f68bd82c24a7623c414f)) (.fork (.leaf 0xb9450cb)
      (.leaf 0x4dd92182f3c8f1))) (.fork (.fork (.leaf 0x2757) (.leaf
      (words [0xd704bc0a30264085, 0xcbdb2f2ca6223a88, 0x5e101e3770d512f8, 0xf51e146b515938a4,
      0x7b35d6965a57615c, 0x9ebd6a19a185f09, 0x7b]))) (.leaf 0x2b8b5f757b3))) (.fork (.fork (.fork
      (.leaf 0x4ebc9d5) (.leaf 0x7b815ef4328eac37e8d7f2f28ba22ab8099)) (.leaf 0x17e3543d453))
      (.fork (.fork (.leaf 0x1aa93804d61) (.leaf 0xeab2f78bac2e8c93623c4099))
      (.leaf 0x6aa19405f60f68))))))

/-- A part of `db7_23`. -/
def db7_23_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d5) (.leaf 0x2c78b142c28a49))
      (.fork (.leaf 0x383cdfb) (.leaf 0x1c196fc5a8764999245f80a9f2744937))) (.fork (.fork
      (.leaf 0x17e3274c915) (.leaf 0x534c125)) (.leaf 0x1c19543d477))) (.fork (.fork (.fork
      (.leaf 0x1eee7bb1eea7ba1ee6) (.leaf 0x3600d7e)) (.fork (.leaf 0x1749) (.leaf 0xd7e))) (.fork
      (.fork (.leaf 0x13032fecbcb) (.leaf 0x68615cf51e93174c0d3004bf92fc35c893e))
      (.leaf 0x2b95653d91b)))) (.fork (.fork (.fork (.fork (.leaf 0x4e6d397)
      (.leaf 0x522948051d8bcf)) (.fork (.leaf 0x3d9cf5d) (.leaf 0x1a986a49a905f217c048a0b21)))
      (.fork (.fork (.leaf 0x5414a6d) (.leaf 0x1ec23d10de02eb4b10)) (.leaf 0x1ed7598d5ed))) (.fork
      (.fork (.fork (.leaf 0x1d83058c0cd)
      (.leaf 0x7b0dab059b14fb5150dff37e8d6e35b0bdb2ac8a66271894b24cc8eb)) (.fork
      (.leaf 0x1c154e7530b) (.leaf 0x4e9939c4e49166))) (.fork (.fork (.leaf 0x121d3794d29)
      (.leaf 0x1bfa57190324078bde2f60bce2f18a9f24e88f10584099)) (.leaf 0x29c0a662970a4828d08bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94) (.leaf 0x2e64b96ae50488cb1e))
      (.fork (.leaf 0x5d5cee7) (.leaf
      (words [0x1323c48dd050c131, 0xa6628d093624a49, 0x538be92e8cab22ac, 0x23a6cdfa3584d583,
      0x2f54ba8f593ba0ed, 0x68617e05f09])))) (.fork (.fork (.leaf 0x298ca3b)
      (.leaf 0x51e516e3b74a66)) (.leaf 0x573d5c5))) (.fork (.fork (.fork (.leaf 0x14e104c4091)
      (.leaf 0xb954143)) (.fork (.leaf 0x59e53a7) (.leaf 0x7b6deb9))) (.fork (.fork
      (.leaf 0x5edcbe9) (.leaf
      (words [0x6228ec8f123740b9, 0x8df035fcbe629c0a, 0xcd01d3d50ea13a6, 0x859195ba56e12f54,
      0xa7c5ef97b65eb164, 0x6a51]))) (.leaf 0x2b83701dbed)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f4d7cd) (.leaf 0x2e67b976cf5ae2ab87)) (.fork (.leaf 0x70450d1)
      (.leaf 0x23c48d703500b7))) (.fork (.fork (.leaf 0x701ca9b)
      (.leaf 0x1a7c5f097ae56e945651412ff40d0e9e29989292464085)) (.leaf 0x1d675f1d74f))) (.fork
      (.fork (.fork (.leaf 0x488c8eb) (.leaf 0x2a7c8f0)) (.fork (.leaf 0x173f51dd453)
      (.leaf 0x937))) (.fork (.fork (.leaf 0x19493824d55)
      (.leaf 0x68518ac5cf95d851d94523b50e983a58bce2a78a5e293c9340304087))
      (.leaf 0x1a2062e17503b80aa5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be5)
      (.leaf 0x27489c826f88eb)) (.fork (.leaf 0x13a73ddce95) (.leaf 0x2f7cbad2abca7323c4099)))
      (.fork (.fork (.leaf 0x1c112724933) (.leaf 0x1ec364b191e596d2292f78b1c2988a4e))
      (.leaf 0x2e5d54154f3))) (.fork (.fork (.fork (.leaf 0x379c13b) (.leaf 0x1d5e7571d58)) (.fork
      (.leaf 0xb3dd21b) (.leaf 0x4868dfa))) (.fork (.fork (.leaf 0x15bf2f9cbdf)
      (.leaf 0x573d46a4bd4be923c40a30264085)) (.leaf 0x1ec36a3da2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x572d5c5) (.leaf 0x139)) (.fork (.leaf 0x17cf431d01d) (.leaf 0x17e63dd89d724a491f)))
      (.fork (.fork (.leaf 0x5f04b21) (.leaf 0x112)) (.leaf 0x64857b9))) (.fork (.fork (.fork
      (.leaf 0x2c348bf) (.leaf 0x702d5d654394fa51d946e4e993924074ed53578ba32a649d224dc8eb)) (.fork
      (.leaf 0x2ced4e8d383) (.leaf 0x2cf648950dd))) (.fork (.fork (.leaf 0x591cdd7)
      (.leaf 0xd563540a3b)) (.leaf 0x59994fe4e590c637d89bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x436d0d9) (.leaf 0xeaf)) (.fork (.leaf 0x1d4f3cfcedb) (.leaf 0x5d155d857595bf)))
      (.fork (.fork (.leaf 0x4bf4a5f)
      (.leaf 0x7b45a9868a57c45f097585d5138f4c8d22845a0f532eb4b1b297494a23a8131))
      (.leaf 0x1ab159e55cf))) (.fork (.fork (.fork (.leaf 0x17e105840a3)
      (.leaf 0x7b31eca75b965d53d53a74e292263d64ee635c894b)) (.fork (.leaf 0x191d4de52fb)
      (.leaf 0x1eb94c4cedb2c40aad2a6ca62))) (.fork (.fork (.leaf 0x1d4d)
      (.leaf 0x53793794850f440264087)) (.leaf 0x2ceb7b5dec7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6addab3) (.leaf 0x3b4c93424c88eb)) (.fork (.leaf 0x4e95169)
      (.leaf 0x688975a5d15475383cd7535c8d6124e88f1))) (.fork (.fork (.leaf 0xd592fc4ba3)
      (.leaf 0x1aa86a797e04090e0e3804d61343cbf82f9091c)) (.leaf 0x6a1d925))) (.fork (.fork (.fork
      (.leaf 0x575c933) (.leaf 0x165348a4085)) (.leaf 0x1945542d461)) (.fork (.fork
      (.leaf 0x1d5d3794d77) (.leaf 0x1c187051c0e64d95df3aa0bdf2eb4a9e2a68a9823c4161))
      (.leaf 0x15f057995dc45f0bd9))))))

/-- A part of `db7_23`. -/
def db7_23_90 : Bank ℕ :=
  .fork db7_23_88 db7_23_89

/-- A part of `db7_23`. -/
def db7_23_91 : Bank ℕ :=
  .fork db7_23_87 db7_23_90

/-- A part of `db7_23`. -/
def db7_23_92 : Bank ℕ :=
  .fork db7_23_84 db7_23_91

/-- A part of `db7_23`. -/
def db7_23_93 : Bank ℕ :=
  .fork db7_23_77 db7_23_92

/-- A part of `db7_23`. -/
def db7_23_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0x15ec57895d845e0bdf))
      (.fork (.leaf 0x1d6d37d4d73) (.leaf 0x64d97e04090f763838e0a343cbdf293c8f1235c161))) (.fork
      (.fork (.leaf 0x57a493f) (.leaf 0x59194e13758085)) (.leaf 0x1a1751d546b))) (.fork (.fork
      (.fork (.leaf 0x6fcdbf1) (.leaf 0x1d79)) (.fork (.leaf 0x51a5171)
      (.leaf 0x1ece760c93123c40c0))) (.fork (.fork (.leaf 0x3604ba3)
      (.leaf 0x573d46b45fcbd1293ca3423c40a30264085)) (.leaf 0x6a75935)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45a5167) (.leaf 0xf4d)) (.fork (.leaf 0x1d6d3d74edb)
      (.leaf 0xed32fa0ba32988a3b23c48dd03040a3))) (.fork (.fork (.leaf 0x13132a8ca5d)
      (.leaf 0x7b417b4578116e4328f533a54df12fe00a3)) (.leaf 0x578d5d9))) (.fork (.fork (.fork
      (.leaf 0x18e303f40af) (.leaf
      (words [0xd12a94a73271c933, 0x8ed42fe4bef2fa4b, 0xe9d30c45c90d23b7, 0xd57c946a51a14664,
      0xd546a35a28630965, 0x2e5b7b29d7d7591]))) (.fork (.leaf 0x193b4e652f9)
      (.leaf 0x2e5459214e04e7138245a4bda2f10b102a6c9d2))) (.fork (.fork (.leaf 0x1eb5)
      (.leaf 0x146a2fa493623c4099)) (.leaf 0x2cff7bbdec3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ff0bfa2fe0bf6) (.leaf 0x3dd8f6c3d88bac)) (.fork (.leaf 0x146f3b4ce9f)
      (.leaf 0xd612e8ca3b23c4099))) (.fork (.fork (.leaf 0x251493b)
      (.leaf 0x16735949650592164648a50d1)) (.leaf 0x2e6754554f7))) (.fork (.fork (.fork
      (.leaf 0x3bac0d7) (.leaf 0x7b19ec47b09ec0)) (.fork (.leaf 0xb975227)
      (.leaf 0x6aa10ce37f89c6))) (.fork (.fork (.leaf 0x15cb2fbcbdf)
      (.leaf 0x57714744c30d6c24d8934)) (.leaf 0x1ed76a8da2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57555cf) (.leaf
      (words [0xc72f10a5f23c0087, 0xd1664310df03798b, 0x9593874e093784dd, 0xfb3d6ce8ae296605,
      0x2e67b976cf]))) (.fork (.leaf 0x40bd025) (.leaf 0x5f990243530a3527448f1235c0a3))) (.fork
      (.fork (.leaf 0x62b4a9d) (.leaf 0x11c)) (.leaf 0x684573f))) (.fork (.fork (.fork
      (.leaf 0x2fb491d) (.leaf 0x575921a3b54dfa2a788f0)) (.fork (.leaf 0x2cfd4e9d381)
      (.leaf 0x12243d4c9bf24d80c1))) (.fork (.fork (.leaf 0x59bcdff)
      (.leaf 0x194a62b98aa2fb8bec26fc931)) (.leaf 0x59c950a4e890d238089c9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x297ca5d) (.leaf 0x488921848388ea)) (.fork
      (.leaf 0x40ace87) (.leaf
      (words [0x7729249d623c48d7, 0xcbde2f64b0a2abca, 0xba8ee83780be62f8, 0x43790db4078f403,
      0x5f157195c2570521, 0x9d7be5ed975a5d11, 0x75a5a7c64719145f, 0xae59ebd])))) (.fork (.fork
      (.leaf 0x18b124ec91f) (.leaf 0x544c163)) (.leaf 0x1d4f537d47b))) (.fork (.fork (.fork
      (.leaf 0x2b82ae02b7eadf2b7a) (.leaf 0xeac3aa8ea8)) (.fork (.leaf 0x5f05227) (.leaf 0x1915)))
      (.fork (.fork (.leaf 0x4c64bc9) (.leaf 0x68618b05d3974c51fd46d517145a35c893a))
      (.leaf 0x2ce964ed925)))) (.fork (.fork (.fork (.fork (.leaf 0x4e953a3) (.leaf 0x5cf8be7))
      (.fork (.leaf 0x4ba501d) (.leaf 0x7b28f533d10f41382cdeb35d8d6924e88f1))) (.fork (.fork
      (.leaf 0x56fca77) (.leaf 0x7b80df53774d732a98a35)) (.leaf 0x1eeb59ed5ef))) (.fork (.fork
      (.fork (.leaf 0x1eb904c40d7) (.leaf 0x17d859f54fb4e8d01e3dd8e0f37fcd613540b9d28ec915)) (.fork
      (.leaf 0x1c1b4e9d30d) (.leaf 0x7594142))) (.fork (.fork (.leaf 0x3834d29)
      (.leaf 0x15d64078bde2f38a9f24d88f10584099)) (.leaf 0x3aa0e9e3a50e8034388dd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a6ce99) (.leaf 0x2e60b95ae4c48a4b1a)) (.fork (.leaf 0x5eecf4b)
      (.leaf
      (words [0xdd050c13103040a3, 0x8a3424d892723c48, 0x538be92e8cab2298, 0x598138c3b48dfa3,
      0x1bfe6a49a9])))) (.fork (.fork (.leaf 0xd692a64a35)
      (.leaf 0x1bfc6fb16524378ee53b74ea837c4bde29389d7058412f)) (.leaf 0x18ad57755cb))) (.fork
      (.fork (.fork (.leaf 0x15090564091) (.leaf 0x6a399265ef8b11)) (.fork (.leaf 0x4c152f1)
      (.leaf 0x75a1d5e))) (.fork (.fork (.leaf 0x5f34be3) (.leaf 0x167e59d8bde2f60a760584099))
      (.leaf 0x2ce97025bf5)))) (.fork (.fork (.fork (.fork (.leaf 0x17e65f917e25f817de)
      (.leaf 0x27509d2271c8eb)) (.fork (.leaf 0x760d0db) (.leaf 0x5d1147551ad4632a708f1))) (.fork
      (.fork (.leaf 0x74bcaa3) (.leaf 0x5f0965a515938a4074f453a78d4c2fa0ba22998a3b23a80a30264085))
      (.leaf 0x1d7b5f6d74f))) (.fork (.fork (.fork (.leaf 0x4bcc91f) (.leaf 0x48a520f3b4c8f0))
      (.fork (.leaf 0x174b51ed453) (.leaf 0xedb))) (.fork (.fork (.leaf 0x1a1535bcd63)
      (.leaf 0xed53aacd5e2f78bac2e8c93623c40c10264085)) (.leaf 0x1a2863017583ba0aaf))))))

/-- A part of `db7_23`. -/
def db7_23_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930)
      (.leaf 0x7b69d7270290ca)) (.fork (.leaf 0x2b95383cddb)
      (.leaf 0x5f60f5c3828d61343cbdf2eb4a4f23c4161))) (.fork (.fork (.leaf 0x17552514913) (.leaf
      (words [0xa2293c9d12450085, 0x8f523d00e99383cb, 0xdf522943610c53d7, 0xc5f8967d59253ac4,
      0xaa86a79a80652991, 0x2cfeb3dace9ae55]))) (.leaf 0x1aa3540546b))) (.fork (.fork (.fork
      (.leaf 0x1d7c75e9d7875d9d74) (.leaf 0x139d2f78bdc2f28bc829d8a62)) (.fork (.leaf 0x575d17d)
      (.leaf 0x1a1e62d974e3b78aa6))) (.fork (.fork (.leaf 0x40ccbfb)
      (.leaf 0x5eb5214407cba22c2ca3b23740a3)) (.leaf 0x1d8365358b1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c152ff) (.leaf 0x926247091223a88d6)) (.fork (.leaf 0xa89cf71)
      (.leaf 0x6a1146b3a6cba323c48d604bc0c1))) (.fork (.fork (.leaf 0x4ea4a5d)
      (.leaf 0x3a7ca62235c14d050c12f044c0d503040b70264085)) (.leaf 0x1c1f59f55dd))) (.fork (.fork
      (.fork (.leaf 0x1ab3058c0b9)
      (.leaf 0x7b8139c4e5101d3838dfe3578bdb29d8a662970a4828ec9d424d88eb053008e)) (.fork
      (.leaf 0x1a874e05305) (.leaf 0x1d503b6caad2a640d5))) (.fork (.fork (.leaf 0xf413774d15)
      (.leaf 0x192664718c262e938d4c692f2459d025)) (.leaf 0xae46b7b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35e0d7635d0d72) (.leaf 0x6ad9aac6a88bfc)) (.fork (.leaf 0x15ed3b94ea9)
      (.leaf 0xa9f24a48f123580a3))) (.fork (.fork (.leaf 0xae4c9d3)
      (.leaf 0x2e52ae0ded77b41c0643290c537dcdf1)) (.leaf 0x175957c55c1))) (.fork (.fork (.fork
      (.leaf 0x136b0494087) (.leaf 0x62ac0c3)) (.fork (.leaf 0x56e52ef) (.leaf 0x5f097b85eb8be2)))
      (.fork (.fork (.leaf 0x59dcbd9) (.leaf 0x58c4099)) (.leaf 0x2e576a9da93)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59cd66f) (.leaf 0x64a17b63780b1e2c28a492454143)) (.fork
      (.leaf 0x688d033) (.leaf 0x68a1a1e6859a145d6973e57595d45724bf62ac0a7123c48d7))) (.fork (.fork
      (.leaf 0x6a14b0b) (.leaf 0x8f1050c0c102dc0a30264085)) (.leaf 0x1bed5ec5747))) (.fork (.fork
      (.fork (.leaf 0x3d3c8dd) (.leaf 0x1c1e7044df72a78936)) (.fork (.leaf 0x4e9d3a5)
      (.leaf 0xed335c8a35))) (.fork (.fork (.leaf 0x17d337dcd51)
      (.leaf 0x7b08bde2f60ba328ec93624608f105840c1028c099)) (.leaf 0x51a946051591723a88a67))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e88b9c) (.leaf 0x75a1d5e7550940)) (.fork
      (.leaf 0x13193b74e9b) (.leaf 0xee53584be32f78ba323c4099))) (.fork (.fork (.leaf 0x6a1492d)
      (.leaf
      (words [0xdb2e88a4f24e8099, 0x90dc4348f3f37c4b, 0x7c92294839178437, 0x259a966859856495,
      0xec375b9bf26fc167, 0xb99eb967b59]))) (.leaf 0x2b7b54054df))) (.fork (.fork (.fork
      (.leaf 0x248c0af) (.leaf 0x5d4174e5d3174a)) (.fork (.leaf 0x75a5229) (.leaf 0x2b89))) (.fork
      (.fork (.leaf 0x14672fdcbcf) (.leaf 0x51b546a2f44a6223c40a30264085)) (.leaf 0x1c136aada15))))
      (.fork (.fork (.fork (.fork (.leaf 0x53954df) (.leaf 0xb3facf4b3a9219)) (.fork
      (.leaf 0x5745031) (.leaf 0x7b2dbfc48900d5))) (.fork (.fork (.leaf 0x59aca77)
      (.leaf 0x1ee870616784ea0eda35fca6729889d42748946)) (.leaf 0x2e5d59b565b))) (.fork (.fork
      (.fork (.leaf 0x2b91058412f) (.leaf 0x1bf337e8d7f2f6c8f0)) (.fork (.leaf 0x1eeb4ebd323)
      (.leaf 0x3b48a9d))) (.fork (.fork (.leaf 0x51e4d77) (.leaf 0xba32a7c93623c4099))
      (.leaf 0x15de51d930e35b8933))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3da4f67)
      (.leaf 0x2abc94b)) (.fork (.leaf 0x6894ee5) (.leaf 0xf593b4cbe92e8c8f123580a3))) (.fork
      (.fork (.leaf 0x2a7ca4f) (.leaf 0x1ed67b290c53d4cdf1275c0a3)) (.leaf 0x194b59ed5c7))) (.fork
      (.fork (.fork (.leaf 0x1677058c099) (.leaf 0x1d585ef574f)) (.fork (.leaf 0x17e34e9d2eb)
      (.leaf 0x7b08de02eb4b10))) (.fork (.fork (.leaf 0x688cbf7)
      (.leaf 0x1ec27ae1470514938c45fcdec2fa4bde2f44a9e24d8131)) (.leaf 0x2cf375edd5f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6855a11)
      (.leaf 0x76099495f9d74f57a15e0573d5c151ad316383cd512a9494024f88d7)) (.fork (.leaf 0xb97d0db)
      (.leaf 0x1be95d1cbe42f388f1235c0d5))) (.fork (.fork (.leaf 0xadfcb09)
      (.leaf 0x2e60b3dab904378f713d248d7)) (.leaf 0x5f0d7b9))) (.fork (.fork (.fork
      (.leaf 0x51bc937) (.leaf 0x122923c0084)) (.leaf 0x18af51d5461)) (.fork (.fork
      (.leaf 0x1be7375cd69) (.leaf
      (words [0xf105840d502dc099, 0xcaac2a60a7625188, 0x7ecd693578bde2e8, 0xb59ad0ce40c8f663,
      0xed47609c046a71a2, 0x7ba9]))) (.leaf 0x251093a24c08ea))))))

/-- A part of `db7_23`. -/
def db7_23_96 : Bank ℕ :=
  .fork db7_23_94 db7_23_95

/-- A part of `db7_23`. -/
def db7_23_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0x1a246869a1040b8bf9))
      (.fork (.leaf 0x1edb37ecd7f) (.leaf 0x1a966a49a9053d50302ff4bdf2e8c8f1))) (.fork (.fork
      (.leaf 0x59f49d5) (.leaf
      (words [0x1b2c24a66271c914, 0x8f52383cbce2e88b, 0xc9030409cf743d7, 0x3515122943290c54,
      0x94e64917d8544550, 0x2dab66ac1a9e6a49, 0x2b95ae]))) (.leaf 0x1a83539546b))) (.fork (.fork
      (.fork (.leaf 0x706dc19) (.leaf 0x1c1d3d88ed5)) (.fork (.leaf 0x5415171)
      (.leaf 0xae0550153814de))) (.fork (.fork (.leaf 0x2fdcba7) (.leaf
      (words [0x1823c414f028c099, 0x8b9c2ac8a62293c9, 0x5a8d623560bd12f2, 0xb3a88e9b35d8d6c3,
      0x2fc4ba90243d10ea, 0xe165a51a938a4bf9, 0x1ee06891a1859]))) (.leaf 0x1c1f652d8af)))) (.fork
      (.fork (.fork (.fork (.leaf 0x487921c4869218) (.leaf 0x57294624be891d)) (.fork
      (.leaf 0x1ecf3d64ee9) (.leaf 0x2e8ca7229888f123580c1))) (.fork (.fork (.leaf 0x137d2c24a63)
      (.leaf 0x17c25eb965a59194564e293764074e9e3770d4e3530be82e88a6623a80a3))
      (.leaf 0x1bfd596d5d7))) (.fork (.fork (.fork (.leaf 0x1a3703ac0b7)
      (.leaf 0x59894fa3838dfa3578bac23c0163)) (.fork (.leaf 0x1a2b4c8d301) (.leaf 0x1bfb2a640c1)))
      (.fork (.fork (.leaf 0x2b85) (.leaf 0x5758be92f3893623c4099)) (.leaf 0xb3beb87))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3544d4d) (.leaf 0x543950453e9173)) (.fork
      (.leaf 0x14ff3d7cea1) (.leaf 0xbe623c4099))) (.fork (.fork (.leaf 0x1edf271c945)
      (.leaf 0x122648908f0)) (.leaf 0x1747575d5b9))) (.fork (.fork (.fork (.leaf 0x26c087)
      (.leaf 0x4c54087)) (.fork (.leaf 0x51ed313) (.leaf 0x5f3c9bf))) (.fork (.fork
      (.leaf 0x5784bdf) (.leaf
      (words [0x9e2a70a762998099, 0x4bd02f10ba72e70a, 0x90f593a58d542fb, 0x84c152f448a11684,
      0x74457195c453d548, 0x7001]))) (.leaf 0x2b876a9da7f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5935647) (.leaf 0x69f19144078d542924928050c0af)) (.fork (.leaf 0x64c5029)
      (.leaf 0x574546648a4e9e2f88a73275c8f1235c0b7))) (.fork (.fork (.leaf 0x1933)
      (.leaf 0x12144838f4428ec12f)) (.leaf 0x6a257b7))) (.fork (.fork (.fork (.leaf 0x3ab48dd)
      (.leaf 0x14fb53813a64e7138a486cdea3788143)) (.fork (.leaf 0x4e75393)
      (.leaf 0xb992ceeae1950453d139c4e3138a48950d127509bf))) (.fork (.fork (.leaf 0x175b35fcd51)
      (.leaf 0x15cf56f117a3aa8bf72fbcbde29d8099)) (.leaf 0x2ff0bf22fa0bac)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ac8ab02ab8aac) (.leaf 0x5f017b65eb101f)) (.fork
      (.leaf 0x483cf3f) (.leaf 0x3584bde2e8ca9f23c4099))) (.fork (.fork (.leaf 0x1a1324cc929)
      (.leaf 0x167659b14fa45a0e9e2f38bac26fc8eb)) (.leaf 0x1d87544d481))) (.fork (.fork (.fork
      (.leaf 0xb3d6cef) (.leaf 0x4df137a4de1376)) (.fork (.leaf 0x1a0f) (.leaf 0xea3))) (.fork
      (.fork (.leaf 0x4e74bc5) (.leaf 0x1a1664d95cb51a93024bd517c45e90343530be42f38a3524b0099))
      (.leaf 0x686da11)))) (.fork (.fork (.fork (.fork (.leaf 0x51b5467) (.leaf 0xb94aceaae090c7))
      (.fork (.leaf 0x519502f) (.leaf
      (words [0xd82f2094523c40b7, 0x4eeb3b6cea23a54d, 0xc613054bf12253d0, 0x4688964857c93914,
      0xd7675c9a926a41a2, 0xadedeea7ba1])))) (.fork (.fork (.leaf 0x15ef2acca77) (.leaf
      (words [0xeb03040b7028c085, 0x8dd8298c8f104bc0, 0x6e94f44e28eac37a, 0x6594964657615ce5,
      0x1eb]))) (.leaf 0x2b9559fd64b))) (.fork (.fork (.fork (.leaf 0x22ed04bc0f5)
      (.leaf 0x2a2ca8acc683178c543128bef274c9cb27048eb02dc0a3)) (.fork (.leaf 0x1eb94df5323)
      (.leaf 0xb976b86))) (.fork (.fork (.leaf 0x4e4cdf5)
      (.leaf 0x2cf640cceab2e8ca9f24d891823c4099)) (.leaf 0x571945e4bd9026355891f))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3ba4ee7) (.leaf 0x12183d20de02c4013b)) (.fork (.leaf 0x6454f45)
      (.leaf 0x68a5a24688947651d146b45c8bd1))) (.fork (.fork (.leaf 0x3a64a63)
      (.leaf 0x7619d7275b9d6c545147f45c4bd2)) (.leaf 0x191959255c7))) (.fork (.fork (.fork
      (.leaf 0x15ef035c09b) (.leaf 0x64c19266471027)) (.fork (.leaf 0x17b34df52ef)
      (.leaf 0x1ee06aa166c4e710cf3b4c9c6))) (.fork (.fork (.leaf 0x645cbed) (.leaf
      (words [0x1429c0a6229248f1, 0x8df02f98bce2c78b, 0xbd52ef40c901e3a7, 0x4570946c51993824,
      0x64a191e57195c]))) (.leaf 0x7b7dd77)))) (.fork (.fork (.fork (.fork (.leaf 0x649d925)
      (.leaf 0x653d7e65444e0f271c8f1)) (.fork (.leaf 0xb3a50cb) (.leaf 0x175a5d417462fa0be6)))
      (.fork (.fork (.leaf 0x1ecd2c74aaf) (.leaf 0x1ab05f809d124748d7)) (.leaf 0x5f057ad))) (.fork
      (.fork (.fork (.leaf 0x4e6c9c1) (.leaf 0x2e577b093924e4532348a520e2518131))
      (.leaf 0x17c153cd455)) (.fork (.fork (.leaf 0x1a9137c4d5f)
      (.leaf 0x7609a9e6a7194a5f8967059b166b573917f3b4ceab382cdfb3584ba324b00b7))
      (.leaf 0x6a4992a5f092223d48b1b))))))

/-- A part of `db7_23`. -/
def db7_23_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc)
      (.leaf 0x14d253214be52d0ea3)) (.fork (.leaf 0x2e5337ecded)
      (.leaf 0x6a41a8669f19286450d572924919))) (.fork (.fork (.leaf 0x5efc919)
      (.leaf 0xbd22f40bce)) (.leaf 0x1bf353bd477))) (.fork (.fork (.fork (.leaf 0x7b45ecb)
      (.leaf 0xa7629c8a70)) (.fork (.leaf 0x598d17f) (.leaf 0x8f1))) (.fork (.fork
      (.leaf 0x12f52fb4bc5) (.leaf 0x146b40c8a3423c40a30264085)) (.leaf 0x64a5917)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13864e113824e0137e) (.leaf 0x1a1862c0aa7)) (.fork
      (.leaf 0x2cf93dc4f49) (.leaf 0xb982ceab3a2b907bbdec36ad9ab259414894c1521943790dc249c8f1)))
      (.fork (.fork (.leaf 0x52fca67) (.leaf
      (words [0x4d04bc0b7028c085, 0xcd0f298c9bf23c41, 0xd60f443aacea2382, 0x57615ce4e291783,
      0xbfa596964657b15e, 0x7b29]))) (.leaf 0x1d8759f55e7))) (.fork (.fork (.fork (.leaf 0x3540cb)
      (.leaf
      (words [0x66271894b24cc8eb, 0xcd6e35b0bdb2ac8a, 0x1513164c31168383, 0x359b14fe53a94685,
      0x1ec]))) (.fork (.leaf 0x4c6d30f) (.leaf 0x37eca34))) (.fork (.fork (.leaf 0x4364e09)
      (.leaf 0x10333aacb9c2a7c93624c48f10584099)) (.leaf 0xb97ee4d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37e8df837d8df4) (.leaf 0xae3ab84ade9213)) (.fork (.leaf 0x16693d8cead)
      (.leaf 0x1ecc7af0aaf25188f1))) (.fork (.fork (.leaf 0x274c9bf)
      (.leaf 0x7b5d0de436cdf1275c161)) (.leaf 0x17dd59b55bf))) (.fork (.fork (.fork
      (.leaf 0x26408f) (.leaf 0x746c0fd)) (.fork (.leaf 0x5985391) (.leaf 0x93624d0932))) (.fork
      (.fork (.leaf 0x5d3cbe9) (.leaf 0x68dc0b7)) (.leaf 0x7b45c01)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ecd7b1) (.leaf 0x59694ea538138a2f60bc42c6ca35)) (.fork (.leaf 0x1a9d431502f)
      (.leaf 0x3b68d722a98aa223c48d7))) (.fork (.fork (.leaf 0x6f6ca9b)
      (.leaf 0x15ce4bf8ea83a7ca3b235c0a30264085)) (.leaf 0x1c1b5f9d747))) (.fork (.fork (.fork
      (.leaf 0x45a48f1) (.leaf 0xb212c44a49)) (.fork (.leaf 0x59b550b) (.leaf 0x1c1d))) (.fork
      (.fork (.leaf 0x191d3774d57) (.leaf 0x3aacd0f2f78ba3293ca3b23c40b70294099))
      (.leaf 0x1a1662b97463b58a99)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f74bd9)
      (.leaf 0xb952cecae110d3)) (.fork (.leaf 0x138d3d54e97) (.leaf
      (words [0x3b24dc92923c40a3, 0x8ba62e8caa32a78a, 0xb4cd603530be42f8, 0x5d3973f3dd8ee53,
      0x7b81ebd647175])))) (.fork (.fork (.leaf 0x6e7c931) (.leaf 0x592522948650de2e88085))
      (.leaf 0x2ce954054ef))) (.fork (.fork (.fork (.leaf 0x2fa40a5) (.leaf 0x6a89aa06a79a9c))
      (.fork (.leaf 0xae2d215) (.leaf 0x299ca62))) (.fork (.fork (.leaf 0x53ecbd1)
      (.leaf 0x573d2f52f64bd123c40a30264085)) (.leaf 0x1d7d6aa5a21)))) (.fork (.fork (.fork (.fork
      (.leaf 0x545d511) (.leaf 0xb976ceeae2c9c6)) (.fork (.leaf 0x5d3501d)
      (.leaf 0x13824df13024be12ee4840e982f38ba329cca6628d48f1))) (.fork (.fork (.leaf 0x5d64ab3)
      (.leaf 0x92c2474918)) (.leaf 0x59e566f))) (.fork (.fork (.fork (.leaf 0x245c8bf)
      (.leaf 0x53e939c4e19382486916e37e8bdf2e9ca9e29988f0)) (.fork (.leaf 0x2b874e7537b)
      (.leaf 0x1ec23b98edc2e98b10))) (.fork (.fork (.leaf 0x56ecd4b)
      (.leaf 0x5d0945440c903040a0bde2eb0ba329d88f1028c099)) (.leaf 0x59194de4dd8dd6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4) (.leaf 0x4854dd9)) (.fork
      (.leaf 0x1bfd3d54ed3) (.leaf
      (words [0x9a298c8f12374161, 0x8be42f64bd12f1ca, 0xdc0ede3578bfc2fd, 0x84c3930c4bd52ea3,
      0x47651d1466516131, 0x8174e57795be51e1, 0x1a186859a145f])))) (.fork (.fork (.leaf 0x299ca5d)
      (.leaf 0xf533ba8bad2ac894a23a8131)) (.leaf 0x1a8f595d5d1))) (.fork (.fork (.fork
      (.leaf 0x17ad04c40a3) (.leaf 0x138b2974085)) (.fork (.leaf 0x18c34c6d2f5)
      (.leaf 0x75619305cf930d48711683a50bfa2fd8be92c4ca62050c085))) (.fork (.fork (.leaf 0x6aa4bf9)
      (.leaf 0x62dd5e6518d2f935d893e)) (.leaf 0x7b35eb9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a65a97) (.leaf 0x687d47a51e146b)) (.fork (.leaf 0x137d4855167) (.leaf 0x23c48d7)))
      (.fork (.fork (.leaf 0xb97cb21)
      (.leaf 0x146b518d4534bd4f45343cbe22f2ca4f28ec8f1235c0a30264085)) (.leaf 0x68458a9))) (.fork
      (.fork (.fork (.leaf 0x54349cb) (.leaf 0x59492292f74085)) (.leaf 0x1915539545d)) (.fork
      (.fork (.leaf 0x1c153804d6f) (.leaf
      (words [0x9a23c414f030c0a5, 0xbfa2f94bcb2ac8a, 0x4492f43bace0a355, 0x464d98ba5f9d67a5,
      0x6a79a2]))) (.leaf 0x13224c6130e45a8bc7))))))

/-- A part of `db7_23`. -/
def db7_23_99 : Bank ℕ :=
  .fork db7_23_97 db7_23_98

/-- A part of `db7_23`. -/
def db7_23_100 : Bank ℕ :=
  .fork db7_23_96 db7_23_99

/-- A part of `db7_23`. -/
def db7_23_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0x18c262e18ae40a8bed))
      (.fork (.leaf 0x1eb93764d7f) (.leaf 0x70419363aa0e0f2f88ab228ec93623c416103040b9028c099)))
      (.fork (.fork (.leaf 0x59ac9c1) (.leaf
      (words [0xf02f78bd829c4a4f, 0xcf5237fcdfa3554b, 0x92522948490d8409, 0xb6aa19245f097b25,
      0xb99ecf9b3d6b8]))) (.leaf 0x1a23521546b))) (.fork (.fork (.fork (.leaf 0x701dc05)
      (.leaf 0x7ba1c183824d73)) (.fork (.leaf 0x14e54855171)
      (.leaf 0x1ed07b35ebd59e964c579d4f553bd4764c24d6b2f4893d23c40c3))) (.fork (.fork
      (.leaf 0xe9b2f1cbad) (.leaf 0x15d451b130440d092c)) (.leaf 0x1bf3647d8a9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45fd17d) (.leaf 0x437cf73)) (.fork (.leaf 0x1eb93d04ee7)
      (.leaf 0x2e8c8f123580a3))) (.fork (.fork (.leaf 0x131b2ac4a63) (.leaf 0xf5437c40a3))
      (.leaf 0x1bed59255df))) (.fork (.fork (.fork (.leaf 0x1a1103040b7)
      (.leaf 0x7ba9ee05d0903240c0d5e2eb0ba32a7894723c014f)) (.fork (.leaf 0x1a134c3d305) (.leaf
      (words [0xad2a6ca62297893d, 0x4e9635c8bac2c4ca, 0x5c11684348f773d6, 0x54df13764c4921c4,
      0xed17561a94598148, 0x7ba9])))) (.fork (.fork (.leaf 0x31acc4d)
      (.leaf 0x15d62fa4bce2a7c93623c4099)) (.leaf 0x7baded7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3180c5e3170c5a) (.leaf 0x4e9939c4e49169)) (.fork (.leaf 0x14e13d04ea1)
      (.leaf 0xa9f23c4099))) (.fork (.fork (.leaf 0x7a0c947)
      (.leaf 0x59192294864ba2272416104c4085)) (.leaf 0x54554fb))) (.fork (.fork (.fork
      (.leaf 0x432c14f) (.leaf 0xae5ab94ae4ab90)) (.fork (.leaf 0x51752f5) (.leaf 0x3d8c9bf)))
      (.fork (.fork (.leaf 0x575cbdb) (.leaf 0x146a4bd4be923c40a30264085)) (.leaf 0x6a2da7d))))
      (.fork (.fork (.fork (.fork (.leaf 0x579d5e3) (.leaf 0x2b936454f702ff0bac2c449d123ac161))
      (.fork (.leaf 0x6455027) (.leaf 0x3d14e962e8c8f1))) (.fork (.fork (.leaf 0x6304ab3)
      (.leaf 0xfc)) (.leaf 0x69f57b3))) (.fork (.fork (.fork (.leaf 0x35bc935)
      (.leaf 0x1d764e8d317)) (.fork (.leaf 0x2e5d4e7538f) (.leaf 0xd6d))) (.fork (.fork
      (.leaf 0x173f35a4d51) (.leaf 0x51a14544bf92f43aacbe32f60bce2e70a6629888d7))
      (.leaf 0x59d950e4e989d5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a78a9c2a68a98) (.leaf 0x53e14ee5390bd4)) (.fork (.leaf 0x10cb3d7ce87)
      (.leaf 0x343cbde2e8ca9f23c4099))) (.fork (.fork (.leaf 0x647c91d) (.leaf 0x14f853b94e4))
      (.leaf 0x1d71540547f))) (.fork (.fork (.fork (.leaf 0x2b96ae52b92ae42b8e)
      (.leaf 0x10284099024)) (.fork (.leaf 0x6455215) (.leaf 0x131f))) (.fork (.fork
      (.leaf 0x4e0cbc7) (.leaf
      (words [0x9e26fc94a24e8936, 0x4d4b2fb4bd12e9ca, 0x82cd7635b0d6a356, 0xe4bf117240a0ee63,
      0x45c51693034c012f, 0x815c951d146d518d, 0x686174e5d315e857]))) (.leaf 0x2e5d650d92f))))
      (.fork (.fork (.fork (.fork (.leaf 0x5165457) (.leaf 0x2a2697b8f75)) (.fork (.leaf 0x4e550c5)
      (.leaf 0x1ec23d48f443a6cde02eb4ba329cc8f1))) (.fork (.fork (.leaf 0x15df2a7ca73)
      (.leaf 0x5f015ce56e94f448a0f5837c0dda2c80a6228ec12f041c0b7028c085)) (.leaf 0x2b8159a564d)))
      (.fork (.fork (.fork (.leaf 0x1eeb058c0d7)
      (.leaf 0xb95ee4f6a61a9059b10c837e8d7f35b4bdb28ec94b23ac085)) (.fork (.leaf 0x1d7d4e8d317)
      (.leaf 0x35bc0c0))) (.fork (.fork (.leaf 0x4c54d75) (.leaf 0x5758bde2a7c93623c4099))
      (.leaf 0x56f94564bb901e3538915))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b58ed43b48ed0) (.leaf 0x10243550bec24700af)) (.fork (.leaf 0x5f9cf77) (.leaf
      (words [0x3e23c4161050c0a3, 0x8be22c68ab22ab89, 0xa6ce0b37acd762fd, 0xa3ba8ee83b68ed33,
      0x7ba9bf])))) (.fork (.fork (.leaf 0xddb2c2ca3b) (.leaf 0x5f60f673584d0f))
      (.leaf 0x18b7579d5cb))) (.fork (.fork (.fork (.leaf 0x15c702bc09b) (.leaf 0x1ec26fc921a))
      (.fork (.leaf 0x17514c652ed) (.leaf 0x19266478df02c80143))) (.fork (.fork (.leaf 0x62c4bef)
      (.leaf 0x62a95d8545946a4bd52ef2fa4bdf2a788f10304099)) (.leaf 0x2e67707dbfd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18c263018be62f18ba)
      (.leaf 0x2cf964a19144899212437d0354078be82c80b0929249d7)) (.fork (.leaf 0xae050cb)
      (.leaf 0x15dc51d0d6d2fdc93323c48d703540c3))) (.fork (.fork (.leaf 0x7a5caad)
      (.leaf 0x15c451712f44090d54)) (.leaf 0x1ecd5f05759))) (.fork (.fork (.fork (.leaf 0x4c6c94b)
      (.leaf 0x48a520f37708f0)) (.fork (.leaf 0x1759522d457) (.leaf 0x93d))) (.fork (.fork
      (.leaf 0x1a7d3774d61) (.leaf 0x1a9f5f615ce545d46c4be117840a0eab2ff0bfa2fa0be62f64a7624708f1))
      (.leaf 0x6a1191c5ed12143d10b09))))))

/-- A part of `db7_23`. -/
def db7_23_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93b) (.leaf 0x18e263618ce6310d59))
      (.fork (.leaf 0x2cef37fcde1) (.leaf 0x577d2143b4cddc35bc9360508087))) (.fork (.fork
      (.leaf 0x5dec915) (.leaf
      (words [0xce2f2cba229c49d1, 0x501d3dc0f3e378cb, 0x3cd4df4ea138248a, 0x459f564954595105,
      0xb3f2cf66aa191]))) (.leaf 0x1ab3545d46d))) (.fork (.fork (.fork (.leaf 0x7af5eb7)
      (.leaf 0x247891c)) (.fork (.leaf 0x16514865179) (.leaf 0x5d38aa323c40d5))) (.fork (.fork
      (.leaf 0x2f3cbc5) (.leaf 0x17b657192f640c8be62f90b09292491c)) (.leaf 0x1ec764958c1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4c65313) (.leaf 0x51b14625160a69)) (.fork (.leaf 0x2b8d3da4f45)
      (.leaf 0x14522fe4be82f98bdb2f14a3524608f1))) (.fork (.fork (.leaf 0x146f2a7ca67)
      (.leaf 0x167859916483ab0e983a58df029d8a73235c1430264085)) (.leaf 0x1d63596d5e3))) (.fork
      (.fork (.fork (.leaf 0x1be904c40c3) (.leaf 0xdfa343cbdb2e70a6c29988f0)) (.fork
      (.leaf 0x1aa94e7d2fd) (.leaf 0x15d63b48dfa2e70a35))) (.fork (.fork (.leaf 0xf713824d0f)
      (.leaf 0x15c857195c256ec8f1)) (.leaf 0xb97ecff))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3774dd7) (.leaf 0x7bb9ee47b68ab2)) (.fork (.leaf 0x16513d24ea9) (.leaf 0x2a7c8f1)))
      (.fork (.fork (.leaf 0xb3fc9d7) (.leaf 0xb99ded776090de37c4aad2a6c9d7))
      (.leaf 0x17c759755b9))) (.fork (.fork (.fork (.leaf 0x13930534087) (.leaf 0x652c163)) (.fork
      (.leaf 0x57b531b) (.leaf 0x59a15004e609bf))) (.fork (.fork (.leaf 0x5cfcbe3)
      (.leaf 0x692c0b9)) (.leaf 0x758dbfb)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574f)
      (.leaf 0xb99ee5db3d6b8aae1d0d0)) (.fork (.leaf 0x6a35033) (.leaf 0xbfd2f388f1235c0b7)))
      (.fork (.fork (.leaf 0x6a5cb21) (.leaf 0x57395c456e91783aa0a76)) (.leaf 0x1bff5f05747)))
      (.fork (.fork (.fork (.leaf 0x407c919)
      (.leaf 0xae32b7e4e0921b3d2cdf02f10bad2c80b112ac8a4927589d227288f12374085)) (.fork
      (.leaf 0x579d479) (.leaf 0x1d6e3b4cd72))) (.fork (.fork (.leaf 0x18a935a4d55)
      (.leaf 0x7541bfc6fe97c45f097c05d697452f8c919)) (.leaf 0x57495c856f917c3ab0a71)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc7) (.leaf 0x2e52b3aab82431c9c2)) (.fork
      (.leaf 0x13793d04e97) (.leaf 0x194a2fb49bf))) (.fork (.fork (.leaf 0x1aa7271c927)
      (.leaf 0x1652575937848a4bde2e88160)) (.leaf 0x2b8754154e3))) (.fork (.fork (.fork
      (.leaf 0x29dc09b) (.leaf 0x6499924648191e)) (.fork (.leaf 0x4895211) (.leaf 0x177b))) (.fork
      (.fork (.leaf 0x51e4bcf) (.leaf 0x146d51a8bd123c40a30264085)) (.leaf 0x1d556a0da1f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x150254014fe53f14fa) (.leaf 0xbf224880ad)) (.fork
      (.leaf 0x59b50cf) (.leaf 0x16603d54df02f28b212988098))) (.fork (.fork (.leaf 0x5cfca9b)
      (.leaf 0x12fe4be92f84ba91724090eab3aa0ea23578bad28d492c24600b7028c099))
      (.leaf 0x2e6759ed661))) (.fork (.fork (.fork (.leaf 0x2e610584143)
      (.leaf 0x7b8117a37f8bdf2f28bad2a7893623ac085)) (.fork (.leaf 0x4e35379) (.leaf 0x2acca34)))
      (.fork (.fork (.leaf 0x53fcdf7) (.leaf 0x7061ab064d98ac62a97e04360ee83b98bee2fb0161))
      (.leaf 0x57814784c4093f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x409d025)
      (.leaf 0x116b)) (.fork (.leaf 0x6a4cf53)
      (.leaf 0x1bf26fa0f583b7ceda3a6cbe92e8ca6328d493623c48dd03040a3))) (.fork (.fork
      (.leaf 0x45a4a63) (.leaf 0x48890c44074f4b3bacdf13584bde275c8dd)) (.leaf 0x1a1f57a55d3)))
      (.fork (.fork (.fork (.leaf 0x174d03340a5) (.leaf 0x2e5e45a4f5237d4b9c28d49bf252c0c1)) (.fork
      (.leaf 0x18af4c352f9) (.leaf 0x4890f5837c0143))) (.fork (.fork (.leaf 0x6a2cbf9)
      (.leaf 0x10cb3d88f5c)) (.leaf 0x2e5b75edd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a666991a626981a5e) (.leaf 0x2e67b976cf9b3d520f436ce0f29388f1)) (.fork
      (.leaf 0x45ed167) (.leaf 0x18b65d4174e57714783544aa5244c8f1235c0d5))) (.fork (.fork
      (.leaf 0xb93cb1d) (.leaf
      (words [0xa62a780c10264085, 0xcbf72f88bdb2f44b, 0xa0f7037e8d61343, 0x845c90ca40d10324,
      0x4534c3930c4c1517, 0x3d5c9522146b518d, 0x649574c59455d657, 0x1ec2686194a])))
      (.leaf 0x2e4f5f3d7c5))) (.fork (.fork (.fork (.leaf 0x14dd) (.leaf 0x597538a48a4bdd))
      (.leaf 0x18b151fd463)) (.fork (.fork (.leaf 0x1bfd37c4d6f) (.leaf
      (words [0xf103000b70294099, 0x8a9e2a60a3b25208, 0x7c4d61343cbde2e9, 0x34bf90de3dd8df73,
      0xab059fd3ae4ea132, 0x2e607b41]))) (.leaf 0x3b98edc3b48ba7))))))

/-- A part of `db7_23`. -/
def db7_23_103 : Bank ℕ :=
  .fork db7_23_101 db7_23_102

/-- A part of `db7_23`. -/
def db7_23_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ea) (.leaf 0x7b01d586fc1218))
      (.fork (.leaf 0x2b7b37ecdd7) (.leaf 0x357893623c4161028c099))) (.fork (.fork
      (.leaf 0x174324cc915) (.leaf 0x10df3dd8e0f3584a4f)) (.leaf 0x1a8d53b546d))) (.fork (.fork
      (.fork (.leaf 0x1d687599d647589d60) (.leaf 0x1eeb4370f7725100c3)) (.fork (.leaf 0x570d17f)
      (.leaf 0x174e52254813bacd8135c8d6d2f3c93a23c40d5))) (.fork (.fork (.leaf 0x3cfcba7)
      (.leaf 0x70617e65f8174757714744ea93a84c393084bbcd6c2a7893423c48dd)) (.leaf 0x1d6764a58b9))))
      (.fork (.fork (.fork (.fork (.leaf 0x48a5225) (.leaf 0x57c948a4c88945)) (.fork
      (.leaf 0x1ee53dacee9) (.leaf
      (words [0xa32c40ab2298c8f1, 0xddc3760bfc2f48b, 0xe5137648410353d2, 0x653e14e852254674,
      0x7b0da84599164])))) (.fork (.fork (.leaf 0x4e4ca5d)
      (.leaf 0x1bfa6f99a9264a17c24e28f602988a352374161053412f02dc0a30264085))
      (.leaf 0x1c0559955d9))) (.fork (.fork (.fork (.leaf 0x1a8b04ec0b9)
      (.leaf 0x5f6566253e932337e8a9e270494b23ac14d)) (.fork (.leaf 0x1a7d4df52ff) (.leaf
      (words [0x102ab4a9927480a3, 0xcbf92fb0be22e8cb, 0x7c95f04090edb3b4, 0x86879920630974e5,
      0xeca7b09eb97541a2, 0x1])))) (.fork (.fork (.leaf 0x3a6cd15) (.leaf 0xbe923c4099))
      (.leaf 0xb976b8d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x358cd5f)
      (.leaf 0x5f817d65f30be2)) (.fork (.leaf 0x56f4eab) (.leaf 0x121437c0ba228ec8dd))) (.fork
      (.fork (.leaf 0x2301) (.leaf 0x19343d7014d02dc0a3)) (.leaf 0x173f57755c1))) (.fork (.fork
      (.fork (.leaf 0x13090304085) (.leaf 0x571c09b)) (.fork (.leaf 0x54153a1) (.leaf 0x4099024)))
      (.fork (.fork (.leaf 0x5974bdb) (.leaf 0x7a340d7)) (.leaf 0x2cf36aada8d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x597d65b) (.leaf 0x59893924598f763a68bc72eb08dd)) (.fork
      (.leaf 0x684d031) (.leaf 0x6a79a9c4c10f5e3a68e942fe0bed29748f1))) (.fork (.fork
      (.leaf 0x688caad) (.leaf 0x15c64bd90292fb091c)) (.leaf 0x6acd7e3))) (.fork (.fork (.fork
      (.leaf 0xedf24fc8dd) (.leaf 0xb982cfe488d21b484d0d22c689ca)) (.fork (.leaf 0x4eb5393)
      (.leaf 0x3b70ed337ecd7228d4933))) (.fork (.fork (.leaf 0x17b93784d4b) (.leaf 0x166537d8099))
      (.leaf 0x4c092f84bb91683a60a5d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c4cb11) (.leaf 0x6a59a8c6a0902f2fe892a)) (.fork (.leaf 0x4bece9b)
      (.leaf 0x3b94d61343cbe52f78ba323c4099))) (.fork (.fork (.leaf 0x1a232514929)
      (.leaf 0x1d5859495e857994ef4c58de2378093d)) (.leaf 0x1ed753ed485))) (.fork (.fork (.fork
      (.leaf 0xb95ee55) (.leaf 0x53e14f653d14f2)) (.fork (.leaf 0x6a2d21b) (.leaf 0x1033))) (.fork
      (.fork (.leaf 0x4e9cbcb) (.leaf
      (words [0x3525280b90264085, 0xbe42f44bc52a70a, 0xc3917c45e91722fb, 0x4573d5c951ad4634,
      0x174]))) (.leaf 0x1bf76a3da13)))) (.fork (.fork (.fork (.fork (.leaf 0x51fd47b)
      (.leaf 0x1514542950045bcbd2)) (.fork (.leaf 0x53ed0cb) (.leaf 0x3d60ba323c48d6))) (.fork
      (.fork (.leaf 0x164d2c24a77) (.leaf
      (words [0x4e25208f123740d5, 0xcee83b78bde2ac0a, 0xc90243d54f4b3cf, 0x65eb175457192244,
      0xbf268a1a2464a17b, 0x1ed06ff1]))) (.leaf 0x2cf559c5657))) (.fork (.fork (.fork
      (.leaf 0x49411b) (.leaf 0x2e56b3b1eee53813ad4e913964c8d0d23788ddc2f6cb142ac8a5e252c8f0))
      (.fork (.leaf 0x1ecf4e3d323) (.leaf 0x2c68142))) (.fork (.fork (.leaf 0x4ebce0f)
      (.leaf 0x15d457495cc4070bec292491c0288099)) (.leaf 0x57414684c010303580929))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d60f563d50f52) (.leaf 0xa75)) (.fork (.leaf 0x652cf73) (.leaf
      (words [0x3523c48dd03040a3, 0x8bac2e8ca9c298ca, 0xb4ce9b3530bfc2f8, 0x65d6174e4c68f593,
      0x1a1])))) (.fork (.fork (.leaf 0x3d14b0b)
      (.leaf 0x7b81ed67b51d766869a185451489520547a51e145645c91713bacea22f48a69))
      (.leaf 0x193959a55c9))) (.fork (.fork (.fork (.leaf 0x165b050c099) (.leaf 0x1d8275b8aa4))
      (.fork (.leaf 0x17c14e352ef) (.leaf 0x7b0cde3))) (.fork (.fork (.leaf 0x652cbef)
      (.leaf 0x12f52fa4a3423c4099)) (.leaf 0x2b917605d4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64ed937) (.leaf 0x53a93824860f483aa0bde2e88b10)) (.fork (.leaf 0xb3fd0dd)
      (.leaf 0x1bb26e5174756fcd6e35a8bfa2f98a9c24d893223c48d7))) (.fork (.fork (.leaf 0x25db)
      (.leaf 0x17e259c967059b166a59a166257050c74074be4)) (.leaf 0x2b8d5f657ad))) (.fork (.fork
      (.fork (.leaf 0x4eb49d5) (.leaf 0x48a4dff23c0085)) (.leaf 0x17db5435457)) (.fork (.fork
      (.leaf 0x1aa137ecd63) (.leaf 0x1aa36a7966657394664bf10c63a78df63578bec2e98a67293c91823c40b7))
      (.leaf 0x6a8993a5f48f62))))))

/-- A part of `db7_23`. -/
def db7_23_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27549d3) (.leaf 0x14204e012e)) (.fork
      (.leaf 0x37fcdf5) (.leaf
      (words [0xd124c08f1235c0a3, 0x8d61343cba62a7c9, 0x74dfe37dcd7635c, 0x27609a7c57190cb4,
      0x7b59ec])))) (.fork (.fork (.leaf 0x17dd2724919) (.leaf 0x521c0d7)) (.leaf 0x1c115435477)))
      (.fork (.fork (.fork (.leaf 0x7b95edf) (.leaf 0xd623580d5e)) (.fork (.leaf 0x59f517f)
      (.leaf 0x931))) (.fork (.fork (.leaf 0x13032ff4bc9)
      (.leaf 0x6a099265ef97b24e3138a4e013034be116840bd01d3a60bfa2f98b142988a5f))
      (.leaf 0x2b936525915)))) (.fork (.fork (.fork (.fork (.leaf 0x139a4e613964e51392)
      (.leaf 0x4c893184c38bc7)) (.fork (.leaf 0x2e5f3dc4f55) (.leaf 0x5974f522e8cb2123c48d6)))
      (.fork (.fork (.leaf 0x53fca69) (.leaf 0x165a4e292ea45a0e9b2eb4ba328ec8dd053012f028c099))
      (.leaf 0x1ecf59855f1))) (.fork (.fork (.fork (.leaf 0x1d6f053c0cd)
      (.leaf 0x2e574338dfe3770d7f2a78a3b2454085)) (.fork (.leaf 0x1c0b4e6530d) (.leaf 0xb3dcb10)))
      (.fork (.fork (.leaf 0x1213376cd29) (.leaf 0x6fe8f543828be82f60bce2e8ca9f24e88f10584131))
      (.leaf 0xb97ee5d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x383ce09)
      (.leaf 0xb3dacecb38921d)) (.fork (.leaf 0x5d0ced3) (.leaf
      (words [0x2923c414304c40d4, 0xca6628d093624d09, 0xa6cd582fa4bdc2e8, 0x84e312f54ba8ed23,
      0xbfe68617c259215b, 0x1])))) (.fork (.fork (.leaf 0xb07)
      (.leaf 0x7ba50de436cdf1275c9320584099)) (.leaf 0x17e559f55c1))) (.fork (.fork (.fork
      (.leaf 0x14b5041c091) (.leaf 0x7b840d7)) (.fork (.leaf 0x59bd39d) (.leaf 0x17465d1173e)))
      (.fork (.fork (.leaf 0x5edcbe3) (.leaf 0x13604d58a6729888d7)) (.leaf 0x2b83702dbe9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17d25f417ce5f317ca) (.leaf 0x1923)) (.fork
      (.leaf 0x1ab7436d035) (.leaf 0x57248f1235c0b7))) (.fork (.fork (.leaf 0x1bfd2c84a9f)
      (.leaf 0x2fa0be62e8c91824500a3)) (.leaf 0x1d5d5ef574f))) (.fork (.fork (.fork
      (.leaf 0x120526548eb) (.leaf 0x1229483cb0b23c48dd)) (.fork (.leaf 0x174751c5451)
      (.leaf 0x35cc0d5))) (.fork (.fork (.leaf 0x193737dcd57) (.leaf 0x62c98b0579d5c9))
      (.leaf 0x1a1a62c974a3b68aa5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be3)
      (.leaf 0x2e60b3e2b90437c9d0)) (.fork (.leaf 0x139f3d9ce95) (.leaf 0xbe62f88ba323c4099)))
      (.fork (.fork (.leaf 0x1c0b26fc937)
      (.leaf 0x7af567059b165b5921646521922948490df3d4cdf12e88a4f2718945)) (.leaf 0x2e5154054f9)))
      (.fork (.fork (.fork (.leaf 0x35bc0c3) (.leaf 0x7079c1c7069c18)) (.fork (.leaf 0xb3b521b)
      (.leaf 0x3d8cf41))) (.fork (.fork (.leaf 0x15b92f8cbdf) (.leaf
      (words [0xcf2a78a6924f8913, 0xd6a2fe4be92f40b, 0x5c916840c8d7635b, 0xe4bf12f04ba917c4,
      0x45c51694574c0d2f, 0x3174256e946d5199, 0x6891a1862c18aa5d]))) (.leaf 0x1ec36a3da23))))
      (.fork (.fork (.fork (.fork (.leaf 0x571d5c5) (.leaf
      (words [0xc72f10b202c24091, 0x8e9837c0de63760b, 0xd38f443ab0ea23a6, 0x748a12194598f623,
      0x66059594ea4de137, 0x2cffb3f2cf2b3a1]))) (.fork (.leaf 0x5f1d01f)
      (.leaf 0x5f9cba328d48f105840a3))) (.fork (.fork (.leaf 0x5f04b1b) (.leaf 0x111))
      (.leaf 0x64557b3))) (.fork (.fork (.fork (.leaf 0xab3251c8bf)
      (.leaf 0x3580bac2a88a9e28ec93723c00c1)) (.fork (.leaf 0x2cf54e75381) (.leaf 0x2e55))) (.fork
      (.fork (.leaf 0x5784d75) (.leaf 0x652d4763dd8f713820bde2e8ca9e23c40c10264085))
      (.leaf 0x59814f84e40df0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x434d0d1)
      (.leaf 0xe86)) (.fork (.leaf 0x1c1d3ddced5) (.leaf 0x5ecd3784dd92ef))) (.fork (.fork
      (.leaf 0x4be4a63) (.leaf
      (words [0x3e24b091523a8131, 0x49c626fc94a25209, 0x584bc62978a4f272, 0x3459d0303d4cdf13,
      0x9365f8939c4e2932, 0xb97ee4f75b9]))) (.leaf 0x1aa359a55d3))) (.fork (.fork (.fork
      (.leaf 0x17cf053c0a5) (.leaf 0xb9517d859754ea538122645990ce3d64dfe3578bc42e70a7629c88eb))
      (.fork (.leaf 0x191b4df52f9) (.leaf 0x13823784b13))) (.fork (.fork (.leaf 0x1c0d)
      (.leaf 0x70015df53813824de0a9e24d80c1)) (.leaf 0x2b937bbdebd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6acdab1) (.leaf 0x59d966c53e91683a78bce2eb09bf23ac091)) (.fork (.leaf 0x4e75167)
      (.leaf 0x174f579c8f1))) (.fork (.fork (.leaf 0xd552fb4b9d) (.leaf
      (words [0x4304c40b90264085, 0x491c23a88d6053c1, 0xf2ca62293c94a24a, 0x245a0dfa37c4d0f2,
      0x5cf521946b4bd517, 0x6ff17e059fd]))) (.leaf 0x6a0d915))) (.fork (.fork (.fork
      (.leaf 0x56fc919) (.leaf 0x594d38a48a4bd92e8ca76)) (.leaf 0x193b5405461)) (.fork (.fork
      (.leaf 0x1d553774d75) (.leaf 0x15f32f7c8f1)) (.leaf 0x520947851b8bd3))))))

/-- A part of `db7_23`. -/
def db7_23_106 : Bank ℕ :=
  .fork db7_23_104 db7_23_105

/-- A part of `db7_23`. -/
def db7_23_107 : Bank ℕ :=
  .fork db7_23_103 db7_23_106

/-- A part of `db7_23`. -/
def db7_23_108 : Bank ℕ :=
  .fork db7_23_100 db7_23_107

/-- A part of `db7_23`. -/
def db7_23_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30c0c1) (.leaf 0x17585d397444078be5))
      (.fork (.leaf 0x1d813824d73) (.leaf 0x145451412e83aa8d4e3530be32e74a6224508d7))) (.fork
      (.fork (.leaf 0x164f) (.leaf 0x59253aa48a50db4360bd22e88a71293c9d104bc085))
      (.leaf 0x1a1f520546b))) (.fork (.fork (.fork (.leaf 0x6ff5bfb)
      (.leaf 0x1ee87b85ede6891a22653993e62f18ba5f30f662eb4aac)) (.fork (.leaf 0x51e5173)
      (.leaf 0x1ed157714754c24d7e2a888f1))) (.fork (.fork (.leaf 0x383cba3)
      (.leaf 0x1c0053d54794c3122845a0f593a6cbc72e9ca69)) (.leaf 0x630d8af)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45cd171) (.leaf 0x432cf5f)) (.fork (.leaf 0x1d813dc4edb)
      (.leaf 0x2fa0ba329888f123740a3))) (.fork (.fork (.leaf 0x131b2acca5f)
      (.leaf 0x56e94574ba8d4a2fa00a3)) (.leaf 0x57cd5df))) (.fork (.fork (.fork
      (.leaf 0x1929050c0af) (.leaf 0x1ec275b9d504840f483b98e0b3780d722e9cb10)) (.fork
      (.leaf 0x194f4eb52f9) (.leaf 0x1eea7b455d754394e052211683838bc42e70aae))) (.fork (.fork
      (.leaf 0x1edd) (.leaf 0x10df2fa4bde2f70bd80584099)) (.leaf 0x2e5f7bbdecd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ff4bf9) (.leaf 0x4ea139e4e511672f10a5c)) (.fork
      (.leaf 0x14853b94e9f) (.leaf 0xba323c4099))) (.fork (.fork (.leaf 0x758c93b)
      (.leaf 0xb3f9eee7b0d675592d5ef48a521c4344ab2)) (.leaf 0x5415501))) (.fork (.fork (.fork
      (.leaf 0x3d8c14f) (.leaf 0x7bb9eec7ba9ee8)) (.fork (.leaf 0xb99d227) (.leaf 0x2e545f650ce)))
      (.fork (.fork (.leaf 0x15d32ff4bdd) (.leaf 0x59f8bde2f60a730584099)) (.leaf 0x1eef6acda2b))))
      (.fork (.fork (.fork (.fork (.leaf 0x57755d7)
      (.leaf 0x2b835ed966059593914e1d3784ddd16637c0de62f1cbad297ca4923c0087)) (.fork
      (.leaf 0x62f5025) (.leaf 0x138c4df0f523a6cbca2eb4a63))) (.fork (.fork (.leaf 0x62c4aa5)
      (.leaf 0x1cfd)) (.leaf 0x6885751))) (.fork (.fork (.fork (.leaf 0x353c919)
      (.leaf 0xee635c8aae2a7c93a)) (.fork (.leaf 0x2e514e65391) (.leaf 0x1d877595224))) (.fork
      (.fork (.leaf 0x3554d4b) (.leaf
      (words [0x6224b08d70584099, 0x8bd82eb4ba329d8a, 0x578bfc2fe8be32f7, 0x44bd102e3aace9a3,
      0xab0574d5ce51a145, 0x1]))) (.leaf 0x59e95124ea90da38289d1)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29a4a67) (.leaf 0x4e313824de0bc6)) (.fork (.leaf 0x3d34e87)
      (.leaf 0x579d31235c8aa42a7ca7724f8937))) (.fork (.fork (.leaf 0x633c91d)
      (.leaf 0x15c64bd9026355891f)) (.leaf 0x1d6353d5479))) (.fork (.fork (.fork (.leaf 0xae2eb87)
      (.leaf 0x3d28f48)) (.fork (.leaf 0x18b5) (.leaf 0x2b81))) (.fork (.fork (.leaf 0x4c6cbcb)
      (.leaf 0x2f44a3423c40a30264085)) (.leaf 0x2cf9652d91f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ebd3ad) (.leaf 0x1a226860bfb)) (.fork (.leaf 0x1311)
      (.leaf 0x121b3a84dea2e8ca3523c48d6))) (.fork (.fork (.leaf 0x5734a77)
      (.leaf 0x122837c0ba228ec12f)) (.leaf 0x5975649))) (.fork (.fork (.fork (.leaf 0x1ed505340d5)
      (.leaf 0x175956f948b4c8d01e3538915)) (.fork (.leaf 0x1d5f4e0d319) (.leaf 0x383cb9c))) (.fork
      (.fork (.leaf 0x4bf4d63) (.leaf 0x5d3974457190294078be325248f1))
      (.leaf 0x56f94564bb901e3538913))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a8cea1)
      (.leaf 0x116e3a78bce2998091)) (.fork (.leaf 0x5f3cf5f)
      (.leaf 0x4be0f593b4ce9b2fa4bc42e8cab229888f1237413103040a3))) (.fork (.fork
      (.leaf 0xd732a8ca35) (.leaf 0x1ee043790db3b68df135b49d705840c1)) (.leaf 0x18b7579d5c9)))
      (.fork (.fork (.fork (.leaf 0x15b90294099) (.leaf 0x1aac65117dc)) (.fork
      (.leaf 0x17454c352ef) (.leaf 0x62c0aa7))) (.fork (.fork (.leaf 0x2fdcbed)
      (.leaf 0xbde2f68bd829d8099)) (.leaf 0x2cfd707dbf5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18ae62b18aa62a18a6) (.leaf 0x19145ed92264848d623538be82c80b09292492c050c0a2)) (.fork
      (.leaf 0x7ba50d9) (.leaf 0x68597d851d146b2fdcbcf24cc8f1235c0d5))) (.fork (.fork
      (.leaf 0x1d632c6caa3) (.leaf
      (words [0xf1235c0a30264085, 0xcdf02c78a6224488, 0xc0d0244078f453a6, 0x259695cf56f938a4,
      0x64a17c]))) (.leaf 0x1d835f9d751))) (.fork (.fork (.fork (.leaf 0x4c5c93f)
      (.leaf 0x7b3d648575939c4e2937c4dd9229483cde32978a3523c0099)) (.fork (.leaf 0x175151fd457)
      (.leaf 0x14d))) (.fork (.fork (.leaf 0x1a233604d5f)
      (.leaf 0x3b50eab3578bde2eb0ba324d88f10304099)) (.leaf 0x69d990e5e99206))))))

/-- A part of `db7_23`. -/
def db7_23_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc933) (.leaf 0x7ba1d8070610d8))
      (.fork (.leaf 0x2ce537d4de1) (.leaf 0x1a966a49a904368e0e3454bdf2e88a9e293c94a24d8161)))
      (.fork (.fork (.leaf 0x175b251c919) (.leaf 0x2b8d48a50ce4074f45)) (.leaf 0x1ab15445467)))
      (.fork (.fork (.fork (.leaf 0x761dd81) (.leaf 0x1d506fa10c93d88f5c3b6c94b053c0c1)) (.fork
      (.leaf 0x57bd17b) (.leaf 0x2f388f1))) (.fork (.fork (.leaf 0x45ccbd3)
      (.leaf 0x15c64bd90293d10ba224700a3)) (.leaf 0x1ebd646d8c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c3530b) (.leaf 0x12fe4bd12ea3a50a5f)) (.fork (.leaf 0x2b7b3d8cf41)
      (.leaf 0x7b45d63598165c522147651d130e3d4cf443a84dea2f14bad2e8ca9828d48f1))) (.fork (.fork
      (.leaf 0x5144a67) (.leaf 0x7b29eb67591bfa6f995e84c6116f3d60df02f38a6924ec143))
      (.leaf 0x57b55e3))) (.fork (.fork (.fork (.leaf 0x1bb303f40c3)
      (.leaf 0x167e54393aa45f10ce37e8bdb2e70a5e27509d223ac14f026008e)) (.fork (.leaf 0x1a974e45303)
      (.leaf 0x2f2cb9c))) (.fork (.fork (.leaf 0xf5537c4d15) (.leaf 0x1ab75f8091d23c48d7))
      (.leaf 0xb936ce5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3608d8035f8d7c)
      (.leaf 0x7609d7875b8aa4)) (.fork (.leaf 0x16473cfcea9) (.leaf 0x101e2a7c91823c40a3))) (.fork
      (.fork (.leaf 0xb3b49cb) (.leaf 0x1eea7ba167c59d93ac4364d812e88161)) (.leaf 0x17b3592d5c1)))
      (.fork (.fork (.fork (.leaf 0x138b050c085) (.leaf 0x641411d)) (.fork (.leaf 0x575d309)
      (.leaf 0x6aa10ce37f89d427489be))) (.fork (.fork (.leaf 0x59fcbdf) (.leaf 0x1d107418d77))
      (.leaf 0x2e5f6acda97)))) (.fork (.fork (.fork (.fork (.leaf 0x17465d117425d0173e)
      (.leaf 0x2e67b976cfeae2ab875ed96765989660595939d4e1d3824340de627208f0)) (.fork
      (.leaf 0x6a15033) (.leaf 0x57448f1235c0b7))) (.fork (.fork (.leaf 0x6a3cb15)
      (.leaf 0x53cd45645bcf4424cc8d7030c0a3)) (.leaf 0x1bf55ef5747))) (.fork (.fork (.fork
      (.leaf 0xf6b272c8dd) (.leaf 0x1ee12a7c94a)) (.fork (.leaf 0x575d475)
      (.leaf 0x75b8ed335c893d))) (.fork (.fork (.leaf 0x17e7383cd4d)
      (.leaf 0xd542f78ba328ec93623c4161028c099)) (.leaf 0x51a946051591723a88a69)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4) (.leaf 0x2e50b3a2b8043149c0)) (.fork
      (.leaf 0x13213ba4e9b) (.leaf 0x15cf40c0d6023c4099))) (.fork (.fork (.leaf 0x6a4c927)
      (.leaf 0xae3137848a4bde2e88163)) (.leaf 0x2b8354054e3))) (.fork (.fork (.fork
      (.leaf 0x252c0d7) (.leaf 0x5f997e45f897e0)) (.fork (.leaf 0x7b45229) (.leaf 0x2b82))) (.fork
      (.fork (.leaf 0x51bcbcf) (.leaf 0x57395ba4be92f84090ea82fb0bad29cca4f23c4099))
      (.leaf 0x6895a1b)))) (.fork (.fork (.fork (.fork (.leaf 0x53d54f3) (.leaf 0x3a68bca2988085))
      (.fork (.leaf 0x15eb) (.leaf 0x489122248692113d2cdec2e8c8f1))) (.fork (.fork
      (.leaf 0x59d4a77) (.leaf
      (words [0x34252894623740c1, 0x4bcf2e70b1e29a4a, 0x838d7f35d8d6c2fa, 0x240c8ee83b68e9b3,
      0x3924e4538a4c2117, 0x695d856e94e05229, 0x6fe9a96598966059, 0x547ba9ee87b31eca, 0x2e])))
      (.leaf 0x2e6759fd65d))) (.fork (.fork (.fork (.leaf 0x2e4d0534143) (.leaf 0x2e88a6725108eb))
      (.fork (.leaf 0x2a2d4eb5371) (.leaf 0x251c936))) (.fork (.fork (.leaf 0x53d4ded)
      (.leaf 0x145651514504bc12ee4ba0eaa3544be329888d7)) (.leaf 0x15e8520131835e093b))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3ddcf73) (.leaf 0xb17)) (.fork (.leaf 0x6a1cf4b)
      (.leaf 0x6fc930e3d4cf483ba4be92e8ca6328d493623c48dd))) (.fork (.fork (.leaf 0x2c54a4f)
      (.leaf 0x6ad90df40a101d3dd8e0f)) (.leaf 0x1a1557755d3))) (.fork (.fork (.fork
      (.leaf 0x2e40a5) (.leaf
      (words [0xbf252c16103040a3, 0xaad2974a4f27409, 0xfe4bec2f88bc42e7, 0x437f8d4e3530bfc2,
      0x243d64f523ba8ee, 0x5516643650ce4321, 0x51a13984c3122648, 0xb6aa1a1a6861648, 0x2e4c7541c])))
      (.fork (.leaf 0x17e74eb52ef) (.leaf 0x7b40b212a94a9b))) (.fork (.fork (.leaf 0x1a613144bf7)
      (.leaf 0x57813823a68df035fcbda2f60bc52e9cab22a7c8f1)) (.leaf 0x2e5175c5d69)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6885a1b) (.leaf
      (words [0x3223c48d703340c1, 0x8a71271c93e24d09, 0xf6cb1e2c6caa52a7, 0x83a88e0f37c4bef2,
      0xc540a101e3dc0ea, 0xbd45c45e10db4339, 0x64717cf56e950b53, 0x6e6aa1aa364d9925,
      0xb99ee5ab3a5d]))) (.fork (.leaf 0x433d0c5) (.leaf 0x17472f908f1235c0d5))) (.fork (.fork
      (.leaf 0xb3b4b11) (.leaf 0x62b55d857595c9)) (.leaf 0x2cf55f757bb))) (.fork (.fork (.fork
      (.leaf 0x51e493d) (.leaf 0x122923c0099)) (.leaf 0x18b751fd461)) (.fork (.fork
      (.leaf 0x1bf13784d69) (.leaf 0x7b69ab06a79a9c68917d83bacbfd2fe0ab2)) (.leaf 0xaae2a90a9a))))))

/-- A part of `db7_23`. -/
def db7_23_111 : Bank ℕ :=
  .fork db7_23_109 db7_23_110

/-- A part of `db7_23`. -/
def db7_23_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x588160) (.leaf 0x1a246869a1040b8bfd))
      (.fork (.leaf 0x1eed383cd81) (.leaf 0xb3d967b4eb90de3dc4f5523c48d7))) (.fork (.fork
      (.leaf 0x24a4915) (.leaf
      (words [0x4f275c8d7028c085, 0xea82f44ba22c4ca, 0x87121243450243dd, 0x954454ef51612294,
      0x9145f817cc5ec964, 0xa1a9e65399366471, 0xb3bace9ae0dab06a]))) (.leaf 0x1a8753bd46b))) (.fork
      (.fork (.fork (.leaf 0x7545d4f) (.leaf 0x1eee70790d93ddcee83b98e0b35c893d)) (.fork
      (.leaf 0x545d173) (.leaf 0x5770bce24d08f1))) (.fork (.fork (.leaf 0x312cbad)
      (.leaf 0x1a2857995dc51f94744c0d3004bf92fc40c8d7635b0bf924f8931)) (.leaf 0x1d5f64958b7))))
      (.fork (.fork (.fork (.fork (.leaf 0x48a12264891222) (.leaf 0x15d651b8935)) (.fork
      (.leaf 0x1ed73d8ceeb) (.leaf 0x2f64bc72e8c8f123580c1))) (.fork (.fork (.leaf 0x138b2c6ca5d)
      (.leaf 0x4d813563a64a5f)) (.leaf 0x1c01597d5dd))) (.fork (.fork (.fork (.leaf 0x1a7d04c40b7)
      (.leaf 0x6aa4bf6058414d)) (.fork (.leaf 0x1a2b4c6d303) (.leaf 0x1ec23b98edc2eb4b10))) (.fork
      (.fork (.leaf 0x2cfb)
      (.leaf 0x5f217c25f01747598165a57715d656f15ba56e14e04e093782a789360304099))
      (.leaf 0xb94eb7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3564d55)
      (.leaf 0x59f967459a91792f78a76)) (.fork (.leaf 0x150f3ddce9f) (.leaf 0xbe32e8ca9f23c48d6)))
      (.fork (.fork (.leaf 0x1eeb275c94b) (.leaf 0x18c2630173f40a0bed)) (.leaf 0x174557755bf)))
      (.fork (.fork (.fork (.leaf 0x12f702bc087) (.leaf 0x517c091)) (.fork (.leaf 0x53a5381)
      (.leaf 0xb96d224))) (.fork (.fork (.leaf 0x57c4bdf) (.leaf 0x589c099)) (.leaf 0x6a4da89))))
      (.fork (.fork (.fork (.fork (.leaf 0x595d651) (.leaf 0x59893924598f763a5cbc72e8c8dd)) (.fork
      (.leaf 0x193f433d025) (.leaf 0x5f849d124508f1))) (.fork (.fork (.leaf 0x6864aa5)
      (.leaf 0x8f1235c0c102dc0a30264085)) (.leaf 0x6a557c5))) (.fork (.fork (.fork
      (.leaf 0xed324dc8dd) (.leaf 0x165253ed3824889167383cbcb2c44a6628ec085)) (.fork
      (.leaf 0x4e75399) (.leaf 0x7bb9ee47545c19702d6524e71376436d0c53d98edc3b4cba62c40a3526fc933)))
      (.fork (.fork (.leaf 0x17ad375cd51) (.leaf 0x1936573950151590c54094ea23578bfc2fe0bc5293c8f1))
      (.leaf 0x3580d563530a3b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2accaaf)
      (.leaf 0x64c192664710272fc8922)) (.fork (.leaf 0x3aace97) (.leaf 0x2f78ba324608f12374099)))
      (.fork (.fork (.leaf 0x1a1b24ec927) (.leaf 0x1a8d53a146b)) (.leaf 0x1ec553bd489))) (.fork
      (.fork (.fork (.leaf 0xb3fecf9) (.leaf 0x520147e51e9478)) (.fork (.leaf 0x69f5213)
      (.leaf 0xa49))) (.fork (.fork (.leaf 0x4e94bcb)
      (.leaf 0x5d115ba51ad4634be92f845c8ea82f90bd92f44a9c28d40b90264085)) (.leaf 0x1bed6a15a13))))
      (.fork (.fork (.fork (.fork (.leaf 0x51d5471) (.leaf 0x2e54b3b10d3)) (.fork (.leaf 0x147d)
      (.leaf 0x48a12244888f5837c0143))) (.fork (.fork (.leaf 0x58c4a71)
      (.leaf 0x12f041c0df03540c102dc0a30264085)) (.leaf 0x2ce959a5657))) (.fork (.fork (.fork
      (.leaf 0x49c109) (.leaf 0xb95dec34868dfa35fcbdb29988f0)) (.fork (.leaf 0x1ecf4e4531b)
      (.leaf 0x4598a63))) (.fork (.fork (.leaf 0x4e84e01) (.leaf
      (words [0x4924701630534087, 0xbe32f68bd82e8ca, 0xde12fa459d01d2fb, 0x262e95c651594504,
      0xb966a4192664718c, 0x82e54b942cfeb3da, 0xb9]))) (.leaf 0x57414684c010303580927))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3d14f3f) (.leaf 0x10de3dd8e0e2758161)) (.fork
      (.leaf 0x64a4f53) (.leaf 0x68a148a51e94764c813164c1530235d8bfc2fe4bdc2f1ca6624f48f1))) (.fork
      (.fork (.leaf 0x3b7caa7) (.leaf 0x56e94574ba8be824500a3)) (.leaf 0x192959855c5))) (.fork
      (.fork (.fork (.leaf 0x163b049409b) (.leaf 0xf763d88bac)) (.fork (.leaf 0x17b74e1d2ef)
      (.leaf 0x3ddc9d3))) (.fork (.fork (.leaf 0x647cbed) (.leaf 0x12f52fb4be92f78a3b23c4099))
      (.leaf 0x2b7b75bdd4f)))) (.fork (.fork (.fork (.fork (.leaf 0x64c592f)
      (.leaf 0xae0deee7069c10485121043790c63d7cf3e383cdd92500161)) (.fork (.leaf 0xb3cd0d3)
      (.leaf 0x93323c48d703540c3))) (.fork (.fork (.leaf 0x7b6cab3) (.leaf
      (words [0x61343cbcb2e980c3, 0x4f703d14dfa37c4d, 0x3490ca43210c6407, 0x67b41aa84c792114,
      0x2b9]))) (.leaf 0x5f057af))) (.fork (.fork (.fork (.leaf 0x4e949cb) (.leaf 0xa3b24dc8f0))
      (.leaf 0x17d15405457)) (.fork (.fork (.leaf 0x1a9737bcd63)
      (.leaf 0x1ab05f610d137f8dfb3584d0f2e8c9d724b00b7)) (.leaf 0x6a5992e5f192263d58b1d))))))

/-- A part of `db7_23`. -/
def db7_23_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x272c9c7) (.leaf 0x1d4274e1d2e7490edf))
      (.fork (.leaf 0x2e5f382cdeb)
      (.leaf 0x2e56b951d727541c046ff10c43d74f5837c0d722ac8aa2275c1610534143))) (.fork (.fork
      (.leaf 0x17cf26fc915) (.leaf 0x51440a3)) (.leaf 0x1c115415471))) (.fork (.fork (.fork
      (.leaf 0x7b6ded5) (.leaf 0xbf02fb8bec)) (.fork (.leaf 0x59d517d) (.leaf 0x1229))) (.fork
      (.fork (.leaf 0x12ff2fdcbc5) (.leaf 0x17b65948f483544bde2e88b132a7ca5f))
      (.leaf 0x2b8364ed919)))) (.fork (.fork (.fork (.fork (.leaf 0x13904e3938c4e29388)
      (.leaf 0x1a8c64917bc4870b13)) (.fork (.leaf 0x2e5d3da4f59) (.leaf 0xf532e8c8f123580c1)))
      (.fork (.fork (.leaf 0x14f32c6ca67) (.leaf 0x29888d7050c12f041c0eb03540c102dc0a30264085))
      (.leaf 0x1ebd592d5f1))) (.fork (.fork (.fork (.leaf 0x1d4304940cd) (.leaf 0xbd5)) (.fork
      (.leaf 0x1bf34e0d30b) (.leaf 0x3d64ba6))) (.fork (.fork (.leaf 0x3594d29)
      (.leaf 0x40c901e2f78bd92a7c93123c4099)) (.leaf 0xb97ee55))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3810e023800dfe) (.leaf 0x2cfeb3d2cea4864b16)) (.fork (.leaf 0x167f3ddceab)
      (.leaf
      (words [0x3624d093223c40c1, 0xba32a88a6628d09, 0xb78d582fa4bdc2f2, 0x84c8130c4bf12f53,
      0x68615f256e147])))) (.fork (.fork (.leaf 0x2f3ca67)
      (.leaf 0x54513a84e91172459d0de37d0bd22f10a7727289bf0264085)) (.leaf 0x17e559f55bf))) (.fork
      (.fork (.fork (.leaf 0x146502dc091) (.leaf 0x7594145)) (.fork (.leaf 0x59ad39b)
      (.leaf 0xa9c2a68a98))) (.fork (.fork (.leaf 0x5ebcbe3) (.leaf 0x68b40b9))
      (.leaf 0x7badc1b)))) (.fork (.fork (.fork (.fork (.leaf 0x5ef57b9) (.leaf 0xae)) (.fork
      (.leaf 0x1ab1436502f) (.leaf 0x687d8b262a15c951ad0242fbc8f1))) (.fork (.fork
      (.leaf 0x1bf32c4ca9b) (.leaf 0x12fe4bd12ea3a50a62)) (.leaf 0x1d4f5ebd74b))) (.fork (.fork
      (.fork (.leaf 0x24b48f1) (.leaf 0x12224860f583d108d7)) (.fork (.leaf 0x59e5511)
      (.leaf 0x2cf7))) (.fork (.fork (.leaf 0x192b37acd55) (.leaf
      (words [0x3423c40c10264085, 0x8d582f38a9e293c9, 0x94f773a88e08357, 0xa57395c854494764,
      0x194]))) (.leaf 0x68398a65cf8a9d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f7cbdd) (.leaf 0x2e60b3e2b90436c9d0)) (.fork (.leaf 0x13933d8ce97)
      (.leaf 0x1a9e57015bc56e0d613540bf82fa0be62f7cba328ec92c2450161))) (.fork (.fork
      (.leaf 0x6fcc933) (.leaf 0x59252292e88085)) (.leaf 0x2cfd54554ef))) (.fork (.fork (.fork
      (.leaf 0x315c113) (.leaf 0x6fd9bf46fc9bf0)) (.fork (.leaf 0xb3a521d) (.leaf 0x3d60f49)))
      (.fork (.fork (.leaf 0x15b92fa4bd9) (.leaf 0x4bd4bd123c40a30264085)) (.leaf 0x1ebd6a0da29))))
      (.fork (.fork (.fork (.fork (.leaf 0x56fd5bb) (.leaf 0xf6d)) (.fork (.leaf 0x5edd01d)
      (.leaf 0x17c259755d148a0ba323c40b7))) (.fork (.fork (.leaf 0x5edcb11)
      (.leaf 0x41c0df03540c102dc0a30264085)) (.leaf 0x62c574f))) (.fork (.fork (.fork
      (.leaf 0xa9d24d48bf) (.leaf 0x167659b150254014fa4e9938748691682f60bac2e709c023ac14c)) (.fork
      (.leaf 0x2b954eb537d) (.leaf 0x3d8cba7))) (.fork (.fork (.leaf 0x575cd6b)
      (.leaf 0x3aacbed2f78ba328ec93624608f1028c099)) (.leaf 0x59494ea4e08de2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x43250c7) (.leaf 0x48a4ded)) (.fork (.leaf 0x1c0b3d8ced3)
      (.leaf 0xbe92e8c8f123580a3))) (.fork (.fork (.leaf 0x4ba4a63)
      (.leaf 0xb97d511538116e3dc4a66)) (.leaf 0x1a9559755d1))) (.fork (.fork (.fork
      (.leaf 0x17c105140a3) (.leaf 0x6a29a883794d5e2ff4ba3)) (.fork (.leaf 0x19154de52f5)
      (.leaf 0x2c44aad2a94a9b))) (.fork (.fork (.leaf 0x1be5) (.leaf 0x6fdd5df4e08d6f))
      (.leaf 0x2b837b5debd)))) (.fork (.fork (.fork (.fork (.leaf 0x1aac6aa9aa86a99aa4)
      (.leaf 0x5d0973e51d5457)) (.fork (.leaf 0x139148a5167)
      (.leaf 0x1eda7040eeb383cd7f251493d24cc8f1))) (.fork (.fork (.leaf 0x2f64b9d)
      (.leaf 0x12fe3a68a4f28ec8f1235c0a30264085)) (.leaf 0x68858b1))) (.fork (.fork (.fork
      (.leaf 0x545c9d5) (.leaf 0x594d38a48a4df02f78bca29c0a4f)) (.leaf 0x192553b5463)) (.fork
      (.fork (.leaf 0x1c1b383cd6f) (.leaf 0x5f610ca3d70df73584ba623c4160))
      (.leaf 0x148a520147645d0bcf))))))

/-- A part of `db7_23`. -/
def db7_23_114 : Bank ℕ :=
  .fork db7_23_112 db7_23_113

/-- A part of `db7_23`. -/
def db7_23_115 : Bank ℕ :=
  .fork db7_23_111 db7_23_114

/-- A part of `db7_23`. -/
def db7_23_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0x62e98b06298bf1)) (.fork
      (.leaf 0x1ecd37b4d7f) (.leaf 0x3578a3b24d88f105840b9028c099))) (.fork (.fork
      (.leaf 0x59d49cb) (.leaf 0x2cf9ae56b83592550e4eb1229436cbd12e889d704bc085))
      (.leaf 0x1a23521546d))) (.fork (.fork (.fork (.leaf 0x7045c0f) (.leaf 0x12113d10dd828d48f1))
      (.fork (.leaf 0x14f948a5171)
      (.leaf 0x1eee6a49a1a48a50c8431ce0f3540bfa2fd8bdb2ac893d24cc8f1))) (.fork (.fork
      (.leaf 0xeab2f7cbad) (.leaf
      (words [0xed2ac8a73252814f, 0x547f518d45740a0b, 0x9ed5f257a15e0572, 0x68918ac5d3974c5,
      0x1ee]))) (.leaf 0x1c13650d8ad)))) (.fork (.fork (.fork (.fork (.leaf 0x484d20f)
      (.leaf 0x15c051612f03540913)) (.fork (.leaf 0x1ec33d2cee7)
      (.leaf 0x14f54e29224488916737c0dea))) (.fork (.fork (.leaf 0x4d84a5d)
      (.leaf 0x6a197b653cd4df48a122445bcb0a29248ea)) (.leaf 0x1bf7594d5df))) (.fork (.fork (.fork
      (.leaf 0x1a23035c0b7) (.leaf 0x6aa15d63dc0dfa2eb4ab229a49d223ac14d)) (.fork
      (.leaf 0x1a1f4c65303) (.leaf
      (words [0x102ab4a3524e80d5, 0x8bc82f14ba72e8cb, 0xbb91683b98edb3a5, 0x54bf92fc4be12f24,
      0x3924e453824c8130, 0x1bf25d69])))) (.fork (.fork (.leaf 0x9c9cc51)
      (.leaf 0x15e85220be92f64bce24d893423c4099)) (.leaf 0xb3a6b7b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3540d4e3530d4a) (.leaf 0x544150653f11712f38a66)) (.fork (.leaf 0x14f93d64ea1)
      (.leaf 0x70057c25f01747598165f59695df57015bc56e95b8))) (.fork (.fork (.leaf 0x7b2c945)
      (.leaf 0x7ad9c106ff1bf24838f3f383cd6a2e74aa22a789bf24e80c1)) (.leaf 0x5445507))) (.fork
      (.fork (.fork (.leaf 0x4854131) (.leaf 0xb94ae50b93ae4c)) (.fork (.leaf 0x51bd30b)
      (.leaf 0x28ec937))) (.fork (.fork (.leaf 0x5774bdf)
      (.leaf 0x1a2462d975457b15d8572517f40a0d722fbcab029cc93a)) (.leaf 0x6a55a81)))) (.fork (.fork
      (.fork (.fork (.leaf 0x57bd5ed) (.leaf
      (words [0x2e2fd8bc7050c087, 0x930145990df40c90, 0x9f17e65f017b64c7, 0x6a61a906a11a826,
      0x2e67ae4dab]))) (.fork (.leaf 0x6495029) (.leaf 0x15d251992f043790243a78bdc23c48d702dc0a5)))
      (.fork (.fork (.leaf 0x647cb13) (.leaf 0xf4)) (.leaf 0x6a1d7b7))) (.fork (.fork (.fork
      (.leaf 0x383c9d5) (.leaf 0x7bb950e4e70dff37e8ab227008f0)) (.fork (.leaf 0x2e674ebd38d)
      (.leaf 0x7b51c063b70edb3b4ca9928d49bf))) (.fork (.fork (.leaf 0x174f35dcd51)
      (.leaf 0x7b8131e4074e0937e8d7f3584d0f2f78ba629200c3)) (.leaf 0xb602b00a2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b) (.leaf 0x5f097b85eb901d2f88912)) (.fork
      (.leaf 0x10df3dcce87) (.leaf
      (words [0x927589d427448d7, 0x10db4074f402f98b, 0xf9d7be5ed974f484, 0x67551a876a01a1b5,
      0x2b9])))) (.fork (.fork (.leaf 0x193f271c91d) (.leaf 0x45b8e9e2f38a66))
      (.leaf 0x1d7d542d47f))) (.fork (.fork (.fork (.leaf 0x2ceab3a2ce6b392ce2)
      (.leaf 0x121c4869218)) (.fork (.leaf 0x64a5223) (.leaf 0x12e))) (.fork (.fork
      (.leaf 0x4e54bc5) (.leaf
      (words [0xd128d493624d08f1, 0x12ea4090e9b2fa4b, 0x1b546351712fe4bf, 0x857815d257255ba5,
      0x1a1857c95e]))) (.leaf 0x2e656535931)))) (.fork (.fork (.fork (.fork (.leaf 0x518d461)
      (.leaf 0x192e649191a4094bf0)) (.fork (.leaf 0x4e9d0dd) (.leaf 0x3d60f522e8ca3b23c48d6)))
      (.fork (.fork (.leaf 0x15e92a94a77) (.leaf 0x15ce51614564bf917245b90353a88d5e2f3892c))
      (.leaf 0x2b8b59d564b))) (.fork (.fork (.fork (.leaf 0x203105140df)
      (.leaf 0x6ad9a1a68610d1431d035)) (.fork (.leaf 0x1d874ead319) (.leaf 0x37ec14c))) (.fork
      (.fork (.leaf 0x4df4ddd) (.leaf 0x192c57192f640a491c)) (.leaf 0x571945e4bd9026355891d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b7cedb) (.leaf 0xeda35c8aa224e80cd)) (.fork
      (.leaf 0x62ecee5) (.leaf 0x7001be8592130e3d10eea3b98e9b2f28ab22abcaa62a70a6324d88f1))) (.fork
      (.fork (.leaf 0xded2c84a3b) (.leaf 0x1ee043790db3b68df1275c161)) (.leaf 0x18c157c55cb)))
      (.fork (.fork (.fork (.leaf 0x15d90304099) (.leaf 0x50812e)) (.fork (.leaf 0x17574c6d2ef)
      (.leaf 0x4c5130a4598bc7))) (.fork (.fork (.leaf 0x62ecbef)
      (.leaf 0x146a4bd4bed2fa4bde23c4099)) (.leaf 0x7065c0f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x191c64699186459914) (.leaf 0x2e676adda9040c9030383cdf1275c92c)) (.fork
      (.leaf 0xae350d3) (.leaf 0x5d195e756f8be524708f1235c0d5))) (.fork (.fork
      (.leaf 0x1ec12c44aad) (.leaf
      (words [0x102c2494a2450912, 0x8ed33780bfc2fe0b, 0xeb92244074f483cf, 0xf6891a185f117c25,
      0x7b41a8]))) (.leaf 0x1eef5f9d757))) (.fork (.fork (.fork (.leaf 0x137f)
      (.leaf 0x7b0d39248a4d7f28d494b)) (.fork (.leaf 0x17ad537d459) (.leaf 0x0))) (.fork (.fork
      (.leaf 0x1a87378cd5f) (.leaf 0x6a7d7e25f60bec2e988f1)) (.leaf 0x6a299225ee921a3d28b13))))))

/-- A part of `db7_23`. -/
def db7_23_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c945) (.leaf 0x1e8279e1e6e7990d81))
      (.fork (.leaf 0x2cf73824de3) (.leaf 0x93623c4099))) (.fork (.fork (.leaf 0x5ed4919)
      (.leaf 0x59254f448a501d2e88a7104bc085)) (.leaf 0x522d477))) (.fork (.fork (.fork
      (.leaf 0x7b1dec1) (.leaf 0x27009be)) (.fork (.leaf 0x165d489517b) (.leaf 0x175952248f1)))
      (.fork (.fork (.leaf 0x12f12fa4bc7) (.leaf 0x17b648510333d10b092a7ca3b24d80b9))
      (.leaf 0x647d919)))) (.fork (.fork (.fork (.fork (.leaf 0x137c4de93784dd9374)
      (.leaf 0x68598ae5d18a9b)) (.fork (.leaf 0x3d4cf49)
      (.leaf 0x1d646a61a926891a1059712223d60dea3578bfd2e8ca6323c4143))) (.fork (.fork
      (.leaf 0x147b2a8ca67) (.leaf 0x298814d050c12f041c0eb03540c102dc0a30264085))
      (.leaf 0x1d7759bd5e3))) (.fork (.fork (.fork (.leaf 0x1c07053c0c3)
      (.leaf 0x5758ed3299ca6225108eb)) (.fork (.leaf 0x1ab54eb5305) (.leaf 0xf763d88ba7))) (.fork
      (.fork (.leaf 0x40bcd5f) (.leaf 0x166c3aa4bd92a7c93123c4161)) (.leaf 0xb3feceb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37c0dee37b0dea) (.leaf 0x2b94ae2ab80483cb0a)) (.fork
      (.leaf 0x16613d64eab) (.leaf 0x1c006fa16485380eea3b98e9b2f28bc42ac893623c4131))) (.fork
      (.fork (.leaf 0xb97c9d3) (.leaf 0x7ba1ed743790db37c4aad275c161)) (.leaf 0x17c7597d5c1)))
      (.fork (.fork (.fork (.leaf 0x13a7058c085) (.leaf 0x6aa40b9)) (.fork (.leaf 0x5925379)
      (.leaf 0x7bace0b))) (.fork (.fork (.leaf 0x5cfcbe9) (.leaf 0x69040b7)) (.leaf 0x7af5bed))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d65757) (.leaf 0x5f017b6537d455)) (.fork
      (.leaf 0x6a5d033) (.leaf 0x146c51a8bf723c40b7))) (.fork (.fork (.leaf 0x2a8ca99)
      (.leaf 0x23c48d702dc0a30264085)) (.leaf 0x1c0b5f45745))) (.fork (.fork (.fork
      (.leaf 0x434c9cb) (.leaf 0x4e0921b37c0ddc2f10bad2c44ab229248f12374085)) (.fork
      (.leaf 0x596d4f3) (.leaf 0xed3))) (.fork (.fork (.leaf 0x18bb35fcd55)
      (.leaf 0x2f78ba324d88f1028c099)) (.leaf 0x57495c856f917c3ab0a73)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f4cbcf) (.leaf 0x2e5cb3d2b8c433c9cc)) (.fork
      (.leaf 0x13813d24e95)
      (.leaf 0x7af5a10647191462b17e05d410284074f763b94e0e35a4d572fb4be42a8c9bf))) (.fork (.fork
      (.leaf 0x1ab7274c92d) (.leaf 0x164948a521c48610de2e88085)) (.leaf 0x2b9554554e3))) (.fork
      (.fork (.fork (.leaf 0x2c84145) (.leaf 0x6859a146849a10)) (.fork (.leaf 0xaded215)
      (.leaf 0x2e53))) (.fork (.fork (.leaf 0x522cbd3) (.leaf 0x51a8bd123c40a30264085))
      (.leaf 0x1d676a65a1f)))) (.fork (.fork (.fork (.fork (.leaf 0x150c54295085419504)
      (.leaf 0x3ba8ab225280d5)) (.fork (.leaf 0x59ed0db) (.leaf 0x122448450d12e8c8f1))) (.fork
      (.fork (.leaf 0x5d1ca9d) (.leaf 0xa62041c0df03540c102dc0a30264085)) (.leaf 0x59e5663)))
      (.fork (.fork (.fork (.leaf 0x8b9) (.leaf 0x7b0d5d64868dfa2f7c8f0)) (.fork
      (.leaf 0x2b814e6537b) (.leaf 0x6f41bc63b48a9b))) (.fork (.fork (.leaf 0x543ce0f)
      (.leaf 0xa9f24d88f1028c099)) (.leaf 0x15ee521931e35f8947))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x40cd02f) (.leaf 0xd79)) (.fork (.leaf 0x3b9ced3) (.leaf
      (words [0xc72a88a6223c48dd, 0x4e9b3578be92f64b, 0xc4930e4bd52ea3b7, 0x57795be51d94744,
      0x1a1868517e])))) (.fork (.fork (.leaf 0x4874b15) (.leaf 0x3d4cdf1275c0a3))
      (.leaf 0x1a85592d5d3))) (.fork (.fork (.fork (.leaf 0x176703ac0a3)
      (.leaf 0x4368f663d88df5271814d)) (.fork (.leaf 0x18b34c4d2f5)
      (.leaf 0x68a57474c352f845a0a62))) (.fork (.fork (.leaf 0x6a54bf9)
      (.leaf 0x595946a4e292fa4bd10323a68e952fa4bcf2f10b1c29c4a6229388f1)) (.leaf 0x2e5f761dd65))))
      (.fork (.fork (.fork (.fork (.leaf 0x1a8e6a31a8a6a21a86)
      (.leaf 0xb976cf5653994a651193e6469027)) (.fork (.leaf 0x4c55167)
      (.leaf 0x62c574457a55d656f8eac2a708f1))) (.fork (.fork (.leaf 0xb974b21)
      (.leaf 0x2e60b951ab3573d4e851acf443770bd12f2ca5d24648f1235c0a30264085))
      (.leaf 0x2e655f9d7c7))) (.fork (.fork (.fork (.leaf 0x540c9c1) (.leaf
      (words [0x92a68a7629988d7, 0x8bde2f68bd82f38b, 0x32101d3a7ce9937e, 0x348a517143490ca4,
      0x670598565c575d4f, 0xb95dc107005]))) (.leaf 0x18bd521545d)) (.fork (.fork
      (.leaf 0x1c0737ecd6f) (.leaf 0x3aa0d612f78a9824d88f10584099))
      (.leaf 0x13204c5930c45a0bc5))))))

/-- A part of `db7_23`. -/
def db7_23_118 : Bank ℕ :=
  .fork db7_23_116 db7_23_117

/-- A part of `db7_23`. -/
def db7_23_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464913) (.leaf 0x7b31d646ff1224))
      (.fork (.leaf 0x2b8337dcddd) (.leaf 0x5739030343cbe82f7cbac2e8c91c23c40b7))) (.fork (.fork
      (.leaf 0x174724cc919) (.leaf 0x2cfeb3e2cf6b3a567d5948a71)) (.leaf 0x1a9953d546d))) (.fork
      (.fork (.fork (.leaf 0x1d7275c1d6e75b1d6a) (.leaf 0x754094b24ec0c1)) (.fork (.leaf 0x573517f)
      (.leaf 0xbce23c40c0))) (.fork (.fork (.leaf 0x407cbe7)
      (.leaf 0x6a7946c45fd16e459cf6235a8bce2f2ca4e26fc93624b00b90264085)) (.leaf 0x1d7164ed8b7))))
      (.fork (.fork (.fork (.fork (.leaf 0x4bed2f5) (.leaf 0x167254293a243489c7)) (.fork
      (.leaf 0x1eeb3ddceeb) (.leaf 0x2f14bac2e8ca6323c48d6))) (.fork (.fork (.leaf 0x4e74a5d)
      (.leaf 0x7af1eb66f995d8537d308485116f2a780c1)) (.leaf 0x1c1159bd5d7))) (.fork (.fork (.fork
      (.leaf 0x1a9d05340b7) (.leaf 0xe0e37fcdfa)) (.fork (.leaf 0x1a7d4ddd305)
      (.leaf 0x7ba9eda7b29a2b6890edb2fe8bed2eb0a9928d494b))) (.fork (.fork (.leaf 0xed335bcd15)
      (.leaf
      (words [0x9f275091c0584143, 0x8df03530bec2fa0a, 0x9101d3dd8f58383, 0xa64717e05f490284,
      0x6a1d94]))) (.leaf 0xb99eb97))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd69)
      (.leaf 0x652994064d8bee)) (.fork (.leaf 0x15d73b4cea9)
      (.leaf 0x19145eb1214407cbcb2c20a492374131))) (.fork (.fork (.leaf 0x2a2b274c997)
      (.leaf 0xb982e5eadf9ed77af53994e1937848710c537dcdf1)) (.leaf 0x174f57a55bf))) (.fork (.fork
      (.fork (.leaf 0x131b0354087) (.leaf 0x59c409b)) (.fork (.leaf 0x543d3ab)
      (.leaf 0x191a6461916))) (.fork (.fork (.leaf 0x598cbdf) (.leaf 0x58ec09b))
      (.leaf 0x2cff6ad5a8d)))) (.fork (.fork (.fork (.fork (.leaf 0x59a5665)
      (.leaf 0x2b96ae52b8cae292144848b0a)) (.fork (.leaf 0x6865035)
      (.leaf 0x1ab64ea10de3a7cbed2f388f1235c0b7))) (.fork (.fork (.leaf 0x68acab1)
      (.leaf 0xa6223c40c102dc0a30264085)) (.leaf 0x5d6573f))) (.fork (.fork (.fork
      (.leaf 0xeeb251c8dd) (.leaf 0xb3f921b43790d3383cb1a)) (.fork (.leaf 0x4e9d39d)
      (.leaf 0x7065c107039c0b4e490db4314f663758d6e2e98b1029c09bf24d8933))) (.fork (.fork
      (.leaf 0x17c537c4d51) (.leaf 0x3540bde2e8ca3b24d88f1028c099))
      (.leaf 0x4c092f84bb91683a60a5f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c7cb1b) (.leaf 0x6ff1bf26fa0932)) (.fork (.leaf 0x130d3b54e9b)
      (.leaf 0xd612f94be22f78ba323c4099))) (.fork (.fork (.leaf 0x692c929)
      (.leaf 0xae59ed77b29ebd48a521237dcdf1)) (.leaf 0x1ee3542d489))) (.fork (.fork (.fork
      (.leaf 0x2e66b992e62b982e5e) (.leaf 0x593164a5921646)) (.fork (.leaf 0x6fc5219)
      (.leaf 0x1a19))) (.fork (.fork (.leaf 0x14592fa4bd1) (.leaf
      (words [0xd92f389d42748918, 0xcf703a78e082fb4b, 0xea13a64bed2ea40b, 0x59e15ba51713aa4,
      0x64d97e]))) (.leaf 0x1c016a65a13)))) (.fork (.fork (.fork (.fork (.leaf 0x5225485)
      (.leaf 0xae5ab8cae0920f)) (.fork (.leaf 0x544d0db) (.leaf 0xba323c48d6))) (.fork (.fork
      (.leaf 0x165b2c6ca71) (.leaf
      (words [0xd7050c10702dc0a3, 0xbfa2f28a6224b08, 0xba8f443a6cdf02ff, 0xe51a13604d592fe4,
      0x69f15ce56e946]))) (.leaf 0x2cfd59fd655))) (.fork (.fork (.fork (.leaf 0x514131)
      (.leaf 0x1ec37041a986a413ac43710c837fcdfa35fcbdb2e88a6628ec9c1252c8eb)) (.fork
      (.leaf 0x1ee14e95323) (.leaf 0x17b33758d4f))) (.fork (.fork (.leaf 0x51bcd6d)
      (.leaf 0xeaa2fa0be62e8c92c24600a3)) (.leaf 0x15dc51d130c35b0931))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d7cf5d) (.leaf 0x2a6c937)) (.fork (.leaf 0x686cedb)
      (.leaf 0x68a9a165d455e757214585158d5e2fe4bce23c48dd))) (.fork (.fork (.leaf 0x29dca4f)
      (.leaf 0x15bb23c40a3)) (.leaf 0x193f59bd5c5))) (.fork (.fork (.fork (.leaf 0x1663053409b)
      (.leaf 0x4860f483780b10)) (.fork (.leaf 0x17d34e652ef) (.leaf 0x7b5cdf7))) (.fork (.fork
      (.leaf 0x687cbfb) (.leaf 0x1a1e57c15dc51ad30c4c150dc2fb8be9293c94824d08f1))
      (.leaf 0x758dd59)))) (.fork (.fork (.fork (.fork (.leaf 0x653d949) (.leaf 0xb3a5a9e6a71a8d))
      (.fork (.leaf 0xb9550d1) (.leaf 0x68698b262c174f57054563a88d5124f48f1))) (.fork (.fork
      (.leaf 0x2a13) (.leaf 0x68798c25d3974457995c9570517c4078ede2fbcbe32f6caa5))
      (.leaf 0x2b935f957ad))) (.fork (.fork (.fork (.leaf 0x515c919)
      (.leaf 0x59d966c543939c45a09d427008eb053c084)) (.leaf 0x17e7544d459)) (.fork (.fork
      (.leaf 0x1ab3382cd61) (.leaf
      (words [0xf105840d502dc099, 0xcaac2a60a7625188, 0x7ecd693578bde2e8, 0xb4bf90ce40c8f663,
      0xd827011a9c68ad66, 0x1eea7b51]))) (.leaf 0x6ac19485f80f70))))))

/-- A part of `db7_23`. -/
def db7_23_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca35) (.leaf 0xdec3788dd8)) (.fork
      (.leaf 0xe81) (.leaf
      (words [0x1923c414d0264087, 0xcd0f2a7c9d124f89, 0xd54ee83b78eab37d, 0xc5f317b6432cf673,
      0x7609a7])))) (.fork (.fork (.leaf 0x17e3275c919) (.leaf 0x53d4145)) (.leaf 0x5225479)))
      (.fork (.fork (.fork (.leaf 0x7bb5eeb) (.leaf 0xdfa37d8df4)) (.fork (.leaf 0x5eb5211)
      (.leaf 0x1211))) (.fork (.fork (.leaf 0x4c34bc9) (.leaf 0x7b81ede3dacee9))
      (.leaf 0x64ad921)))) (.fork (.fork (.fork (.fork (.leaf 0x13a44e893a04e7939c)
      (.leaf 0x147851b8bd3)) (.fork (.leaf 0x3ddcf63)
      (.leaf 0x6a494e03d64ea137a8bdb2e8ca3523c48d6))) (.fork (.fork (.leaf 0x543ca69)
      (.leaf 0xa62050c12f041c0eb03540c102dc0a30264085)) (.leaf 0x1edb59a55f1))) (.fork (.fork
      (.fork (.leaf 0x1e7903d40d5) (.leaf 0xdfa35fcbdb2ac894a23c00d5)) (.fork (.leaf 0x1c134e8d30d)
      (.leaf 0x3bacd0e))) (.fork (.fork (.leaf 0x122737bcd29)
      (.leaf 0x15d63aacbde2f38a9f24d88f10584099)) (.leaf 0xbda2f40bc6))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a64e95) (.leaf 0x2e60b95ae4c4894b1a)) (.fork (.leaf 0x5eb4f3f) (.leaf
      (words [0x2723c48dd050c0c1, 0x8a6628d094624d89, 0x7d4bf92fa4ba32a8, 0xc3ba0eda3a6ce013,
      0xa9068a5a18598138, 0x29d507079c006a49, 0x7ba9ee87b51ecc7b])))) (.fork (.fork
      (.leaf 0x29c4a35) (.leaf
      (words [0x3a24d09320304085, 0x89d727289bf24f89, 0x5a8bdb2f10b9d29d, 0x1459d0de436ceda3,
      0x3a84c5930e45f117, 0x81ede7601c187011, 0x7b]))) (.leaf 0x18ad57755c9))) (.fork (.fork (.fork
      (.leaf 0x14f50514091) (.leaf 0x59d150c4e909c7)) (.fork (.leaf 0x59f53a7)
      (.leaf 0x68a1a1e6850bf9))) (.fork (.fork (.leaf 0x5f04be3)
      (.leaf 0x13044be8dfa2fa4bd923c4099)) (.leaf 0x2b8d7055be9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17dc5f697d85f597d4) (.leaf 0xb99ee5db3d6b8a)) (.fork (.leaf 0x707d0df)
      (.leaf 0x686cd8023c48d703040b7))) (.fork (.fork (.leaf 0x7044a9b)
      (.leaf 0x1a8659695ba538145651413904e293864bfd0343a78ddc29989292464085))
      (.leaf 0x1d655f25751))) (.fork (.fork (.fork (.leaf 0x272c8f1)
      (.leaf 0x5921229483cf593b4cddc2e708f0)) (.fork (.leaf 0x174551d5457) (.leaf 0xee7))) (.fork
      (.fork (.leaf 0x194f383cd57) (.leaf 0xed43aacdfa3578bde2eb0ba324d88f10304099))
      (.leaf 0x1a2462f17543b90aad)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fc8bf02fb8bec) (.leaf 0x27489c826f88f1)) (.fork (.leaf 0x13ad3dd4e9b)
      (.leaf 0x6aa0eeb37f8bfc2e8ca9f23c4099))) (.fork (.fork (.leaf 0x1c192744931)
      (.leaf 0x5f612294338dfe37c4d61)) (.leaf 0x2e5d54354f5))) (.fork (.fork (.fork
      (.leaf 0x37ec14f) (.leaf 0x75c9d7075b9d6c)) (.fork (.leaf 0xb3fd21d)
      (.leaf 0xb942ce843149c0))) (.fork (.fork (.leaf 0x15c52fb4bd9) (.leaf 0x5754bf929d8099))
      (.leaf 0x1ed16a5da23)))) (.fork (.fork (.fork (.fork (.leaf 0x572d5c9) (.leaf 0x121f)) (.fork
      (.leaf 0x17d9434501d) (.leaf 0x17dd5f309d12724914))) (.fork (.fork (.leaf 0x5f1cb21)
      (.leaf 0x124)) (.leaf 0x64a57c7))) (.fork (.fork (.fork (.leaf 0x270c8bf)
      (.leaf 0x15d63b54dfa2e8ca9e28d48f0)) (.fork (.leaf 0x2cf54e75385) (.leaf 0xb3b10d3))) (.fork
      (.fork (.leaf 0x598cdf7) (.leaf 0x194b3dc4ed33540ba32a78a3b2528936))
      (.leaf 0x59a95024e690ca37e89bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x43750db)
      (.leaf 0x102b)) (.fork (.leaf 0x1d553d14edd) (.leaf 0x10242ff4be82e8c92c24600a3))) (.fork
      (.fork (.leaf 0x4c0ca63) (.leaf 0x1ed14328f5437c4a5d03540a3)) (.leaf 0x1ab359ed5d1))) (.fork
      (.fork (.fork (.leaf 0x2dc0ad) (.leaf 0x51d546d51a93a745c8ed42fa4a9b)) (.fork
      (.leaf 0x19314e3d2f9) (.leaf 0x1d5868519245d6921c3ba8ee42fd8be92c4caad050c0d5))) (.fork
      (.fork (.leaf 0x1d61) (.leaf
      (words [0x3e24d893423c40c3, 0x4be92f3ca9b28d49, 0xbe92f440c90282fb, 0x6577d5dc51a93024,
      0x63015e]))) (.leaf 0x2ced7b95ec3)))) (.fork (.fork (.fork (.fork (.leaf 0x6fa5be7)
      (.leaf 0xcb)) (.fork (.leaf 0x4eb5169) (.leaf 0x5d394753604d7535c8d69358493a23c40c0))) (.fork
      (.fork (.leaf 0xd612ff4ba3) (.leaf 0x2f94ba324600a3)) (.leaf 0x6a4d92b))) (.fork (.fork
      (.fork (.leaf 0x5774935) (.leaf 0x164929cca62)) (.leaf 0x194b545d463)) (.fork (.fork
      (.leaf 0x1d6337acd73) (.leaf 0x1ee064d97d93aa0bad2e8c93623c4161028c099))
      (.leaf 0x15ec57895d845e0bdb))))))

/-- A part of `db7_23`. -/
def db7_23_121 : Bank ℕ :=
  .fork db7_23_119 db7_23_120

/-- A part of `db7_23`. -/
def db7_23_122 : Bank ℕ :=
  .fork db7_23_118 db7_23_121

/-- A part of `db7_23`. -/
def db7_23_123 : Bank ℕ :=
  .fork db7_23_115 db7_23_122

/-- A part of `db7_23`. -/
def db7_23_124 : Bank ℕ :=
  .fork db7_23_108 db7_23_123

/-- A part of `db7_23`. -/
def db7_23_125 : Bank ℕ :=
  .fork db7_23_93 db7_23_124

/-- A part of `db7_23`. -/
def db7_23_126 : Bank ℕ :=
  .fork db7_23_62 db7_23_125

/-- The clauses of the refutation of the board 7_23. -/
def db7_23 : Bank ℕ :=
  db7_23_126

end RACatalog.S4N0.RA2963
