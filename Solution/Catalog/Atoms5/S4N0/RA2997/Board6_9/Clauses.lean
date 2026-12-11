/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_9 of $2997_{3013}$

The board of the chart 9 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_9.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_9. -/
def board6_9 : Board :=
  ⟨30,
    (words [0x2842108410842101, 0x443088630886110c, 0xad6110820a082218, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x32106306d6b5ad0f, 0x631bdef7bdef2108,
        0x26b5ad6b43de318c, 0xbde4211ef7908318, 0x5ad0318c637bdef7, 0xf7bde418c131ad6b,
        0x6f7bdef7908423de, 0x6098c8b5ad6b40c, 0x108f7bdef7bc6319, 0x22d6b5ad031bdef2,
        0xf78c6318c6304c64, 0x6b43de4211ef7bde, 0xdef782642106b5ad, 0x3def18c6318c6318,
        0x18def23def7bc242, 0xfffffffffff98c1f, 0x8f7bdef1bfffffff, 0xfffffe609bc637bc,
        0xbc4fffffffffffff, 0x84c6f18def23def7, 0xffffffffffffffff, 0x6f791ef7bdef0bff,
        0xfffffff3183fffcc, 0xbdef7bc6ffffffff, 0xfcc137fff31bde47, 0xf13fffffffffffff,
        0xfffcc6f791ef7bde, 0xffffffffffff098d, 0xbc8f7bdef7bc2fff, 0xfcc6307fffffff37,
        0xf7bdef1bffffffff, 0x6fffffffcdef23de, 0xc6ffffffffff3182, 0xfff37bc8f7bdef7b,
        0xffffffcc131bffff, 0xf23def7bdef13fff, 0xf098c6fffffffcde, 0xdef7bc2fffffffff,
        0xffffffff3791ef1b, 0x1bfffffe6307ffff, 0xffcde47bc6f7bdef, 0xff9826ffffffffff,
        0x1ef1bdef7bc4ffff, 0xbffffffffffff379, 0x7bdef0bfffffe131, 0xffffffffc8f78c6f,
        0x6ffcc60fffffffff, 0xfff23de31bdef7bc, 0x4dffffffffffffff, 0x78c6f7bdef13ff30,
        0xfffffffffffffc8f, 0xef7bc2ffc2637fff, 0xfffffff478c637bd, 0xc1fffffffffffff,
        0xfd1e318def7bdef1, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1d8000000000, 0x0, 0xc000000000000000, 0x38, 0x0, 0xf0200000, 0x0, 0x1c0084000000000,
        0x0, 0x3000000000000000, 0x38000, 0x0, 0x30000380000])⟩

/-- A part of `db6_9`. -/
def db6_9_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084)
      (.leaf 0x1e5f58ad61c58490124020f263b34d6a3238c8430fcc2a2c4c9e522d0107))
      (.leaf 0x20bf66f59ab)) (.fork (.fork (.leaf 0x19a12e54b67) (.leaf
      (words [0xd51f287c51d4c0c3, 0x490020648071f847, 0xd0ca7429c094424c, 0x737b0c7f31f0b4f2,
      0xf1c3c58f143b34df, 0xe976e5d096395878, 0x1f8b66e19a661]))) (.leaf 0x15e5321c7c3041c0cd)))
      (.fork (.fork (.fork (.leaf 0x44e47d7)
      (.leaf 0x19a04010de035e0c913224c843208c7c311cb4429807e01f307c3030c085))
      (.leaf 0x3f2cec53a7caf5)) (.fork (.leaf 0x17114014ffd) (.leaf 0xc7c31e8c7823dc7cf1f200c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x4ded379) (.leaf
      (words [0xc01ef877b041c0cb, 0x48281f847d41f247, 0x1c4b432bc890122c, 0xd37e8db03234c7f3,
      0x4e3ff8f2e3b44ec, 0x198845da97195909, 0x62]))) (.leaf 0xc7e2d488fa1f380c1)) (.fork (.fork
      (.leaf 0xffb3b4ce95) (.leaf 0x66656123c98f233b90ee13b4cd743590d6031d0c4922bc7cd04200c3))
      (.leaf 0x66a19a25cfcc9329a87d7))) (.fork (.fork (.fork (.leaf 0xb9d29c49bd) (.leaf
      (words [0x581f587c204200c1, 0xcc8d3224c7c31ccb, 0xd097195875006379, 0xa66999a566658875,
      0x19a]))) (.leaf 0x10123b94c352d8c7e1)) (.fork (.leaf 0x15e5498524d)
      (.leaf 0x15ed3fc4eda3b30eca3a5cde63244c7931c4106))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3120c46) (.leaf
      (words [0xcb1f087be041c0c1, 0x90023b48281f847, 0xd0b9f2d60b1b2c2, 0x43580c8d3224c7d3,
      0xede3a84df435b8d6, 0x62691393cbc]))) (.leaf 0x666186c5d016143780a5f)) (.fork (.fork
      (.leaf 0x61c4c89) (.leaf 0x17483240c282d807c2)) (.leaf 0x10083fc0c86320ca601f0c0cd))) (.fork
      (.fork (.fork (.leaf 0xedb23fc8af) (.leaf 0x187f58a51403ff0ff23b14d783240b9e2d909f21f887e0))
      (.leaf 0x3cd8f2c35d8d6c357cb0827708b0)) (.fork (.leaf 0x150345fd11b)
      (.leaf 0x404900f3b94c3d)))) (.fork (.fork (.fork (.fork (.leaf 0x44ac0c3)
      (.leaf 0xc863208c7c2bc87e1)) (.leaf 0x3248c8831f8c74)) (.fork (.leaf 0x18453ba4ed9)
      (.leaf 0x5c451313fc0c7e31f4c712d88b4c1f8c7d71f300c1))) (.fork (.fork (.fork (.leaf 0x66aca77)
      (.leaf 0x19b066999a46664c923240c8c1f807de)) (.leaf 0x15d937e8df035e0c7a2d387cc1f0c0c3))
      (.fork (.leaf 0x199b5d0d71b)
      (.leaf 0x18775d3573f585cde136c4c7531c0a611f307cb1f087c0041c087)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27249c7)
      (.leaf 0x112c44a0d683578c893124b592d38af227d090a242090023ec8c41f280c1))
      (.leaf 0x46090563ca8cd22e98829)) (.fork (.fork (.leaf 0x100f3244c3f) (.leaf
      (words [0xdd1f507cd1f08087, 0xb622c6890023b07, 0x210c7a31ccb662d9, 0xb4010d643580c903,
      0x15d]))) (.leaf 0x20c037ecb9e29c8946))) (.fork (.fork (.fork (.leaf 0x189720bc7d5)
      (.leaf 0x15ed579513044a90064010eda36bcc912d64b4d2bc87e01f307c3))
      (.leaf 0x126344e4fd83ab07a3)) (.fork (.leaf 0x18754125009)
      (.leaf 0x44a8ee4321cc7a2d387ce1f30106030c084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61ed877) (.leaf
      (words [0xb2203c7e01f147c0, 0xb08251c93d23b08, 0x220c7e31f0c7030d, 0x83b98ed43b10d603,
      0x4e41110123c98ee, 0x186b58ad5ef45c1]))) (.leaf 0x113444a912035d09f3)) (.fork (.fork
      (.leaf 0x16133c44ecd) (.leaf 0x379cc8931f00cd)) (.leaf
      (words [0xc822e07d61f4c7c4, 0x8c4730fcb442c448, 0x4e50384044ff137e, 0xe61e186d5cfd1434,
      0x19a6668d87])))) (.fork (.fork (.fork (.leaf 0x44bc9f3)
      (.leaf 0x171944ed0123580d5e3240c8d2d389dc22c07e11f3c1090304087))
      (.leaf 0x112a44a0c7a31247cd)) (.fork (.leaf 0x199d584d5ed)
      (.leaf 0x17513c74ed43b48ed037c48b4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cdcf35)
      (.leaf 0x5d7cf2c3b38c732e70af229c09dc271c89020a07cd1d74751)) (.leaf 0x82f1f907990cd7)) (.fork
      (.fork (.leaf 0x110335fcd75) (.leaf 0x3240c7c1f3c7cc)) (.leaf
      (words [0xcc1f287c01efc0cd, 0x490023f87dc1f487, 0xd70b5a2d38b4c2d1, 0x631f4c7a31c0b622,
      0x3220c8])))) (.fork (.fork (.fork (.leaf 0x4e248ff) (.leaf 0x587d17437c4d782e607c3)) (.leaf
      (words [0x281f847d91f247b8, 0xa0823fc8c3221c8, 0xce0af3284ca10283, 0x830f4c352d3cb492,
      0xea63a5cd5f3234c8, 0x84eca3b24ec03ab0, 0x3f60fd23cdcee73b, 0x2244850673fd8fec,
      0x1390496113944bd1, 0x43950c54214c052c, 0x75da576159015165, 0x87dd84]))) (.fork
      (.leaf 0x184544f5133) (.leaf 0x187744ccfff3798daf3244c86311c9f21f14085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d1c7c3)
      (.leaf 0x186d5848dfb3244c893208c7b2bc8a601f807d51f487cd1f140c1)) (.leaf 0x67199bc2d9890e))
      (.fork (.leaf 0x113b404cfcb) (.leaf 0x3b387cd0304087))) (.fork (.fork (.fork
      (.leaf 0x12572d3cb27) (.leaf
      (words [0xe11f107c21dec0c3, 0xb6029d0a6027247, 0x208c7c31e0c7231c, 0x83c58de23780c873,
      0x8475d3174b588561, 0x1f89795588261bd])))
      (.leaf 0x671963d46290653fc0fcb35e4bb3256c7e21f7c7c3)) (.fork (.leaf 0x19ab621d845) (.leaf
      (words [0xd21f347c41f08106, 0xa6b23c08ec20607, 0x208c7231c0b4829c, 0x3fc8dfb3798dae3,
      0x75758a55e344d913, 0x621d])))))))

/-- A part of `db6_9`. -/
def db6_9_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2224887)
      (.leaf 0x66818455848de63208c752d807d7)) (.leaf 0x4488ff63b28c722d187bf)) (.fork (.fork
      (.leaf 0xdb13214c2b) (.leaf
      (words [0xdc1f587c41f080c3, 0x4c732d80a601f807, 0x780d643218c8531e, 0xa58a96293c58de23,
      0x19a]))) (.leaf 0x670189a57b4c822d648fe23d882d1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x162920647bf) (.leaf 0x5c651264018ffc3fc8da535bcc911f807cd)) (.leaf 0x584cde0))
      (.fork (.leaf 0x17534144fff) (.leaf 0x311cb1b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58ad629) (.leaf 0x37e8d5e3218c822bd47e01f50107030c087))
      (.leaf 0x17685d78df837b8de43694d7635b0d622d308f4)) (.fork (.fork (.leaf 0x12b33cbcead)
      (.leaf 0x3780c8630a47d7032c087)) (.leaf 0x5d5973f29d07c1))) (.fork (.fork (.fork
      (.leaf 0xf1129849e1) (.leaf 0x170f321c7cd0304087))
      (.leaf 0x44b112a4000ffe3b44da435d8c7f2c1c7cc1f280c3)) (.fork (.leaf 0x171b57bd5db)
      (.leaf 0x117845c116e31248c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36e8db8)
      (.leaf 0xc892d5c7d41f480cb)) (.leaf 0x1052412103e30fc8be)) (.fork (.fork (.leaf 0xebd3644d5f)
      (.leaf 0x5c44c8731e8b4e23a87c9041c0c1))
      (.leaf 0x19995cfd711578d0083fc0edb3798c932e20b4e2d30b431f747d91f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x1063256c8bb) (.leaf 0x19aa61b97113208c7431c0c472bc87e11f587c2))
      (.leaf 0x611d7605d7d0124018ffa30d4b632c209db1f847d61f307c5)) (.fork (.leaf 0x171944ed12d)
      (.leaf 0x17535d0cde1369c81b1f387cc)))) (.fork (.fork (.fork (.fork (.leaf 0x611c0cd)
      (.leaf 0x3ff0e9735d4c7a1f340c1)) (.leaf 0x19b066999a4667199a323490f)) (.fork
      (.leaf 0x199b3c3cee7) (.leaf 0x19a561bd13a3234c7d31c4b9223107e1041c0c3))) (.fork (.fork
      (.fork (.leaf 0xf212e74b07) (.leaf 0x18785cfd62037e8de637848071dec751)) (.leaf 0x959253c891))
      (.fork (.leaf 0x1f8b5d4d74b) (.leaf 0x6690b881f84085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cacb27) (.leaf
      (words [0xe11d6c7530304087, 0xc8f7224482820947, 0xbd4a7729d09e8271, 0x43b38d5f31f0c732,
      0xbf62354fa44eced, 0x8336]))) (.leaf 0xb602d58b4c2d089bd)) (.fork (.fork
      (.leaf 0x15db31ecc71) (.leaf
      (words [0x66203c7e01f5c0c3, 0x4c7c31e4c7329a8a, 0x8790123c3cdea378, 0xb61d986f5d617445,
      0x199]))) (.leaf 0x797d9a162017563fc0de13218b942e48b4c2d0c93d203c8061f487ca1f0c0cd))) (.fork
      (.fork (.fork (.leaf 0xb1b230c891) (.leaf 0x3240c7c31e0af21f080c1))
      (.leaf 0x3220b5c2d60b5624100cb)) (.fork (.leaf 0x19ab413500f)
      (.leaf 0x19b066a988261f9628588ca6024247be)))) (.fork (.fork (.fork (.fork (.leaf 0x7e5df93)
      (.leaf 0x41390123b94ec437e8d65320cc7c30d0b602d58b082bd47e01f5c7c1041c0c1))
      (.leaf 0x8300dfb37b8de435d8d6c3588b9e29c8946)) (.fork (.fork (.leaf 0x171b3b94ecf)
      (.leaf 0x32247cc)) (.leaf 0x11354024c85))) (.fork (.fork (.fork (.leaf 0x584ca5d)
      (.leaf 0x15e544c0c8331ecc7330ac7d71f080cd)) (.leaf 0x44d112a3fc0d6927d47c3)) (.fork
      (.leaf 0x1f9558d5621) (.leaf 0x5d34c7a2d3893d20440c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44a5127) (.leaf 0x3ff8ed237e8cd93234c7831ccb602d308ed20cc7e11f507cc1f087c11dec0c3))
      (.leaf 0x189a6240daf2d70904)) (.fork (.fork (.leaf 0x175337d4da7) (.leaf 0xde735d4c90))
      (.leaf 0x5cfd61e4500d793118b6224388ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x176925648f5)
      (.leaf 0x5d2561f35e0c903234af2)) (.leaf 0x4fa93e84f89380337cc8d30a4a85280c0cb)) (.fork
      (.leaf 0x199b45a513b) (.leaf
      (words [0xce1f307c304180c3, 0x8a6127c89df1f8c7, 0x21cc7c31c4c47298, 0x63a5cdea3798c903,
      0x3840190003fc8ee, 0x794d16a44b1]))))) (.fork (.fork (.fork (.fork (.leaf 0x3ba47e1) (.leaf
      (words [0xdc1f5c7cc030c085, 0xc472d887e01f787, 0x214c7e31f0c7a31d, 0x461bcff035e0c883,
      0x19a]))) (.leaf 0x36740c3)) (.fork (.leaf 0x15ef4054ff1)
      (.leaf 0x17113fc0c8231c4b5629d47de1f587d21f347c004200cb))) (.fork (.fork (.fork
      (.leaf 0x174d2e54b4f) (.leaf 0x175f5d2104e3ff8ed13240c7e31e0c732d30a741f847d31f307ca1f100c3))
      (.leaf 0x4484ff330f47c3)) (.fork (.leaf 0x1f9b626d875) (.leaf 0x413104240e08b8))))))

/-- A part of `db6_9`. -/
def db6_9_2 : Bank ℕ :=
  .fork db6_9_0 db6_9_1

/-- A part of `db6_9`. -/
def db6_9_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f347cb)
      (.leaf 0x16295848de63240c741f5c0cd)) (.leaf 0x27c09e627709c826f875b)) (.fork (.fork
      (.leaf 0x1e552e54b8b) (.leaf 0xc901f847c2))
      (.leaf 0x19c6670163d450113a40550083fc0b6323d483220b47c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x13871f3c7b1) (.leaf 0x57b513040190043fc8ff036bcd783244c7931c47e01f307c3))
      (.leaf 0x4af92b42ca89fe)) (.fork (.leaf 0x174740f5001)
      (.leaf 0x173e44a900835d0c722d84b592d187d71f04107030c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14bc52e94b852d94b4) (.leaf 0x37ecc871f547c5041c0c3))
      (.leaf 0x112e4008ed631f8b5220c08261f247b81eb87a4)) (.fork (.fork (.leaf 0x112b3b3ce9f)
      (.leaf 0x19aa61c186e3b9cde035d4c7031b88fe1f080cd)) (.leaf 0x5cfd71b40247e1))) (.fork (.fork
      (.fork (.leaf 0x37e4a77) (.leaf
      (words [0xd81f587c204200c1, 0xc7c31ccb5829807, 0x8a561d379cc8d322, 0xa66658785d097195,
      0x19a]))) (.leaf 0x18754024ff2276c7e11f14085)) (.fork (.leaf 0x18974f9d38d)
      (.leaf 0x187744cd00e4018ff23a5cde636bcc8631f4c7231b8c462d0c7c2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3360cd63350cd2) (.leaf 0x188d58d95e53cc4edd3b28ec4))
      (.leaf 0x19bc624176458e0a7d)) (.fork (.fork (.leaf 0x66c4c91) (.leaf 0xc901f107c2)) (.leaf
      (words [0xe31f387cb1d4c0cd, 0x88ec23a8891203c7, 0x9d0a7025108fe23d, 0x2e70b602d38b442,
      0xee637dcdf431d0ba, 0x719985cfd6294048, 0x66cd9b066b19a666, 0x8319e55])))) (.fork (.fork
      (.fork (.leaf 0xffb23ec8b9) (.leaf 0x188336c0c87041c0cb)) (.leaf 0x44f4ee52d84b09)) (.fork
      (.leaf 0x161b45ad125) (.leaf 0x187445c10384048ffe3f2cd7835c8d5e3208c7231b8c4927cc0c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x52ac0c1)
      (.leaf 0x61e987861d175a58b961f578d16a450d134447cdfa311ca7427d48c8))
      (.leaf 0x1f967e49e6a3360cd63348b9c2e48b88221c826)) (.fork (.leaf 0x187d3c6cedf)
      (.leaf 0x5d5570f5865129324cc7d31c4b4e2d308eb1f887d71f307c51dec084))) (.fork (.fork (.fork
      (.leaf 0xcdd2ec4af3) (.leaf 0x830df924188f243c40d5f27788b22240750))
      (.leaf 0x585d5e5379cd753218c2b2e38b5a298c9f227c09c71f547c3)) (.fork (.leaf 0x1e535d25743)
      (.leaf 0x5d5d74a5c44f313b70ece3248c742d3c8eb1f3c7ca0304087)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x298ca5d) (.leaf
      (words [0x9120a47c20304087, 0xa7427a090022e08, 0x234c7330d0b572c2, 0x44ed00d3a5cd5f3,
      0x19bc626989]))) (.leaf 0x14b24e1925a31f88f5)) (.fork (.fork (.leaf 0x113b323cc47)
      (.leaf 0x112a448100e3798db035c8c462d5c8c823087d71f307c204180cb)) (.leaf 0x584ca60))) (.fork
      (.fork (.fork (.leaf 0x1e7320bc807)
      (.leaf 0x170f4018d783240c8731ecc472d90b1d24047e21f807cd0304085)) (.leaf 0xc923240c7e31f0c6f))
      (.fork (.leaf 0x189b419500b) (.leaf 0x162b379cc74311caf3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x66959a3) (.leaf 0x171140550124020ff63fc0d643240c8e320cc7831c4b621f807d71f080c1))
      (.leaf 0x16285878c7523a87be)) (.fork (.fork (.leaf 0x16353cbcec5)
      (.leaf 0x19a4379cc8923f87cc)) (.leaf 0x5cfcc8629ac7e0))) (.fork (.fork (.fork
      (.leaf 0x118d2a149ef) (.leaf
      (words [0xdc1f3c77b04200c1, 0x8b1a29d08f023b87, 0x5b8c7c31e8c78311, 0xd3cc4ec83b10de63,
      0x14044e91224138ff, 0xf189058a962945a9, 0x66])))
      (.leaf 0x62411324018db03210c822d608331f587d41f480cb)) (.fork (.leaf 0x1e555885617)
      (.leaf 0x1120447d0003ff0ed436c4c923240c7a31d0c7231c0c2b24048ec23a87c0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x404d011)
      (.leaf 0x170f588cd64321cc7e31f0a7423d87dd1f547ca030c084)) (.leaf 0x11904618d7527c88c6))
      (.fork (.fork (.leaf 0x136f364cd89) (.leaf 0xedc3b140cb)) (.leaf 0x173f44c07d71efc0cd)))
      (.fork (.fork (.fork (.leaf 0x161724cc8ed) (.leaf 0x199958a4ff035e0c902bc87e2))
      (.leaf 0x15064db52be3640ce23190b38283095b1eb87ac)) (.fork (.leaf 0x187b45cd137) (.leaf
      (words [0xe01f50779032c085, 0xcc3e2e7093120607, 0x6c0d6f3240c84311, 0xa3fd8f223b98de13,
      0x883611d75858b100, 0x6211]))))) (.fork (.fork (.fork (.fork (.leaf 0xd931edc77b) (.leaf
      (words [0xcc1f287c4030c085, 0x87e01f787d81f5c7, 0x1e8c472d8c9051f8, 0x35e0c903214c7c3,
      0x86f611574c4500ff, 0x1]))) (.leaf 0x2d80b562d30b42)) (.fork (.leaf 0x1503414cfef)
      (.leaf 0x7e25130449cc7431c4a772988a6023ac7cd1f14107))) (.fork (.fork (.fork
      (.leaf 0x16232e64b47) (.leaf 0x66a900437dcde63218c8231f0c7329d07e11f647cc1f087c11de80c3))
      (.leaf
      (words [0xb820c87e31f0c085, 0x8c4627a895b22e88, 0xfcb3b24d6e31f, 0xa419106241850024,
      0x671976b58f518]))) (.fork (.leaf 0x1e6b624586b) (.leaf 0x162a3244c7923d07c8041c0c1))))))

/-- A part of `db6_9`. -/
def db6_9_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f5) (.leaf 0xb622d807e1))
      (.leaf 0x44f90123b98c8e2d887dd)) (.fork (.fork (.leaf 0x3c2cc35)
      (.leaf 0x19a866999a0620574037acc933210b662d3c90023b08111f707d41f340c3))
      (.leaf 0x671563d58d55ed3fc0c7d20cc7cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x176120947cb)
      (.leaf 0x174d5c4517041110083ba0ed43b28d603210c7a311cc342c7493d20440c1))
      (.leaf 0x66c19a6667090c242c7e3)) (.fork (.leaf 0x1845403d009)
      (.leaf 0x171b58acfcb31d0c3c30d4b4e2d34b072bcc7cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d5d753) (.leaf 0x10123b98dfa3230c872d80af51f807d41f340c3))
      (.leaf 0x10123b98c8e2d887dd)) (.fork (.fork (.leaf 0x15db3b3cec5) (.leaf
      (words [0xf01f647d21f107c1, 0x8b4427c88fe23d08, 0xfc8dae3694c8931c, 0x44f1129448911e3,
      0x625975e578d19]))) (.leaf 0x404cee7))) (.fork (.fork (.fork (.leaf 0x40149eb)
      (.leaf 0x7975e55668974a588561e37e8df43798a6a1f787d41f4c7ca))
      (.leaf 0x61d50524024dfa36bcd6f30fc8be)) (.fork (.leaf 0x1871584d5e3)
      (.leaf 0x61dd6123798c7d1f0c085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b54ed1)
      (.leaf 0x357cc863208af21f84084)) (.leaf 0x5d5974c5d08c7d23d87ca)) (.fork (.fork
      (.leaf 0xffb369cd69) (.leaf 0x11344480c9031f0b601f30084))
      (.leaf 0x113b3f2ceda3b40c8f3230c2927787e1))) (.fork (.fork (.fork (.leaf 0x113b243c8c5)
      (.leaf 0x57951334484c883218c71)) (.leaf 0x611d7614024ed330d4b08276c7e11f307c2)) (.fork
      (.leaf 0x174f45cd12f) (.leaf 0x459903a3c38b8a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8871d6c751) (.leaf
      (words [0xd81f4c7cd0304085, 0x4b4429a88c81f787, 0x1c0c6e311cc282d3, 0xb37c0c893218c823,
      0x61c584d143447cdf, 0xd62e58b16245889, 0x7e258785d]))) (.leaf 0x590964058f963c)) (.fork
      (.leaf 0x1f8b3c8cf19) (.leaf
      (words [0xeb20608051f840cb, 0x4b4c29c094424008, 0x380c8d31fcc7130a, 0xb37d0df036bcda73,
      0x76a5d0173e3b40df, 0x1e5561d5])))) (.fork (.fork (.fork (.leaf 0x10632eccb13)
      (.leaf 0x6681749379cd6429d07e01f107c20304087)) (.leaf 0x671963d3fc095b20c882e1f747c3)) (.fork
      (.leaf 0x20cd5da5753) (.leaf
      (words [0xde1f707cd1efc106, 0x89f223b08191f8c7, 0x1f0c7b31c8b9e2d1, 0x535e0c903230c7e3,
      0xed03a5cdf13798da, 0x6d126447cffc3fc8, 0x61fd86f611575257, 0x19a2]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d9cb63)
      (.leaf 0x113b357cc893218af5271c89120a07d80304084)) (.leaf 0x40490083ff8ff435a89eb)) (.fork
      (.fork (.leaf 0x5cfcc7b) (.leaf 0x1e5558a96124138f1637e8df43788b0729d8a742984944201c753))
      (.leaf
      (words [0xea1f747d41f2c0cd, 0x8b43298090e24308, 0x20cc7c31e0c712d8, 0x83fd8ff03b14c8e3,
      0x99c5c6d1244488ff, 0x19ab66a19a66679])))) (.fork (.fork (.fork (.leaf 0x35b48bf)
      (.leaf 0x187461b0c903234c7c2bc80c1)) (.leaf 0x83220be37dcd7635b0b9c29c0944)) (.fork
      (.leaf 0x19c74195015) (.leaf 0x61dd6124484de636bcd743220c492d64084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3f4c087) (.leaf 0x2bc8084)) (.leaf 0x66e0db83230b622d807dc)) (.fork (.fork
      (.leaf 0x17513c6ced5) (.leaf 0x19a4)) (.leaf 0x31d0b5729d48191f847c4))) (.fork (.fork (.fork
      (.leaf 0x5d6ca75) (.leaf 0x7975e5566698455d296215878dfa37d0de6324ca6a1f787d41f4c7ce1f287c4))
      (.leaf 0x668561f31e48f41f540c3)) (.fork (.leaf 0x186f5d0d711)
      (.leaf 0x66958775cf8de63788db13240c7230ac807))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45fd17d) (.leaf
      (words [0x222c48ae20907d6, 0xd653214c732ea49, 0xb78eda3b60eca3b1, 0x54138f163c50f0a3,
      0x833588d62115e]))) (.leaf 0x37e8df035e0d6e)) (.fork (.fork (.leaf 0x1e5337acde1)
      (.leaf 0x666571b3b34d6f31f0c7830fc8ba22e07d71de41070304087))
      (.leaf 0x173f5878b6223a87dd1f5c0cd))) (.fork (.fork (.fork (.leaf 0x19ab251490b)
      (.leaf 0x668d9995da97495d0d719587d19044bd11f37b4c8d31f4b582d5c93a23a87de))
      (.leaf 0x161d57b4f223b9cecb3234c3522c07e1)) (.fork (.leaf 0x19b7460d13d)
      (.leaf 0x448911e4038ffa3fc8ff03798daf35e4c7c31c8c7031b89f41f787d71f08106)))) (.fork (.fork
      (.fork (.fork (.leaf 0x403c7e3) (.leaf 0x66718705d116182988a60))
      (.leaf 0x58a96122e50a7429a0a61201c753)) (.fork (.leaf 0x161d4114ff7)
      (.leaf 0x162b31f0c7431c47dc041c0c1))) (.fork (.fork (.fork (.leaf 0x18772e4cb57) (.leaf
      (words [0xe11f587d41f240c3, 0xb4229a89de24007, 0x380c863214b4c2d2, 0xd37c0dec3780d5f3,
      0x61257b4f233b84ec, 0xa988462098475d4d, 0x1e7479]))) (.leaf
      (words [0xf623b08b81f700c1, 0xc7a2d38b1127908, 0xfc8ed43a7ce97359, 0x6400d0003ff0ff53,
      0x71944d1120402500, 0x5da1]))) (.fork (.leaf 0x1e55668599d)
      (.leaf 0x62057585d3974c58891303798c7c31c8a6023d08071f5c7cf1d440c3))))))

/-- A part of `db6_9`. -/
def db6_9_5 : Bank ℕ :=
  .fork db6_9_3 db6_9_4

/-- A part of `db6_9`. -/
def db6_9_6 : Bank ℕ :=
  .fork db6_9_2 db6_9_5

/-- A part of `db6_9`. -/
def db6_9_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec07ae1eb07aa)
      (.leaf 0x161d5794c6e1f5c7c20334085)) (.leaf 0x20cd67159b3)) (.fork (.fork (.leaf 0x6b34b95)
      (.leaf 0x17483240c843208a741f847d61f307c2))
      (.leaf 0x67199bc58f55ef338cc903238b622d107dc1f0c753))) (.fork (.fork (.fork
      (.leaf 0x12491f147a1)
      (.leaf 0x66ad74a57b512f4010df135e0c9131f0c7831c4b1d2bc87cc1f287c81f0c0c3))
      (.leaf 0x163c31cc7c0)) (.fork (.leaf 0x171b404cfff)
      (.leaf 0x20cc83199aa6255881611576a58ad61e5860c7f31d0c7129d07e1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x13e04f793dc4f693d8) (.leaf
      (words [0x9120647d51f14753, 0xa70251090f23d08, 0xd80b4f2d30b4829d, 0x7369cc7f2e80b9c2,
      0x63d58a55ed3c90df, 0x1]))) (.leaf 0xdf42e70a702510818)) (.fork (.fork (.leaf 0x100f3b94e97)
      (.leaf 0x186c5d4962558615ef4109038404cff23fc0de71f747c11de4107)) (.leaf 0x61bd73f1f5c085)))
      (.fork (.fork (.fork (.leaf 0xcd529f49c9) (.leaf 0x19b344e9012404100e3c98ee53234c352e887e3))
      (.leaf 0x15ed37b4c8d31cc7e1)) (.fork (.leaf 0x21f74aed2b1) (.leaf
      (words [0x462d64a6027b88c2, 0x8d723244c8231b8c, 0x4890063fc8eda379, 0xd44e113644c11244,
      0x8775d31748579513, 0x6691])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc7b)
      (.leaf 0x795562923b48191f107c2)) (.leaf 0x66898765d2961e37a8a6d)) (.fork (.fork
      (.leaf 0x18913364c89) (.leaf
      (words [0x6025107cd04200c3, 0xcb462d08b0729d0a, 0x7e8d64321cc7930a, 0xe3fc0f163b4cecd3,
      0x61241390124038ff, 0x718815d517115861, 0x1e5566]))) (.leaf 0x19b92d98b602438908))) (.fork
      (.fork (.fork (.leaf 0x3f4c8bf) (.leaf 0x186c35e0c9031f0af21f3c0c1))
      (.leaf 0x1e7479a91683784d6c2e30a60)) (.fork (.leaf 0x15e544c5123)
      (.leaf 0x61dd6123b44de636bcd743124c3c27a4084)))) (.fork (.fork (.fork (.fork (.leaf 0x1267)
      (.leaf 0x18815d6d70f45e11364498edb3218b9e2e70b5a206c7d81f587cd))
      (.leaf 0x2e70b922e209bf253c887)) (.fork (.leaf 0x18713c44ee1) (.leaf 0xc7c31c87d71f387c4)))
      (.fork (.fork (.fork (.leaf 0xc3f2c4caf5) (.leaf
      (words [0xce1f307c2041c0c1, 0xcb5629807e01f5c7, 0x240c8c31f0c7a31c, 0xe4048eda379cc923,
      0x71b5875617418904, 0x5d35]))) (.leaf 0x666d89161cd76058d0de7)) (.fork (.leaf 0x19ad5d55719)
      (.leaf 0x61dd6123798d6431d47c1041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d49ef) (.leaf 0xede357cc8d3218c822d64af520a47d80304084))
      (.leaf 0xec03ad8eac35888af)) (.fork (.fork (.leaf 0x112131c4c49) (.leaf
      (words [0xc41f087c0041c0c3, 0x8a6229707e01f587, 0x1ccb882d80a7429a, 0x33798c863214c793,
      0x87061bd7465d1161, 0x668199e6671]))) (.leaf 0x5d80c7d1f200c3))) (.fork (.fork (.fork
      (.leaf 0x19ab20647e1) (.leaf 0x66915e53240c7c31ecaf21f4c7c204200c1)) (.leaf 0xd6e27a88be))
      (.fork (.leaf 0x187f413500d) (.leaf 0x19a461b17525d21740379cda53218c72)))) (.fork (.fork
      (.fork (.fork (.leaf 0x624588d) (.leaf 0xf223c60d6030d0b08297c8b0))
      (.leaf 0x18825d5962a37d8a77)) (.fork (.fork (.leaf 0x161d3c74ecb)
      (.leaf 0x1e5f668d998620587a37b0dea3380c822d38a6a29807d81f587d204240c1))
      (.leaf 0x5cfd71b3b94c3327787e1))) (.fork (.fork (.fork (.leaf 0x116b298c9f5)
      (.leaf 0x176a5c451304048ec43230c8632109de23d87e11f607d60304087))
      (.leaf 0x61b1845321ca601f740cd)) (.fork (.leaf 0x19a558855ef)
      (.leaf 0x17573ffcde135a8d6931e8c3e279893122e881b0304085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3ffcffb) (.leaf
      (words [0x8920a07c11de4107, 0x895923fc8fb23b48, 0x840a0627709c726f, 0x431c0c2b2d58b492,
      0xcde3214c8231e4c7, 0x28ec83ac0da73590, 0x52b91273b68ecd3b, 0x3658b162258614fa,
      0xd75f5d6d71159016, 0x87d60cd5db]))) (.leaf 0xcde3350c292bd09c8)) (.fork (.fork
      (.leaf 0x116f37acd73) (.leaf 0x19b066717113ffcec53780c903234085))
      (.leaf 0x61bd73f578d131404900e4020ffa3f2ceca36c4d6431c8b882d187bf))) (.fork (.fork (.fork
      (.leaf 0x52d4905) (.leaf 0x1f895d0cde131f48f51f707d21ef8779)) (.leaf 0xc5b3144c29)) (.fork
      (.leaf 0x186b45ad135) (.leaf
      (words [0xb51f8c7d71f08085, 0xb4e2bd4a6c22f08, 0x240c7d311cc3e2d6, 0x24044fff3c98d6a3,
      0x13a44d113044a905, 0xcd719588961e57b5, 0x66]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x31f47cf) (.leaf 0x186f6114dfa3240c883214c7c31e8c73311cb632bc87d81f287c21f040c3))
      (.leaf 0x578cdaf)) (.fork (.leaf 0x118d4184fcb) (.leaf 0x44987cd030c085))) (.fork (.fork
      (.fork (.leaf 0x15e52d64b45) (.leaf 0x20cc83199b35da962931fcc731f707d21f307ca1f20778))
      (.leaf 0x671963d256c83220b87e21f807c3)) (.fork (.leaf 0x1e5561d586d)
      (.leaf 0x61bd62b3788c702d88b4e2d10a5e24c881b))))))

/-- A part of `db6_9`. -/
def db6_9_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c623108c2)
      (.leaf 0x18815d4d70f44c10063b68df73798daf3234c852e78b572bc87d7030c085))
      (.leaf 0x44a0ffc3b40c782d307cf)) (.fork (.fork (.leaf 0xed131e4c33)
      (.leaf 0x20cc83199b766cd755369cb612d308f4))
      (.leaf 0x671176558f55ed464118a44e8ffa3fc0f2d3c5cc7d1f0c0c1))) (.fork (.fork (.fork
      (.leaf 0x173f201c7cd) (.leaf 0x1e5f620988161e186d320cb592d0c90823d07d4)) (.leaf 0x3fccd69))
      (.fork (.leaf 0x176b4194ffb) (.leaf 0x5d2171b5870ff0379cc7e31e0c7430d47cc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5c69718) (.leaf
      (words [0xe21f587d41f040cb, 0x90b240890020887, 0xccb632c1c9de251, 0xc3b10df436c0c733,
      0x4e3c58ee53b4cec, 0x857485cf97195849, 0x6259884620d8765d, 0xcc8319f9266a99a0, 0x20])))
      (.leaf 0x1f9e7e50df837b4de435d8d6c3588b9429a093c)) (.fork (.fork (.leaf 0x13df3cbceb7)
      (.leaf 0xde71f307c2)) (.leaf 0x45e104c3c80b9c))) (.fork (.fork (.fork (.leaf 0x3fc49e5)
      (.leaf 0x15ef44d111f3590c8d31ec7e1)) (.leaf 0x369cd7835b8c7d041c0c3)) (.fork
      (.leaf 0x174f58755db) (.leaf 0x7e25e5f5cfcded24cc0c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf7) (.leaf 0x1f9237dcd5f31f0c732e80b9c2bc8a7429c08291f847ca030c087))
      (.leaf 0x58a161e5850c7123a87be)) (.fork (.fork (.leaf 0xf1537c4d5f)
      (.leaf 0x61b17483240c7c1f300c1))
      (.leaf 0x5cfcc7231c4a74298490823f88f723c07c41f087bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x112b23dc8c5) (.leaf 0x19a461a97435870c8831f4c7431c0c6e1f600cb))
      (.leaf 0x188c611d7613ba0ee43b4ceca35d8d6c2c209db)) (.fork (.leaf 0x173f45ad12b)
      (.leaf 0x61dd612449cde636bcc4727cc9e8)))) (.fork (.fork (.fork (.fork (.leaf 0x19b5)
      (.leaf 0x66919a161e174845c0dfa3244c8632087e01f607c30304085)) (.leaf 0x4491122448111e)) (.fork
      (.leaf 0x19ab3c9cee7)
      (.leaf 0x5d9176044b10003b50c8d31fcc712d80b4c2d20b4424208f023b07c91f140c3))) (.fork (.fork
      (.fork (.leaf 0xfff2d3cb13) (.leaf 0x171b40210043ff4ffa3fc0dfa3234c711f84108))
      (.leaf 0x35e0d6f30f4c3527d49bf230c8b822b8891221c753041c086)) (.fork (.leaf 0x1f9f5dad74d)
      (.leaf 0x61fd7553ff0ff23a5cde63234c7b2e787cd04180c1)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d4cb4d) (.leaf 0x44ecd5f3224c862bd49c722448281f607ca0304084))
      (.leaf 0x3ba0ede3b50eca35889db)) (.fork (.fork (.leaf 0x588cc75)
      (.leaf 0x187061b17435860de02988a60)) (.leaf 0x19aa4020ff03218c7d30a8a6024c47dd1f0c0cd)))
      (.fork (.fork (.fork (.leaf 0xba92544893) (.leaf
      (words [0xfe1f807c30304085, 0xcc712d8cb5224208, 0x4a8d783240c8d321, 0xa61fd86f58a55e34,
      0x669199]))) (.leaf 0x111e3fc8c7031b87c5)) (.fork (.leaf 0x19b7416500f)
      (.leaf 0x4010ff03f2cdaf35d0d5e320cc492d649de1f587d4)))) (.fork (.fork (.fork (.fork
      (.leaf 0xea9) (.leaf 0x20cd625986d5d24db1324cc8331c4b662d80b562bd490e24208fe224482c))
      (.leaf 0x21f72244887)) (.fork (.fork (.leaf 0x174d3c6cecf) (.leaf 0xc83))
      (.leaf 0x66acdb03224c84251c8ea20647d21f107c21d6c0cb))) (.fork (.fork (.fork (.leaf 0x5cfca5f)
      (.leaf 0x7e25e55666562920647d21f20778)) (.leaf 0x5d5175235d8c7f2e8c8fa1f3c0c3)) (.fork
      (.leaf 0x20c358dd62d) (.leaf 0x5cfd0081f847d21f20778))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x450513b) (.leaf 0x20cc61a8dfa3578c732bd4a7420a07e11f507cc1f0477b030c087))
      (.leaf 0x7e71f9237b4b92299893a)) (.fork (.fork (.leaf 0x187937b4db1) (.leaf 0x7e3))
      (.leaf 0x5cfd13a3578c8f311cb62243c8ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x187f251c903)
      (.leaf 0x162145d0ec537c4b9827c09c826f88f12308890))
      (.leaf 0x66a9876611d6213c60f163c50edf3798d6531ccb5c24288f623b07c4)) (.fork
      (.leaf 0x19b345e513b) (.leaf 0x19a061dd6124000de636bcc47)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fdc7c5) (.leaf 0x3218c8231f0af21f587c2)) (.leaf 0x19a466687e1)) (.fork
      (.leaf 0x161740ecff5) (.leaf 0x5c450124010ffe3fc0fcb3238c8731c490b1f887dc1f340cb))) (.fork
      (.fork (.fork (.leaf 0x18452d84b57) (.leaf
      (words [0xca1efc77b041c0c3, 0x89de20407e11f547, 0x1ecb4e2c1ca7429a, 0xd321cc8231f8c7c3,
      0xee737b0dea357cc8, 0xad70f58950003fe8, 0x1f967e4187661])))
      (.leaf 0x5c451203fe8ee03b78edc3b60ece35d0d69357cc9031c87d61de4087)) (.fork
      (.leaf 0x20bf622d881) (.leaf 0x5d6174e5d10c7c23dc8f41f3c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_9 : Bank ℕ :=
  .fork db6_9_7 db6_9_8

/-- A part of `db6_9`. -/
def db6_9_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f8c7e1)
      (.leaf 0x187a61e18455848de63240c8229d07d7)) (.leaf 0x43f8fd23a987a5)) (.fork (.fork
      (.leaf 0xd5f30ccc29) (.leaf 0x31cca741f547c41f0877b041c0c3))
      (.leaf 0x163d3fc0c8c31e8b622d8090e24308291f887ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x15db1f2c7c1) (.leaf
      (words [0x1d2bc88c822447cd, 0x4d783230c702d10b, 0x290064010ffc369, 0x357b516a450d1264,
      0x62c5891622587161, 0x919a0666570f58b9, 0x19b066a99a666]))) (.leaf 0x4ef0d6e3590c651ed8106))
      (.fork (.leaf 0x174d4114fff) (.leaf 0x112b3ffcb4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x545d511) (.leaf 0x19b061b17565764de73248c9031f8c7c31cca7424308f61f807ca))
      (.leaf 0x3ce0f2e3c90f1037b8d5f27788b2)) (.fork (.fork (.leaf 0x113b3b94ea1) (.leaf
      (words [0xcd1f107c20304085, 0xc6e30ac90123f87, 0xb60d743220c8631c, 0x558491344010ee73,
      0x19a161dd84]))) (.leaf 0x66f19ac624186d5d8173f58a8df737d0c8c3224ba32d60a7424108ea1f8c107)))
      (.fork (.fork (.fork (.leaf 0x3b5c9df) (.leaf
      (words [0x901f847d804200c1, 0x89e127788b422c08, 0x220c8431f0b9c2d5, 0x4379cde03580c8d3,
      0xedd3b68ed73b34df, 0xd90084010fcb3c98, 0x58715ef578d13040, 0x7a61c98705d51748,
      0x19ad668187f61f18]))) (.leaf
      (words [0x7427809c91f840cb, 0xc6e3124b1b2c24a, 0x6bcd643578c7f31c, 0x558715ef4024ff93,
      0x668184]))) (.fork (.leaf 0x176d54554b1)
      (.leaf 0x187761b96123798daf3234c7029a89091f807c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35bcd6b) (.leaf 0xd5e3218c822bc87e11f281070304087)) (.leaf 0xb9e2e50b8a2bd4892))
      (.fork (.fork (.leaf 0x7e5ccd9) (.leaf 0xdf037a8de035d4085))
      (.leaf 0x11283ff0c7d31e0b4c1f300c1))) (.fork (.fork (.fork (.leaf 0x100d24148bf)
      (.leaf 0x3ff0d6f3240c7c2d8caf2))
      (.leaf 0x611d0063b9ced43b48e9f323cc7830ccb62276c7e11f587cc1f107c2)) (.fork
      (.leaf 0x170f44dd127) (.leaf 0x187458495e541390443ff8ed13a84d6e31c8c4727cc7ca04240c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x163b) (.leaf
      (words [0xd61f487cd04240c1, 0xc8ec22407e01f607, 0x208c7b2bc8a6a299, 0x83b10df13244c863,
      0x87a5d5562b586d61, 0x66ad]))) (.leaf 0x623188461e987861c186e36c4c88320c0cd)) (.fork
      (.leaf 0x188f3cbcedf) (.leaf 0xed037c0de63234c842d3090123ac7e10334084))) (.fork (.fork (.fork
      (.leaf 0xec92d14b09) (.leaf 0x19a466690123b98c903230b601f8c7e0)) (.leaf
      (words [0x2c20187cf1d4c0c3, 0xc90423e88ec22448, 0xd10a6a24ec932242, 0x13224c7931c4b962,
      0x75f5d60dec3788de, 0x9187d61e18735da1, 0x7e81f9c7e699c666]))) (.fork (.leaf 0x1e715dad73f)
      (.leaf
      (words [0xd81f307c2041c087, 0xc702d70b5a29d07, 0x6c4c903230c86321, 0x53b74df63788de13,
      0x61dd7565848ee]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca75) (.leaf
      (words [0xcf1f287c21f040c1, 0x88f422e08ae1f847, 0xd34b0727a090023d, 0x4357cc7330fcc2b2,
      0x83ff0ffa3b20ec, 0x163644ed04e4049]))) (.leaf 0x15164fa92be3388959)) (.fork (.fork
      (.leaf 0x1243319cc53) (.leaf 0x44c10043f2cc852d647d7)) (.leaf 0x11283ff0ed031e0b4c1f307ca)))
      (.fork (.fork (.fork (.leaf 0x9ef230c887)
      (.leaf 0x19a4578cc903238c8731f0c7831c8b4e2d107d41f347c20304085))
      (.leaf 0x6268c822d8890a23d88ec1f480c1)) (.fork (.leaf 0x19a5410d00f)
      (.leaf 0x19aa5d2162b45d8c7d31e0c742d8c7e1030c086)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19c667119c267019be) (.leaf 0x37e8d5f31f0af20304084)) (.leaf 0x3ca0d63)) (.fork
      (.fork (.leaf 0x163f3cdcec9) (.leaf 0x379c7cc)) (.leaf 0x3b90eda3b40df03798c8d30a47e1)))
      (.fork (.fork (.fork (.leaf 0x4deca07)
      (.leaf 0x61b962137a8c7e31ccb6029a89091f807ce1f307c2041c0c1))
      (.leaf 0x66856193fecc7231c08f61f340c3)) (.fork (.leaf 0x1e7358f5613)
      (.leaf 0x18775848df63798c711f84084))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x414d04d)
      (.leaf 0xd5f321cc822bd49c720a07e0030c084)) (.leaf 0x15165430d912cf8a12)) (.fork (.fork
      (.leaf 0x58c4d9b) (.leaf 0x66b4dec3240c2a2d80b5829a8a5e2044109))
      (.leaf 0x5cfd1312d887e31f5c0cd))) (.fork (.fork (.fork (.leaf 0x174124c48f5)
      (.leaf 0x37acd782bc80c3)) (.leaf
      (words [0x871f3c7b81eb80cb, 0xc95b23d48c322d48, 0xa14a0427f09c626f, 0x23370c7e2d4cb242,
      0xfe23b50d7c35d8ce, 0xa93e64ac12683fb0, 0x4f]))) (.fork (.leaf 0x18914615131)
      (.leaf 0x187744990133ff8de636bcc9131f0c72311c7e01f60085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b147c5) (.leaf 0x20cc83198845d5175258a4c933220c8531ccb5c24008f61f607d61f380c3))
      (.leaf 0x24ec811201c753)) (.fork (.leaf 0x15e34024ff1) (.leaf
      (words [0x6b23ac7cd1f14107, 0x8ec431d0c7129c0a, 0xd617525865130449, 0x66a988461f98755,
      0x7e259b])))) (.fork (.fork (.fork (.leaf 0x5c9cb53)
      (.leaf 0x611cede3b68d6f3218c822d68b5627787e11f587d3)) (.leaf
      (words [0xc51f787dc1f0c085, 0xc7d2ecc9ea27908, 0x28ff035d0c8e322, 0xc58f912041950144,
      0x21f567199b]))) (.fork (.leaf 0x1f896205877)
      (.leaf 0x61dd1313798db13244c7c31e8c7931c8c70206c8071f5c7c2))))))

/-- A part of `db6_9`. -/
def db6_9_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243490b) (.leaf
      (words [0xf427a08c920a40c1, 0x8b582d58b1b2c1c9, 0x218c8231f4c752d8, 0x13a5cd783578c883,
      0x124020ff43b38ea, 0x914044d912e44b1, 0x45]))) (.leaf 0x11744120f1c2e6080f)) (.fork (.fork
      (.leaf 0xffb31fcc3d) (.leaf
      (words [0xca1f107c2041c0c3, 0xa6a29789de1f587, 0xe28b612d5cb0729d, 0x93218c8431e8c732,
      0xdec3798de2357cc8, 0xbd621418904e3c50, 0x1f967e41e5d61]))) (.leaf 0x112931f48c404240c1)))
      (.fork (.fork (.fork (.leaf 0x187920447d5) (.leaf 0x19ab5d497485d011313694d7832188c41f5c086))
      (.leaf 0xbb126f4891)) (.fork (.leaf 0x186f40ed009)
      (.leaf 0x5c6500e40210043ff8ff43b74ed33a54c8e30fcb621f887e0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5dbd769) (.leaf 0x19b761ad76a5d2cdf7369cc9331e4c712e80b662d30af529d090e23d0891))
      (.leaf 0x111244208c7)) (.fork (.fork (.leaf 0x15ed3b9cec5) (.leaf 0xc75))
      (.leaf 0x61bd73f44a4c8d29a87e11f58107))) (.fork (.fork (.fork (.leaf 0x104929b49eb)
      (.leaf 0x5c3cffa3234c7e31f0c7a31cc7d91f387c204200c1)) (.leaf 0x10093218c35276c7e1)) (.fork
      (.leaf 0x1875588d5e5) (.leaf 0x61dcde136c4c8724c480f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf123c40f0e3c30f0a) (.leaf
      (words [0xc41f847cf1f300c3, 0x89e627709c823188, 0x1d0c722d08b1b2bc, 0xe3b70c8d321cc7f3,
      0x12f4489012403cff, 0x1]))) (.leaf 0x66c19a66670c8d24307e0)) (.fork (.fork
      (.leaf 0x1037379cd69) (.leaf 0xff53a7cd723240c7e31f0b622d30b1a24207e01f30084))
      (.leaf 0x5cfd6223590c852d8ca6127248ed1f847780334084))) (.fork (.fork (.fork (.leaf 0x494c8f5)
      (.leaf 0x19a05c3d19044cd1264488c7431c8c702d10af229809f21f5c7c21ef80c3)) (.leaf
      (words [0x281f847d91f247b8, 0xb4923b48c3221c8, 0x2c14ae52a4fec3b0, 0xc54214c052f54ba5,
      0x1f75da5516543950, 0x2]))) (.fork (.leaf 0x1765462512f)
      (.leaf 0x61dd6124044fff3798daf31f0c4730f87ca)))) (.fork (.fork (.fork (.fork
      (.leaf 0x94f208c751) (.leaf 0x66919a058ad61c57b516a450cc933230c73311c90e24208c8201c7de))
      (.leaf 0x44ecd73)) (.fork (.leaf 0x11273fecfcb)
      (.leaf 0x795562b58651223fd8ff03b40c8d31fcc7123ac7e11f307c81ef80c3))) (.fork (.fork (.fork
      (.leaf 0x113d2d84b1b) (.leaf 0xc901f080c1)) (.leaf 0x58d55ef2d1490a)) (.fork
      (.leaf 0x19a161d5845) (.leaf 0x174d45e4ffc31f0c7a31e093d20447cf1f300c1)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e88ba02e78b9c) (.leaf
      (words [0xae1e907791d4c0c1, 0xc8251f607d61f087, 0x71c95b23ac8b120c, 0xd31ccc2b29dc9fc2,
      0xf2f3b10ea135d0c8, 0x110073fd8fe23f60, 0x58d94fa44a910e44, 0x20cd82fd640])))
      (.leaf 0x4e5138a4e013763618a03)) (.fork (.fork (.leaf 0x5d64c7f)
      (.leaf 0x174057b50063fc8e973240c8630ac7d71f140c3)) (.leaf 0x10083fc0dfb3218a601f0c0cd)))
      (.fork (.fork (.fork (.leaf 0x3b048b5)
      (.leaf 0x19a061d586c5d20d783234c87311cb632d38b4d29809081f807c30304085))
      (.leaf 0x199c61c17445860a5d)) (.fork (.leaf 0x12b14615103)
      (.leaf 0x5859612448912040f90383b34de63784d73)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40e4085) (.leaf 0x357cc8231f0b601f847c20304085))
      (.leaf 0x1e5d5d5961329dc8051f5477b)) (.fork (.leaf 0x17533c84ed7)
      (.leaf 0x58ad61931d0c712d588f01f10107))) (.fork (.fork (.fork (.leaf 0x61fca77)
      (.leaf 0xc7f31e8b4d1f3c0c1)) (.leaf 0x162858787c3)) (.fork (.leaf 0x187f5d5d70f)
      (.leaf 0x18775848de63240c71))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x496d259)
      (.leaf 0xdfb3218c7323f87d2041c0c3)) (.leaf 0xd6030d0b0827708b0)) (.fork (.fork
      (.leaf 0x830cdfb) (.leaf
      (words [0x3f2c4c9e51f08107, 0x4eca35a8c863208c, 0x7955d94048ffe3b8, 0x961b17555c656125,
      0x199]))) (.leaf 0x31c0c6e23ac7c5))) (.fork (.fork (.fork (.leaf 0x20c92564945)
      (.leaf 0x795588261b575658a561d585d5e531cca7429ac7de1f607d61f287c2))
      (.leaf 0x1847587117e4018de73234c462c68a7427b87e1)) (.fork (.leaf 0x1f8945e516f) (.leaf
      (words [0x71f807d71f3c7cc, 0x4c352e50b622d10b, 0x6bcc8531f0c7a30f, 0x74018ff23fc0de63,
      0x668587]))))) (.fork (.fork (.fork (.fork (.leaf 0x443c7b1)
      (.leaf 0x668511e3780d783244c8531f0c472d5ca601f807d71f307c2030c085)) (.leaf 0x112931e4b4d))
      (.fork (.leaf 0x163d417cff1) (.leaf 0x5d2962b587961831f4c7431c47cc1f280c1))) (.fork (.fork
      (.fork (.leaf 0x188d2ea4b59)
      (.leaf 0x61d58455909638586cde031fcb8c2d8cb4d29807e11f547cc1f200c3))
      (.leaf 0x671971958f4c8631c49eb256483220b47dd1f0c0cd)) (.fork (.leaf 0x1f8b66ad9a3)
      (.leaf 0x19ab62051914010ff03798daf1f5c7cc1f04106))))))

/-- A part of `db6_9`. -/
def db6_9_12 : Bank ℕ :=
  .fork db6_9_10 db6_9_11

/-- A part of `db6_9`. -/
def db6_9_13 : Bank ℕ :=
  .fork db6_9_9 db6_9_12

/-- A part of `db6_9`. -/
def db6_9_14 : Bank ℕ :=
  .fork db6_9_6 db6_9_13

/-- A part of `db6_9`. -/
def db6_9_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d4c751) (.leaf 0x1e5f58b962c584c107))
      (.leaf 0x20c566f59b3)) (.fork (.fork (.leaf 0x19b72e9cb61) (.leaf
      (words [0x741f847cc1f240c3, 0x8c7c31e0b522c1ca, 0x7dcc903234c8731f, 0xa58796123c58dfa3,
      0x795588161d962]))) (.leaf 0x19c65da17195c451283ff0ce33220c8631e89591f8c7c31d4c0c1))) (.fork
      (.fork (.fork (.leaf 0x45b4811) (.leaf
      (words [0xcc1f2c7c304240cb, 0x87e01f647d41f487, 0xd0c94424208191f8, 0xc31e8c472e78b9c2,
      0xda735e0c893210c7, 0xcd12a447cde136c0, 0x611576a5d5571944, 0xab66999a3666d86a, 0x794d9])))
      (.leaf 0x402cedc3b68c843208b582d587d3)) (.fork (.leaf 0x1719404cffb)
      (.leaf 0x58acc7431c49011f54107)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538d)
      (.leaf 0x620d87561b0dec2d74107)) (.leaf 0xdb83230b6024207dc)) (.fork (.fork
      (.leaf 0x10053b64e97) (.leaf 0x5d117413c38f0a3b84ed33b28ec4379cd6431d07cd041c0c3))
      (.leaf 0x66a19a25cfca6a1f887d7))) (.fork (.fork (.fork (.leaf 0xc3d27949c7)
      (.leaf 0x666574258a95ef578d01237c0de73234c8931f0c732d649e81f847c2041c0c1))
      (.leaf 0x3a5cc352c6cb09)) (.fork (.leaf 0x17574a95253)
      (.leaf 0x1170459513444a8c7231189311f0c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31ccc71) (.leaf
      (words [0x7024288f623b07cb, 0xc7d30d0b9c2c20a, 0xb74eca37dcdf4358, 0xe5d997553ce4ee83,
      0x20b]))) (.leaf 0x669987a5d3962237b8a67)) (.fork (.fork (.leaf 0x61fcc85)
      (.leaf 0x3fc0c8730a4b6029d07e21f807cd1f14107030c087))
      (.leaf 0x10083fc0dfa3244c8e3210c8231e4b4329808fe1f7c7d81f587ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xf1924f48b1) (.leaf 0x61b0c9031f0af224200c1))
      (.leaf 0x44d900a3b78c862d688301f547b81eb87a4)) (.fork (.leaf 0x15db44ad121)
      (.leaf 0x625176e590918c450d13244c0c891f640cd)))) (.fork (.fork (.fork (.fork (.leaf 0x1181)
      (.leaf 0xc7c2bc87e1)) (.leaf 0x17643690c782d3c8331f307ca1f200c3)) (.fork
      (.leaf 0x186f3c4ced9) (.leaf 0x1e556680c7c31e8c7130a4b4e23a87e01f787cc1f107c2))) (.fork
      (.fork (.fork (.leaf 0x1f9f2a1ca69) (.leaf
      (words [0xe01f08778041c0c1, 0xa6c29a0a601f8c7, 0xe50b922d84b0829d, 0x23240c8c31e8c732,
      0xdec3788de0357cc9, 0x8904e3bacece37e8, 0x5d1d7445c6d61741, 0x1f8979d174d])))
      (.leaf 0x1e692e78b94253c892)) (.fork (.leaf 0x19a95d25719) (.leaf
      (words [0xcc1f081080334087, 0x4d642e708af20187, 0x7e8df737c4de6378, 0xc58956173c8ced03,
      0x88461dd84558b962, 0x66c99b06219]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27a89e827989e4) (.leaf 0x20cc7e498825d5961e3348ba72e80b4329d089120a47be))
      (.leaf 0x46390623cd8cde2ec8833)) (.fork (.fork (.leaf 0x412cc3f) (.leaf
      (words [0x71f587ca041c0c3, 0x893124248f623b08, 0x1f0c732d5ca6a298, 0x13220c863208c7e3,
      0x99c61c186f3798de, 0x6679]))) (.leaf 0x7e79f9437acb9429a093c))) (.fork (.fork (.fork
      (.leaf 0x19a1203c7df) (.leaf
      (words [0x181f807d41f0c0c3, 0xaf229aca6629808, 0x7c0ded3244c832e5, 0x45d2d5ed45c10043,
      0x1f8979559a]))) (.leaf 0x5d78c782d308f420b40c3)) (.fork (.leaf 0x187f413d007)
      (.leaf 0x44a8ee43248c903218c742d80b522d38b4c2c1c7e21f30106030c084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x621d881) (.leaf 0x61a8d643218c7230cc8ae1f847cc030c084))
      (.leaf 0x14b852b94a43648a13)) (.fork (.fork (.leaf 0x16213c74ec5)
      (.leaf 0x35d4c8923f87d21f300cd)) (.leaf 0x111f3b24d7535c8c7231189ee23087c3))) (.fork (.fork
      (.fork (.leaf 0x44dc9f5) (.leaf 0x161c45c0ffc3fc8e9731cc7cd1f080c1))
      (.leaf 0x58d5188461912123b48c3)) (.fork (.leaf 0x19a158955ed)
      (.leaf 0x1143447cedb3b24db135a8d603218c4627b88c21f647c3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3fdcff1) (.leaf
      (words [0xe01f10779030c087, 0x89dc271c90a20a07, 0xe70b572d30af2277, 0x531e4c7431ccb9f2,
      0xd643580c8e3218c8, 0x156293cbcdf737d0, 0x1e55626987661]))) (.leaf 0x20cc7e81e74337c830))
      (.fork (.fork (.leaf 0x113536c4d75) (.leaf 0x5d84c903234084))
      (.leaf 0x18773c70df13590b981f5c0cd))) (.fork (.fork (.fork (.leaf 0x4f3c947)
      (.leaf 0x3240af21f600c1)) (.leaf
      (words [0x8243c8ff1f647ae, 0x4b572cf8b07284ca, 0x348c883214c5b30d, 0xf3b84ec035d8d5f3,
      0x4a24de1264446900, 0xdd8475da55065291, 0x19c766]))) (.fork (.leaf 0x186d45ad131) (.leaf
      (words [0xde27687d61f507d2, 0xb622d80b4e2d109, 0x208ba02e70b922d9, 0x13b78eca36bcc893,
      0x424018f263ba0ee, 0xb19aa620d8775d25, 0x66]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d747d7) (.leaf 0x111f37e8c7c31cc7cd030c085)) (.leaf 0x2ec4ba92544752)) (.fork
      (.leaf 0x113b4054fcd) (.leaf 0x45c50453c70f16))) (.fork (.fork (.fork (.leaf 0x14a92d24b3f)
      (.leaf 0x57bcffe35bcc8d3214c731f847c2))
      (.leaf 0xeda3578c8c3208c6e30ccb0727788ff1f887e01f707d5)) (.fork (.leaf 0x19b96235847) (.leaf
      (words [0xe01f587d51f34106, 0x8b942d88b5a203c7, 0xb40de63694c8e321, 0x144d91263ff0ff23,
      0x19a15d2d71])))))))

/-- A part of `db6_9`. -/
def db6_9_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b1) (.leaf
      (words [0xd71f08779030c085, 0x8b1a2bcc9f21f807, 0x234c8531c8c6e2e7, 0x4018eda3798daf3,
      0x8815d4d70f579513, 0x1]))) (.leaf 0x44a8ffe3b48c7a2d387c9)) (.fork (.fork
      (.leaf 0xebf319cc35) (.leaf 0x1e7466dd87a5d0570f5875617324cc8531e4b662d5c90e23d07d91f580c3))
      (.leaf 0x66e18915d8175e3248c903224c712eccb63))) (.fork (.fork (.fork (.leaf 0x170f1f4c7c9)
      (.leaf
      (words [0x6023d88f41f640c1, 0x8b592d38b4329d8a, 0xcf95e53780c832d8, 0xb666188462058785,
      0x797d99]))) (.leaf 0x31c0b4423b07c0)) (.fork (.leaf 0x17614164fff) (.leaf
      (words [0x3f2d88b581f340cb, 0xc8e3230c7231c4c, 0xff8ffa3fc0fcb324, 0x55c4513240490043,
      0x19a461d184]))))) (.fork (.fork (.fork (.fork (.leaf 0x58e5637)
      (.leaf 0xee63230c862d80af51f807d5030c087)) (.leaf 0x189a6240df837b8de436c4d7635b0d622d70904))
      (.fork (.fork (.leaf 0x137d3b34eb9) (.leaf 0x19a1379c7cc1f08087))
      (.leaf 0x18825d5962d2e88a74))) (.fork (.fork (.fork (.leaf 0xf2529d49df)
      (.leaf 0x1f89669188461f986c5d54de03240c8d31f0c721f080c1))
      (.leaf 0x58fccd631c0c6e2d84af425448ed1f847c0)) (.fork (.leaf 0x174b587d5d9)
      (.leaf 0x621162c44810063784c7d31d0c492e70b1d24c48181f887e01f100c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37c0dee37b0dea)
      (.leaf 0x1e5558a513b37dcdf4357cc8531ccb9f2e70b572bc88281f847c9030c087))
      (.leaf 0x13d04f193bc316c7aa)) (.fork (.fork (.leaf 0xedb36bcd5f)
      (.leaf 0x79919ac669186f5cf970f5860c903230c8731fcba32d80b4f1f707cc1f280c1))
      (.leaf 0x5cfcff83fd8ff03b14de63234c8631f4c352e20b5a2d307d81f587cc04180cd))) (.fork (.fork
      (.fork (.leaf 0x444c8c9) (.leaf
      (words [0x6024f48111f640c3, 0xc7531c0c6e2d60a, 0x7c4de13220c86321, 0x45d3117044d50383,
      0x7e799a]))) (.leaf 0x611d7604024c352d8cb08276c7e11f307c5)) (.fork (.leaf 0x174345ad127)
      (.leaf
      (words [0x3120648071f24085, 0xcd6f311cc3e27cc9, 0xe90143ff4de6369, 0xc58495e545c11294,
      0x7565d4174e5d3161, 0xf987861b175a5d61, 0x7e259a4668188061]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x620c0cd) (.leaf 0x37e8c863208c7c31ccaf21f080c1)) (.leaf 0x3b30eca3b20ec4)) (.fork
      (.leaf 0x19a53c64ee7) (.leaf 0x171b403cfcb3ba8ee83590c8f31f4c7130a4b612d30b1d1f300cd)))
      (.fork (.fork (.fork (.leaf 0xff32d0cb11) (.leaf 0x66817494010de73234a741f847c41f080c1))
      (.leaf 0x794d7505d397485d040c3)) (.fork (.leaf 0x1f935d7d74b) (.leaf
      (words [0xd61f507c20304085, 0x48111f807dc1f607, 0xe78b5629a094724f, 0x31e8c7931c8c702,
      0x13037c4de63784c9, 0x919a261fd87a61e1, 0x7e259ad66]))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d1cb43) (.leaf
      (words [0xae1e90779041c0c1, 0x87cf1f287c21ee07, 0x3b489120cc7d81f5, 0x7271c945243c8f62,
      0xc8d31ccc2b2d8ca7, 0x34eca37e8ce23348, 0x58d913b3fd4fe23b, 0x19c766dd9b0])))
      (.leaf 0xc903218c7c31c89c7)) (.fork (.fork (.leaf 0x586cc73)
      (.leaf 0x5d4cc903218c8431c87d71f107c2)) (.leaf 0x795493d2044805))) (.fork (.fork (.fork
      (.leaf 0xb612424891) (.leaf 0x61b0c9031f0af21f080c1)) (.leaf 0x6269896624188c36c4b5b)) (.fork
      (.leaf 0x19ab4135013) (.leaf 0x5d5974c5d08c7c31e8c781f307ca1f200c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x83160bf) (.leaf 0x175858755db31eca7623e07cc))
      (.leaf 0x79c0de63790b882970930)) (.fork (.fork (.leaf 0x17433c3ced3) (.leaf 0x1753))
      (.leaf 0x199961f97435c6d005324cc7d2d10a741f887e0))) (.fork (.fork (.fork (.leaf 0x5874a6d)
      (.leaf 0x199b5d2161c3240c8631f0c7b31ccb631f307c81f081070304087))
      (.leaf 0x176e5d9175b5d31620576d17e4148ec535d8c7c31c48f523b07ca1f000c3)) (.fork
      (.leaf 0x1fa158fd61d)
      (.leaf 0x66b59a461e162e58b161837b0db1321cc712d30b482d08a6a20447e11f387cc))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x113844d913444c9130) (.leaf 0x5874f263b24dfa35948b4))
      (.leaf 0x79c9e683784b8a2978932)) (.fork (.fork (.leaf 0x186b379cdaf) (.leaf 0xd753240085))
      (.leaf 0x5cfd61e35e4c462d888f523a87dd1f5c0cd))) (.fork (.fork (.fork (.leaf 0x187524f48ff)
      (.leaf 0x35e0c902bc8a60)) (.leaf
      (words [0x653234c4923087e1, 0x8f143b9cedf35ccd, 0x88961e584d1783c5, 0xa61d9874611d6245,
      0x187]))) (.fork (.leaf 0x19a545d513b) (.leaf
      (words [0xdd1f307ca1f0c0c3, 0x8c782d90b602d0c7, 0xb4cc903230c7c31e, 0xc585d14044cd11f3,
      0x174]))))) (.fork (.fork (.fork (.fork (.leaf 0x3ca4825) (.leaf
      (words [0xf31f787dd1f287c5, 0x4c912e38b482d109, 0x86116a4478ff237c, 0x4611d74c58b161b5,
      0x19a]))) (.leaf 0x625188a2d588fe)) (.fork (.leaf 0x161740dcff1)
      (.leaf 0x1fa066a59a262298765d296235878c9331e4c7129a890e))) (.fork (.fork (.fork
      (.leaf 0x17572e7cb4f) (.leaf 0x1882321cc702d10a741f4c0c3))
      (.leaf 0x19c6611563d46450043fe8f353b60ea13580ce33238c8d277c7e31f0c087)) (.fork
      (.leaf 0x1f9f625d879) (.leaf 0x3784c9124c48071d44107))))))

/-- A part of `db6_9`. -/
def db6_9_17 : Bank ℕ :=
  .fork db6_9_15 db6_9_16

/-- A part of `db6_9`. -/
def db6_9_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d5)
      (.leaf 0x66c19a6669199c6668c923240c8c1f807de)) (.leaf 0x35e0d6e3590779)) (.fork (.fork
      (.leaf 0x1f952ea4b95) (.leaf 0x19b75d916294048f313ba0ee63b4cdf73240c732d80a601f347c41f0877b))
      (.leaf 0x323cc8832187c3))) (.fork (.fork (.fork (.leaf 0x14af1f2c7b7)
      (.leaf 0xc863210c8231f0af21f587cc)) (.leaf 0x2ecc9bf224c887)) (.fork (.leaf 0x174d4124ffb)
      (.leaf 0x668162b31c8c6f1f5c7cc1f040c1)))) (.fork (.fork (.fork (.fork (.leaf 0x531d4c1)
      (.leaf
      (words [0xdd1f387c21dec107, 0xcc3430a4b0829d07, 0xb10dfa3594d6031c, 0x44138f313ba0ed43,
      0x66dd76]))) (.leaf 0x162c58896183380cd632b8ca43268c6f23b87c2)) (.fork (.fork
      (.leaf 0x11353b64e9f) (.leaf 0x61e186e32248fe1f640cd))
      (.leaf 0x66a19a661b973f3230a6a1f14107))) (.fork (.fork (.fork (.leaf 0x3b149dd)
      (.leaf 0x17545d28c7c31e8c781f3c0c1)) (.leaf
      (words [0x352c409db1f84087, 0x4eca321cc7130f0c, 0xfe4f263c58ee43b3, 0x8587905241310093,
      0x79559a061d974]))) (.fork (.leaf 0x163d543d4a5)
      (.leaf 0x19a061dd11e3fc8de636bcd74324cc7d31d0c7231c0c492d088071f087be))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x338cce1)
      (.leaf 0x66a904e403d0083b70d5e3238c893208c7d31248ba1f887dc1f307cb041c0c1))
      (.leaf 0x29d0a6a29809c7)) (.fork (.fork (.leaf 0x19c13374c8d) (.leaf 0x17483240c861f300c1))
      (.leaf
      (words [0xe31f2c7c31d440cd, 0x893124208f5201c7, 0x1f8c7d2e20b43298, 0xd57b4ff03b94de63,
      0x666186])))) (.fork (.fork (.fork (.leaf 0x100323ec8bf)
      (.leaf 0x795587961d974c45a9133447d0003b4cd783234c8731f0c4723207ce1f0c0c3))
      (.leaf 0x5d811324018c8231e0b622d38b4c2d107e21f100cb)) (.fork (.leaf 0x162145c5121)
      (.leaf 0x18773b44daf3208c3f2d70b5829ac9e91dec087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1513) (.leaf 0x66a99a461e17565d2162a37e8c913224c863208c722e247ca1f000c1)) (.leaf
      (words [0xa20447e01f7c0c3, 0x8a7429b0a6b251c9, 0x348c9231e4b922d8, 0xc5d2d74237b4cd63,
      0x99b66617645d8174, 0x49e6d797de5566f1, 0x1f967e]))) (.fork (.leaf 0x18813c84edb)
      (.leaf 0x19c65908c7d2d88b5323c07e21f807de1f507c51de80c3))) (.fork (.fork (.fork
      (.leaf 0xe952c44b07) (.leaf 0x5d20c9031f07c204200c1)) (.leaf 0x82f8cd2299c94e2224822)) (.fork
      (.leaf 0x1e695d9573f) (.leaf 0x187761a962b587161241390083b6cc7029d08ff1f847c41f08107))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29aca69) (.leaf
      (words [0x3220a47d20304087, 0xb0829d08c222448, 0x234c8231ccc4930d, 0x13b20ec43a84d5f3,
      0x8906235139403cf3, 0x19bc6269]))) (.leaf 0x14e84ef12903780931)) (.fork (.fork
      (.leaf 0x45b4c49) (.leaf 0x3220c7e31e8c7831ccb601f307c41f080c3))
      (.leaf 0x19a35cf90083fc0edc3798de23244b43298093224207dd1f287c31de00cd))) (.fork (.fork (.fork
      (.leaf 0x20c720cc819) (.leaf 0x669187861d171135e0c8731f07d31f347c10304086))
      (.leaf 0x44acfff31ecc3d)) (.fork (.leaf 0x199b40f500f)
      (.leaf 0x162b4110ffe3b90ea13a5cc7430d0b4e2c747e1030c084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x66c59ad) (.leaf
      (words [0xcc1f04779041c0c1, 0x8191f747d71f3c7, 0xbd4a74271c8ae20a, 0x32e70b632d80b562,
      0xdfa37dcc93320cc7, 0x5d2173e4138]))) (.leaf 0x20be7e48cd52538822)) (.fork (.fork
      (.leaf 0x16393cc4ecd) (.leaf 0x19a16660de71f30087)) (.leaf 0x1847404cc822d587e11f4c0cb)))
      (.fork (.fork (.fork (.leaf 0x49649ff) (.leaf 0x61e186e4020edc3218c822d587d91f500c1))
      (.leaf 0x668561f31c49f520cc7d51f380c3)) (.fork (.leaf 0x1e6b58e5613)
      (.leaf 0x18775848de6321c7c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40f503b) (.leaf
      (words [0x331f807dc1f540c3, 0xb082a1c8f623b08, 0x24cc8e3230c342d8, 0xf3b50eca3580cde3,
      0x9b362398474188f2, 0x8335]))) (.leaf 0x13e44f68d872cb8a02)) (.fork (.fork
      (.leaf 0x15ed36e4d9b) (.leaf 0xc903234b60)) (.leaf 0x164258f0c7531c0c6e1f007be))) (.fork
      (.fork (.fork (.leaf 0x163525448ed) (.leaf 0x117040e0de12e50b1d29c0a66271c93120608071d68752))
      (.leaf 0x12bf4ac0d762c90833)) (.fork (.leaf 0x188145fd131)
      (.leaf 0x18775d20ffe3798daf3244c84311cc3529809f21f64085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xdeb203c779) (.leaf 0x669174c37d4df13218c731f5c0c3)) (.leaf 0x58a161e31d0c7223a87be))
      (.fork (.leaf 0x15db400cff1) (.leaf
      (words [0x4c23ac7dd1f340cb, 0x8c8731d0b582d58b, 0xc4ced037c0d65323, 0x161d57585d490123,
      0x795588])))) (.fork (.fork (.fork (.leaf 0x16352ea4b45) (.leaf
      (words [0xcf1f307ca1f040c3, 0x8b522d389011f4c7, 0x7e8c7c31ecc732d5, 0xd5d117425c456293,
      0xf927e41884620187, 0x7e59]))) (.leaf 0x66f176458f4ec93224c713124c33256c7c3)) (.fork
      (.leaf 0x1e73625586b) (.leaf
      (words [0xf223ac7cd1f040c1, 0x4c7531c8a7129ac9, 0xfc8e9737ecc7a31e, 0xa5d2d17045b0ffc3,
      0x7e79f9])))))))

/-- A part of `db6_9`. -/
def db6_9_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24148ff) (.leaf
      (words [0x291f887d81f300c1, 0xcc8631f09f222c48, 0xb9cec43a84c90323, 0xc6241137401cf313,
      0x19b]))) (.leaf 0x116440e0f0c2e20805)) (.fork (.fork (.leaf 0xff131c4c3d)
      (.leaf 0x833a0c666c19aa625588161147e3)) (.leaf 0xff035d0c7d1f2c7c30334085))) (.fork (.fork
      (.fork (.leaf 0x18471f7c7d5) (.leaf 0x6680c8631f0af21f580c1)) (.leaf 0x136d30acb2627e87a2))
      (.fork (.leaf 0x186f40e5005) (.leaf 0x171b58acfcb3a84c7430f0c352d38b072bcc7cc)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d8575f) (.leaf 0x176a590cf2437dcba02e70a7429c09441f547c5))
      (.leaf 0x11824158cd22e98823)) (.fork (.fork (.leaf 0x15e33b74ec5) (.leaf 0xd751f080cd))
      (.leaf 0x186f5cfd16e3234c7129a88eb1f847d61f08107))) (.fork (.fork (.fork
      (.leaf 0x103d29849e9) (.leaf
      (words [0xc41f081080304087, 0x87e11f647ce1f307, 0x1d0b8a29a88f023b, 0x1584cde13234c7b3,
      0x9a55d0d62a58a562, 0x19ac66a9]))) (.leaf 0x4024c8730d49db22447e1)) (.fork
      (.leaf 0x1873584d5e5) (.leaf
      (words [0x792d607dc1f207c3, 0x4ec537c4d793230c, 0x48111f41210113fd, 0x75d517405c651344,
      0x1e53669987])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b84edd) (.leaf
      (words [0xf522447d5030c084, 0xcb9c2d4ca7429c08, 0x864df43590c872e7, 0x5620574e5d217445,
      0x1e5]))) (.leaf 0x620987861b8c8524007d4)) (.fork (.fork (.leaf 0x100536bcd6b)
      (.leaf 0x61d170f3240c7f31f07dd1f307ca1f20084))
      (.leaf 0x10083b10c883218c7a31d4b622d4cb4e2d307e11f647c01efc0cd))) (.fork (.fork (.fork
      (.leaf 0x117925148c3) (.leaf 0x66a984531f47d7041c0c3)) (.leaf
      (words [0xfa27e48ff23b47c9, 0xc743148b38284c9, 0x9351393f60eac322, 0xe4e4137c49b12584,
      0x150853014a]))) (.fork (.leaf 0x175b45f512d) (.leaf 0x18773b9cde636bcc91320cc35277c7ca))))
      (.fork (.fork (.fork (.fork (.leaf 0x9091f74751)
      (.leaf 0x19a466818783240c893218c8231f0c732bc87d81f080c1)) (.leaf 0x833a0cc83220c6)) (.fork
      (.leaf 0x20c73cdcf21) (.leaf 0x162b321c7c9041c0c1))) (.fork (.fork (.fork
      (.leaf 0x11272d4cb1d) (.leaf 0x199961bd7495c3d04c35e4c833118b6029d09f21f807d71f140c1))
      (.leaf 0x19c658f4ce33248c9031f8c712ecc95b1f887c3)) (.fork (.leaf 0x20cf5dbd75b)
      (.leaf 0x66c19a662596433798de13234c7b31d4b63298093224208051f8c7e0)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e3cb8d) (.leaf
      (words [0xca1de41070304087, 0x489120a07d81f587, 0xbd4a74271c8f623b, 0x930acba22e80b9c2,
      0x73c98d6431ccc4, 0x403d]))) (.leaf 0x44f913444a912035d09f5)) (.fork (.fork (.leaf 0x5d44c7d)
      (.leaf 0x669199a4048ffe3240c7830a47e31f347c2)) (.leaf 0x10083fc0c8629807dd1f0c0cd))) (.fork
      (.fork (.fork (.leaf 0x3a9c8af) (.leaf 0x578cff135e0c8d321cc471f0c0c1))
      (.leaf 0x67199bc35d8d6c2d9890e)) (.fork (.leaf 0x1fa3419d049) (.leaf 0x19a461e174c5880df1))))
      (.fork (.fork (.fork (.fork (.leaf 0xffb0304087) (.leaf 0xd5f3208c7c2d807e11f081070304085))
      (.leaf 0xdba)) (.fork (.fork (.leaf 0x17533c8ced1) (.leaf 0x1877))
      (.leaf 0x61157113b64c923238c7431c4b622d64b4d2d18b421f887dd1f487c41f040cb))) (.fork (.fork
      (.fork (.leaf 0x61d4a67) (.leaf
      (words [0xd61f387ca1f10753, 0x88f623b07e01f607, 0x7e8df43798c9329a, 0xa588561e4048f0f3,
      0xe5d79559b0611574, 0x1]))) (.leaf 0x668561b57b4ff12e28b88201c7dd)) (.fork
      (.leaf 0x187d5d2570f) (.leaf 0x61fced03798c8d2e787e10418087))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x493d24d) (.leaf 0x15ef44a90123ff8dfa3234c8531cc7e11f08108))
      (.leaf 0x27189bc221875a)) (.fork (.fork (.leaf 0x1f8937d4deb)
      (.leaf 0x17425d01612459d1343c4ced73b34d743220c7c31e0c49))
      (.leaf 0x5cfcc8e2d8893023ac7e01f5c0cd))) (.fork (.fork (.fork (.leaf 0x1e692544933)
      (.leaf 0x5d24de02bc87c2)) (.leaf 0x5874df63788c8629d08fe1f707d21f200cb)) (.fork
      (.leaf 0x19c74645141) (.leaf 0x58b162a45e517044d912c40f8ff93fc8f183244c7031b89ef22f87c5))))
      (.fork (.fork (.fork (.fork (.leaf 0x412c819) (.leaf
      (words [0xd71f287c41f080c3, 0xb1d2bc89f223187, 0x1f0c7231c0b582d1, 0x24478de73244c863,
      0x99b5d1174145a912, 0x19ab668d]))) (.leaf 0xc8c3208c7831b8c28)) (.fork (.leaf 0x162d413cff1)
      (.leaf 0x171158ad13044a4c7431c47cb041c0c1))) (.fork (.fork (.fork (.leaf 0x187f2e8cb59)
      (.leaf 0x5d20c9032087e11f587cc1f107c2)) (.leaf 0x26fc959224482d)) (.fork
      (.leaf 0x1e6d66f599f) (.leaf 0x66ad88144c10064010ff23fc0de636bcc8531e4b9e1f807d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_20 : Bank ℕ :=
  .fork db6_9_18 db6_9_19

/-- A part of `db6_9`. -/
def db6_9_21 : Bank ℕ :=
  .fork db6_9_17 db6_9_20

/-- A part of `db6_9`. -/
def db6_9_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147bf)
      (.leaf 0x58a56123798c7430a48191f5c0cd)) (.leaf 0x20bf7e4df89)) (.fork (.fork
      (.leaf 0x6fe4b99) (.leaf
      (words [0xd41f247c5041c0c3, 0x4c842d30a601f847, 0x7d0d603380c8d322, 0xf3c8ced33b40ec43,
      0x9a0620d7535d215e, 0x1]))) (.leaf 0x447cff3))) (.fork (.fork (.fork (.leaf 0x125b1f3c7a7)
      (.leaf 0x19a466810064010ff23784d743244c79311ca6a1f807dd1f547cc1f0c0c3))
      (.leaf 0x44b11284000ffc3b508fa1f2c0c1)) (.fork (.leaf 0x174340fcffb)
      (.leaf 0x162b31c8c7031bc7e11f30107)))) (.fork (.fork (.fork (.fork (.leaf 0x52a54a3)
      (.leaf 0xdfa3578c8d321caf51f847d5030c087)) (.leaf 0x37c0de63590084)) (.fork (.fork
      (.leaf 0x10593cb4e97) (.leaf
      (words [0x1d22d07dd041c0cb, 0x8c7431c8c6e3124b, 0xb84db0369cd7431f, 0x45d5571944a8f263,
      0x797d87]))) (.leaf 0x199b5cfcdfa3230c842d149de1f84108))) (.fork (.fork (.fork
      (.leaf 0x35dc9f3) (.leaf 0x19a461b575658a561d585cc9031cc7de1f607d61f287c2041c0c1))
      (.leaf 0x5c651293694d783234c7d311cc2b24288c41f78086)) (.fork (.leaf 0x163f4f9d379)
      (.leaf 0x19a461dd74c5d217435cf8de6369cc7d1f107c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3224c87) (.leaf 0x19b744ecf2e37e88282088108)) (.leaf 0x19aa61f97525898a75)) (.fork
      (.fork (.leaf 0x6684c8d) (.leaf 0xf233c70f163590a63))
      (.leaf 0x66c19a666718903240c8231f8c742d1090823f88f623b08ea1f8c7d91f380c1))) (.fork (.fork
      (.fork (.leaf 0x3fb48bf) (.leaf
      (words [0x81f807cc1f0c0c1, 0xcc7c31e8c702d389, 0x4ad11f3ff0c93321, 0x958a519044c91304,
      0xe5566b587f5d2971, 0x1]))) (.leaf 0xd7635b0c752d208f020c87c5)) (.fork (.leaf 0x15ef44ed125)
      (.leaf 0x61dd6123798daf35d0c4927a4084)))) (.fork (.fork (.fork (.fork (.leaf 0x1383030c0a5)
      (.leaf
      (words [0xd61f347c41f040c1, 0xc8c8206c80f1f607, 0x208c742d8caf223a, 0xa44e911f37e8c863,
      0x87861d162e58a516, 0x1]))) (.leaf 0x666186c5d14de02980a5e)) (.fork (.leaf 0x18773c5cedb)
      (.leaf 0x5c4512a3ff4ff03b38da73238c8231e4c712d88b561f8c7d31f340cb))) (.fork (.fork (.fork
      (.leaf 0xc792d34af3) (.leaf 0x5d2961e3c70df13590b932d84a6a1f5c0cd))
      (.leaf 0x82f99a866999a0666175f5d6174e3780cd531e4a6023e882c20888191f3c0c3)) (.fork
      (.leaf 0x1e535d2573f) (.leaf 0x61dd6123798d64041c084)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2820a062810a02) (.leaf 0x44ecd5f3234c863208af520a47d80304084))
      (.leaf 0x52913784930d9c31c08eb)) (.fork (.fork (.leaf 0x112b31ecc49)
      (.leaf 0x44a8d7431ccb591f08085)) (.leaf 0x112c44a90003ff8ed13690c7f2c1c7cc1f280c3))) (.fork
      (.fork (.fork (.leaf 0x19c520cc7e1) (.leaf
      (words [0xcd1f1077904180c1, 0xa7424c481b1f707, 0x230c8731e0c722d2, 0x837ecde135e0c933,
      0x757587917045b903, 0x1f8966cd]))) (.leaf 0x461905a3cb88282098822)) (.fork
      (.leaf 0x1891417500d) (.leaf 0x669d0444109040404901035bcb98)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6675999) (.leaf
      (words [0xae20a08191f04107, 0x8a74243890823f88, 0x1ccb9c2d98b602d5, 0xa37dcdb1324cc833,
      0x61b561d4138df]))) (.leaf 0x45c116631248c4)) (.fork (.fork (.leaf 0x16253c74ecd)
      (.leaf 0x19a166615d9379cc8923f87cc)) (.leaf 0x5cfcf2e3b9cede3b6cece3218c8231c07e11f58109)))
      (.fork (.fork (.fork (.leaf 0x117d29d49f3) (.leaf 0x174d4048de73240c8c31f0c731f847c204200c1))
      (.leaf 0x1719404d0024000ffe2d34b09)) (.fork (.leaf 0x19b958d55ef) (.leaf
      (words [0xde24c48111f707c3, 0x8c923240c872d3c9, 0xb24de636b8d60357, 0x845c0ff13c70ece3,
      0x66b59a461fd87])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4025005)
      (.leaf 0xd5f3218c8231d0c732bc88281f507c4041c084)) (.leaf 0x10644168d6927a08bc)) (.fork (.fork
      (.leaf 0x462cd79) (.leaf 0x5c3d16444cd11f40210063f2cde635e0c903224c492e24b5c2c4c8bc1f24086))
      (.leaf 0x173f58f15ed324cc7231c4b662d90b6229d08fe23dc7de1f707bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x15d923d48eb) (.leaf 0x1749587d0043fc0d783240c8d31c4b942bc87e0))
      (.leaf 0x66dd18525448b022487e1)) (.fork (.leaf 0x187d45bd131)
      (.leaf 0x1e5561dced33798daf31f4c72311ca601f807d71f307c51de0085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x335c829) (.leaf 0x6114ff035e0c8e3214c79311cb622bc890523ac7e01f5c7cc1f200c3))
      (.leaf 0x18855d5962a37d8a74)) (.fork (.leaf 0x138b401cfdf) (.leaf
      (words [0xd61f347be1de0107, 0x4b922d60b561f707, 0x24cc843208c7931c, 0x245f1176449cff03,
      0xc67e258815d6175, 0x8332])))) (.fork (.fork (.fork (.leaf 0x16192e3cb47)
      (.leaf 0x5d20de73240c8229d07e11f587cc1f107c2)) (.leaf
      (words [0x5b22b87de1f707c3, 0xce33240c712d109, 0x1850144038ff13ba, 0x666f163d46451434,
      0x19c]))) (.fork (.leaf 0x1e5d61fd86f) (.leaf 0x1f8b669987a5d3562237b0b4f24c4807))))))

/-- A part of `db6_9`. -/
def db6_9_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b48eb) (.leaf 0xc7830cc7cd0304087))
      (.leaf 0x44d10083b70c842d607d5)) (.fork (.fork (.leaf 0xedb320cc33) (.leaf
      (words [0xc41f0877b041c0c3, 0x7e31f507d31f347, 0x9b0a6827709c9240, 0x330a4b922d84b4c2,
      0xde7357cc893210c7, 0x8904e3baced83b4c, 0x5d05629585d5db41, 0x8979559ac66a9744, 0x1f])))
      (.leaf 0xdb13220c8631bcb602d30af3))) (.fork (.fork (.fork (.leaf 0x175320647cb)
      (.leaf 0x1719464113a3244c7a31c8c7031b89f21f347c20304085)) (.leaf 0x161f29ac7bf)) (.fork
      (.leaf 0x1845403d005)
      (.leaf 0x1f8966918785d2171b58ad61c3f2ce953578c7f30d4b562d387e01f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17505d3974c5d29748) (.leaf 0xd5e3218c822bd47e0030c087))
      (.leaf 0xfea3af8c662ce87b7)) (.fork (.fork (.leaf 0x14bb3b7cec3) (.leaf 0x668587861d9845))
      (.leaf 0x668d86e5cfd62932347e11f58107))) (.fork (.fork (.fork (.leaf 0x40049e9) (.leaf
      (words [0xe11f587c204200c1, 0x4c8631fcc7a31cc7, 0xfc8ece3b20df1323, 0x357bd04e4020ffa3,
      0x86e5d557515c6561, 0x668d]))) (.leaf 0x10093a5cc35276c7e1)) (.fork (.leaf 0x175358bd5db)
      (.leaf 0x187f29d8a74))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xec23b00ebe3af0eba)
      (.leaf 0xdf735bcd5f3214c8231ccb562bc87e11f28107030c087)) (.leaf 0x5d5974c5d08c7923d87ca))
      (.fork (.fork (.leaf 0x3ce4d65) (.leaf 0x186b414900736bcd6f3590c3d22f8084))
      (.leaf 0x44ed0083ff4ff43b68c4727a89e827780c1))) (.fork (.fork (.fork (.leaf 0x113524048c5)
      (.leaf 0x113335d4c863124af51f5c0c3)) (.leaf
      (words [0xc62404893221c833, 0x4b492c4caf4276c9, 0x378c8631d0c702d7, 0x63ac0eac3a98e973,
      0xfd73cdcedf3b34eb, 0x7925844890093fd8, 0x588937c49b126249, 0x163f58e562c]))) (.fork
      (.leaf 0x174945b5129) (.leaf 0x61dd6123798daf311c9f3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e6f) (.leaf
      (words [0xd21f0c1090304085, 0x8111f887e01f507, 0xd80b522d0ca6a298, 0xc3218c8231b8c282,
      0xdfa37c4de135e0c8, 0xe975a5d6162e58b0, 0x668d99b666188161, 0x797d9a6])))
      (.leaf 0x4af92bc4ae92b8)) (.fork (.leaf 0x19c53ce4eeb)
      (.leaf 0x62297653234c7f31c4b482d108f023b07c5))) (.fork (.fork (.fork (.leaf 0x100f2d9cb13)
      (.leaf 0x32407e11f080c1)) (.leaf 0x1066419105e2a149ea27a095b23108b02248752)) (.fork
      (.leaf 0x20c35d85753) (.leaf
      (words [0xdc1f507cd1f08752, 0xcc2b2e78b4520447, 0x220c7e31ecc7231b, 0x53380cd63240c8c3,
      0xe9737a8de63784da, 0x990383ff0ff23b40, 0x5c6d628576d13444, 0x261fd87a5d5574e,
      0x74b9c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d6cb59) (.leaf
      (words [0xcb1de41070304087, 0x89120cc8251f607, 0x56c8f523b48bc22e, 0xb2ea4b9f2c209c72,
      0xcd93224c8630d0c2, 0xbcec43a5cd6a3580, 0x5db113b419105e3c, 0x82fd88d])))
      (.leaf 0x40410063ff0ff235a09e5)) (.fork (.fork (.leaf 0x163f337cc71)
      (.leaf 0x576d1273b28c7231b8b462d087bf)) (.leaf 0x3208c7e2d88b4424208fe23a87d21f380c1)))
      (.fork (.fork (.fork (.leaf 0x31fc8f9)
      (.leaf 0x1fa07e59e7479a987f58f0ce03234c7f31c4b522d108fa23b00c1)) (.leaf 0x8282090822)) (.fork
      (.leaf 0x19c1417d00f) (.leaf 0x61dd0444010ff03784daf35d0d5e3208b5629ac9de1f64779)))) (.fork
      (.fork (.fork (.fork (.leaf 0xee3)
      (.leaf 0x61b186a5d5973e58a56125764d643230c7e31f0c732d808f620647ca1f04084))
      (.leaf 0xbb12a14959)) (.fork (.fork (.leaf 0x17493c6ced3) (.leaf 0x186d))
      (.leaf 0x11273b68dfa369cc8e31ecc292d88b4d1f74108))) (.fork (.fork (.fork (.leaf 0x5d3ca6b)
      (.leaf 0x66a999a3230c8631f0c7b31cc7e01f387cc1f081070304087))
      (.leaf 0x19a1587cc7923d07d51f3c0c3)) (.fork (.leaf 0x18475c6d711)
      (.leaf 0x187861b87d71f500cd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45a5167)
      (.leaf 0x3578c863208af229d08281f847d41f307c1030c087)) (.leaf 0x37c0de635b8d64)) (.fork (.fork
      (.leaf 0x199b378cdbb) (.leaf 0x19b3)) (.leaf 0x173f58a4d78323cb6223a87dd1f5c0cd))) (.fork
      (.fork (.fork (.leaf 0x19a124f4909) (.leaf 0x19aa61f96293fc4eda3798c8d311ca751f0c106)) (.leaf
      (words [0xf823d88c41f307ca, 0xcc7b3124a7424048, 0x88161c5849133321, 0x2611d76d58a96225,
      0x20c]))) (.fork (.leaf 0x19b345f5141) (.leaf 0xecb27d09f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40147d3) (.leaf 0x1e6a79919b9666d88a61cd638)) (.leaf 0x369c0c1)) (.fork
      (.leaf 0x1621410cff1) (.leaf 0x58acc7431c47cd041c0cb))) (.fork (.fork (.fork
      (.leaf 0x186b2e3cb59) (.leaf 0x3590c7d29807e104180c3)) (.leaf 0x3b3cec5)) (.fork
      (.leaf 0x20cd626d885) (.leaf 0xde6324493b201c751))))))

/-- A part of `db6_9`. -/
def db6_9_24 : Bank ℕ :=
  .fork db6_9_22 db6_9_23

/-- A part of `db6_9`. -/
def db6_9_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4825)
      (.leaf 0x66e19a061e962b58495ef31d0c702d80a6b1f5c0cb)) (.leaf 0x111a3fb8ec22cf87b5)) (.fork
      (.fork (.leaf 0xd87316cc29) (.leaf 0x79d1e70625187a58756173388ce03370c852d5c7d91f580c3))
      (.leaf 0xcd32eccaf4))) (.fork (.fork (.fork (.leaf 0x1613201c7c3)
      (.leaf 0xc903218c7c2bc87d61f080c1)) (.leaf 0x5da106540040c3)) (.fork (.leaf 0x17574134ffb)
      (.leaf 0x19a058acc7231bc7cd1f040c3)))) (.fork (.fork (.fork (.fork (.leaf 0x586d619)
      (.leaf 0x830df9236bccd22d70904224482c1f64753)) (.leaf 0x464118645a0df837b8d7527c88c6)) (.fork
      (.fork (.leaf 0x118d3cd4e9f) (.leaf 0xee7379c7c20334087))
      (.leaf 0x20c88319fa079d19c066cd76e5908ce032247e3))) (.fork (.fork (.fork (.leaf 0x3b7c9e1)
      (.leaf 0x5d20de73780c903234c7c1f587c204200c1)) (.leaf 0x15e54478ff236bcc9031f07c41f08779))
      (.fork (.leaf 0x19c7545d4c7) (.leaf 0x61dd6123798daf31c0b421f707c2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35fcd7d) (.leaf 0x17114000ec937e8c852d5cb4f2bd49de1f5c1080304087))
      (.leaf 0xf203c58f0c30d48ae)) (.fork (.fork (.leaf 0x8334ce3)
      (.leaf 0x61f986c5d697483780c903234c7c1f300c1))
      (.leaf 0x61b973f5c6d70f3b94ec53798c8931e8c352d8cb4e2c1c8ae1f887d90334084))) (.fork (.fork
      (.fork (.leaf 0x103924c48b9) (.leaf 0xc9031f0af2)) (.leaf 0x18474024b62276c7e11f307c2))
      (.fork (.leaf 0x171144c512d) (.leaf 0xffe3fe8ed13a84c8631c8c4727cc0c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1749041c0c3)
      (.leaf 0x668587a61e187461b4dfa3244c8230a0af223147cd1f000c1)) (.leaf 0x176f31fc7cf)) (.fork
      (.leaf 0x18973cd4ed9) (.leaf 0x7e5d0623c6cd5f30d4af427788b2))) (.fork (.fork (.fork
      (.leaf 0xed92d64b07) (.leaf
      (words [0xce1f2077904240c1, 0xb4c2d109f223d07, 0x230c7c31c8c702d8, 0xc44a4d74324cc903,
      0x116]))) (.leaf 0x15ed5794edf3798c9131e4c7127c87dd1f0c106)) (.fork (.leaf 0x1e775dbd747)
      (.leaf 0x18775848de6041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c4cb11)
      (.leaf 0x405100a3fd8e973580c7d30d0b08279c8f71f307cb1f200c1)) (.leaf 0x1f707d21f207be1de075d))
      (.fork (.fork (.leaf 0x13893224c5d) (.leaf
      (words [0xcc1f107c21ef80c3, 0x893b24c480f1f5c7, 0xd4ba22d80b5829a, 0xa3208c7a31e0c733,
      0xf0f3ba8ee837dcde, 0x7913a404900e3c98, 0x61d986f5d1974458, 0x5566c19aa666d881, 0x1e])))
      (.leaf 0x19ab3fc0c912d0c80f1f747ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0xa7b253c887) (.leaf
      (words [0x6c243090a1f807c5, 0xc8831f8c7c31c0a, 0x8495ef3248c90323, 0x666918905d097405,
      0x1e6466e59a]))) (.leaf 0x11904190f383380832)) (.fork (.leaf 0x19a54115013)
      (.leaf 0x3b44c332c1c8f41f200c3)))) (.fork (.fork (.fork (.fork (.leaf 0x1e7679d1e7279c1e6e)
      (.leaf 0x5d9163458a96292e88ba02e70b522d10a7424208fe23dc8f023b87cf1f040c1))
      (.leaf 0x58f0d9b2d088ea)) (.fork (.fork (.leaf 0x170f3b64ed3) (.leaf 0x19ab58a4d7531e47cc))
      (.leaf 0x36bcc892d709041f507d2))) (.fork (.fork (.fork (.leaf 0x13e52a14a03)
      (.leaf 0x17192d887e01f387c41f0877a0304087)) (.leaf 0x11293ff4c79)) (.fork
      (.leaf 0x1e77590d61b) (.leaf 0x61dd6123798de131c4c2924c8818))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1110443910c4429108) (.leaf 0x1f8924cc807)) (.leaf 0x17685d78da52d308f4))
      (.fork (.fork (.leaf 0x174937b4da5) (.leaf 0x19b358ad17e3fc4dfb3798d743240c8c24387de1f70106))
      (.leaf 0x668d620587961c57b517445a91433230c492e58b942d18b4429889f5243c7dc))) (.fork (.fork
      (.fork (.leaf 0x174924ec8f9) (.leaf 0xde035e0c902bc8a60)) (.leaf 0x125e4964c8d3144c29))
      (.fork (.leaf 0x1899464d137) (.leaf 0x112c4000ed431f0b501f387cc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b547cf) (.leaf
      (words [0xc81f307ca1f080c3, 0xc7a31e0c73311c8, 0x87112c449911f31f, 0x85d4974e5d317115,
      0x1f8961bd75]))) (.leaf 0x199a584d5ef)) (.fork (.leaf 0x15e34014ff7)
      (.leaf 0x58acc7431c48ea1f347c4041c0cb))) (.fork (.fork (.fork (.leaf 0x173f2e3cb51)
      (.leaf 0x17483240c8d3218c8229d07e11f587d41f307c41f08107)) (.leaf
      (words [0x291f8c7c3032c085, 0xcba627d49e722b88, 0x5d0d643238c6f30c, 0xe3b60ed63b50e9f3,
      0x6541750363b80ed, 0x2163d58d1193447d, 0x19c662]))) (.fork (.leaf 0x1f95622d875)
      (.leaf 0x18775848de6))))))

/-- A part of `db6_9`. -/
def db6_9_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945)
      (.leaf 0x5d9118d41890604049008400cffe3694d6f31ccb5227a090a24007c2))
      (.leaf 0x117a4138f222e7881b)) (.fork (.fork (.leaf 0x1005320cc3f) (.leaf
      (words [0xcd1f107c21f04107, 0x8a6124007dc1f507, 0x1e8c732d84b5629a, 0x1357cc903224c843,
      0x743584d0043b4cdf, 0x1]))) (.leaf 0x79559ad626963e578cff03238b6220647e21f807cb1f0c0cd)))
      (.fork (.fork (.fork (.leaf 0x187f206c7d7) (.leaf 0x5d3174231f0c7a31e07cf1f300c3))
      (.leaf 0x2ec4ba72a1c9bd)) (.fork (.leaf 0x18794125005)
      (.leaf 0x3f2cc7430fcc352d88b522d3cb132bcc7d704180c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61c586d) (.leaf
      (words [0xdd1f547c81f147c2, 0x890e24208f423b07, 0xd80b562d30b4429a, 0x7324cc7931c4b662,
      0x74058615d937a8da, 0x8988a61d986b5da9, 0x7e51f9066cd9a966, 0xc67e81f9e7e69f96, 0x20])))
      (.leaf 0xee43b68ed035789db)) (.fork (.fork (.leaf 0x16133c4cec9) (.leaf 0x304087))
      (.leaf 0x173f3fc4dfa1f0c108))) (.fork (.fork (.fork (.leaf 0x110527f49f5)
      (.leaf 0x5d2161c3240c8d31f07e11f3c7c204200c1)) (.leaf 0x27d09f027b88c8)) (.fork
      (.leaf 0x187f58a55e5) (.leaf 0x58a962058587c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c8cf21) (.leaf
      (words [0x291f547cf1f140c3, 0xc7a2eccb9f2bd48, 0xce4ee73b60c8d31f, 0x6830df9266ccffe3,
      0x20c]))) (.leaf 0x7009bf86fb8ca5)) (.fork (.fork (.leaf 0x104b37dcd6f)
      (.leaf 0x3240c7e31f0c782d807cc))
      (.leaf 0x173f3220c8631d4b6329d0a6124008ed1f8c7e01f007bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x49b490f) (.leaf 0x184557b514044a91203fc8ed03240c883218c471f887e01f0c0cd))
      (.leaf 0x3ae0d5f3174c352bd0a0828189db)) (.fork (.leaf 0x176d464d12d)
      (.leaf 0x61dd61744cd00e3ffcffa3fc8e973240c7c31c8c4730fc9f223207ca1f240c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa67203c75b) (.leaf
      (words [0x921f747ca1f1477a, 0x8b9427c894723188, 0x86513935d4c892e7, 0x162218455d6d62b5,
      0xe6a79919b766b59a, 0x8309]))) (.leaf 0x6684deb)) (.fork (.leaf 0x11293fecfcd)
      (.leaf 0x18812e787d7032c087))) (.fork (.fork (.fork (.leaf 0x11832e9cb1b)
      (.leaf 0x6115748379cc903208c7b29d07e11f107c2))
      (.leaf 0x5dad71158f4ec535bcc883210c3526f495b20c882e1f887dc1f207c3)) (.fork
      (.leaf 0x19a161dd847) (.leaf 0x61dd6123798c73)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ec8bb0) (.leaf 0x162c404900837e8d643234c8931f4c7431c88ee1f607cc1f2c7c2041c0c1))
      (.leaf 0x14c452e94b05298a0f)) (.fork (.fork (.leaf 0x176f338cc7f) (.leaf
      (words [0xe21f807d51f287c0, 0xcc7e31f0a6023d87, 0x8855db37dcde0369, 0x561bd86c5d597195,
      0x7e25e5]))) (.leaf 0x83058815d6975858d0c7f2d107ca1f207c3041c0c1))) (.fork (.fork (.fork
      (.leaf 0xecd23c48b5) (.leaf 0x620575736b8da53208c7f2d58b5224208fe23a87cc1f200cd))
      (.leaf 0x4ae92b035d8d6c2c989fa)) (.fork (.leaf 0x1399450d109)
      (.leaf 0x61dd6124480de63784daf35d0c8430d0b5929d4084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x415c085) (.leaf 0x1882587161b586116f45a8ff237d8c6e2e38a7129ac9f3206c7e21f607cb))
      (.leaf 0x5d5961d5794d9c2d10a7429ac7d5)) (.fork (.leaf 0x176b3cd4ecf)
      (.leaf 0x324cb631f387cc1f107c2))) (.fork (.fork (.fork (.leaf 0x6684a67)
      (.leaf 0x16134048eda324cc903230c8231f0c7a31cca6a1f807d71f3c7c2041c0c1))
      (.leaf 0x5c44ee43b80ed83b40d5e1f340c3)) (.fork (.leaf 0x18815d4d711)
      (.leaf 0x18775848de631c47cc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12b44ac92b04ab92ac) (.leaf 0x3578c863208af229d07e11f507cc030c087))
      (.leaf 0xb2a27f87a6)) (.fork (.fork (.leaf 0xff13b24e95) (.leaf 0x18762e787d7032c087))
      (.leaf 0x5cfd71135e4c903230c7131b8b641f887e01f5c7c5))) (.fork (.fork (.fork
      (.leaf 0xb13279c9bf) (.leaf 0x186d585c90a23fc8f6)) (.leaf
      (words [0x74276c7e11f307c2, 0xc7330d4b9c2c20a, 0xb48eca3798d6531f, 0x344b10094000f223,
      0x884611d62c588561, 0x1]))) (.fork (.leaf 0x20cf464d17f)
      (.leaf 0x799163f586d16735e4c6f31249f023c08ea23107c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44b47cd) (.leaf 0x1f9679a9e6466e59ab666d88a586cc89)) (.leaf 0x449cffb)) (.fork
      (.leaf 0x170f4014ffb) (.leaf 0x6250db03224c842d607d41f480cb))) (.fork (.fork (.fork
      (.leaf 0x19992e24b61) (.leaf 0x4010c9031f0a741f847cc1f207c51f08107)) (.leaf
      (words [0xd31f307c31d400cd, 0x8b4e27908291f8c7, 0xfc0eda3208b582d5, 0xf419501440390003,
      0x9c65c3d63d450111, 0x1]))) (.fork (.leaf 0x1f9566e59a5) (.leaf 0x66ad8813798daf1f5c106))))))

/-- A part of `db6_9`. -/
def db6_9_27 : Bank ℕ :=
  .fork db6_9_25 db6_9_26

/-- A part of `db6_9`. -/
def db6_9_28 : Bank ℕ :=
  .fork db6_9_24 db6_9_27

/-- A part of `db6_9`. -/
def db6_9_29 : Bank ℕ :=
  .fork db6_9_21 db6_9_28

/-- A part of `db6_9`. -/
def db6_9_30 : Bank ℕ :=
  .fork db6_9_14 db6_9_29

/-- A part of `db6_9`. -/
def db6_9_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x19ab4010de630a47d7))
      (.leaf 0x20c566e59ab)) (.fork (.fork (.leaf 0x19b12e8cb65) (.leaf
      (words [0xd51f307c51d4c0c3, 0x490424089001f847, 0xe70b0729d0a70298, 0x73370c7a31e0c712,
      0xf163b48ecd37e8df, 0x3963c58a961e3c70, 0x620587a61e57645d, 0x9c7e69f8b79559a6, 0x1f])))
      (.leaf 0x3ba8ee03b54ecc35909de))) (.fork (.fork (.fork (.leaf 0x45047e1)
      (.leaf 0x19a0620d847324490120647dd)) (.leaf 0x3f2cec52bd49dc)) (.fork (.leaf 0x17114015001)
      (.leaf 0x58ad13337e8c7431c4b9e22e8107)))) (.fork (.fork (.fork (.fork (.leaf 0x4e15383)
      (.leaf 0xf2e3b44dfa3580c8d321caf21f847d4030c087)) (.leaf 0x36c0c842d609001f500cb)) (.fork
      (.fork (.leaf 0xfff3b4ce97) (.leaf 0x1625586cf263b348b4))
      (.leaf 0x19a8668973f2d8ca6a1f887d7))) (.fork (.fork (.fork (.leaf 0xbb12a149bd)
      (.leaf 0x669186d58a561d585cc903224c7c2d38a6b1f607d61f307c2041c0c1)) (.leaf 0x611d009276c7e1))
      (.fork (.leaf 0x16434aed249) (.leaf 0x189461dcde636bcc7c31c8c4629807cc1f0c085))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31d0c7231c0c6e) (.leaf 0xd5f3218c822bc88280304084))
      (.leaf 0x199661a973e5848a61)) (.fork (.fork (.leaf 0x61f4c87)
      (.leaf 0x171137e8c8731e4c7131247cd04200c3))
      (.leaf 0xff037e8c913238c792d0c7df1f287c304200cd))) (.fork (.fork (.fork (.leaf 0xee124148b5)
      (.leaf 0x61d561f45c11403ff0ff23b14d783240b942d909f21f887e0))
      (.leaf 0xf383cb8f1a3c40d5f27788b2)) (.fork (.leaf 0x1517464d11b)
      (.leaf 0x61dd03b36bcd74321cc492c7477b)))) (.fork (.fork (.fork (.fork (.leaf 0x1163)
      (.leaf 0x611574858715d94478ff237ecc872d807e1041c0c3)) (.leaf 0x3240c8631f0c72)) (.fork
      (.leaf 0x18473baced9) (.leaf 0x162b5864c7e31d0c712d387ce1f10107))) (.fork (.fork (.fork
      (.leaf 0x1e6529f4a63) (.leaf 0x20cd66ccb61251c90b22408191f8c750))
      (.leaf 0x15d931e4c712d347c3)) (.fork (.leaf 0x19a15d45719)
      (.leaf 0x18775848df13798a61041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27849db) (.leaf 0x670589a41910624179011402c0c1)) (.leaf 0x46310603cd0cdc2ec082f))
      (.fork (.fork (.leaf 0x40dcc3f) (.leaf 0x3240c863210c7a29a8a611f587c41f08107))
      (.leaf 0x101440290003fd89e7))) (.fork (.fork (.fork (.leaf 0x199920147dd) (.leaf
      (words [0xd21f307c31de80c3, 0xcaf21f807d61f507, 0x220c863210c7830a, 0xb5d5574157b4c913,
      0x66ad99]))) (.leaf 0x189036b8c843208b5c2d587d9)) (.fork (.leaf 0x1881413d005) (.leaf
      (words [0x3f2d38b0727c87e0, 0x4e95379cc8631f0c, 0xfe8fcb3c50ece3a8, 0x958ad61c4010ffe3,
      0x171]))))) (.fork (.fork (.fork (.fork (.leaf 0x18866211882620187e) (.leaf
      (words [0x2c1f847cf030c084, 0xcbb12d8095824ec8, 0x590cdf31fcc7831c, 0xc5d2163f58795ed3,
      0x832187661d176]))) (.leaf 0x497125249209fd)) (.fork (.fork (.leaf 0x161f3c64ec5)
      (.leaf 0x6690de731c48fe1f300cd)) (.leaf 0x5cfcc923240c8c3224c6e2d10af51f587d2))) (.fork
      (.fork (.fork (.leaf 0x44c49f1) (.leaf 0x3f2cde6321c7cc1f081060304087))
      (.leaf 0x5c450043ff0ed83240c7831c47e01f080c1)) (.fork (.leaf 0x199d584d5ef)
      (.leaf 0x61dcde636b8c7c1f0c108))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfda3f60fd63f50fd2) (.leaf
      (words [0x7a1d6c753030c087, 0x489120cc8251f047, 0xd24af523ec8eb22c, 0x231e4c7431c0bb12,
      0xf2f3b28ec83590ce, 0x615d944b912c3fec, 0x5dbd63658b162258])))
      (.leaf 0x8329f9e79c8cdd256882e)) (.fork (.fork (.leaf 0x11293694d73)
      (.leaf 0x66c186a6114f143b74d643240c8c321cc782d308191f8c084))
      (.leaf 0x66e0c7a31c0c292d88b571f8c7d70334087))) (.fork (.fork (.fork (.leaf 0x4e3c905)
      (.leaf 0x44d8d6f3218b5a27c87d31f0c0cd)) (.leaf
      (words [0x281f847d91f247b8, 0x9c923fc8c3221c8, 0xd4b4f2d24af3284, 0x7357cc8d316cc3d3,
      0xec93b00eac3a98e9, 0x48f373b9cee13b28, 0x419cff63fb0fd83f, 0x5144e512f4489121,
      0x950752c136d49612, 0x11d7695d85640545, 0x87dd8916]))) (.fork (.leaf 0x184744ed137)
      (.leaf 0x15e54018fff3fc8ede3b60e973798c9131c4c4730cc9f21f207c304180c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d447cf) (.leaf 0x61b51703244c863208af2271c8fe1f807d81f587c31de80c1))
      (.leaf 0x19b83230b622d807dc)) (.fork (.leaf 0x1141403cfcb) (.leaf 0x44a91293694d7431c47cd)))
      (.fork (.fork (.fork (.leaf 0x137d2d24b35)
      (.leaf 0x5d857113b84ed3357cc892c209de27708b222c00c3))
      (.leaf 0x19c658f4ff0256c83220b87e21f807c3)) (.fork (.leaf 0x19ab6205847) (.leaf
      (words [0xe01f647d21f347c4, 0x8a702088818203c7, 0x1c8b942d88b4e29c, 0xe35d4c8e3224c823,
      0xffc3fc8de63788da, 0x45628587913040e0, 0x66858875d5d74b5c])))))))

/-- A part of `db6_9`. -/
def db6_9_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c48af)
      (.leaf 0x18815d4d1334018ff23b64de636bcc472e78b612c74106)) (.leaf 0x4470ff03b107c3)) (.fork
      (.fork (.leaf 0xe9f311cc33) (.leaf 0x585d5db404900e4010d643214c7931ccb921f347c2041c0c3))
      (.leaf 0x19b85c3d63d44d8ff035e0c923240c862d608321f607cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x163920a47c5) (.leaf 0x15ed35e0c8631f0af21f587d41f080c1)) (.leaf 0x5764da5)) (.fork
      (.leaf 0x175b412d001) (.leaf
      (words [0x622d607de1f340cb, 0x8c8c3208c7231c4b, 0xff8ff03f2cc90323, 0x4611571140490043,
      0x669187]))))) (.fork (.fork (.fork (.fork (.leaf 0x58bd62b)
      (.leaf 0x7e81f9e7e699a9622975e5d2cda72d98b4c24388f4))
      (.leaf 0x176e5d90df837b8de4369cd7635b0d622d488fa)) (.fork (.fork (.leaf 0x136d3af4eb3)
      (.leaf 0x379cd751f307c2))
      (.leaf 0x66a186e5cfd6243c68f163c50dfb3234c7129b0a6a23f87e11f647d2))) (.fork (.fork (.fork
      (.leaf 0xf1d29ac9df) (.leaf
      (words [0xc21ef81090304087, 0xcc7024207dc1f347, 0x1dd74b57bcc8d321, 0xf66c19a0667199a6,
      0x1e5]))) (.leaf 0x10093234c7f276c7e1)) (.fork (.leaf 0x1741584d5db) (.leaf 0x40147d6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde1) (.leaf 0x4034ee13a5c90522f08b822c88ae))
      (.leaf 0x117845b916431248c2)) (.fork (.fork (.leaf 0xed13694d5f)
      (.leaf 0x66b174a58ad5ef44acc903230c8731fcba02d90b6023d88f41f787d31f300c1))
      (.leaf 0x4020ff03220c861f0c0cd))) (.fork (.fork (.fork (.leaf 0x44248c9)
      (.leaf 0x44ccc903218c70311caf21f847c2)) (.leaf 0xba926fc893)) (.fork (.leaf 0x1741459d127)
      (.leaf
      (words [0xf3206c8071f887cc, 0xcd6a3594c7d311c9, 0xb4ce9f3798de136b, 0x75849129404d0103,
      0x66a99a0666d87]))))) (.fork (.fork (.fork (.fork (.leaf 0x1877041c0cb) (.leaf
      (words [0xd91f587c204240c1, 0x8a6a23148111f807, 0x244c893208c722bc, 0xe58b0de63784d783,
      0xfa07e599ab5d5574, 0x1]))) (.leaf 0x1f8924ec80f)) (.fork (.leaf 0x19a33c5cee5)
      (.leaf 0x17495d0d70f44ecc8931f4c712d38b4c23ac7e11f307c5041c0c1))) (.fork (.fork (.fork
      (.leaf 0xfcd2c74b13) (.leaf 0x19a46681749379cd643234c7231b893223d88061f847d91efc0c1))
      (.leaf 0x5d7cc8931e4c712d308fa23d07e01f547cf1f300c3)) (.fork (.leaf 0x1f955d7d749) (.leaf
      (words [0xe01f787dc1f507cd, 0x8b562d3ca6820447, 0x798da535c8c792e7, 0xc3fc8ed03a5cdf13,
      0x87a61e174040e0ff, 0x4d9ad66a59a461fd, 0x1f8979]))))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cf4b3b)
      (.leaf 0x19c753114be52e14a44fa93863388c8d31f8c2b284c95923d48331f3c7a7))
      (.leaf 0xb622d60b4e2d109bf)) (.fork (.fork (.leaf 0x15ef323cc71)
      (.leaf 0x5d20c903218c731f107c2))
      (.leaf 0x19a15d1d71944a50523ff8ffc3fe8ec53230c7f30f4b602d487dd1f280cd))) (.fork (.fork (.fork
      (.leaf 0xb4d23d4891) (.leaf
      (words [0xcd1f107c21de40c1, 0xb442bd47dc1f607, 0x230c7c31c8c702d6, 0xc44a4d743240c8e3,
      0x87261c186c5da516, 0x19a4621187c61e9]))) (.leaf 0xfcb3a7cc47)) (.fork (.leaf 0x19ab413d011)
      (.leaf 0x19995d0d71931f4909)))) (.fork (.fork (.fork (.fork (.leaf 0x7e85f9f)
      (.leaf 0x10123b98dfb3220c7c31ccb4d24007e01f607c1041c0c1)) (.leaf 0x66c4b9829b0107)) (.fork
      (.fork (.leaf 0x171b3b9ced3) (.leaf 0x7cf)) (.leaf 0x1133320cb57))) (.fork (.fork (.fork
      (.leaf 0x5864a63) (.leaf 0x5c3d13844d913044b912c320cc7b2d640c1))
      (.leaf 0x668561f5860d6931c09f51f540c3)) (.fork (.leaf 0x1f9758dd625)
      (.leaf 0x5c650154020ffa3f2cece36c4d60320cc742d64b4c27788b01f807d71f30106))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x44b5129) (.leaf
      (words [0xd21f247c11d400c3, 0x8191f847d61f507, 0xbc8a7025108ec20a, 0x531ccb602d3cb4c2,
      0xdf73594c8d3218c8, 0x9161e3c28ee73b78, 0x833589a61d98475d]))) (.leaf 0x19c066d8dbb2d80908))
      (.fork (.fork (.leaf 0x5d9cda7) (.leaf 0x45c0d743240c862e20085))
      (.leaf 0x5cfd1764504d793240c8f2d6490c23b47de1f5c7cb1f140cd))) (.fork (.fork (.fork
      (.leaf 0x186b24cc8ff) (.leaf 0x5d2561f44d10043fc0d783240b612bc89f5))
      (.leaf 0x10623cd8cde2ec8832)) (.fork (.leaf 0x1999459513d) (.leaf
      (words [0xd81f587cf1f0c106, 0x49f523207e01f707, 0x11cb4f2bd4a62298, 0xf3240c8831f0c713,
      0xee637a8de63784da, 0x9513a44d10063fc8, 0x620d617584916a45, 0x797de53668199c]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x3c2c807) (.leaf 0x62115ef37e8c9131f0a601f807d81f587cd030c085))
      (.leaf 0x19995d0c8fe23dc8ea)) (.fork (.leaf 0x15ef404cff5)
      (.leaf 0x5c4512737e8c913238c8631c4c282d88b5a2d3c8fb1f7c7d81f58779041c0c3))) (.fork (.fork
      (.fork (.leaf 0x17512e64b53) (.leaf
      (words [0xe11f647c9041c0c3, 0xcc2929d09e120887, 0x798c863210c8231c, 0xc5d90f313c28ee73,
      0x19b]))) (.leaf 0x19c666f184758f55e546450123b74ea13580c8e277c7e3)) (.fork
      (.leaf 0x1fa16255875) (.leaf
      (words [0x71f3c7c41d44085, 0x4c8831f0b8929808, 0x5c1131410cde6324, 0xb61e17645d091794,
      0x7e259ab669199])))))))

/-- A part of `db6_9`. -/
def db6_9_33 : Bank ℕ :=
  .fork db6_9_31 db6_9_32

/-- A part of `db6_9`. -/
def db6_9_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f547d3) (.leaf 0x61fc7d7))
      (.leaf 0x27c09e627709c826f875d)) (.fork (.fork (.leaf 0x1e712ec4b89)
      (.leaf 0x6680ed13218c731f807d61f080c3))
      (.leaf 0x671976858f50153fc0c883218b622d3883220b47dd1f0c0c1))) (.fork (.fork (.fork
      (.leaf 0x13e120a47b1) (.leaf 0x57b513040190043fc0daf35e0c912d34b1d2bc87e01f307c3))
      (.leaf 0x5da08fa23d88f41f380c1)) (.fork (.leaf 0x174b4124ffb)
      (.leaf 0x162b324cc7d23b07d71f307c1041c087)))) (.fork (.fork (.fork (.fork (.leaf 0x52f54b9)
      (.leaf 0x16294138f163b2cde73594c7330ccb07277494720647c1))
      (.leaf 0xce03358cae3290c9a29c0a6629709c7221875a)) (.fork (.fork (.leaf 0x11293b3cea1)
      (.leaf 0xde035d4085)) (.leaf 0x5cfcec4323cc352d847e1))) (.fork (.fork (.fork
      (.leaf 0xea127c49dd) (.leaf 0x66a99a558a561d578d0043234c8831cc7e11f647c204200c1))
      (.leaf 0x19a561ad04c40e0f263ba0ee43b68eca30f0c352c409e4276c8c922fc087)) (.fork
      (.leaf 0x20cd4fad3d5) (.leaf 0x66918775d317485d0d73e3798da731f4c702d10931201c7c2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3364cd7) (.leaf 0x18824138c7322b87cb1efc107))
      (.leaf 0x19c0625176858f0a87)) (.fork (.fork (.leaf 0x19b7334cc8d)
      (.leaf 0x19a05848df437a8daf30a47d7)) (.leaf
      (words [0xe31f2c7c31d440cd, 0xca7724c490823d47, 0xb94de631f4b882d0, 0xa61d186d57b4ff03,
      0x666187])))) (.fork (.fork (.fork (.leaf 0xffb23ec8bd)
      (.leaf 0x5d58db035e0c8731d0108032c086)) (.leaf 0x611d7603ff8ed23240c7831c8b4e2d307d4)) (.fork
      (.leaf 0x161d45d511f) (.leaf 0x413904440490043fc0fcb3b94dea36bcd653218c7229809e91dec109))))
      (.fork (.fork (.fork (.fork (.leaf 0x14c3)
      (.leaf 0x113635e0c8d3218c8431ecb5a2d347d81f587cd0304085)) (.leaf
      (words [0x4429d08fa1f487cf, 0x8cde3224c792d88b, 0xd5962a36bcda7338, 0x661b176a5d917595,
      0x830989a624187]))) (.fork (.leaf 0x18813c9ced9)
      (.leaf 0x17555864c9331f4c712d4c8eb1f887cc1f147c21dec107))) (.fork (.fork (.fork
      (.leaf 0x37bcb99) (.leaf 0x5d2106241390123b68c923240c7c31e8c732d587d71f387cc1f081070304084))
      (.leaf
      (words [0xd51f0c75a1d480c3, 0x890b23fc8921f747, 0xd74b432bd0a6327c, 0x931c4c2b2e38b622,
      0x61757b4de73238c8, 0x1]))) (.fork (.leaf 0x1e5d5d55741) (.leaf 0x16285878c7531c07c5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66)
      (.leaf 0x113a4038ec43580c8e3234c8930d07d90304087)) (.leaf 0x14ba4e392623218901)) (.fork
      (.fork (.leaf 0x113b3234c49) (.leaf 0x17483240c8631ecc732d807cc1f107c2))
      (.leaf 0x163d4020ff032187dc1f0c0cd))) (.fork (.fork (.fork (.leaf 0x1f952094811)
      (.leaf 0x161c5848c872d147cd041c0c1)) (.leaf 0x31c0c6e2d0c8f01f147c0)) (.fork
      (.leaf 0x199940ed00f) (.leaf 0x162b4110ffe3b44ea13a5cd6031d0c342d38b1d1f840c3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x66a59a5) (.leaf
      (words [0x9120a08191f2c753, 0x90e24208fe23d88, 0xd58b4e29d0a70251, 0x32e80b9c2d98b602,
      0xdf736c4da5324cc8, 0x186d5d24]))) (.leaf 0x19a46668c9324287de)) (.fork (.fork
      (.leaf 0x16353cb4ec9) (.leaf 0x6690de732247cf1f30087)) (.leaf 0x66a173f))) (.fork (.fork
      (.fork (.leaf 0x493c9ff) (.leaf 0x5d2161c3240c7c31cc7e11f081080304087))
      (.leaf 0x19c65db97685908c891f340c3)) (.fork (.leaf 0x1e5f58a5613)
      (.leaf 0x66b587f58a4ffc3fc8ec535bcc923240c7130f4b9e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x405d013) (.leaf 0x170f588cd643230c8731f8c7c2d80a7424ec8f61f547ca030c084))
      (.leaf 0x12b84ab8d7d2c909f8)) (.fork (.fork (.leaf 0x15d93694d9b)
      (.leaf 0x19b0448111f40e100a40250063b24de135d0d6e35a8c903234c462c687e3))
      (.leaf 0x173f578cc8231c0b621f8c7d70334087))) (.fork (.fork (.fork (.leaf 0x162124f48ed)
      (.leaf 0x162935e0c902bc87e2)) (.leaf
      (words [0xf323d48eb20cc0cb, 0xc7030d4c292d24a, 0x5d8c8d31f8c7c31d, 0x64df13783b24eab3,
      0x5db96394fa538]))) (.fork (.leaf 0x187b45cd139) (.leaf 0x44c90063224c821f640cb)))) (.fork
      (.fork (.fork (.fork (.leaf 0xdaf1f4c779)
      (.leaf 0x61bcdfa3240c883214c7c31e8c73311caf21f887d81f287c21dec0c3)) (.leaf 0x16165848a61))
      (.fork (.leaf 0x15d94004ff1) (.leaf
      (words [0xca1f207c0041c087, 0x8eb22e88b81f807, 0xc6ca7029808f623d, 0x731c4b562d48b502,
      0xed437d0deb324cc8, 0xc11294498ffb3b58, 0x66c19aa669987544])))) (.fork (.fork (.fork
      (.leaf 0x16292e74b43) (.leaf 0x5884dec31ccb9429a09011f1077b041c0c3)) (.leaf
      (words [0xde1f607d61f0c0cb, 0x890a22e88b822b87, 0xccb5827a89de276, 0x83218c8431f4c493,
      0xed835b8d64324cc8, 0xd912e4028ee73b70, 0x625161257b514344]))) (.fork (.leaf 0x1e6d623d871)
      (.leaf 0x44acffc3b40e9731e8b4f2c6c7cd))))))

/-- A part of `db6_9`. -/
def db6_9_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f9)
      (.leaf 0x323cc893208b1b2bd48280304087)) (.leaf 0x44f90123b98c8e2d887df)) (.fork (.fork
      (.leaf 0xf37337cc35) (.leaf 0x174d587561740390043590c8531e4c731f347c2041c0c3))
      (.leaf 0x58f55e54020ff032187ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0x176b20bc7cb)
      (.leaf 0x11283ff0c7f31e8b4e1f3c0c1)) (.leaf 0x545950c2cf8a12)) (.fork (.leaf 0x1845403d00d)
      (.leaf 0x187e58a15e54020ff01f0c0cd)))) (.fork (.fork (.fork (.fork (.leaf 0x5d65757)
      (.leaf 0x3b98dfa3230c872d80af522b87e01f70107030c087)) (.leaf 0x45910382e20805)) (.fork (.fork
      (.leaf 0x15db3b4cec9) (.leaf 0x8fe1f080cd)) (.leaf
      (words [0x602c1c90a23ac7d6, 0xd783234c8931c4b, 0x20ffd3fe8ff03b9, 0xd5cfd01640510124,
      0x186])))) (.fork (.fork (.fork (.leaf 0x40549e9)
      (.leaf 0x19ac66a97545d1170f57b4c8d31f0c7329d0a621f847d91f3c7c2041c0c1))
      (.leaf 0xc923240c7e31f0c71)) (.fork (.leaf 0x186b586d5e5) (.leaf
      (words [0xdc1f307c81f0c085, 0x4c2b29d88c522f07, 0x7a8d7835a8c8c31e, 0xc404500a3fd4e9f3,
      0x7585d517405c6504, 0x794d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xee03b78edc3b68ed8) (.leaf 0x58d962c58896183fd8eca31d0c722d247c2))
      (.leaf 0x620987861b8c8324007d4)) (.fork (.fork (.leaf 0xffb3694d6f)
      (.leaf 0x6115136447d0073240c7e31f0b601f30084)) (.leaf 0x3b90ed0323cc8330a47e1))) (.fork
      (.fork (.fork (.leaf 0x114124348c9) (.leaf 0x620570f35d0c7d30a87d704200c3))
      (.leaf 0x5d852ba495cd762d3c9fa)) (.fork (.leaf 0x175345f5129)
      (.leaf 0x61dd6123ffcde636bcc7c311c9e91f287c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8f51f24751) (.leaf
      (words [0xd31f347c20304085, 0xcb4d29a88c81f607, 0x224c8631f0c73311, 0xb45a914337c4c903,
      0x9a061f98785d0d62, 0x19aa6691]))) (.leaf 0x19c667119c0)) (.fork (.leaf 0x1f993cbcf1b) (.leaf
      (words [0xeb20147e1041c0c3, 0x4b4c29c0a6024ec8, 0x7d0c8d31fcc7130a, 0x44890123b40dfb3,
      0x7e2586a5d6d74])))) (.fork (.fork (.fork (.leaf 0x11272d3cb1b)
      (.leaf 0x19a05d24a741f807c41f080c1)) (.leaf 0x93d24cc753)) (.fork (.leaf 0x20cd5db5759)
      (.leaf 0x19a461e175a5d617545d4974058b962c37b0c7b29a881920447cd1f107c2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e34b89) (.leaf
      (words [0xd61f287790304084, 0x88b9224c8281f607, 0xc209e4271c9bd240, 0x43580c8630d0c2b2,
      0x673cbcec43a5cd6, 0x44ed]))) (.leaf 0x44f913444a912035d09f1)) (.fork (.fork
      (.leaf 0x5d14c7f) (.leaf 0x188137e8c90321c7c41f08107))
      (.leaf 0x19aa3fc0df63244c832d0ca601f747cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0xe9522e48af)
      (.leaf 0x585d16a3b14de735e0b8e)) (.leaf 0x8309f9679a8cd5)) (.fork (.leaf 0x1e5d4135039)
      (.leaf 0x61dd87061a962c58851343798daf35d0c7030fcb592980084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fcc085) (.leaf
      (words [0xf61f847cc0304085, 0xcc472d58b5229808, 0x5a8c8231f0c7b31c, 0xb58a561d585d5ed4,
      0x9985d617545d2971, 0x7955]))) (.leaf 0x18455c64db9)) (.fork (.fork (.leaf 0x17553c9cecf)
      (.leaf 0x106)) (.leaf 0x18475d4d12a3b68ed337e8c8231c4b612d58b4627787e11f587d41f04107)))
      (.fork (.fork (.fork (.leaf 0x61aca63) (.leaf 0x5d20c903218c7c31ecc731f081080304087))
      (.leaf 0x15db369cc7b31d0c72)) (.fork (.leaf 0x18755d4570f)
      (.leaf 0x199b61fced03798c8d2e78b881f84106))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1192464118e463118a) (.leaf
      (words [0x741f847c11de80c3, 0xcc342d40b4c2c20a, 0x578c8d31f0c7831c, 0x44138ed437e8d603,
      0x83320c261a974]))) (.leaf 0x7781d68750)) (.fork (.fork (.leaf 0x7994de1)
      (.leaf 0x5c6cde735bcc7c1f081070304087)) (.leaf 0x173f5878b6224c48ea1f5c0cd))) (.fork (.fork
      (.fork (.leaf 0x1e5324ec931) (.leaf 0xc903234af2)) (.leaf 0xb07276c8af)) (.fork
      (.leaf 0x19c7463513b) (.leaf 0xff63fc8eca31c8c6e2d147c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40dc805) (.leaf 0x4488c722d189f427c87d71f040cb)) (.leaf 0xc2a2720890222075c)) (.fork
      (.leaf 0x1629414cff1) (.leaf 0x5c4562b58610123b68d5e324cc7d31c47e01f5c7cb041c0c1))) (.fork
      (.fork (.fork (.leaf 0x18752e54b5d) (.leaf 0x58fd0623c90d5f31c0c6e2d149de22c87c0))
      (.leaf 0x44d900a3b78c8832189041f4c0cd)) (.fork (.leaf 0x1e5d66ad99b)
      (.leaf 0x18815d6174e5d3162244c0de631f0c7229808071f5c7cf1d440c3))))))

/-- A part of `db6_9`. -/
def db6_9_36 : Bank ℕ :=
  .fork db6_9_34 db6_9_35

/-- A part of `db6_9`. -/
def db6_9_37 : Bank ℕ :=
  .fork db6_9_33 db6_9_36

/-- A part of `db6_9`. -/
def db6_9_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1eec7b7)
      (.leaf 0x58a56123798c8e3210c7430a48191f5c0cd)) (.leaf 0x1f8b797de55)) (.fork (.fork
      (.leaf 0x6fbcb8f) (.leaf 0xde13380c712e2cb562d20a69298090823f88f4224c8871f140c3))
      (.leaf 0x176e5da1134404cff13ba0eda3580c8d31e8c712d8c90f20a47cc1f0c0c1))) (.fork (.fork (.fork
      (.leaf 0x12531f3c7a1) (.leaf 0x6680db03244c893210b5c2d607e01f500cb)) (.leaf 0x402c9dd))
      (.fork (.leaf 0x174140ecffb) (.leaf 0x58acc7431cc107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f9d3e5) (.leaf
      (words [0x1f547cc1f140c3, 0xa70242890424089, 0x1e8c782e80b9c29d, 0xe3c90ed237dccd83,
      0x62057645878ff]))) (.leaf 0x3388832)) (.fork (.fork (.leaf 0x103b3c3ce97) (.leaf
      (words [0x1327947dd041c0cb, 0x8c7431c8c6e30fcb, 0xb84db0369cd6a31f, 0x45d557194048ffe3,
      0x797d87]))) (.leaf 0x20c883199b36269894621d76e59080c1))) (.fork (.fork (.fork
      (.leaf 0x35949df) (.leaf 0x5d515e34480c8931f0c733124b592d3490a1f3c7c2041c0c1))
      (.leaf 0x19bc62417645d8175e5d710584159054400cff9)) (.fork (.leaf 0x15db4dfd37b)
      (.leaf 0xc913208c7d31b80c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x321cc83) (.leaf
      (words [0xf623b08c41f3c0c1, 0x8b422c6c90a24208, 0x1ecb602d64b522d3, 0xd44dd1283234c893,
      0x624113]))) (.leaf 0x66c98865d6962e37e8a71)) (.fork (.fork (.leaf 0x189b338cc89) (.leaf
      (words [0xde1f547cd1d700cb, 0xa60272490a20647, 0x7d0c8f321cb0729d, 0x1586104e3c58dfa3,
      0xe5562058455d5171, 0x1]))) (.leaf
      (words [0xd81f2c7c31d4c0cd, 0x889120648051f707, 0x9d0a6024c48fe23d, 0x22e80b4e2d10a772,
      0xdf73780c903224c8, 0x317494048f193ba0, 0x66cd99c62])))) (.fork (.fork (.fork
      (.leaf 0x3f748bf) (.leaf 0x79559ad61fd629464113244c112b447cffc31c0b9c2d809081f387cc1f0c0c1))
      (.leaf 0x19b762348281f747ca1f0077a)) (.fork (.leaf 0x15ed44ed121)
      (.leaf 0x40490043fc0ee530f4b562d08b132c1c9e9)))) (.fork (.fork (.fork (.fork (.leaf 0x12b7)
      (.leaf 0xeda3b38d783234c7b1f340c1)) (.leaf 0x17195764da5)) (.fork (.leaf 0x18773c74ed9)
      (.leaf 0x58ad6193224c7c31c48ea1f807c4041c0c3))) (.fork (.fork (.fork (.leaf 0xc5b2cbcaf3)
      (.leaf 0x20cc83199b358a4b612d0890d24008f6))
      (.leaf 0x20c967059a05d7cdf03224c7931c4b99241090023e87dd1f547cf1f0c0c3)) (.fork
      (.leaf 0x19ad5d4d71b) (.leaf
      (words [0x621f747c50334087, 0x8c8331ecc7031b8b, 0x3900c4028eda323, 0x544e113640590144,
      0x184557b55e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27f89fc27e89f8)
      (.leaf 0x44ecd5f3234c863208b592bd48290304084)) (.leaf 0x1118443910435d88c3)) (.fork (.fork
      (.leaf 0x112931e4c47) (.leaf
      (words [0xdc1f587cd1f040c3, 0x8b582d58a621f8c7, 0x218c8531ccb992d9, 0x458a4f183c58f143,
      0x87661d18455d0563, 0x1e5d79559aa61e1])))
      (.leaf 0x5d9112c44a90003ff8ed13690c7f2d307cc1f280c3))) (.fork (.fork (.fork
      (.leaf 0x19b7208c7dd) (.leaf 0x5794c903210c7c31e0b602d60b4d2d1090424087dc1f347c50304085))
      (.leaf 0x44c900b4018eda3208b56)) (.fork (.leaf 0x188b415d007)
      (.leaf 0x61b173e5c6562b579513041390043780da731f4c742d4cb0729807e01f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6265897)
      (.leaf 0x1f967e4174f58d56214138dfa37dcc732e70a7422b88191f3c7c1041c0c1))
      (.leaf 0x625976a58f8a87)) (.fork (.fork (.leaf 0x161d3c64ecd)
      (.leaf 0x620587b578d17445c116c44d913444c111f)) (.leaf 0x173f5c6cee527787e1))) (.fork (.fork
      (.fork (.leaf 0x117329ac9f5) (.leaf
      (words [0xd91f081080304087, 0xa6024288c41f787, 0x1ccc3c2d58b1029d, 0x323cc863208c7a3,
      0x13b40510123b6cde, 0x188c5d3561d585d]))) (.leaf 0x66d90043b60c4927c07d7)) (.fork
      (.leaf 0x19ad58a55ed) (.leaf 0x19ad61fd7573ffced03578c923240c7130ccb9e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4004fff) (.leaf 0x576d1263214c7330ac7cd1f080c3))
      (.leaf 0x3cd0f2a357cb0627688ae)) (.fork (.fork (.leaf 0x117737dcd79)
      (.leaf 0x19b066718473780c903234b582d10085)) (.leaf 0x173f31d47d71efc0cd))) (.fork (.fork
      (.fork (.leaf 0x53ec945) (.leaf 0xc903224b582bc87e2)) (.leaf 0x48e4d893174c29)) (.fork
      (.leaf 0x187745cd131) (.leaf 0x61dd6123ffcde636bcc47)))) (.fork (.fork (.fork (.fork
      (.leaf 0x32247d7) (.leaf 0x170f3b4cd783234c85311c8f71f5c0c3))
      (.leaf 0x189b338cb5c241082e20b00cb)) (.fork (.leaf 0x1269403cfdb)
      (.leaf 0x58ad61931d0c7129b4107))) (.fork (.fork (.fork (.leaf 0x5814b49)
      (.leaf 0x1748379cc903218c8229d07e11f587cc1f107c2)) (.leaf 0xbb3224888820b4778)) (.fork
      (.leaf 0x1e5d621d86b) (.leaf 0x170f44d91343b3cc863210b5a2d607d5))))))

/-- A part of `db6_9`. -/
def db6_9_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x231c8c5)
      (.leaf 0x6681847584913a4014de6324cc8c30ccb602d607e01f5c778)) (.leaf 0x44d10083b70c842d607d3))
      (.fork (.fork (.leaf 0xed331ecc35) (.leaf 0x20c283019bd66b19aa6674df42e9ca6c2510818))
      (.leaf 0x832189462057573b14df7320cc7d2e70a7023f87cb0304084))) (.fork (.fork (.fork
      (.leaf 0x174d20447cb) (.leaf 0x66919a057bcd793244c8631f0c7b2bc88191f340c1))
      (.leaf 0x3b14d61)) (.fork (.leaf 0x176d4195001) (.leaf
      (words [0x101f307c204240cd, 0x8c7831d0c3c2d34b, 0xfe8fcb3a54dae31f, 0x25d2170f57b55e53,
      0x66a975]))))) (.fork (.fork (.fork (.fork (.leaf 0x5d15741) (.leaf
      (words [0x71f487c81f0477b, 0x90e24208fe23d08, 0x214c792d98b602d3, 0xb584cda7324cc863,
      0x86c5d317405c3d62, 0x79f8966a59a46229, 0x20c27e]))) (.leaf 0x83320c23c90df735d8d6c2e80a74))
      (.fork (.fork (.leaf 0x14a53b24ebf) (.leaf 0x61d87d71f107c2))
      (.leaf 0x668d86e5cfd6293234c701f847d61f08107))) (.fork (.fork (.fork (.leaf 0x3fc49eb)
      (.leaf 0x57bd13644d111f3590c8d23ac7e1)) (.leaf 0x40249db24008911f847c91ef8086)) (.fork
      (.leaf 0x175358bd5d9) (.leaf
      (words [0x5c27d48c81f780c1, 0xcb8a2e20a6a2978a, 0x798de231f4c74311, 0xa4595129447cdec3,
      0x8455d5d617463516, 0x9187e61dd87261c1, 0x7e259a666])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xeae3ab0eaa3aa0ea6) (.leaf
      (words [0xbc1f847cf1f280c3, 0xcb522c44af227c08, 0xcbcede3b50d5f31f, 0xe3ff0ffa3fd8fcb3,
      0x5d915db4028ff]))) (.leaf 0x589961c5848c73)) (.fork (.fork (.leaf 0xf2137d4d5f)
      (.leaf 0x32400c1)) (.leaf 0x61d974d5d2973f5879139413900f401cffd3224c3d2d74a6a27848ba)))
      (.fork (.fork (.fork (.leaf 0x112f23ec8c9) (.leaf 0x830988a61cd7615d25743379cc75)) (.leaf
      (words [0xe11f607c41f080cb, 0xc9e026fc82e20b07, 0xd60b532d24b1a2bc, 0xf3378c8d31e0c352,
      0x5ed3fd0ec836bcd5, 0x18906235]))) (.fork (.leaf 0x174b45c5127)
      (.leaf 0x61dd612449903e3798daf311c9f3)))) (.fork (.fork (.fork (.fork (.leaf 0x1d1b) (.leaf
      (words [0xd21f0c77904240c1, 0x8b602d0ca6a29807, 0xd54dec37a8c8c320, 0x6668d998620587a5,
      0x797d9a]))) (.leaf 0x46211864611182)) (.fork (.leaf 0x19bb3cc4ee9)
      (.leaf 0x625575e5c3cda7321cb4c24047c9))) (.fork (.fork (.fork (.leaf 0x10092d64b13)
      (.leaf 0xc9032347e11f080c1)) (.leaf 0x66c19aa44f503e37c4d6f30f4a6022f87dd)) (.fork
      (.leaf 0x1fa35dbd751) (.leaf 0x17554498c7b311cc332e78b9322447cd)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d70b5a2d60b56) (.leaf 0x671d517419d0113fb0fea3f9890f))
      (.leaf 0x3ba8ee03b58ecc35909dd)) (.fork (.fork (.leaf 0x16353354c71) (.leaf
      (words [0x47224c82e20187e3, 0x8b4229d0a5e29709, 0xe50b922e3cb612d1, 0x566c562b586cde72,
      0x20c67e25e5]))) (.leaf 0x10083fc0c8631f4a6024c47dd1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x31cc8f1) (.leaf
      (words [0xe01f3c7c81f0c0cd, 0x4c8731c4b5224207, 0x6c4da535e0c90323, 0xf3ff0ff23b40df13,
      0x5db45c112a44a511, 0xbd75e5d497405cf9, 0x79a9e64667187f61])))
      (.leaf 0xd6a311cb092bcc9e622e8085)) (.fork (.leaf 0x19b9416d00f)
      (.leaf 0x61e916441390444108de63214c3d29809e924087d6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b3c0c3) (.leaf 0x41390123f2cdfa3578c8331f4af51f807cc1f080c1)) (.leaf 0xde63788de0))
      (.fork (.fork (.leaf 0x17493c64ed1) (.leaf 0x66840cd))
      (.leaf 0x5db976437e8c8e3218c7a30a4b622d80b522d087dd1f5c7ca04200c1))) (.fork (.fork (.fork
      (.leaf 0x5d1ca61) (.leaf 0x17483240c8631f0c7b31cc7cf1f081080304087))
      (.leaf 0x668561f31e4c702d087d51f0c0c3)) (.fork (.leaf 0x20c758f562b)
      (.leaf 0x66918775848de63784c9031c4c29))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x116a45a11664591162) (.leaf 0x188458755e53214a7624087d6))
      (.leaf 0x83220be37dcb9c29c0944)) (.fork (.fork (.leaf 0x188337dcdb1) (.leaf 0x199f))
      (.leaf 0xc4930d4b1b))) (.fork (.fork (.fork (.leaf 0x189525648ff)
      (.leaf 0x17485878de03240c8d2bc8108)) (.leaf 0x18475da17645d78ffe3b48c923220c711f3c7cc))
      (.fork (.leaf 0x19ab45e5141) (.leaf 0x9f51f587c2030c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fec7cf) (.leaf 0x17585d3974c5d1174231e4b6223f88ea1f300c3))
      (.leaf 0x58ad61323ac819201c753)) (.fork (.leaf 0x161b40f4ff7)
      (.leaf 0x44b912c3230c8231e4c6e2d60b562d3490b23ac7d51f140c3))) (.fork (.fork (.fork
      (.leaf 0x6174b5b) (.leaf 0x5d20c9029d07e11f587cc1f107c2))
      (.leaf 0x163d3fd4f363cd4e9f35c8d6430acbb2279895b20c882d1f0c085)) (.fork (.leaf 0x20cd625587f)
      (.leaf
      (words [0x101f5c7cf041c0c3, 0xa76299893c23d08, 0x244c7c2e78b9c2e2, 0x245d113544c0df13,
      0x7585d3974c5c4562, 0x18816115])))))))

/-- A part of `db6_9`. -/
def db6_9_40 : Bank ℕ :=
  .fork db6_9_38 db6_9_39

/-- A part of `db6_9`. -/
def db6_9_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2068818)
      (.leaf 0x6114ee53b60c8d32147d7)) (.leaf 0x4420fdc3ac07af)) (.fork (.fork (.leaf 0xd73311cc29)
      (.leaf
      (words [0xce1f287c41f080c3, 0xca6023d87e01f507, 0x1f8c7c31ccb602d5, 0x3590c8c3218c843,
      0x9a061e562a58a4df, 0x19a86699]))) (.leaf 0x19c4624163d46290083fc0c9131bc7cb1f0c0cd))) (.fork
      (.fork (.fork (.leaf 0x15ef1f7c7c1)
      (.leaf 0x5c651264018ffc3fc8ed03694d78324cc8331ec7e31f807cd)) (.leaf 0x4f993dc2cc0a04)) (.fork
      (.leaf 0x17514125003) (.leaf 0x17552e787cd0304087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x161a58616165851612)
      (.leaf 0x79d189262298715da975e5d0570f585cda7324cc8531e4b662d3090e23d07d9))
      (.leaf 0x118c4608df837b8de435ccd6c3588b1a27b88c2)) (.fork (.fork (.leaf 0x116f3c5ce9f)
      (.leaf 0x66a8ece379c7c41f080cd)) (.leaf 0x19ab3240c8c))) (.fork (.fork (.fork
      (.leaf 0x3b649dd) (.leaf 0x16285874107)) (.leaf 0x10093fc8c8c31fcc70276c7e1)) (.fork
      (.leaf 0x189954554bd) (.leaf 0x18775848de636bcc702d087dc1f087be))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35e4d73) (.leaf 0x10043b70d5e3234c893208c7d1f847cc1f2c1070304087))
      (.leaf 0x37e8df03798c2b)) (.fork (.fork (.leaf 0x830ccd9)
      (.leaf 0x15e33ff0ff23fc0de63234c8731c47c304180cd)) (.leaf
      (words [0x4c24cc8ae1f8c0cd, 0x4c7d31e0c712d80b, 0xfd8ff53b14de1322, 0x957b512444890083,
      0x61b576])))) (.fork (.fork (.fork (.leaf 0x1013242c8bb) (.leaf 0x3240c7e31f0af2))
      (.leaf 0x403cc8d30ccb61)) (.fork (.leaf 0x171144e5127) (.leaf 0x4048ee632447e0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d040c1) (.leaf 0xd7431ecb622d60af21f340c1))
      (.leaf 0x1f967e49e6d797de5566f19b6668574c2e4894724289092044109)) (.fork (.leaf 0x18913cc4ee1)
      (.leaf 0x67199c05db964232247e1))) (.fork (.fork (.fork (.leaf 0xed12d34b07)
      (.leaf 0x19a43240c7c31ecc722d807e21f807dc1f507c20304085)) (.leaf
      (words [0x2c20187cf1d4c0c3, 0x890423e8893221c8, 0xd10a6a298ca6024c, 0x23784c8931e4b622,
      0x8785d7d75837b0de, 0x71f9a669189061f5, 0x82f9fa07e]))) (.fork (.leaf 0x1e715da5741)
      (.leaf 0x17575c456293c58ee536c4c8c3220c742d70b5a23d87e31f807d21de0087)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2bd4af3)
      (.leaf 0x44ecec4357cc863208c342c44b08271c89120a07d90304084)) (.leaf 0x1f707d21f207be1de075b))
      (.fork (.fork (.leaf 0x12bb337cc53) (.leaf
      (words [0x601f5c7c41f040c3, 0xcba22e70b6029c0a, 0x780c8531f0c7931c, 0x62057584010ffe3,
      0x19b]))) (.leaf 0x19a34020ff03244c8629809081f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xa6724ec887) (.leaf 0x187861d186c5848c92321ca601f4c7cd1f140cd))
      (.leaf 0x5db976831e8b4e2bcc7ca1f200c1)) (.fork (.leaf 0x19a3410d011)
      (.leaf 0x41390444048ffe3a5cc8d31e8c74311cc3f30d0b4f2c1c7e11f10106030c084)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7951e52) (.leaf 0x357caf20304084)) (.leaf 0x4ae0d7d2c909f8)) (.fork
      (.fork (.leaf 0x170f3b84ecf) (.leaf 0x19a458a4c8923f87d81f3c7cc)) (.leaf 0x117045988c4)))
      (.fork (.fork (.fork (.leaf 0x4e3ca09)
      (.leaf 0x666d621584cdec37a8c903230c8631f0c7b31ccb6029a87e01f081070304087))
      (.leaf 0x17565d3174231f8c7c23d87ca)) (.fork (.leaf 0x1e75590d613)
      (.leaf 0x18775848de63784c7130a4a6124c8818))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10664191062418105e) (.leaf
      (words [0xe01f547c5030c084, 0xcb4f2bd48ec20a47, 0x24cc8e321cc792e7, 0x85c3cf3937dcd643,
      0x830d74]))) (.leaf 0x163c58c8d9b2d088ea)) (.fork (.fork (.leaf 0x171b36ecda7)
      (.leaf 0x66c11643b10d753240b60)) (.leaf 0x5cfd5ef2d888051f8c7d71f000cd))) (.fork (.fork
      (.fork (.leaf 0x174924f48f5) (.leaf 0x199c6669748587cde035e0c902bc87d4))
      (.leaf 0x58f137a4af524f4488ff63b28cd931c0c6e2cac95b23b87c4)) (.fork (.leaf 0x18914625139)
      (.leaf 0x61dd6123798daf3244c47)))) (.fork (.fork (.fork (.fork (.leaf 0x3b3c7c9) (.leaf
      (words [0x472d5caf523200c3, 0xcc883214c7b31ccc, 0x1bd61c450113a447, 0xa66919a0667999c6,
      0x19a]))) (.leaf 0x620187632187d71f480cb)) (.fork (.leaf 0x15e54034ff1) (.leaf 0x5d4c7cd)))
      (.fork (.fork (.fork (.leaf 0x173f2e3cb4d) (.leaf 0x170f3218c7831ccb4c1f707d21f2077b041c0c3))
      (.leaf
      (words [0x5b1f8c7c31d4c085, 0x4c332ecc9ea27909, 0xfc0d743220c7d312, 0xd5849193447d0653,
      0x87d59c666f163]))) (.fork (.leaf 0x1f8961fd87b) (.leaf
      (words [0xf6206c7d71f080c1, 0xc7a31c8c70251c8, 0x358cae3290c9a31f, 0x44488ff235d4ce03,
      0x62b588961845bd12, 0x1])))))))

/-- A part of `db6_9`. -/
def db6_9_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931)
      (.leaf 0x3248c903230c8231f0af50304087)) (.leaf 0x11784130f202e70819)) (.fork (.fork
      (.leaf 0x10053214c3d) (.leaf
      (words [0xd31f347c11dec0c3, 0x890c203c8071f8c7, 0x988a5e2778947243, 0x12d64b562c1ca6a2,
      0xc7330a4b8a2e20b6, 0xc4de23784d5f3224, 0x4048f163b98ed837, 0x7d61d962a587904e,
      0x5e5d66b19aa66718, 0x1f927e2]))) (.leaf 0x189461e186e5c450083b70c8423f88331f887cb1f100cd)))
      (.fork (.fork (.fork (.leaf 0x188120647d3) (.leaf 0xc8631f0c732bc87c2))
      (.leaf 0x176844ad0003ff0ed41f2c0c1)) (.fork (.leaf 0x18774115005)
      (.leaf 0x5c6562b58491213ff8fcb3b38e953210c7c31d0c3f2d88b4c2c4c7e01f307c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x187261c186e61b186a) (.leaf
      (words [0xde276893c2040107, 0xeda3b60dec30cc9, 0xcc4f213c70f0e3b7, 0x8799189161ad04e3,
      0x7e2de6]))) (.leaf 0x54193da334894f)) (.fork (.fork (.leaf 0x15ef3b9cec9) (.leaf 0x8f0))
      (.leaf 0x173f57bcc2a29d0a6a1f847c2041c087))) (.fork (.fork (.fork (.leaf 0x105329dc9eb)
      (.leaf 0x66a8c92321cc7c31cc7e2041c0c1)) (.leaf 0x4024c35276c7e1)) (.fork
      (.leaf 0x187b58755e5) (.leaf 0x61dcff13798db1324cc8731fc7dc1f307c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3c64f17)
      (.leaf 0x162c3590c8d321cc7431c8a7423b87e11f547cc1f247c51f08107030c084))
      (.leaf 0x66c19a66670c8f24307e0)) (.fork (.fork (.leaf 0x104337acd69)
      (.leaf 0x11203240c7c1f30084)) (.leaf 0x173f4020ff03218a611f847c41f000cd))) (.fork (.fork
      (.fork (.leaf 0x4974901) (.leaf 0x1135311caf21f5c0c3))
      (.leaf 0x4430ebf35acc6530acb301eac779)) (.fork (.leaf 0x176b464d127) (.leaf
      (words [0xc81f8c7ca1f240c3, 0xc72311cc3f2c448, 0xfc8fcb3240c7c31d, 0x34498fff3fe0ff63,
      0x61dd617576d13]))))) (.fork (.fork (.fork (.fork (.leaf 0x9f91e8475b)
      (.leaf 0xc863208c7c31ccaf21f080c1)) (.leaf 0x57bcd9d)) (.fork (.leaf 0x11273fecfcd)
      (.leaf 0x5c6d13440490083b40d643234c7831c4b4c1f847cc))) (.fork (.fork (.fork
      (.leaf 0x11652e24b1b) (.leaf 0x6114de73590c903208c7c31eca741f847c41f08107))
      (.leaf 0x671963d3fc0d6f2d14b1326fc95b20c882d1f7c7c3)) (.fork (.leaf 0x19a361dd845)
      (.leaf 0x66898786114c7d31c07c20304085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e84b9f) (.leaf
      (words [0xcc1f287c81f040c1, 0x8f622e889120a07, 0xd089e6271c90a240, 0x43388c8d3124b632,
      0x114044d8d7]))) (.leaf 0x53014b652b14a23640a0d)) (.fork (.fork (.leaf 0x17653364c7f)
      (.leaf 0x113844d8e973220c863210c2b2d6490023f87d41f140c3)) (.leaf
      (words [0x91f807cb1f0c0cd, 0x4c8331c4b4e29809, 0xda97485c44dfa324, 0x4624188c61e98785,
      0x7e79f8966f19a])))) (.fork (.fork (.fork (.leaf 0xecb23c48b3)
      (.leaf 0x19a337ec94724048f71f0c0c1)) (.leaf 0xee83b78ed43b289dd)) (.fork
      (.leaf 0x138544bd10f) (.leaf
      (words [0xbd22e089320647c5, 0x8b1029c0a6027909, 0xd0b9c2e3cb5c2d5, 0xb3580c8931c4c3d3,
      0xdf737c4de136bcd6, 0xe10073fd4f2e3a84, 0x415104d412503c40, 0x61dd6194619062]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1041041c087)
      (.leaf 0x6241133323cc8231f0c7831ccb622d58af21f880c1))
      (.leaf 0x5d5962e58b162a584ca7420147d51efc77b)) (.fork (.leaf 0x17633cc4ed5)
      (.leaf 0xc782d308f41f200c3))) (.fork (.fork (.fork (.leaf 0x6224a7d)
      (.leaf 0x7e25e554138f2137e8df43788b072978944)) (.leaf
      (words [0xee1f747cd1f080c3, 0xc7227849de23d08, 0xb60ecd3798d6531d, 0x358b15d93c38ee43,
      0x19a161cd74]))) (.fork (.leaf 0x18835d4d70f)
      (.leaf 0x1f8958b962c587d61b45bd16a44911223fc8c712e3881b1f087be))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x126e49b126a49a1266) (.leaf
      (words [0x9120887e11f587d2, 0xb582bd490023f88, 0x234c863214c7f2d7, 0xc6115765584cdaf3,
      0x998624188a61c186, 0x20c266e1]))) (.leaf 0x35a0c3c2c409e422e0087)) (.fork (.fork
      (.leaf 0xfcb3a7ce95) (.leaf 0x1f8b61a8c87041c0c3))
      (.leaf 0x173f5c44d793238c7130a4b621f747d7))) (.fork (.fork (.fork (.leaf 0xaf527249bf)
      (.leaf 0x1178413904840f9012403900a40210003ff8ff637e8d683590c8d27a07e1)) (.leaf
      (words [0xae1f847d61f107c2, 0xa74276c8f622c08, 0x1ccc352e70b5c2d6, 0x83c58ed43798d653,
      0x62c58856133c88f1, 0x559aa6211876611d, 0x79]))) (.fork (.leaf 0x1fa3464d175) (.leaf
      (words [0xee230c7cc1f287c2, 0xc6e2e24b1d2bcc8, 0x244c863214c7c31c, 0x23b64e973798daf3,
      0x61dd62c4018ff]))))) (.fork (.fork (.fork (.fork (.leaf 0x44947c3)
      (.leaf 0x668586a4478ff23780c9131f0c702d3cb4429807d71f080c3)) (.leaf 0xaf427188921d68752))
      (.fork (.leaf 0x163f4184ff1) (.leaf 0x162b31d0c71041c0c1))) (.fork (.fork (.fork
      (.leaf 0x65fcb67) (.leaf 0x10043240c7c29d0a601f847cc1f207c51f08107))
      (.leaf 0x19c658f500a4020edc27ac95920c882d1f0c0cd)) (.fork (.leaf 0x1f9566f59a1)
      (.leaf 0x66ad8814014ff03798daf311c7d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_43 : Bank ℕ :=
  .fork db6_9_41 db6_9_42

/-- A part of `db6_9`. -/
def db6_9_44 : Bank ℕ :=
  .fork db6_9_40 db6_9_43

/-- A part of `db6_9`. -/
def db6_9_45 : Bank ℕ :=
  .fork db6_9_37 db6_9_44

/-- A part of `db6_9`. -/
def db6_9_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dec779)
      (.leaf 0x61d8de635b8d6431f40c1)) (.leaf 0x20c967059ad)) (.fork (.fork (.leaf 0x6b0cb8b)
      (.leaf 0x795574c5d095db3b48c873210c7c31b87e11f307c81f140c3))
      (.leaf 0x19c65da112844810133fc4d78338cc8e3220b622d389591f8c7c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x462c82d) (.leaf
      (words [0xcf1f307ca1f0c0c3, 0x890b24208111f507, 0xd60b442bd4a6a24c, 0xc3788c8431f0b622,
      0x66ad9a45d30de]))) (.leaf 0x321cb5c1f600cb)) (.fork (.leaf 0x171b405cffb)
      (.leaf 0x1e6466e599b3ff8f0a3b44d5e31f0c7a31e0b4c29848f71f847cc1f240c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e6d395) (.leaf 0xf2e3b44d60321caf21f847d4030c087))
      (.leaf 0x37b0b9429a093c2040107)) (.fork (.fork (.leaf 0x10093b74e97)
      (.leaf 0x379c7c20420087)) (.leaf 0x19a35cfcc9229a87d7))) (.fork (.fork (.fork
      (.leaf 0xc5327ec9c9) (.leaf 0x19a461b574d58a561d585cc903224c7c2d8ca6b1f607d61f307c2041c0c1))
      (.leaf 0x61e18765d497483798de23240c722e38a70271c9332248779)) (.fork (.leaf 0x176d4af525b)
      (.leaf 0x3124b442c6c7c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ecc79) (.leaf
      (words [0xd61f2077a04200c1, 0x8b4d2c2090f1f607, 0x578c8631ecc342d6, 0xa58a913b3b78d603,
      0x174]))) (.leaf 0x669987a5d3962237b8a69)) (.fork (.fork (.leaf 0x6214c89)
      (.leaf 0x321ca741f707c81f1477b041c0c3)) (.leaf 0x19b0669999c66690123c64c932d887e3))) (.fork
      (.fork (.fork (.leaf 0xf37256c8b1)
      (.leaf 0x799187561bd73e37ecc923240c8c321cc712bd490c242881b1f807cc1f0c0c1))
      (.leaf 0x175337d8da7)) (.fork (.leaf 0x15e544c511f)
      (.leaf 0x61dd1333b44de636bcd7431c8c4930f0b5827a4084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x494c0c3) (.leaf 0xdfa3218c8231f0af2041c0c1)) (.leaf 0x83320c25d64df7)) (.fork
      (.leaf 0x18713c44edf) (.leaf 0x162b5864c7431c4b4e1f10107))) (.fork (.fork (.fork
      (.leaf 0x21f72a1ca7d) (.leaf
      (words [0x1b1f8c7e01f240c1, 0xca6c277890022c88, 0x1ccc292d98b622d3, 0x7357cc923240c7f3,
      0xf233c48f0a3baced, 0xb19a65d5d629585c, 0x831a0c279559b066, 0x20cc])))
      (.leaf 0x6681879611cc911f747d5)) (.fork (.leaf 0x19ab5d4d719) (.leaf
      (words [0xca1f107c21de40cd, 0x8b621f787dd1f5c7, 0x590c8e320cc7b31b, 0xa3fc0eda3b28d783,
      0x5e5404900e4020ff, 0x1]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e7)
      (.leaf 0x113a449900b3f2cd5f30d0b08)) (.leaf 0x2848a0827f8887)) (.fork (.fork
      (.leaf 0x10613374c3d) (.leaf 0x18956204df736bcb5729c09bf251090422448191f64753))
      (.leaf 0xd7835d0d72))) (.fork (.fork (.fork (.leaf 0x19a120447e3)
      (.leaf 0x795599861f187a61d187261c186c3240c7c31c80c1)) (.leaf 0x26fc9592244887)) (.fork
      (.leaf 0x1883413d009) (.leaf 0x3b90ed0321c106030c084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1890623988c6229888) (.leaf 0x176b4138dfa37dcc732e70b5229d08fa22b88191f3c7c1041c0c1))
      (.leaf 0x199861b17403780a63)) (.fork (.fork (.leaf 0x161d3c6cec9)
      (.leaf 0x66ad9a4668cde135d4c883218b4e23f88f61f480cd)) (.leaf 0x19a85cfcc8629a87e0))) (.fork
      (.fork (.fork (.leaf 0x450c9f3) (.leaf 0x668d8755d2d0134010de63234c8731ec7cd04180c1))
      (.leaf 0x187761b48ff)) (.fork (.leaf 0x19a958755ed) (.leaf
      (words [0xb220607d21f307c3, 0x8c8631f093224208, 0x798de236b8d60324, 0x13c98edb3b54ec93,
      0x88061e174a5794ff, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fdcff5) (.leaf
      (words [0xc41f087c1030c087, 0x88281f807d21f347, 0x7749c723c08ee22b, 0xf2e70b572d3cb422,
      0xd643238c863214b9, 0xbcee13b78df737d0, 0x626987661156293c, 0x1e55]))) (.leaf 0x83220a0779))
      (.fork (.fork (.leaf 0x113b36ecd79) (.leaf 0x10063ffcff23fc0d603240c8d1f80778))
      (.leaf 0x11343f2cedb320c7d7))) (.fork (.fork (.fork (.leaf 0x529c8ef)
      (.leaf 0x44a912844989f3)) (.leaf 0x44a8ffe3b48c7a2d387cc)) (.fork (.leaf 0x186b459d133)
      (.leaf 0xc7d1f887e01dec0c3)))) (.fork (.fork (.fork (.fork (.leaf 0x31cc7c3)
      (.leaf 0x61151404014ed035e0b631f740c3)) (.leaf 0x61f8a752510818)) (.fork
      (.leaf 0x116f410cfcb) (.leaf 0x61bd04e41110123ff8fcb35c8d6a3580c712c689ee27a09dc23088af)))
      (.fork (.fork (.fork (.leaf 0x15072e9cb39) (.leaf
      (words [0xc41f0877b04200c3, 0xa601f847d61f307, 0x1e8c732d80b4c29d, 0x73788de03218c7c3,
      0x19aa587561]))) (.leaf 0x19c658f518a448111f4191062312495b20c87e21f7c7c4)) (.fork
      (.leaf 0x1e5561dd86b) (.leaf 0x18775d5cde636b8c9131ecc7231c07cd1f08085))))))

/-- A part of `db6_9`. -/
def db6_9_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9)
      (.leaf 0x19a05848de63208af31f5c7c9)) (.leaf 0x44b10003b50c7c2d407cb)) (.fork (.fork
      (.leaf 0xec931c4c35) (.leaf 0x4048f0a3b70c903218c792d80a601f587c41f08108))
      (.leaf 0x20cc83199c458f55ed450113a4194ff03350c7d30d4bb320b47cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x173f201c7c9) (.leaf
      (words [0x9020147ca1d400c1, 0xca6023d88f023b08, 0x1d4b4e2d20b442a1, 0x537e8c86320cc7b3,
      0x86f5d597485c4562, 0x69f9266919a36661, 0x7e])))
      (.leaf 0x58f963437e0dee3790d7635b0d622d108ec)) (.fork (.leaf 0x1763416d003)
      (.leaf 0x58acc74311caf31f340c3)))) (.fork (.fork (.fork (.fork (.leaf 0x590d63d)
      (.leaf 0x4048ee537ecc8c3218b602d307e01f647d61f507c2041c0c3))
      (.leaf 0x79d1e6a40f0de135d8d622e30a60)) (.fork (.fork (.leaf 0x138f3b7ceb7)
      (.leaf 0xde71f3c7cc1f08087)) (.leaf 0x173f5c6d13a3234c8431c490123ac7e1))) (.fork (.fork
      (.fork (.leaf 0xf372a1c9dd) (.leaf 0x17545d4962c58a0a75))
      (.leaf 0x171940390063234b61276c7e1)) (.fork (.leaf 0x1749588d5db)
      (.leaf 0x100e3124b601f847dc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c4def) (.leaf
      (words [0x281f847ca030c087, 0xcb9f2e70b572bc88, 0x57cc863214c7f31c, 0x561d962937dcdf43,
      0x1e5]))) (.leaf 0x58a161e5850c6f23a87be)) (.fork (.fork (.leaf 0xee736ecd61)
      (.leaf 0x17483240b601f300c1)) (.leaf 0x3224c742d38b4c2d1c90a24207d91f100cd))) (.fork (.fork
      (.fork (.leaf 0x112523c48c9) (.leaf 0x66a91333218c8231c0c6e2d88af21f847c2))
      (.leaf 0x611d0624160ffe3ba0ee43a7cc7d31b8c462c689f5276c9bf22e87d61f307c5)) (.fork
      (.leaf 0x173f45a5129)
      (.leaf 0x18775d0d612459cff03b4cde636bcc9130fcb4f20648071f747ce1f2877a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1997) (.leaf
      (words [0xd21f3477904240c1, 0x8b622d80af229807, 0x230c863208c7b31c, 0xb5d2170f37e8d743,
      0x9a3666188161e974, 0x1e5f6699]))) (.leaf 0x3cc0f2e3cb0f28)) (.fork (.leaf 0x19ab3c9cee5)
      (.leaf 0x162b5870ed03230c8731fcc2929807e1041c0cd))) (.fork (.fork (.fork (.leaf 0xffd2d34b11)
      (.leaf 0x5d2517145a914044d9122413904c35e4c462c689f2)) (.leaf 0x19c66700b65)) (.fork
      (.leaf 0x1f9d5dad749) (.leaf
      (words [0xd41f087be1de8085, 0x4c7020447e11f607, 0xb40df13234c7b31d, 0x7576d17944acffc3,
      0x19a461e174]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d24b47)
      (.leaf 0x623513b357cc893218af5271c89120a07d81f281070304087)) (.leaf 0xc903218c7c31c89c9))
      (.fork (.fork (.leaf 0x5874c71)
      (.leaf 0x7e259a466658815d4d74b44d10063fc8c903214c7d2d607d71f107c2))
      (.leaf 0x104f37dcd6030a8108))) (.fork (.fork (.fork (.leaf 0xb9324ec891)
      (.leaf 0x669199a61fd87761bd12a35e0c903234c872d8cb4e24208fe1f807c30304085))
      (.leaf 0x176a590c82c1f547c5)) (.fork (.leaf 0x19ab413d017) (.leaf 0x19a13240c8e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x833e0c9)
      (.leaf 0x17494138f163c48ee83b78dfa37d0d6030d0b0825108181f087c0)) (.leaf 0x2e78b942e28892))
      (.fork (.fork (.leaf 0x17453c44ed7) (.leaf 0x8f7)) (.leaf 0x163c58a161e31d08ef))) (.fork
      (.fork (.fork (.leaf 0x58b4a75) (.leaf 0x199b5d20c903218c7c31ecc731f081080304087))
      (.leaf 0x19a1587cc7931c4b4427d48ff1f540c3)) (.fork (.leaf 0x1fa1590d623) (.leaf
      (words [0xfe20448061f307c2, 0xcc712d48a6a24c88, 0x7b0de136c4c8731f, 0xc586161658490123,
      0x9ad669187858b962, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x44dd133)
      (.leaf 0x20cc8308ed137e8d5e3234c8931ccc332d38b0729d07e11f507cc030c087))
      (.leaf 0x79c1e66379cb882970930)) (.fork (.fork (.leaf 0x187537c4daf) (.leaf 0xc8d))
      (.leaf 0x61150053ba0c902d909e01f887e0))) (.fork (.fork (.fork (.leaf 0x187524f4905)
      (.leaf 0x620d71137dcc8431f4b581f607d61f500c3)) (.leaf
      (words [0xb11f847cc1f107c2, 0xa7026fc8f823d88, 0x594c8d31c0c352d1, 0x440390093c98f223,
      0x1847587504]))) (.fork (.leaf 0x19a945d5143) (.leaf 0x113c4054ed43b48c8c2d809f21f740c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x3fc47bf) (.leaf 0x11353b74c85))
      (.leaf 0x61d962a37d8dec3788c8629d08fe1f480cb)) (.fork (.leaf 0x161b40e4ff1)
      (.leaf 0x1711404900e4010ffe3fc0fcb3b90c8731e4c711f340cb))) (.fork (.fork (.fork
      (.leaf 0x175f2e9cb4d)
      (.leaf 0x61d9748584912c4000ed43798c90321cc7e2d30a741f847cc1f287c81dec0c3))
      (.leaf 0x171144a11203fe8ee03b78edc3b60ece35d0d69357cc9031c87d61de4087)) (.fork
      (.leaf 0x1fa3626d87d) (.leaf 0x7e2599b58491313798ce03244c7c201c7d71f3c751))))))

/-- A part of `db6_9`. -/
def db6_9_48 : Bank ℕ :=
  .fork db6_9_46 db6_9_47

/-- A part of `db6_9`. -/
def db6_9_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f847dd)
      (.leaf 0x1f8979557525cfd62a3784b9c201c77b)) (.leaf 0x4408fd63aa8c522c987a1)) (.fork (.fork
      (.leaf 0x20c12ea4b9f) (.leaf 0x5d20c903218c7b29807d61f107c2))
      (.leaf 0x19c658f50083fc0c8620c882e1f0c0cd))) (.fork (.fork (.fork (.leaf 0x1507208c7b5)
      (.leaf 0xd7831f0c731f341080304086)) (.leaf 0x176341610564151001)) (.fork
      (.leaf 0x174b410cffd) (.leaf 0x11353b74b59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0x3ba0dfa3594c903230c863208c7b2d80af51f807d4030c087))
      (.leaf 0xf363cb0df837b8de435d8d6c357cb0827708b0)) (.fork (.fork (.leaf 0x11333b64ea1)
      (.leaf 0x66a8ee7379c7c20334087)) (.leaf 0x668d86d5cfcc8c2d647d61f10107))) (.fork (.fork
      (.fork (.leaf 0x3b2c9e1) (.leaf
      (words [0xb422407e104200c1, 0xc7b2e70b5627788, 0xb34dfa379cc8d322, 0x84010fcb3c98eda3,
      0x5ef578d13040d900, 0x186d58716165849])))
      (.leaf 0x19a0666d74857bd13b41490384024daf30f4a7427ac9bd22f8891)) (.fork (.leaf 0x175b540d4b3)
      (.leaf 0x1e64666d8735d91638586d5ef2d1490a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3594d61) (.leaf 0xd5e3218c822bd48280304087)) (.leaf 0x29d8a6c29889c9)) (.fork (.fork
      (.leaf 0x7994cd9) (.leaf 0x3240c870304084)) (.leaf
      (words [0xe31f2c7c304240cd, 0x493124308fe201c7, 0x1f8c782e20b4329b, 0x53fc0ee63798c863,
      0x199c61b55e])))) (.fork (.fork (.fork (.leaf 0x100924048bb) (.leaf 0x3240c8d31f0af2))
      (.leaf 0x184744b10003ff8ed43b48d7635b0c8f31e0b622d5caf41f847d41f307c4)) (.fork
      (.leaf 0x16354615121) (.leaf 0x174c585d12c3ff8ff33b44e9731f0c332c1c9e91f280c3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5874109) (.leaf 0x1e5f620586d3208b891f480c1))
      (.leaf 0x1f967e49e6d797de5566f19b6668574c3358b922d88947242890920440c3)) (.fork
      (.leaf 0x187f3c84edf) (.leaf 0x188261157495d0d7405c3cde03220c8629809001f887e01f507cb)))
      (.fork (.fork (.fork (.leaf 0xeb32cbcb07)
      (.leaf 0x199a5c3d0123fe8eda3594c903230c8631ecc7329a87e01f307c204240c1))
      (.leaf 0x66819985d7d70f37c4de03224c7931c48ff23e87dd1f547cf1f0c0c3)) (.fork
      (.leaf 0x1e6b5d8d745) (.leaf 0x19bc62417605d5174a5c64c7f31e8b441f887e01f787d81f100c1))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a71)
      (.leaf 0x3234c7a2d8c8fa23d88281f307ca1f200c1)) (.leaf 0x15084f712b0335094f)) (.fork (.fork
      (.leaf 0x118d3374c47) (.leaf
      (words [0xd71f307c41f080c3, 0xb602d30a601f807, 0x1e0c7330d4ba22e7, 0xa3780c8231f0c7a3,
      0xf263c64eea3ba0df, 0x66a98814048]))) (.leaf
      (words [0xd21f287c00304085, 0xca6024c48ba1f787, 0x5a8c863208c3e2c1, 0x537d0dea3780d753,
      0x66615e54028ec])))) (.fork (.fork (.fork (.leaf 0x9bf224c889) (.leaf
      (words [0xcd1f087be0304086, 0x8c702d8cb441f507, 0x238c8d321cc7c31c, 0x861b15ef35e0c903,
      0x1f89669187]))) (.leaf 0x11213fd4b45)) (.fork (.leaf 0x19a3410500f)
      (.leaf 0x79559a35d0d62b588916a3fc8ee73784c7430fcb8e2d8c7e11f38779)))) (.fork (.fork (.fork
      (.fork (.leaf 0x66ed9b7) (.leaf 0x186c5d0173e58a561a5861612320c7dd1f5c7c1))
      (.leaf 0x1f9e79c8cdf256882e)) (.fork (.fork (.leaf 0x163f3cd4ec5) (.leaf 0x6690de723f87cc))
      (.leaf
      (words [0x7729ac7d31f240cb, 0x561c37ecdb02d58a, 0xd217465d1173e5c6, 0x620586f5da97525,
      0x66a99a])))) (.fork (.fork (.fork (.leaf 0x12b129f49fb)
      (.leaf 0x7975e55668d8825d3974458a96133788c7b2e28a7423f88111f3077b))
      (.leaf 0x79d19b766857625d4963858ad619576d03c3784d7629800c3)) (.fork (.leaf 0x1e6d58dd619)
      (.leaf 0x1882588561837d8c7c31c481b1f5c7cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4125043) (.leaf 0x20cd66ccc8c2ec490a24208251f807dc)) (.leaf 0x13e64f70d892cc0a04))
      (.fork (.fork (.leaf 0x161d37b4d9b) (.leaf 0x19b0379cd743240b60))
      (.leaf 0x795599b625988261f986d5d3573f58795e53220b62240081b20187e31ef80c1))) (.fork (.fork
      (.fork (.leaf 0x171124048f7) (.leaf 0x15e544d511f2d647c3)) (.leaf
      (words [0x871f3c7ba1ec40cb, 0x89bf256c8f5230c8, 0xc90a8528109fc271, 0xc35d8cdc31f8b532,
      0x3ea4f992b049a0d7, 0x176e5441]))) (.fork (.leaf 0x188745fd139)
      (.leaf 0x668587731d0c721f807dd1f607ca1f000c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3abc7a5) (.leaf 0x44c100c40290064010ffc3fc8ff036bcd783234c851f807cc))
      (.leaf 0x1e552064751)) (.fork (.leaf 0x15db3ffcff5) (.leaf
      (words [0xcd1f14778041c084, 0x4a6b27a88eb1f747, 0x5b8c9031d0c712c7, 0x940510124044ec43,
      0x8755d61752586512, 0x19986205])))) (.fork (.fork (.fork (.leaf 0x17112d64b4f)
      (.leaf 0x66a8de63234c863208c7c31ecc7329d07e11f587d41f307c41f080c3))
      (.leaf 0x35c8d643118b1a27a89e022e8892)) (.fork (.leaf 0x1f8961fd875)
      (.leaf 0x19a261f98775d2171958a8de63244c7a31e4b5923d081b201c0c1))))))

/-- A part of `db6_9`. -/
def db6_9_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243890c2428908) (.leaf
      (words [0xea22fc8291f380c1, 0xb422c44b0727c89, 0x1b8b622d60b562d3, 0xe3220c863208c703,
      0x124028ece3a84d5, 0x44810164051]))) (.leaf 0x116640e8f0e2e28807)) (.fork (.fork
      (.leaf 0xff131d4c3f) (.leaf
      (words [0xc41f0877b041c0c3, 0xa6a24248f61f287, 0x210c7931ccb6029d, 0xc61bd6213798c8c3,
      0x667999]))) (.leaf 0x66c176b5c650083b70d643240c8631f4c6f2e7caf320647e31f607cb0334084)))
      (.fork (.fork (.fork (.leaf 0x186f201c7d5)
      (.leaf 0x19a061d186a5c6561c44a0c8c3220c7c31ccb4e29d07d71f307c20304085))
      (.leaf 0x13bc35b8d641ed8106)) (.fork (.leaf 0x186b40fd007) (.leaf
      (words [0x522d30b132bcc7e0, 0xcb622d80b5c2d58b, 0x220c8631f0c7430f, 0x3b68ed036c4d783,
      0x84010ffe3fe8ff, 0x4049]))))) (.fork (.fork (.fork (.fork (.leaf 0x5d95761)
      (.leaf 0x19b761d576a5d04df7369cc9331e4c712e80b662d30af529d090e23d0891))
      (.leaf 0x10623cd8cde2ec882f)) (.fork (.fork (.leaf 0x15e53b84ec5) (.leaf 0x7bf))
      (.leaf 0x173f578d13b3218c8229d07e11f0c107))) (.fork (.fork (.fork (.leaf 0x1043299c9e5)
      (.leaf
      (words [0x8d2e287e104200c1, 0x8ff03b74dfa37c4c, 0x2900840110003fe, 0x44b104e40d90124,
      0x9995d0d61344d913, 0x7975]))) (.leaf 0x576511e3248c903218c7e2d108f623b08eb22e47c2)) (.fork
      (.leaf 0x187b58755e3) (.leaf 0x61dd6123798c9331e47c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ba4ee5) (.leaf 0x100a35bcd5f321cc7c31d0af227708f620a07e11f28107030c084))
      (.leaf 0x620187661b0c8923f87d2)) (.fork (.fork (.leaf 0x100f36ecd69)
      (.leaf 0x11353240c8d31f0c782d807ce1f30084)) (.leaf 0x171b448100f3590c7d31e0b4c1f300cd)))
      (.fork (.fork (.fork (.leaf 0x49248eb) (.leaf 0x44ccc903218c6e2bc87c2)) (.leaf
      (words [0xe11f647c91ee07a4, 0x8ff23b48c320cc7, 0xd24b382bcca10282, 0xd3220c3d30d4b4f2,
      0xeca3ab0eab3a5cc8, 0x9cff63f60fd23b9c, 0x44bd122448510e41, 0x904df12ba4961139,
      0x950e54214c052c13, 0xda57615901636545, 0x18475]))) (.fork (.leaf 0x175f4615127)
      (.leaf 0x61dd01440110003b9ce973798c91279c9df1f800c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x93b203c751) (.leaf 0x66919a0447d0043ff0dfb3214c731f807cc1f080c1)) (.leaf 0x403cd69))
      (.fork (.leaf 0x111f3fccfcb) (.leaf 0x611d0123590c8d321cc711f840c3))) (.fork (.fork (.fork
      (.leaf 0x11312d5cb1d) (.leaf
      (words [0x1f887e01f507c0, 0xda53220c8629809, 0xd257405c3cdf7378, 0x5666588261bd8455,
      0x7e25e5]))) (.leaf
      (words [0x321f887df1f707c3, 0xc9f027b895b24288, 0xcd4eea3ba0c712ec, 0x5464514044f0ffa3,
      0x19c658f563]))) (.fork (.leaf 0x199d61ad845)
      (.leaf 0x17475c6d16a3ff0ed031ecc472e387e11f3c085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e64b93) (.leaf
      (words [0xca1de41070304087, 0x889120a07d81f587, 0xacaf529d09c723d, 0x73cbcd643580c733,
      0xcd624113d403d00, 0x2]))) (.leaf 0x126c498925849389fb)) (.fork (.fork (.leaf 0x5d4cc7b)
      (.leaf 0x15ed3fc8c923240c8831f8c4930acb4c24007d41f140c3))
      (.leaf 0x5cf8ec537d8c7d2e50a7429a08ae1f280cd))) (.fork (.fork (.fork (.leaf 0x3ac48af)
      (.leaf 0x668187561b0c8d321cc7c31c4c472d38b4c2d109081f807c30304085))
      (.leaf 0x1e703798b882970930)) (.fork (.leaf 0x20cf419d053)
      (.leaf 0x187761c186a58a91343798daf35d0c8230f4b5929ac084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1005032c087) (.leaf 0x31f0b6023d87e11f307ca1f081090304085))
      (.leaf 0x5d197405cf970f5848a61)) (.fork (.fork (.leaf 0x17533c84ed3) (.leaf 0x15d9))
      (.leaf 0x187c61e8b9429a093c20407d3041c0c1))) (.fork (.fork (.fork (.leaf 0x61eca6d) (.leaf
      (words [0xcf1f107c2041c0c1, 0x8a6023c08ee1f5c7, 0x1f0c7a31d0b922d0, 0x73248c903230c863,
      0x61744e904e3b74de, 0x3562a58a561d5861, 0x5d]))) (.leaf 0x23e87cd)) (.fork
      (.leaf 0x18775d25711) (.leaf 0x44acffc3a5cc712d3c7cd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4965255) (.leaf 0x17645d80c782d30af51f307ca1f200c3)) (.leaf 0xc282bc89c6)) (.fork
      (.fork (.leaf 0x7e5cdf1)
      (.leaf 0x66618815d0161857bd1333c98ecd379cc492c74a6a278490b23108c222d0753)) (.leaf
      (words [0xe23ac7d71f140cd, 0xcc712e78b9229a89, 0x88d61e5794ce0324, 0x261f97555d2973f5,
      0x83320c666a59a])))) (.fork (.fork (.fork (.leaf 0x1f95254493d) (.leaf 0x2bc80c3))
      (.leaf 0x611d76058750093c84d6530d4b08276c7e11f307c2)) (.fork (.leaf 0x1e5d45e5165)
      (.leaf 0x66918785d30de63244a6a29807c1)))) (.fork (.fork (.fork (.fork (.leaf 0x417c82d)
      (.leaf 0x66ad88135d0b9e1f5c77b04200c3)) (.leaf 0x5908d9c31c08eb20a47c5)) (.fork
      (.leaf 0x162f4144ff7) (.leaf
      (words [0xd71f2c1070334084, 0xcc7d31c4b5624007, 0x7955db3b68c93320, 0x25d2970f58a16235,
      0x5d5575])))) (.fork (.fork (.fork (.leaf 0x187f2e7cb5d)
      (.leaf 0x795588161d97525878dfa3590c903234c8731fcb4c1f847d21f307c81f140c3))
      (.leaf 0x671963d40290083b70c8627ac959240483220b47d61f0c0cd)) (.fork (.leaf 0x1f8966ad9a1)
      (.leaf 0x66ad8813798daf31f87d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_51 : Bank ℕ :=
  .fork db6_9_49 db6_9_50

/-- A part of `db6_9`. -/
def db6_9_52 : Bank ℕ :=
  .fork db6_9_48 db6_9_51

/-- A part of `db6_9`. -/
def db6_9_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f387cc1f287c8) (.leaf
      (words [0xcc1f287c41f080c1, 0x490023d87e01f787, 0x48ee63220c742d3, 0x35d5174a5c6d61d4,
      0x79559a]))) (.leaf 0x8c422e88b02248751)) (.fork (.fork (.leaf 0x7494b99)
      (.leaf 0x17483240c8432087e11f587c2))
      (.leaf 0x19c666f18944020f363b9cec53220b6320b47c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x12b520a47a7) (.leaf 0x6680c863210c8231f0af21f587cc)) (.leaf 0x2a149bd224c887))
      (.fork (.leaf 0x173f40e4fff) (.leaf 0x324cc7d31c0b6123ac7e21f807de1f507c51de80c3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14b252c14ae52b14aa) (.leaf
      (words [0xcc1f2477b041c0c3, 0x48b422b87e11f547, 0x1e8c782c1ca74278, 0x73b48dfa3594c873,
      0x4e3ff8f143c28ee, 0x66e5]))) (.leaf 0x37e8d7835b8108)) (.fork (.fork (.leaf 0x111f3b14ea1)
      (.leaf 0x61e186e1f5c0cd)) (.leaf 0x17655cfd71b44e8ece37e8c8f3218c712d84b5a1f847d81f58108)))
      (.fork (.fork (.fork (.leaf 0x379ca61) (.leaf
      (words [0xe11f0877b041c0c1, 0x8c7a31ccb6329d07, 0xd3574458a5617378, 0x4668187c61e98705,
      0x7e259a866999a]))) (.leaf 0x44ccc87311c8c404240cb)) (.fork (.leaf 0x176d4fa5385)
      (.leaf 0x18774018ff23a5cde636bcc863208c7d31b8b431f5c7c2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x324cc8d) (.leaf 0x3230c822bd47e10304087)) (.leaf 0x19b8623176058d0a7b))
      (.fork (.fork (.leaf 0x6684c93) (.leaf 0x3240b601f107c2))
      (.leaf 0x668d73f37dcce22e80b662d80b4e29d090e24208f622447e31f4c7cb1d4c0c1))) (.fork (.fork
      (.fork (.leaf 0xff523b48bb) (.leaf 0x3248c8c321cc281f887cd0304085)) (.leaf 0x3b90edf3b40d5e))
      (.fork (.leaf 0x161345ad121) (.leaf
      (words [0xc922f87ca1f000c3, 0xcb1329849f327a08, 0xb44ea13578c332c6, 0x5447d0124020ffe3,
      0xe64669174c585d18, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x13c7041c0a3)
      (.leaf 0x170f44d8d783234c863210c7b2d347d81f587cd0304085))
      (.leaf 0x5d817585d3974c5d1174231e40c3)) (.fork (.leaf 0x18793c64edd)
      (.leaf 0x31f8c7c31d0c711f307c2))) (.fork (.fork (.fork (.leaf 0xc8d2d84af3)
      (.leaf 0x66917435c6cc8f23dc7de))
      (.leaf 0x1e6d66e599b5d7d7585d557445d096125764c8931e4a761f807cc1f0c0c3)) (.fork
      (.leaf 0x1e555d3d73f) (.leaf 0x5d5d71158a55e34020edc36b8c923208c7431ccb4e1f587d41f087c0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x284ca0d)
      (.leaf 0x189a624113b4010d5f3348c8d31f4b582bd4a7424008290304084)) (.leaf 0x528137449208ef))
      (.fork (.fork (.leaf 0x1131320cc49) (.leaf 0x5d20c903218c8431cc7cc1f107c2))
      (.leaf 0x5d911283ff0c7f31e8c781f887d81f040c1))) (.fork (.fork (.fork (.leaf 0x1e5d2064805)
      (.leaf 0x321cb6224007df1f4c0c1)) (.leaf 0x35d0d6a3580c2a)) (.fork (.leaf 0x18954185007)
      (.leaf 0x44c90063224b581f640cb)))) (.fork (.fork (.fork (.fork (.leaf 0x19a866999a466899a0)
      (.leaf 0x173f5848da529d07d7041c0cd)) (.leaf 0x16285878c6f23a87be)) (.fork (.fork
      (.leaf 0x162b3c9cec5) (.leaf 0x797d9ab668d74132188fe041c0cb)) (.leaf 0x19a85cfcc87))) (.fork
      (.fork (.fork (.leaf 0x117d29d49f5) (.leaf
      (words [0xe11f3c77b04200c1, 0xa6a27a08f023b87, 0x1e8c782e20b1329d, 0x24020de63594c7c3,
      0x629588561344ed01, 0x797575158a9]))) (.leaf 0x5db976444a0ffc35d8c7a31e0b4e1f3c0c1)) (.fork
      (.leaf 0x1e555875613) (.leaf 0x18773fc4de636b8c9231f09321f707c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x402d009) (.leaf 0xd5f3218c822bc8084)) (.leaf 0x418105635bcb1027908b8))
      (.fork (.fork (.leaf 0x12413644d7d) (.leaf 0x3b74c903234085))
      (.leaf 0x667199a61f58454014c932e50b92203c7e3))) (.fork (.fork (.fork (.leaf 0x15ed24248eb)
      (.leaf 0x62017435d017195848db03230c84320cc7d2d60b4429807d41f487c01de80cb))
      (.leaf 0x18475d850093b28d5f30d4b08276c7e11f307c2)) (.fork (.leaf 0x187545d5133)
      (.leaf 0x1e5561dced33798daf31f4c72311ca601f807d71f30085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd7d1e84779)
      (.leaf 0x61bcdfa3240c883214c7c31e8c73311cb632d3caf21f8c7d81f287c21f040c3))
      (.leaf 0x1e7479a8de23784a6024c8806)) (.fork (.leaf 0x14bd402cfed)
      (.leaf 0xb582d38b43242c8eb))) (.fork (.fork (.fork (.leaf 0x161d2e64b43) (.leaf
      (words [0xc21f047be041c0c3, 0x7e11f487cc1f207, 0x9789de25108ec204, 0xc31e8c7330a0b962,
      0xc8d3224c843208c7, 0x10ee137e8df437b0, 0x61f586f5d1961340, 0x967e4199e6671881, 0x1f])))
      (.leaf 0x19c666f18945dad63d3b24c7f31c4c492d60b56256c7c3)) (.fork (.leaf 0x1e5d61fd873)
      (.leaf 0x187758ad61237987cd))))))

/-- A part of `db6_9`. -/
def db6_9_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ed)
      (.leaf 0x3248c90323cc8231f0c492d58af520a07780304087)) (.leaf 0x44d10083b70c842d607d7)) (.fork
      (.fork (.leaf 0xedd3214c35) (.leaf
      (words [0xdc1f347c41f08107, 0xcb612d58a6027707, 0x23cc893210c7931c, 0x83b4cde7357cc903,
      0x3b98ed]))) (.leaf 0x5d5d7495d197442d4c819041c0c1))) (.fork (.fork (.fork
      (.leaf 0x175320647cf) (.leaf
      (words [0x761f647ce1f300c1, 0xcc86320cc7c31c8a, 0xd1161637d0dea379, 0x4668d88461e174d5,
      0x7e259a]))) (.leaf 0x14a44de124c31c08ed)) (.fork (.leaf 0x1847403d005)
      (.leaf 0x1f8961fd87761b4c822d580c1)))) (.fork (.fork (.fork (.fork (.leaf 0x5d3d74d)
      (.leaf 0x5848dfa321cc7e31f0c7929d08f61f747d31f287c5041c0c3)) (.leaf 0x111e3fc8c6e2d087c1))
      (.fork (.fork (.leaf 0x15173cecec3) (.leaf 0x174c5d087c41f080cd))
      (.leaf 0x66a19a361b973f29a8107))) (.fork (.fork (.fork (.leaf 0x40149e5)
      (.leaf 0x669174c5d216133240c8d3218c7c1f847c204200c1))
      (.leaf 0xc923240c7e31f0b602d308f01f607c51f000cb)) (.fork (.leaf 0x176b58fd5db)
      (.leaf 0x19b2621975a58b8dfa29d8a74))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xecc3b28ec83b18ec4) (.leaf 0x15ef4048ffe35bcc8d3214c731f847c2))
      (.leaf 0x5d5974c5d08c7b23d87ca)) (.fork (.fork (.leaf 0xfe13624d6b)
      (.leaf 0x6114ffe3b74c903230c7f2d808ff1f607cc))
      (.leaf 0x5cfd0083fc0c8d3224a611f107c21f000cd))) (.fork (.fork (.fork (.leaf 0x1137240c8c9)
      (.leaf 0x666574331d0c721f747d71f000c3)) (.leaf
      (words [0xbf23d87e11f107c2, 0xcb562c68a10276c9, 0x5b0d5f31e8c352d8, 0x93cdcedf3b34eca3,
      0x6394df925844e900, 0x66dd88d611d]))) (.fork (.leaf 0x174b45bd129)
      (.leaf 0x1877586961240fcfff3798daf3244c7f311c9e9242c8fa1f3c7c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7e6c107) (.leaf 0x37ecc7c31cc7cd041c0c1)) (.leaf 0x5459514544150e)) (.fork
      (.leaf 0x1e6b3cbcf11) (.leaf 0x1f8966a986f5d0561c37d0c8731fca7729ac7de1f247c0041c0c3)))
      (.fork (.fork (.fork (.leaf 0x10452e54b13)
      (.leaf 0x5d2571145010144038ff037e8d641f5c77b0304087)) (.leaf
      (words [0x291f747c31d68086, 0x4d783240bb3256c8, 0x1790153fd4f363b1, 0x58f95ef463113d4,
      0x67199c]))) (.fork (.leaf 0x20c35d95759) (.leaf
      (words [0x7b31d4c701f8c7c5, 0x511f35e0c903230c, 0x5c114344d113044a, 0xf5db975258f562b4,
      0x66b587]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d8cb61)
      (.leaf 0x162b1f14107)) (.leaf 0x40490083ff8ff435a89e7)) (.fork (.fork (.leaf 0x17113214c7b)
      (.leaf 0x199e6671876587961737a8c7929a893b24c49091f340c3)) (.leaf 0xdae3224c822d647d9)))
      (.fork (.fork (.fork (.leaf 0x324490d) (.leaf 0x669187461b0c903234c7c2bc80c1))
      (.leaf 0x17685d78da535d8d6c2d308f4)) (.fork (.leaf 0x19c7418500f) (.leaf 0x10093214b59))))
      (.fork (.fork (.fork (.fork (.leaf 0xf1f)
      (.leaf 0x621175658755e55764f0a3b84ed337e8d653220c8631f8c7c24088f61f587ca))
      (.leaf 0x2d88b582d38b44)) (.fork (.fork (.leaf 0x17493c74ed5) (.leaf 0x1757))
      (.leaf 0x17525d2173e58acc7431c4b4929d47c41efc107))) (.fork (.fork (.fork (.leaf 0x5d4ca73)
      (.leaf
      (words [0xce1f207c40304087, 0x9da22b87e01f587, 0x208c7831b8c35298, 0x357cc903230c863,
      0xee83b80ede37dcde, 0xe96293c84f193ba8, 0x669999a621d88461, 0x7e25e5566cd9b0])))
      (.leaf 0x668574358495db3fd8ff03b28ec431e4c7130d49f427787dd1f340c3)) (.fork
      (.leaf 0x186b5d05711) (.leaf 0x66a986e61b17523224a6a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45d516f) (.leaf 0x8334ed13578c8d31ecc7330ccb4e2c1c7e11f507cc1f087c1030c087))
      (.leaf 0x623987a61c185c614938e498900a3b780cb)) (.fork (.fork (.leaf 0x19a537b4dbb)
      (.leaf 0x173f)) (.leaf 0x40490083ff8ff435a89e8))) (.fork (.fork (.fork (.leaf 0x19a124ec90d)
      (.leaf 0x5d4962a324cc7d29807de1f707d51f240c3))
      (.leaf 0x18475d850063ff8f2e3b90ed231c8c352d80b1a2c1c9db1f847d61f307c4)) (.fork
      (.leaf 0x19b7461d13b) (.leaf 0x448911e3fc8eca36bcc6e30cc9f4277c7de1f507ca1f107c2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x402c7d9) (.leaf
      (words [0x4224c88f6206c0c3, 0xb9c2e50b922d18b, 0x8495db3798de231c, 0xa5d0d63858ad6185,
      0x79919bc61b986]))) (.leaf 0x61f187a61d8ded041c0c1)) (.fork (.leaf 0x161f410cff3)
      (.leaf 0x5c6d13b40490083f2ceda3234c7f31c48b41f847cc1f200c1))) (.fork (.fork (.fork
      (.leaf 0x186b2e24b5d) (.leaf 0x57bd0043fe8ff03b28d643214c7d31c8c6e1f847c1041c0c3)) (.leaf
      (words [0xdc1ef87781d44085, 0x8c7a2eccb11256c7, 0x1750074000ffe3fe, 0x666f170f58f56384,
      0x19c]))) (.fork (.leaf 0x1e53668d999) (.leaf 0xff11f087be))))))

/-- A part of `db6_9`. -/
def db6_9_55 : Bank ℕ :=
  .fork db6_9_53 db6_9_54

/-- A part of `db6_9`. -/
def db6_9_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20cc82d)
      (.leaf 0x184544c10153238b621f807d7)) (.leaf 0x4448fe63ae87b9)) (.fork (.fork
      (.leaf 0xd9b31bcc29) (.leaf 0x17553fecf2637ecda73590ba2))
      (.leaf 0x19c4670163d4020ff0338cc92324482d20a47cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x161d203c7c1) (.leaf 0x1e5f668d886621188161e186d5884c92320cb621f607cd1f140c1))
      (.leaf 0x67119ba66c19a66671992662197e4e551404050ee8324890b)) (.fork (.leaf 0x1753413cffd)
      (.leaf 0x44acffc3b3ce973694c7b2d347cd)))) (.fork (.fork (.fork (.fork (.leaf 0x588d61f)
      (.leaf
      (words [0x823d08ae2244107, 0xb4c2bd4a7424389, 0x214c7931ccb662d8, 0x34138dfa369cc933,
      0x622976a5d2d61]))) (.leaf 0x15105418df837b8de4364cd7635b0d622ce0a0c)) (.fork (.fork
      (.leaf 0x12633b7ceaf) (.leaf 0xece379c7d91f080cd))
      (.leaf 0x19a361b574d5cfcc8c32087e21f487cb))) (.fork (.fork (.fork (.leaf 0xf0f297c9dd)
      (.leaf 0x17483780c903234c7c1f587c204200c1)) (.leaf 0x10093fc8c7f276c7e1)) (.fork
      (.leaf 0x21f55445507) (.leaf 0x20c8831989a5d4d642464d17f44a912844987e3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3670d9a) (.leaf 0xee83240b6427807dd1f5c0c1))
      (.leaf 0x104e411103a30f48ba)) (.fork (.fork (.leaf 0xe9735acd61) (.leaf
      (words [0x823f87e31f0c0c1, 0x4b602d38b4d2d109, 0x8a95ef3234c8731c, 0x667199a5d1d7115,
      0x1e6a79919b]))) (.leaf
      (words [0xe21f807c30334085, 0xb4e2d30b442c1c7, 0x238c86320cc352e2, 0xf3fc0ee63784c903,
      0x61b973])))) (.fork (.fork (.fork (.leaf 0x104d25148b9) (.leaf 0x66a8af21f080c1))
      (.leaf 0x10623ce4bb2)) (.fork (.leaf 0x171b44ed127)
      (.leaf 0x19b266c113d414d0133b94b89201c7dd)))) (.fork (.fork (.fork (.fork (.leaf 0x5d7c0c1)
      (.leaf 0x3ff0e9731e8c2b23b07cd1f000c1)) (.leaf 0x588161e5870a6b)) (.fork
      (.leaf 0x18993ce4edf) (.leaf
      (words [0xfa1f847ce041c0c3, 0xc712e70b4c29b48, 0xb4cecd37c0c8931e, 0xe58acf103c28ed83,
      0x8475d4d7465d1173, 0x1])))) (.fork (.fork (.fork (.leaf 0xedd2d64b09)
      (.leaf 0x173f31f47e11f081070304084))
      (.leaf 0x19985d7cdf13224c7931c48fa23d07e01f547cf1f300c3)) (.fork (.leaf 0x1f895d6d749)
      (.leaf 0x19a4666961757bcc9023b47de)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c9cb25) (.leaf 0x58e537c4de12ac4410fd83cbcc7431c0b4923ac8251f047a3))
      (.leaf 0x90823f88f423a8887)) (.fork (.fork (.leaf 0x14b93214c67)
      (.leaf 0x161344a8de636c0c863208c731f807d71f307c204180cb))
      (.leaf 0x17563fc8ff03218c7c2d3cb43251080f1f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xb0722bc891) (.leaf 0x199c61fd8453234a6224307e0)) (.leaf 0x827)) (.fork
      (.leaf 0x19a74125015) (.leaf 0x164258e0c7023bc7c0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x79dde73) (.leaf
      (words [0x241f5c7c1041c0c1, 0x8b082bd490822b88, 0xd0b632d80b522d3, 0xa3594c90320cc7c3,
      0x7644138ee83b10df, 0x1]))) (.leaf 0x1e70379cb882970930)) (.fork (.fork (.leaf 0x17113b64ed7)
      (.leaf 0x176a58f55ed4641140447c7cf)) (.leaf 0x61d4a6a))) (.fork (.fork (.fork
      (.leaf 0x52eca13) (.leaf 0x5d5d7465d11629576cc7b242890824008fe23c08ee1f387cc))
      (.leaf 0x3fc4d68)) (.fork (.leaf 0x1f8b58ad621) (.leaf 0x1f8924cc819))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x448511f)
      (.leaf 0x833189a5d917525764ed13234c8531fcc732d80b4f2d3090823b47c11ef80c3))
      (.leaf 0x176a5d80da72d388f6)) (.fork (.fork (.leaf 0x174937c4da7) (.leaf 0x19b03240b60))
      (.leaf 0x5cfd61e37c4d793124b6224248ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x175325148f7)
      (.leaf 0x5d4d62944d10043fc0d783240b612bc89f5)) (.leaf
      (words [0xe11f207c41ee07ae, 0x49c9256c8b5221c7, 0x1ecc352d4cb0729f, 0xc3364cd43234c7c3,
      0xee73b44eca3388cd, 0xbd122403cffd3cec, 0x52c12be4ae126244, 0x611d76e]))) (.fork
      (.leaf 0x1999459d13b) (.leaf 0xe97311caf3)))) (.fork (.fork (.fork (.fork (.leaf 0x3b647d9)
      (.leaf
      (words [0xd71f307ca1f200c3, 0x890523c08ee1f887, 0x1f0c792d88b572bc, 0x35e0c8e3230c853,
      0x86f611574c584cff, 0x7e2599e6671]))) (.leaf 0x2d9890b20cc8291f70753)) (.fork
      (.leaf 0x15ed404cff1) (.leaf 0x17113fc0c8231c4b5629d47de1f647d61f347c004200cb))) (.fork
      (.fork (.fork (.leaf 0x17472e3cb53)
      (.leaf 0x66817483798c8d3218c7a31cca741f847d61f307c41f0877b04180c3))
      (.leaf 0x19c65c4563d3b58ed43b38ce33208c2b256c90a23b08bb1f580cd)) (.fork (.leaf 0x1f956235879)
      (.leaf
      (words [0xcf1f107c21d44085, 0x8a602510811201c7, 0x1f0b9c2e24a7029a, 0x144a0df73798c913,
      0x7585d5974245e513, 0x19a4666d8785d91])))))))

/-- A part of `db6_9`. -/
def db6_9_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x256c959)
      (.leaf 0x625976444ed00b3ff0ffa3ce0dae3694c8e3224c7330fcc2a2d64b5222fc7cf))
      (.leaf 0x11864168f2e3358823)) (.fork (.fork (.leaf 0x100f323cc3d)
      (.leaf 0x18765d3561e37a8b982e58b612d3ca6a)) (.leaf
      (words [0xe21f807cb1f0c0cd, 0x8df437a8c8620cc7, 0xc456204020edc37e, 0xb666189461e173e5,
      0x19a4668d99])))) (.fork (.fork (.fork (.leaf 0x188d20947d5)
      (.leaf 0x19ab44e913435d0c86320cc7c31c8c701f5c7c2030c085)) (.leaf 0x9c826f889020b08221de4750))
      (.fork (.leaf 0x18754115007) (.leaf 0x162b31d0c472d48b4f2bcc0c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x187c61e987861d9874) (.leaf 0xee637ecc8c321cb602bd47e01f707d4030c087))
      (.leaf 0xee43b68ed035789e1)) (.fork (.fork (.leaf 0x16193c44ecb) (.leaf 0xde73224c7c23f80cd))
      (.leaf
      (words [0xde23f87e01f787d6, 0xcc332d10b1d27809, 0x5e0d6e3218c83311, 0xd5cfd14040510123,
      0x186])))) (.fork (.fork (.fork (.leaf 0x448c9f5) (.leaf 0xdf03798c8d3224c291f847d90304087))
      (.leaf 0x584d11f31248ed23107c1)) (.fork (.leaf 0x188d58d55e5)
      (.leaf 0x58a4ec537dcc2a2e78108))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c9cf23)
      (.leaf 0x357cc8231f0af21f84084)) (.leaf 0x20c27e59e6a334c826)) (.fork (.fork
      (.leaf 0x417cd69) (.leaf 0x19b066a984758a50123fccf263b74d603234ba2277c7e3))
      (.leaf 0x5cfcc883218c752d8ca6124147e31f807c01efc0cd))) (.fork (.fork (.fork (.leaf 0x4dec8ef)
      (.leaf 0x188d61bd75e3784db12e28b662d58a5e24c890e23f88071f8c7d3)) (.leaf 0x3378cd42bd09c8))
      (.fork (.leaf 0x176f464d12f) (.leaf 0xc871f887e01f387cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa7b208c75b) (.leaf 0x1e74621d75e58a513944a4dfb3244c8932088fe23d08051f480cd))
      (.leaf 0x66acdfb)) (.fork (.leaf 0x1133401cfcb) (.leaf 0x117445b90453c70f16))) (.fork (.fork
      (.fork (.leaf 0x12492d0cb2b) (.leaf
      (words [0x4423d07cf1f280c3, 0x8b4d2c1ca6c29809, 0x7d0de23780c7c2e4, 0xe5d3104e3c58dfa3,
      0x7e25e55666174]))) (.leaf 0x671963d3fc0d78256c83220b87e21f807c3)) (.fork
      (.leaf 0x19a761d5847)
      (.leaf 0x668574b4498ffc3fc8ed03a5cde63694c8e320cc7b2e50b62203c7e01f34106)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x30d0c32) (.leaf
      (words [0xcb1de41070304087, 0x88c222448281f607, 0xd0c2b2c209c723d, 0x43590d603224c7d3,
      0x73cbcec43a84df, 0x403d]))) (.leaf 0x666186c5d016143780a5d)) (.fork (.fork (.leaf 0x61acc85)
      (.leaf 0x1711321cc713124c2b1f340c3)) (.leaf
      (words [0xe01f707ca1f240cd, 0x8c712d0ca6022b87, 0x238c86320cc7431c, 0x83fd8ff03c28ec53,
      0x11244488ff])))) (.fork (.fork (.fork (.leaf 0xed323dc8b1)
      (.leaf 0x15ed4500ec53240c8e2d90b621f807df)) (.leaf 0x118c4608d7335b0b1a27b88c2)) (.fork
      (.leaf 0x14b144bd119) (.leaf 0x61dd6123798daf35d0c492d64084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10ff) (.leaf
      (words [0xe11f107c2041c0c3, 0xb982d08a7423b47, 0x788c863208c7831d, 0xd44c900637d8dec3,
      0x70f58a962958855e, 0x320c6668988361c1, 0x83]))) (.leaf 0x66e0c8e3230b621f787dc)) (.fork
      (.leaf 0x176b3cdced3) (.leaf
      (words [0xcc1f107c21dec107, 0x4b992d8c8f11f387, 0xcf8ff031f8c7431c, 0x966c19aa5d617525,
      0x1f8])))) (.fork (.fork (.fork (.leaf 0x669ca6d)
      (.leaf 0x5c6d04e31e8c732d8c90922b87c2041c0c1)) (.leaf 0x6684de61f540c3)) (.fork
      (.leaf 0x18955da570f) (.leaf 0xecf1f387cc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4afd2b9) (.leaf 0xd5e3218c822bc87e1030c087)) (.leaf 0xb3e28487ba)) (.fork (.fork
      (.leaf 0xff33b14e97) (.leaf 0xde735d47c20420087)) (.leaf 0x19a55cfcc9331c48eb1f5c7c5)))
      (.fork (.fork (.fork (.leaf 0xb3b283c9bf) (.leaf
      (words [0xe11f607c2041c0c1, 0xc7831ccb922d607, 0x10de73234c8431f, 0x95d0971157bd0064,
      0x669599]))) (.leaf 0x10123234c351f84085)) (.fork (.leaf 0x14ad4955241)
      (.leaf 0x57951363fc4c862d689f41f607d6)))) (.fork (.fork (.fork (.fork (.leaf 0x44c47d5)
      (.leaf 0x1873585d16a4024ff83fd8ed83224b581f507d2032c085)) (.leaf 0xf393cb0ec5357c9dc)) (.fork
      (.leaf 0x1711401cffb) (.leaf 0x162b31f4c7431c4107))) (.fork (.fork (.fork
      (.leaf 0x19a32e4cb61) (.leaf 0x66e163937dcba02e70b4f29d0a70251089120647d51f14753)) (.leaf
      (words [0x2d1f807c31d400cd, 0xeda321c9e420c88, 0x390044000ffa3fc, 0x65c3d63d57950144,
      0x19c]))) (.fork (.leaf 0x1f9d67059a3) (.leaf 0x19ab3798db11f5c106))))))

/-- A part of `db6_9`. -/
def db6_9_58 : Bank ℕ :=
  .fork db6_9_56 db6_9_57

/-- A part of `db6_9`. -/
def db6_9_59 : Bank ℕ :=
  .fork db6_9_55 db6_9_58

/-- A part of `db6_9`. -/
def db6_9_60 : Bank ℕ :=
  .fork db6_9_52 db6_9_59

/-- A part of `db6_9`. -/
def db6_9_61 : Bank ℕ :=
  .fork db6_9_45 db6_9_60

/-- A part of `db6_9`. -/
def db6_9_62 : Bank ℕ :=
  .fork db6_9_30 db6_9_61

/-- A part of `db6_9`. -/
def db6_9_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf
      (words [0xb420648111f080c1, 0x4b1327a09e5251c8, 0x238c883210c3f30a, 0xe3b28df135a8c923,
      0x83c98f233b50ec, 0xf962945e51224049, 0x620575a5d6174a5c, 0x1e5f]))) (.leaf 0x20c366dd9ab))
      (.fork (.fork (.leaf 0x19ab2e8cb61) (.leaf 0x5d816393cb8ee73b348221f547c5))
      (.leaf 0x19c658f5190404cec53238b6227a883220b47e31f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x44ec7df) (.leaf 0x3224c7931c4b522d308fa23d08241f807dd1f547cf1f300c3)) (.leaf 0xd9a))
      (.fork (.leaf 0x17114024fff) (.leaf 0x162b37e8d7931d0c712e78107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4df537b) (.leaf
      (words [0x11f847d81dec0c3, 0x8b4c2d0caf529d09, 0x220c7c31ecc7831b, 0xe3b50ed237e8c8d3,
      0x886621164258f0ff, 0x1]))) (.leaf 0xc7e2d488fa1f380c3)) (.fork (.fork (.leaf 0xffb3b3ce97)
      (.leaf
      (words [0xc920407c21de4107, 0x8c492c74a6a24f08, 0xb9ceca37b0d6431b, 0x64050ff83fd8f233,
      0x17844a5122448501, 0x19a261d96225871]))) (.leaf 0xdb12d809081f7c7d7))) (.fork (.fork (.fork
      (.leaf 0xba729ec9bd)
      (.leaf 0x66a99a5666171958a55ef4018c8d3210c7c31ccb922d607d81f587c204200c1))
      (.leaf 0x611d009276c7e11f307c2)) (.fork (.leaf 0x16394ad5251)
      (.leaf 0x62518773798daf31f0c723118a601f607cc1f0c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3170c5a) (.leaf 0x3388b442a1c9f027989c723dc8c422e88911f2c0c1))
      (.leaf 0x66718705d116183790a5f)) (.fork (.fork (.leaf 0x61d4c85)
      (.leaf 0x5d357113c58dfa321cc782e489e024ec8ff1f34108030c087))
      (.leaf 0x5cf8ed337e8d5f31f48ae1f280c1))) (.fork (.fork (.fork (.leaf 0xedd24048b1)
      (.leaf 0x669199945c0c932d84b582d387dc1f607c30304085)) (.leaf 0x3ce0f2e3c40d5f27788b2)) (.fork
      (.leaf 0x15114645113) (.leaf 0xffb3f2ced130f40c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44d40cd) (.leaf 0x6219884620987e5d595e537ecb44242890424088f623a8107))
      (.leaf 0xcd830a4b66243882e20b07e3)) (.fork (.leaf 0x18473b94ed9)
      (.leaf 0x66d989a32247d41f480c1))) (.fork (.fork (.fork (.leaf 0x66c4a77) (.leaf
      (words [0xae20647e31f80107, 0xca7429c0a6c29808, 0x230c7330a4b612c1, 0xa3788de03248c903,
      0x9a45d117404138df, 0x1f8966b1]))) (.leaf 0x5764ff83fd8ec535d0c8231e8b562d387d51f300c3))
      (.fork (.leaf 0x19a15d35719) (.leaf 0x173f4020c751f307c21efc0cd)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27749db) (.leaf 0x3578c8d3224c8231ccaf220a47e10304087))
      (.leaf 0x46390623cd8cde2ec882d)) (.fork (.fork (.leaf 0x1013323cc3f)
      (.leaf 0x3240c893218c8431e8a6a29847d61f107c21f04107)) (.leaf 0x114044d912c44889f1))) (.fork
      (.fork (.fork (.leaf 0x189920c47d9) (.leaf
      (words [0xd61f307c31de40c3, 0xc2b2bc8a601f807, 0x244c883218c8431e, 0x466817555d397403,
      0x19a]))) (.leaf 0x19a535e0c870304086)) (.fork (.leaf 0x1875411500b)
      (.leaf 0x162b321cc74311cb512d38af3)))) (.fork (.fork (.fork (.fork (.leaf 0x61f5879)
      (.leaf 0x320cb071f840c1)) (.leaf 0x1268497925435f09f9)) (.fork (.fork (.leaf 0x16193c44ecd)
      (.leaf 0xdae3220c863208b4e23f87d2)) (.leaf 0x19a85cfd00937dcc8629a87e0))) (.fork (.fork
      (.fork (.leaf 0x44b49f5) (.leaf 0x16293784c903234c7c31cc7e11f3c7c204240c1))
      (.leaf 0x18955da88321f4c7c1)) (.fork (.leaf 0x1999584d5ef)
      (.leaf 0x7e2d9995d44ec43798d743244c7c23f87c3041c0c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ce4f37) (.leaf 0xce22eccba92bd49c7256c75c)) (.leaf 0x8301f9479a0cd92540824)) (.fork
      (.fork (.leaf 0x111f366cd73)
      (.leaf 0x66c199e667187661ad8455878dea3240c8c29a880f1f807de1f707d51f387cc))
      (.leaf 0x44c4fcb3b6cb57))) (.fork (.fork (.fork (.leaf 0x4e24905)
      (.leaf 0x186f5d5561f3234c892d60b562bc8a74243890823f87e31f0c0c1))
      (.leaf 0x164058d962c5889618583960457e937c4de91223fd8eca31d08ed)) (.fork (.leaf 0x184544ed135)
      (.leaf 0xc6f311c7c3)))) (.fork (.fork (.fork (.fork (.leaf 0x2d247c3)
      (.leaf 0x3218c8231f0af21f080c1)) (.leaf 0x67019b637e0dee3790d7635b0d622d80908)) (.fork
      (.leaf 0x113b405cfcb) (.leaf 0x61b962b5864d7831d0c7229b49e11f34107))) (.fork (.fork (.fork
      (.leaf 0x12652d74b2b) (.leaf 0x15ef44a911f3590c8d32147e1))
      (.leaf 0x671963d464d120447cd793124bb3256c7e21f7c7c4)) (.fork (.leaf 0x19b161fd845) (.leaf
      (words [0xf224208ea1f34106, 0x8b582d18b4229dc9, 0xfc8dfb3798db131c, 0xa621d75758a161e3,
      0x189])))))))

/-- A part of `db6_9`. -/
def db6_9_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224c891)
      (.leaf 0x66818455848de632087d7)) (.leaf 0x4480ff43b20c702d107c1)) (.fork (.fork
      (.leaf 0xe9530f4c33) (.leaf 0x175b58a55db3c80ece31ccb9c1f347c2))
      (.leaf 0x6269899624170f58f51363fc0d783218c8231f490120c87d81f587cb1f0c0cd))) (.fork (.fork
      (.fork (.leaf 0x163520947c1) (.leaf
      (words [0x601f587d41f080c1, 0xcc75311cc342c74a, 0xb50de03594c91320, 0x85cf962157b4f1c3,
      0xf9666ad9a3666187, 0x1]))) (.leaf 0x1efc779)) (.fork (.leaf 0x1757413cfff)
      (.leaf 0xece31e8c332bcc7cd)))) (.fork (.fork (.fork (.fork (.leaf 0x58bd629)
      (.leaf 0x7e259993784c8c2d807e21f807dc)) (.leaf 0x176a5d80df837b8de4369cd7635b0d622d388f6))
      (.fork (.fork (.leaf 0x12bb3cdceab) (.leaf 0xde735d47cc1f107c2)) (.leaf
      (words [0xe11f507c51d70750, 0xa6a23fc8eb20c07, 0x234c292d80b5829b, 0xa3c68f163c50cd23,
      0x86e5cfd6244010ff, 0x20cc79d19a86269])))) (.fork (.fork (.fork (.leaf 0xf17299c9db)
      (.leaf 0x1f89669199a621187e58a561c3240c8d31f0c7230aca601f707c21ef80c1))
      (.leaf 0x11334138c87311cc3523fc8c422b88931f540cb)) (.fork (.leaf 0x173f584d5db)
      (.leaf 0x15d940190043fc8ff03798daf3234c7d31c47e01f0c106))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x378cde1) (.leaf
      (words [0x281f847c8030c087, 0xcb9c2d5caf229c08, 0x7d0d5f3218c8531c, 0x64000ffa3b50df73,
      0x75258a513b44b112, 0x558765db97615d61, 0x20cd79]))) (.leaf 0x117a45c1166311c8c4)) (.fork
      (.fork (.leaf 0xec5366cd61) (.leaf 0x6699120447cc8831f8c7c3124b602d588f61f707d81f0c0c1))
      (.leaf 0x19995cfd711578d0083fc0edc3798c932e20b4e2d30b431f887e01f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x44248c3) (.leaf 0x62097522bc87e11f040c3)) (.leaf 0x17194048fff3234c351f840c3))
      (.fork (.leaf 0x171944ed12f) (.leaf
      (words [0x1b1f887d21f38085, 0xa6327d09e4251c8, 0x11cc3e2e8cb8e29d, 0x837d8daf35bcd6a3,
      0x16a40410083fc0ed, 0x18735d5561b45e1]))))) (.fork (.fork (.fork (.fork (.leaf 0x61ac0cd)
      (.leaf 0xd7835d0b622d60af21f340c1)) (.leaf 0x24208fe23d08ea)) (.fork (.leaf 0x19a13c64ee5)
      (.leaf
      (words [0x4e23ac7e11f307c5, 0x8d6f3224c7d31c4b, 0x20ffe3f2ced036b, 0xd44ed12b404900e4,
      0x5d795e])))) (.fork (.fork (.fork (.leaf 0xf352ec4b07)
      (.leaf 0x5870df03234c7e31cc7e11f387cc1f080c1)) (.leaf 0x20be7e48cd2224483220b0753)) (.fork
      (.leaf 0x1f8b5d5d74d) (.leaf 0x5cfcc7c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd4b31) (.leaf 0x624188d44ecedd3580c893218c342c209011f600c1))
      (.leaf 0xb662d70b522d209bd)) (.fork (.fork (.leaf 0x15e53214c71)
      (.leaf 0x175b44a91283ff8ffc3c98ba220647cf)) (.leaf 0x5d590083fc0c8631f0a601f747ca1f0c0cd)))
      (.fork (.fork (.fork (.leaf 0xb4323ac891)
      (.leaf 0x5da519344c1129448911e3fc8c903234c8731f8c7c31e4c7231c09f21f380c1))
      (.leaf 0x3ce0f36357cb08276c8b5)) (.fork (.leaf 0x19ad414d00f)
      (.leaf 0x1fa07e59e532e54a6a2998109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1fa27e81f9e7e71f9a) (.leaf
      (words [0xe01f747d71f040c1, 0xb0823ac81b201c7, 0x7e8de13580c7330d, 0x941390123ba0ee63,
      0x1f8]))) (.leaf 0xa7629b0a62)) (.fork (.fork (.leaf 0x171b3bacecf) (.leaf 0x7c9))
      (.leaf 0x4478ff231cc7c2))) (.fork (.fork (.fork (.leaf 0x584ca63)
      (.leaf 0x579500e3590c8631ecc731f5c7c20304087)) (.leaf
      (words [0x2e206c7dd1f540cb, 0xca5e24c88f122408, 0xfc4f2e379cc862d5, 0x861cd5ed44d90063,
      0x19a1626989]))) (.fork (.leaf 0x1f9758e5623) (.leaf 0x4048fcb3b68ed03578c2927787e1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x44b5127) (.leaf
      (words [0x191f487c11d400c3, 0x8a70251090120a08, 0x7dcc862d5cb4f2bc, 0xa61d8f2e3b9cee13,
      0x832189]))) (.leaf 0x18966230db12d60900)) (.fork (.fork (.leaf 0x175737dcda7)
      (.leaf 0x66c0d743240108)) (.leaf 0x66e999c4e6126c45010144048c903238c8c2d887dd))) (.fork
      (.fork (.fork (.leaf 0x184524248ff) (.leaf 0xd783240c8d2bc8a60))
      (.leaf 0x87dd88e611d6343cdcf313b28ec43364c9231f8c73)) (.fork (.leaf 0x199d459d13b) (.leaf
      (words [0xdc1f38106030c085, 0x4c472988a6127c87, 0x798c90321cc7c31c, 0xa4000ffe3b98dea3,
      0x1e53585d16]))))) (.fork (.fork (.fork (.fork (.leaf 0x3bac7e1)
      (.leaf 0x3240c863208c7c2bc87c2)) (.leaf 0x1f895d4d74120647c9)) (.fork (.leaf 0x15ef403cff3)
      (.leaf 0x5c4512637e8c913238c8631e4c712d88b5a1f747d81f587cd041c0cb))) (.fork (.fork (.fork
      (.leaf 0x17492e4cb53) (.leaf
      (words [0xd21f1077b041c0c3, 0xc732d30a741f847, 0x218c8231f8c7c31e, 0x13c28ee73b50de63,
      0x19bc5d7cf3]))) (.leaf
      (words [0xbf23d88b01f8c7c3, 0x8af327a89e827709, 0x348c8e3220c712d3, 0x43a84d6a3580d5f3,
      0x124020ff43cd8ed, 0xf176b58f912c4485, 0x19c666]))) (.fork (.leaf 0x1f9d626d875) (.leaf
      (words [0x71f3c7c41d44085, 0x4c7c2e24a6020448, 0xc70f163b9cde6324, 0x85d9174245e51313,
      0x66ad9a4666d87])))))))

/-- A part of `db6_9`. -/
def db6_9_65 : Bank ℕ :=
  .fork db6_9_63 db6_9_64

/-- A part of `db6_9`. -/
def db6_9_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7cd) (.leaf 0x620975658a8dfb))
      (.leaf 0x27d09ea278075b)) (.fork (.fork (.leaf 0x1e5f2e7cb8b)
      (.leaf 0x6680ed13218c7b31cc7e01f587c204200c3)) (.leaf 0xd6431f41060304084))) (.fork (.fork
      (.fork (.leaf 0x139b1f847af)
      (.leaf 0x6684de03244c893210c8231f0c472d10a601f807d61f307c3030c085)) (.leaf 0x13e64ae8cde))
      (.fork (.leaf 0x1749410cffb)
      (.leaf 0x18475cf901435d0c722d84b592d1890f1f5c7cc1f04107030c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x52ed4b7) (.leaf 0x19bc5d9163831cc8221f647c1))
      (.leaf 0x19c466e94c44e6126c45010143ba0c902d907dd)) (.fork (.fork (.leaf 0x11273b54ea1)
      (.leaf 0x61b4ee73780d7531c0c6e1f080cd)) (.leaf 0xeea3ba0edd3b40c8f2d84b59))) (.fork (.fork
      (.fork (.leaf 0xe97279c9dd)
      (.leaf 0x19a558a561d44c100a40190043234c7a31cca7427787e11f0877b04200c1))
      (.leaf 0x19a861f17505890df029b0a6a)) (.fork (.leaf 0x19c74fad39b)
      (.leaf 0x19a461dd7495d0d71937a8de1369cc8c2d0c908))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3364cd3) (.leaf 0x19bc6234f313b74eca3b10d7835b8cd93214c731f887e01f5c0c1))
      (.leaf 0x19c2625976a58f8a85)) (.fork (.fork (.leaf 0x66acc93)
      (.leaf 0x668188161b974957bcff03b107e01f5c7c5030c084)) (.leaf
      (words [0xfe1f707cb1f0c0cd, 0xb4329dc93124208, 0xb94de63234c7d2e2, 0xa61d186d5794ff03,
      0x19a7666187])))) (.fork (.fork (.fork (.leaf 0xffb23ec8bb) (.leaf 0x35d4c8e3210c7a31c07c3))
      (.leaf 0x5d9176044c90063208c782d307e11f547cc1f287c41f080cb)) (.fork (.leaf 0x161d45c511f)
      (.leaf 0x5d3161744b11264010ffe3fe8ff33fc0e973578c3d2c1c9e91f280c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x52d40cb) (.leaf
      (words [0xc81f587cd1f080c1, 0x8c8231ccb632bc88, 0x4e8dfa3230c89321, 0x461e17565d0d61c4,
      0x7e259a]))) (.leaf 0x7e59f9279a8cd83358cd22e48b8829d8887)) (.fork (.leaf 0x187d3c74ee1)
      (.leaf 0x1e55668175558856193ff0c9331f4c712d4c8eb1f887cc1f147c21dec108))) (.fork (.fork (.fork
      (.leaf 0x3794b8f) (.leaf 0x83319c766cd8964188f243c40d5f2d3c9de22c88191f8c7c1))
      (.leaf 0x11343b7cc8231c4b582d58b432bcc9f223fc7d51f0c0c3)) (.fork (.leaf 0x1e5d5d5d73f)
      (.leaf 0x18775848de631d07e1041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x298ca5f) (.leaf
      (words [0x9120a47d20304087, 0xb112c20a7427a08, 0x57cc8d3208c7330d, 0xb4034f313b20ec43,
      0x9bc6269890623513, 0x1]))) (.leaf 0x14ba4e3926232188ff)) (.fork (.fork (.leaf 0x113b324cc47)
      (.leaf 0xff33fc0c8631ec8f61f807cc04180c3))
      (.leaf 0x19a466818785d2162058710083fc0c912d38a60201c7ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x1f8b206c811) (.leaf
      (words [0xc21de41060304085, 0xb421f807d41f147, 0x1e0c72311cb4e2d2, 0x35e0c90321cc7c3,
      0x87861b15e545c112, 0x7e25]))) (.leaf 0x35d8d6c3588c752d208f020c87c5)) (.fork
      (.leaf 0x1899419500d) (.leaf 0x5c6512c44a4ee43b38d5e3240c3c2d40b4e2c409f423101090304087))))
      (.fork (.fork (.fork (.fork (.leaf 0x66a59a3) (.leaf
      (words [0xd71f2c7c51f080c1, 0x88b122448191f807, 0x9c09de251090822c, 0x2e70b602d64b482,
      0xc8e320cc7d31c4ba, 0x9cdf7357cc933240, 0x40490083fc0f243b, 0x1e555cf9711])))
      (.leaf 0x19a46668c8f24287de)) (.fork (.fork (.leaf 0x16393cb4ec5)
      (.leaf 0x1e5f668d7445d04de732248ff04200cb)) (.leaf 0x66847e1))) (.fork (.fork (.fork
      (.leaf 0x49249fb) (.leaf
      (words [0xdc1f3c77b041c0c1, 0xa6a23c08ee1f787, 0x798c7c31e8c7829d, 0xd668962a58a56213,
      0x1e5]))) (.leaf 0x66918785d3162037b0a6a)) (.fork (.leaf 0x1e55587561b) (.leaf
      (words [0xe81f787dc1f4c7cc, 0x8b922d80b562d3c9, 0xb40da53208c782e5, 0x34000ffc3fd8eda3,
      0x71b5c3d048403900, 0x8187f5db97645d35, 0x66919a266])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x405d011) (.leaf 0x79559a261d962358791323fecd643208a7422e87d6030c084))
      (.leaf 0x463118235e4b1a27b88c2)) (.fork (.fork (.leaf 0x14b736bcd91)
      (.leaf 0x19b05c3cde13240c892d5c7dc))
      (.leaf 0x57bd13140490084010ffe3f2cc7e31c4b6227a07e31f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x161f24ec8eb) (.leaf 0x668188061f987661d173e5c3cc7d2980109))
      (.leaf 0x164058d962c5889618583960457e937c4de91223fd8eca31d08eb)) (.fork (.leaf 0x187545bd139)
      (.leaf 0x61dd6123798daf31f4c47)))) (.fork (.fork (.fork (.fork (.leaf 0xda51f24779)
      (.leaf 0x186f37e8c903214c7c31e8c73311cb632bc89051f887d81f287c21dec0c3))
      (.leaf 0x62018763220c851f5c0cb)) (.fork (.leaf 0x1517419cfef)
      (.leaf 0x79559b0669987544810124044ed037acc93321cc4930cc8f623b07e01f700cb))) (.fork (.fork
      (.fork (.leaf 0x161d2e54b49) (.leaf 0x66a98475d48de63224c732d608f51f847d31f1077b041c0c3))
      (.leaf 0x66b575a5d615ed3b9ced7324cc3324288b022b87de1f0c0c3)) (.fork (.leaf 0x1e69623586f)
      (.leaf 0x1fa35da574b45c112e44b0dfb31e4b4f2c74a71224c0c1))))))

/-- A part of `db6_9`. -/
def db6_9_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f7)
      (.leaf 0x3b9cec432247e01f507d20304087)) (.leaf 0x45090163ba8c922d987dd)) (.fork (.fork
      (.leaf 0x3c54c35) (.leaf 0xde73240c863210c7a2d84a601f587c41f08107))
      (.leaf 0x163d58d55ed3fc0c8620cc7cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x176520a47cf)
      (.leaf 0x66855e34000dfb35bcc86320caf21f0c0c1)) (.leaf 0x4fa93e02cd0a08)) (.fork
      (.leaf 0x1845403d00b) (.leaf 0x61fd71b58acfcb3a84c8d31d0c3c30d4b4e2d30b102bcc7cc)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d65755) (.leaf 0x795587e61b0c8724047d5))
      (.leaf 0x113a40387e1)) (.fork (.fork (.leaf 0x15db3b54ec5) (.leaf 0x32247c41f080cd))
      (.leaf 0x5c6d142450113444a4d743234c71))) (.fork (.fork (.fork (.leaf 0x403c9e5)
      (.leaf 0x10083b6cc842d80b4224048f51f840c1)) (.leaf 0x5764c7b31cc8f61f28109)) (.fork
      (.leaf 0x186b584d5e5) (.leaf 0x3798b9e1f0c084))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b5ced3) (.leaf 0x18474048ffe3234c8731d0c722d087e11f300c3))
      (.leaf 0x5d5974c5d08c7f23d87ca)) (.fork (.fork (.leaf 0xffb3694d6b)
      (.leaf 0x44e1136447d00735d4c9031f8c7c2d807cf1f30084))
      (.leaf 0x4020ec431e8c702d88b582d4cb4e1f847d21efc0cd))) (.fork (.fork (.fork
      (.leaf 0x113b24248c9) (.leaf
      (words [0xc61f5c7c41f080c3, 0xb432c74af227c88, 0x1d4c7231c0b582d1, 0xa4488de73234c863,
      0x17405c3d16]))) (.leaf 0x6265769545950e53014bd52b94a45288a13)) (.fork (.leaf 0x175545fd127)
      (.leaf 0x5c650133ffcff5)))) (.fork (.fork (.fork (.fork (.leaf 0x8eb1efc751) (.leaf
      (words [0xd31f347c20304085, 0xcc472d34a6a1f607, 0x224c863208c7c31c, 0x8450cdfb37c0c903,
      0x187]))) (.leaf 0x66c99b066b19aa)) (.fork (.leaf 0x1f973cbcf1b) (.leaf
      (words [0x29298093b1f840c3, 0xdfb37c0c8d321cc, 0x48904a4048f163b4, 0x961a975b5d011764,
      0x1f8])))) (.fork (.fork (.fork (.leaf 0x111f2d0cb1b) (.leaf 0x6681749379ca741f807c41f080c1))
      (.leaf 0x19c658d513d447ccd93238c4724287dc)) (.fork (.leaf 0x20c75dad755)
      (.leaf 0x61fd75745e100e4010ff23ba0ed43b10e9737c4de62e70a6327a48f11f14106)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e38b8c2e28b88) (.leaf 0x4ac12ac3cbcead))
      (.leaf 0x450113644b112235d89ef)) (.fork (.fork (.leaf 0x5d1cc7d) (.leaf
      (words [0xde1f087bf1d70108, 0x8a6120648071f8c7, 0x21cc7930a4a70299, 0x637e8df43248c903,
      0x71158a961e5764f1, 0x1f9279559ac61d9])))
      (.leaf 0x19a157bd0083fc0dfa3210c782e7890123d47cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x35dc8c9) (.leaf 0x20c27e59e6a79a1e6466f1890586cc7f))
      (.leaf 0x7e71f9237c4d7635b0b92299893a)) (.fork (.leaf 0x19c7419d017)
      (.leaf 0x10043fc0fcb35d0d5e30fcc2827780c3)))) (.fork (.fork (.fork (.fork (.leaf 0x3f9c085)
      (.leaf 0x61a973e37d8dec35d4d7230a0a742310107)) (.leaf 0x1e5d5d697585d49741)) (.fork (.fork
      (.leaf 0x17513c74ed7) (.leaf 0x109)) (.leaf 0x5d2173e58acc712d84b4629d47e11f107c1041c0cd)))
      (.fork (.fork (.fork (.leaf 0x61aca5d)
      (.leaf 0x7975e5566698455d296215878dfa37d0de6324ca6a1f607d61f507ce1f287c4))
      (.leaf 0x19a15d0d61f3b108f41f540c3)) (.fork (.leaf 0x18755d3570f)
      (.leaf 0x666d86f6115743))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x461d183)
      (.leaf 0x20cd3578c863208af529d08291f847d41f307c1030c087))
      (.leaf 0x5db17585d3973a5cc14b04e1112c40000c1)) (.fork (.fork (.leaf 0x1e5d37d4de1) (.leaf
      (words [0x3f2c4c8ba22e0087, 0xcd6f3220c7c31e0c, 0x1cf0a3b5cecd379, 0x862057405c6d0084,
      0x795599]))) (.leaf 0xc8e32307e1))) (.fork (.fork (.fork (.leaf 0x19b9254490b)
      (.leaf 0x5d48c903234af2)) (.leaf 0x1876611d62137d8dec3788c8631e0c732d30a741f707d21f207c4))
      (.fork (.leaf 0x19c1464513b)
      (.leaf 0x61dd13440e100e3fe8ff23a5cde636bcd793244c7c31c8c4929809f41f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40547e3) (.leaf 0x199b5d04c9131e0b4c1f200c3)) (.leaf 0x7e2de5f))
      (.fork (.leaf 0x16254124ff9)
      (.leaf 0x17113b50dfa35e0c8331f0c7431c47e01f747cc1f207c204200c1))) (.fork (.fork (.fork
      (.leaf 0x18792e54b59) (.leaf
      (words [0xd61f507c91de00c3, 0xb4229a89de1f847, 0x380c863214b4c2d2, 0x13b34df4379cd5f3,
      0x61257b55db3c8cee, 0x621175358ad]))) (.leaf
      (words [0xf623b08911f700c1, 0xc7a2d38b1127908, 0xfc8ed43a7ce97359, 0x6400d0003ff0ff53,
      0x71944d1120402500, 0x5da1]))) (.fork (.leaf 0x1e5d66b5999) (.leaf
      (words [0xd71f3c7c01d440c3, 0x8b4c24c48071f747, 0x8891303798c9131c, 0xb62057585d397435,
      0x199])))))))

/-- A part of `db6_9`. -/
def db6_9_68 : Bank ℕ :=
  .fork db6_9_66 db6_9_67

/-- A part of `db6_9`. -/
def db6_9_69 : Bank ℕ :=
  .fork db6_9_65 db6_9_68

/-- A part of `db6_9`. -/
def db6_9_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec47ad)
      (.leaf 0x58a96123b98de63238c8431d0c2920647d7041c0cd)) (.leaf 0x21f567059b7)) (.fork (.fork
      (.leaf 0x6fbcb89) (.leaf 0x61b17505d0d7113b84ecd37c0de03224b0729a8a60278494722bc7e1))
      (.leaf 0x19c658f50134020c8e2d889ea256483220b47e31f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x124d1f047a3) (.leaf 0x19ab58a513040190043fc8eda36bcd783244c79311c7e01f307c3))
      (.leaf 0x590963c3364c7031b87c0)) (.fork (.leaf 0x171b403d001) (.leaf 0x58acc7431c4107))))
      (.fork (.fork (.fork (.fork (.leaf 0x4f853db) (.leaf
      (words [0x9120947d51d4c0c3, 0x4b582d3cb48243c8, 0x8f16233cb8ee73b8, 0x362398795d916425,
      0x1fa07e699a]))) (.leaf 0x3360828)) (.fork (.fork (.leaf 0x100f3bace97) (.leaf 0xde71f08108))
      (.leaf 0x66a173f29a87d7))) (.fork (.fork (.fork (.leaf 0xcdf2a1c9c9)
      (.leaf 0x199961c174d5d0961d4040eda379cc8d3210c7c31cca601f847c2041c0c1))
      (.leaf 0x57b5009276c7e1)) (.fork (.leaf 0x15074f6d36d) (.leaf 0x4478ff231b8b42))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3220c863210c82)
      (.leaf 0x1e555d2962a44ecf163578c8d3224c8631ccaf520a07d81dec1080304087))
      (.leaf 0x66b98825d5962a37d8a71)) (.fork (.fork (.leaf 0x1897337cc85) (.leaf
      (words [0xcd1f14108030c084, 0x4c2b2c1ca741f547, 0xb10dfa3590c8731e, 0xe4038ff03c58ee73,
      0x9a666718815c4561, 0x7955]))) (.leaf
      (words [0xdc1f2c7c31d4c0cd, 0x88f622448051f8c7, 0x9dca74298093123f, 0x93208ba02d64b4e2,
      0xee837dcde03240c8, 0x7174958850123c64, 0x66])))) (.fork (.fork (.fork (.leaf 0x3f748b9)
      (.leaf 0x61b0d783240c7c2bc80c1)) (.leaf 0xf303cb8f2c)) (.fork (.leaf 0x15ed44f511f)
      (.leaf 0x411104040490043fc0fcb3b94dea36bcd6529ac9e91dec109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a6c107) (.leaf 0x7e25e5d3788b8a2978819)) (.leaf 0x19a12e4893a2038109)) (.fork
      (.leaf 0x18773c64ed9) (.leaf 0x162b5864c7431c47e11f10107))) (.fork (.fork (.fork
      (.leaf 0xc492c74af5) (.leaf 0x5d5d74e5d1162931f0b4d23c08ee1f5c7ce1f307c41de00c1)) (.leaf
      (words [0xf11f747d51f3c0c3, 0x4b99241090023e88, 0x7c0c913224c7931c, 0x967059a05d7d6293,
      0x20c]))) (.fork (.leaf 0x19b35d4d719) (.leaf
      (words [0x4720647c01efc108, 0xcc7231c0b1d27789, 0x20eca37e8c8d31e, 0x44d101640510124,
      0x58b962c450914]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d49f1)
      (.leaf 0x357cc342c208b3)) (.leaf 0xec03ad8eac35888b1)) (.fork (.fork (.leaf 0x112731f4c47)
      (.leaf
      (words [0x5e29707d61f107c2, 0x8b882d80a6a2988a, 0x240c863214c792e2, 0x4584cf143b70de63,
      0x99c61c186f5d1974, 0x6679]))) (.leaf 0x4afd2b02c90833))) (.fork (.fork (.fork
      (.leaf 0x19ab20647e3) (.leaf 0x15e53798c9031f0c7b2d10af21f4c7c204240c1))
      (.leaf 0x19b7338cc8e3230b6624207dc)) (.fork (.leaf 0x188d415d005)
      (.leaf 0x5c64ffa3f2cece31d0c3f30d4b4c1f807cc04180c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x625d895) (.leaf
      (words [0xd71f081070304084, 0xb602c20a7427787, 0x57cc8331f0c7330d, 0x6667100e3b9cdfa3,
      0x19a]))) (.leaf 0x66d988a5d78a7d)) (.fork (.fork (.leaf 0x16233c74ecb)
      (.leaf 0x66ad62935d4c8832180cd)) (.leaf 0x5cfcf2e3b90ece35e0d5e3218c7127d07e11f58109)))
      (.fork (.fork (.fork (.leaf 0x117329ac9f3)
      (.leaf 0x5d3561d4048c903230c7c31ecc731f847c2041c0c1)) (.leaf 0x4010ed83218c8431247d7)) (.fork
      (.leaf 0x19a958755ef) (.leaf
      (words [0xea20607dd1f3c7cc, 0x8b4c27a893124208, 0xe8cb9c2d80b582d4, 0xc3218c7c31e8c782,
      0xf263b5cdf436c4c8, 0x7d01040290083ff0, 0x5d5d73e5c4562c44, 0x19b06685878])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x4004ffd) (.leaf
      (words [0xc41de4107030c087, 0x9c720a07d41f347, 0x1ccc2b2d58af2277, 0x43590d603208c743,
      0x7113cbcee737dcdf, 0x1]))) (.leaf 0xcde3350c2b2bd09c8)) (.fork (.fork (.leaf 0x117537c4d79)
      (.leaf 0x176a464114044e912f4044ec53a7ce9732348ae)) (.leaf 0x173f5c6513031d47d71efc0cd)))
      (.fork (.fork (.fork (.leaf 0x52fc90f)
      (.leaf 0x1e6866f19b8666986e5d90de03240c8d3224b582bc87d9)) (.leaf
      (words [0xdb1f847cf1f107c2, 0x4b3e2ce0b072bcc9, 0x190c352d60b4e2d2, 0xa3640d5f3234c843,
      0xff43cdcf2f3b48ec, 0x418475d91634541c, 0x19b762]))) (.fork (.leaf 0x187745b5131)
      (.leaf 0x18775d2513a3ffcde636bcc7d311c7d71f08085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x321c7d7) (.leaf
      (words [0xe21f807d81f040c3, 0x90023b08c8201c7, 0x1ccc4730a0b662d8, 0x33220c8231f0c7a3,
      0x99a58715ed45a914, 0x66a99a46681]))) (.leaf 0x66c99b0324cc8c243890820647de)) (.fork
      (.leaf 0x12553ff4fd5) (.leaf 0x4498ecf37e8c712e78b1d1f34107))) (.fork (.fork (.fork
      (.leaf 0x15ef2d8cb45) (.leaf
      (words [0xe11f647c41f080c3, 0xcb4c298082220647, 0xb9ceca3780c7831c, 0xc5d916295874f313,
      0x79559b]))) (.leaf 0x19c666f163544f511f31c4c471f787dc)) (.fork (.leaf 0x1e5561e586f)
      (.leaf 0x79a918645e117045b8de135d4c472e70b922c74a6027c8893))))))

/-- A part of `db6_9`. -/
def db6_9_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x231c8c3)
      (.leaf 0x19a0620584758a0de63208c7230f4b602bc8a6a29807d7)) (.leaf 0x44b90023b58c7e2d487cf))
      (.fork (.fork (.leaf 0xecf31f4c35) (.leaf
      (words [0xc21f0477b041c0c3, 0x7e31f507d31f347, 0x7709c9251090b240, 0x12d30a6c29a09de2,
      0xc8931ccc292e48b6, 0xaced337e8de7357c, 0x585d5db418904e3b, 0x5566b19aa5d11629, 0x7e25e])))
      (.leaf 0x831cce2))) (.fork (.fork (.fork (.leaf 0x174b203c7c9) (.leaf
      (words [0xec20648111f340c1, 0x8c7c31ecaf224208, 0x7e8d7935b8c91321, 0x15d5971958a16203,
      0xf89797d9a4668d88, 0x1]))) (.leaf 0x3fc4d6b)) (.fork (.leaf 0x17694184ffd)
      (.leaf 0x3230c352c4c7e1)))) (.fork (.fork (.fork (.fork (.leaf 0x5d0d73f)
      (.leaf 0x104e4048fcb3b10dfb3578c863208c332c1c7e21f807d61f507c2041c0c3))
      (.leaf 0x20ca8300dfb37b8de435d8d6c3588b9e29c8946)) (.fork (.fork (.leaf 0x13e73cdceb5)
      (.leaf 0x7d71f080cd)) (.leaf
      (words [0xf201c7e11f087c0, 0xb9629d0a70251c8, 0x57cc8d3218c702e7, 0xe413101240210043,
      0x62a589562245e104, 0x1e55669973f58b1])))) (.fork (.fork (.fork (.leaf 0x3fdc9e9)
      (.leaf 0x57bd13444a911f35907e1)) (.leaf 0x4024c87276c7e11f38085)) (.fork
      (.leaf 0x175358ad5d9) (.leaf 0x118345ccdf035d4c472e58af529c4a6a27c88c62244889))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf
      (words [0xc41f0477a1d4c087, 0x483320947e11f247, 0x77895b23ac8b1224, 0x431c0b492bd4a772,
      0xeca3b20d6f3234c7, 0xe92ac49612523cbc, 0x588961857b55db53, 0x6f590163958d962c,
      0x20cd82fd7]))) (.leaf 0x58b16225860c7123b87c2)) (.fork (.fork (.leaf 0xf1537acd65)
      (.leaf 0x5d20c901f300c1)) (.leaf 0x173f3b74ecb3234c8931c8b0729847c41f087bf041c0cd))) (.fork
      (.fork (.fork (.leaf 0x112723d48c9) (.leaf 0x19b8669199c66697495c64c923240c8e29887e0))
      (.leaf 0x18474024c352d8cb08276c7e11f307c5)) (.fork (.leaf 0x174745a512d)
      (.leaf 0x1877584917644a4f133b44de63784daf3234c7d2d8c9f3201c7e21f847cc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6b34109) (.leaf
      (words [0xd21f0c77904240c1, 0x8b4429a8a6023dc7, 0x230c822d88b602d3, 0x8620587a37b0dea3,
      0x797d9a6668d99]))) (.leaf 0x45a91684599164)) (.fork (.leaf 0x19ab3c8ceeb)
      (.leaf 0x19b762357634191016405101240390013fe8ff03364c8d321cc71))) (.fork (.fork (.fork
      (.leaf 0x10072d5cb11) (.leaf 0x66a97555878c8731f87e11f380c1)) (.leaf
      (words [0x871f747791d4c086, 0x49bf25448ae22448, 0xf4c352d88b1a27d, 0x835d4d6f3350c933,
      0x18c44f50153f34d7, 0x67199c066e1]))) (.fork (.leaf 0x1fa15dbd74f) (.leaf
      (words [0xe01f347c204180c1, 0xa6a24f48fe20447, 0x1ecc7030acb9e2e7, 0x63240c8d31f8c7c3,
      0xffc3fc8e9737b0de, 0x19ad669187f61e0]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d4cb4f) (.leaf
      (words [0xcb1f207c2041c0c1, 0xc9e823b87d31f307, 0x224c7d31d0c7230f, 0x83b74dfa35a8c8d3,
      0x58b113b404900]))) (.leaf 0x3b90eda3b40ec635789dd)) (.fork (.fork (.leaf 0x58bcc73) (.leaf
      (words [0x922d149dc22c0108, 0xcdfa369cc79311cb, 0x10ffe3fc0f163b4, 0xe44b112a404900e4,
      0x18755d3512]))) (.leaf 0x19ab62000cd))) (.fork (.fork (.fork (.leaf 0xbb3256c893) (.leaf
      (words [0xe01f387cc1f200c1, 0xcc7f2d8cb4d23a87, 0x1bd6185848c8d321, 0x466b59a466698746,
      0x1f9679a9e6]))) (.leaf 0x23108ba22c0892)) (.fork (.leaf 0x19b7417500f)
      (.leaf 0x4010ff03f2cdaf35d0d5e3220c8331c0c492d649de1f587c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0xebb) (.leaf
      (words [0xe01f5c7c21f000c1, 0x4a6023d88ec1f887, 0xd8cb602d58b082bd, 0xa3240c8331f4c342,
      0x4e3c58f123ba0df, 0x497565d257435879, 0x7e]))) (.leaf 0x66b588629dc0cd)) (.fork (.fork
      (.leaf 0x17513c5cecf) (.leaf 0x186b)) (.leaf 0x176e5d9171131e88f523ac7ca))) (.fork (.fork
      (.fork (.leaf 0x5d14a61) (.leaf 0x15e53578c8331ecc731f5c7c21de80c1))
      (.leaf 0x19a1587c9f51f540c3)) (.fork (.leaf 0x20c758fd629)
      (.leaf 0x61bd73f4594db13590c8331c47d7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x450513d) (.leaf 0xdfb3224c7323f87d2041c0c3)) (.leaf 0x1fa07e58ded2e58a6a)) (.fork
      (.fork (.leaf 0x187f37d4db1) (.leaf 0x90f)) (.leaf 0x1131320cc4730d4b57))) (.fork (.fork
      (.fork (.leaf 0x188b253c8ff) (.leaf 0x161745a8ec5379cb8e27c09c826f88f12308890))
      (.leaf 0x18474024edf3594c7330d4b4c2c209db23d88b122b87e11f307c2)) (.fork (.leaf 0x19ab45fd13d)
      (.leaf 0x18775848de636bcc47)))) (.fork (.fork (.fork (.fork (.leaf 0x3fec7c9)
      (.leaf 0x1f9679a9e6466e59ab666d88a61ccc75)) (.leaf 0xdf02e60a6c)) (.fork
      (.leaf 0x161340e4ff7) (.leaf 0x3ff8ed131e0b4d1f340c3))) (.fork (.fork (.fork
      (.leaf 0x614cb5b) (.leaf 0x17483240c8229d07e11f587cc1f107c2))
      (.leaf 0x189444a912040290063b78eda36c0c4930acb5824000cb)) (.fork (.leaf 0x20c3623d885)
      (.leaf 0x61e58455d3962245d11354018df136c0c91299893c20407d7041c0cb))))))

/-- A part of `db6_9`. -/
def db6_9_72 : Bank ℕ :=
  .fork db6_9_70 db6_9_71

/-- A part of `db6_9`. -/
def db6_9_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x201c805)
      (.leaf 0x187861156123798c9032087d7)) (.leaf 0x110e3f88eb62cc87ab)) (.fork (.fork
      (.leaf 0xd6930f4c29) (.leaf 0x186f584cde63240c8631eca6a1f587c41f08107))
      (.leaf 0x40210043fe8ff03244c7b1f0c0cd))) (.fork (.fork (.fork (.leaf 0x15e51f547c1)
      (.leaf 0x324cc882d38b4424107de1f4c0c1)) (.leaf 0x116440e0b88)) (.fork (.leaf 0x17494115001)
      (.leaf 0x187f5c6d70f3c58db135d0c8731c8b612d3cb46243c7cd1f04085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x57915e2) (.leaf 0xc8c2d808eb1f887e01f707c1))
      (.leaf 0x10604158df837b8de435d8d693588b1027908b8)) (.fork (.fork (.leaf 0x113b3bacea1)
      (.leaf 0x668586e5848ee735d0c8630ac8fe1f107c20334085))
      (.leaf 0x19b3668d7605cfd62957b4df73230c892e70a7429c08ea1f8c107))) (.fork (.fork (.fork
      (.leaf 0x3b549e1) (.leaf
      (words [0xd31f107c2041c0c1, 0x88b0224c8871f847, 0x77894424f08b422c, 0xd2e70b5629a8a602,
      0xedd3b34de0357cc8, 0x615e54188f263c90, 0x61e986d588961c58, 0x79d19ad61fd87c])))
      (.leaf 0x5d90da435d8c7f2d48b4c1f307ca1f200c3)) (.fork (.leaf 0x184553054b7) (.leaf
      (words [0xfe23d07de1f707c2, 0x4c7031b8b922d148, 0xc64de6369cc9331f, 0x75d317485d0d73e5,
      0x19a4668187])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35e0d7635d0d72)
      (.leaf 0xc863208af21f847ca0304084)) (.leaf 0x37e8df03798c29)) (.fork (.fork (.leaf 0x7e6cce3)
      (.leaf 0x578d11f3ff0ff23fc0e9735d4c8d321cc7a1f0c0cd))
      (.leaf 0x18945db9642463118a450d13932240cd))) (.fork (.fork (.fork (.leaf 0x101124248b9)
      (.leaf 0x10003240c7e31f0af2)) (.leaf 0x18474024c8f2d889db1f847cc1f107c2)) (.fork
      (.leaf 0x171144cd127) (.leaf
      (words [0x472d80b4c231077b, 0x8daf35b8c7c31c8c, 0x1390444048ee83b9, 0x7450113d44911224,
      0x61dd61]))))) (.fork (.fork (.fork (.fork (.leaf 0x171103340c3)
      (.leaf 0x5d591673b10dfa3224c863208c7c31c8af21f340c1)) (.leaf
      (words [0xa029d09471f147be, 0xcce23378c8331d4b, 0x8f963858d161e366, 0x6624988562097565,
      0x20c2626989]))) (.fork (.leaf 0x18913cbcedf)
      (.leaf 0x5c4562b3248c8931f4c712d38b4c2988a601f307be041c0c1))) (.fork (.fork (.fork
      (.leaf 0xecf2d44b07) (.leaf 0x5d20c9031f0c731f080c1))
      (.leaf 0x1fa07e71f9a669189b61f58785d7d7585d10dec3224c7929a88fa1f3c0c3)) (.fork
      (.leaf 0x1e755da573f) (.leaf 0x10123b98c931f8c7e0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a18a84) (.leaf
      (words [0xd41f307ca1f080c1, 0x8ff22448281f847, 0xc20a7427a09c8240, 0x630fcc342d58b112,
      0xede3b20ec4357cc8, 0x4900a4020ffa3f48, 0x623513b418904e40, 0x189a])))
      (.leaf 0x15124f992ba337895b)) (.fork (.fork (.leaf 0x125731ecc53)
      (.leaf 0x17483240c8631e0c7329807cc1f107c2))
      (.leaf 0x668d99b4020ff03244c8629809081f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xa5d24c4887) (.leaf 0x19a4668199c6668c8e3234c872d8ca6224207e01f700c1))
      (.leaf 0xb1b2c1caf3)) (.fork (.leaf 0x19a14115011) (.leaf 0x19a358a10133fc8c4730d47c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x671d9c1) (.leaf
      (words [0xd71f2c7c21d400c1, 0x88ed22448191f807, 0x7789c7251090823d, 0x82bd4a702980a5f2,
      0xb9c2d84b592d38b0, 0xcc7831c8c342e80, 0x37dcde0357cc9032, 0x1e40490083fc0f24,
      0x17555d257445d0d6]))) (.leaf 0x4628d77)) (.fork (.fork (.leaf 0x170f3b74ecf)
      (.leaf 0x19aa66907cc)) (.leaf 0x1847404cc871f840cb))) (.fork (.fork (.fork (.leaf 0x4e14a07)
      (.leaf
      (words [0xe01f787d91f2877a, 0xc8c31e0c6e29a87, 0x8790123b98dea324, 0x261c186e5d296215,
      0x621188]))) (.leaf 0x668562b586d618576d12940e0de131c0b8f2d48b5027b89311f147c0)) (.fork
      (.leaf 0x1e7558f5613) (.leaf 0x61d161237d8c71041c0c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x105c41690584159054) (.leaf 0x17114038d64321cc8231e4c7431c87cd030c087))
      (.leaf 0x15125420d932ce8a0e)) (.fork (.fork (.leaf 0x171136c4da7)
      (.leaf 0x66b4df13240c2a2d80b5a2d588111f60109)) (.leaf 0x3f2cedb1f5c0cd))) (.fork (.fork
      (.fork (.leaf 0x174324cc8f7) (.leaf 0x175358a500435e0c903234c71311caf2)) (.leaf
      (words [0xb5221c7cf1ee07ae, 0x495b243c8f5230c8, 0xc1caf329f49db272, 0xd31f8c3530a4b532,
      0xd763388cdc3350c8, 0xecf2d3b9ced43aac, 0x66dd8473fb0fe23c, 0x19c4]))) (.fork
      (.leaf 0x188d4615135) (.leaf 0x79558775848de636bcc91311c7c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b2c7c5) (.leaf 0x20cc831988461a9752584911f324cc8531f0c7324087dd1f587cd030c085))
      (.leaf 0x32c0c1)) (.fork (.leaf 0x15e5401cff1) (.leaf 0x162b5864c7431c4107))) (.fork (.fork
      (.fork (.leaf 0x5cc4b53) (.leaf
      (words [0xd31f1077b041c0c3, 0x89de24047e11f587, 0x218c8231ccb942d5, 0x83c50dec3590c883,
      0x9a6611d74e5884f1, 0x1]))) (.leaf
      (words [0x321f787dc1d4c085, 0x95123148ae22448, 0xccbb329f49ea279, 0xc31c8c6f3124c3d3,
      0xff03b14d743240c7, 0xf163d464d11f4038, 0x19c666]))) (.fork (.leaf 0x1f8961fd879) (.leaf
      (words [0xd71f307c21d440c1, 0x94724208f4206c7, 0x1e8c7831c8c7029d, 0x632b8ca43268c7c3,
      0x16f3ff0df63380cd, 0x16225861])))))))

/-- A part of `db6_9`. -/
def db6_9_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90d)
      (.leaf 0x40490083f2ced036c4d5e321c7cc1f080cd)) (.leaf 0x11704110f182e50811)) (.fork (.fork
      (.leaf 0xffb31e4c3f) (.leaf 0x20c28301f8979759bd66b19aa3784ba729dc807))
      (.leaf 0x163d4020ff03218c7d1f0c0cd))) (.fork (.fork (.fork (.leaf 0x187520447d9)
      (.leaf 0x3218c7c2bc80c1)) (.leaf 0x9f027989dc27209be)) (.fork (.leaf 0x187340f500b) (.leaf
      (words [0xe21f807dc1f300c3, 0xba32d88b602d307, 0x8495ef3248c8c31d, 0xb5d317445d057195,
      0x79a9e6466ad99]))))) (.fork (.fork (.fork (.fork (.leaf 0x5dbd76b)
      (.leaf 0x186b4138f1c3ba0ed43b28d6030d0b08251c8af)) (.leaf 0x53a13bc3780931)) (.fork (.fork
      (.leaf 0x15ed3bacec5) (.leaf 0xecd)) (.leaf 0x668973f31c0c6e29d0a6a1f707be1dec107))) (.fork
      (.fork (.fork (.leaf 0x105129dc9e9)
      (.leaf 0x19aa6695621584cde13234c8631f0c7329a87e11f587c204200c1))
      (.leaf 0x10093b44c35276c7e1)) (.fork (.leaf 0x187758755e5)
      (.leaf 0x7e25e53669987a5d3962140e0ff13c70df1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c4cf11) (.leaf 0xede357cc8231f0af220a07e11f287c8041c084))
      (.leaf 0x66b19a26660c8f24207dc)) (.fork (.fork (.leaf 0x103b378cd6b)
      (.leaf 0x6204ec53a5cdf735d4d723240c7f3118b612d609f224007de1f707d5))
      (.leaf 0x173f588961c40210043fc0c702d8caf429849de1f847d61f487c01de00cd))) (.fork (.fork (.fork
      (.leaf 0x49648fb) (.leaf 0x1f9e668174045c11334484c7431c8c702d10af229807d71f140c3)) (.leaf
      (words [0xde1f507c91ee87b8, 0x88ed230c88720a07, 0x2b4fec3b00c65283, 0x75da551654395085,
      0x21f]))) (.fork (.leaf 0x1769464d127) (.leaf 0xc903230b632bd47e3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x95920b4751) (.leaf
      (words [0xc81f807d91f340c1, 0x8c8231ecc732bc88, 0x87116a450cd78321, 0xa66919a061e17435,
      0x19a]))) (.leaf 0x44ecd79)) (.fork (.leaf 0x11293ff4fcb)
      (.leaf 0x66dd76158e55ed44ed054405901440490083f2cd6431c4b1a243c7c5))) (.fork (.fork (.fork
      (.leaf 0x113b2d94b1d) (.leaf 0x5c44de73590c903218c843208c7c29d07e11f107c21dec107))
      (.leaf 0x19c6625d7115908ee03b78ed83b58ed43b38ce330ccc2b1f30087)) (.fork (.leaf 0x19a161ed845)
      (.leaf 0x186f3784db1321c7dc1f487c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e84b9d) (.leaf 0x19b85db96343694ba92d80b592d088fa))
      (.leaf 0x4e5938c4e093783620a05)) (.fork (.fork (.leaf 0x17613354c7b) (.leaf
      (words [0xfe1f887e01f707c5, 0xc7d2d80b5324008, 0xcf971958a561c322, 0x961e17535d317435,
      0x1f89669199]))) (.leaf 0xff03c50dfa3238c8331f4b0729807e01f707cb1f0c0cd))) (.fork (.fork
      (.fork (.leaf 0xec523c48b1) (.leaf
      (words [0xfa23d88ec1f8c0c1, 0x8b44298093a24208, 0xe48b8c2d80b522d3, 0x53784c8d31fcc712,
      0xc279a99b1668d87, 0x831a]))) (.leaf 0x19b0621175858b0a73)) (.fork (.leaf 0x12bf464d107)
      (.leaf
      (words [0x1029809e422e07c5, 0xccd631c4c3d2e30b, 0x1cf2e37c4de135a, 0x7586518641890494,
      0x1f9e625587]))))) (.fork (.fork (.fork (.fork (.leaf 0x10410424085)
      (.leaf 0xc8231f0c732d807e10304085)) (.leaf 0x162458896205870a6d1f547bf1dec0c3)) (.fork
      (.leaf 0x17613cb4ed3)
      (.leaf 0x5c6571137e8c8e3224c7431c4b622d5cb4f2d18b421f747d91f347c104200c1))) (.fork (.fork
      (.fork (.leaf 0x6214a77) (.leaf 0x5c3d5e544c112c44a8d64320cc7323ec8c41f5c7c21f040c1))
      (.leaf 0x11293b44c79)) (.fork (.leaf 0x187f5d6d70f)
      (.leaf 0x61d161231c47cc1f081070304085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4995261) (.leaf 0x6240dfb3218c732d5cb4f24287d2041c0c3))
      (.leaf 0x35a8c3e2c489e622e8085)) (.fork (.fork (.leaf 0x831cdfb) (.leaf
      (words [0xe523088ba1f08107, 0xcb4c2c68b1327a09, 0x590c863208c7e30f, 0x13b4cda735c8d6a3,
      0x4e4048ffe3f2cee, 0x5571958495e5449d, 0x199961d986c5d]))) (.leaf 0xdfa1f5c1080304086)))
      (.fork (.fork (.fork (.leaf 0x21f7256c951) (.leaf 0x15e536c47d51f107c2))
      (.leaf 0x5d0cf223c60ee43b68ed330d49db)) (.fork (.leaf 0x1fa14645173)
      (.leaf 0x19a161dced83798daf3214c792e507d7)))) (.fork (.fork (.fork (.fork (.leaf 0x448c7c3)
      (.leaf 0x79a9e64668586a5d117414478ff23244c7c2d3c7d71f040c3))
      (.leaf 0x112e44b0c8c3208c7931b8b562d34b4224207d51f140c3)) (.fork (.leaf 0x163d4194ff1)
      (.leaf 0x11313f2cc83311cb57))) (.fork (.fork (.fork (.leaf 0x18972eccb59)
      (.leaf 0x19bc5d85638576cee13b4cecd)) (.leaf 0x67197685c64ce33220c8625649001f707c31d4c0c1))
      (.fork (.leaf 0x1f9366f59a1) (.leaf 0x19ab6204ff03798daf1f5c7cc1f04106))))))

/-- A part of `db6_9`. -/
def db6_9_75 : Bank ℕ :=
  .fork db6_9_73 db6_9_74

/-- A part of `db6_9`. -/
def db6_9_76 : Bank ℕ :=
  .fork db6_9_72 db6_9_75

/-- A part of `db6_9`. -/
def db6_9_77 : Bank ℕ :=
  .fork db6_9_69 db6_9_76

/-- A part of `db6_9`. -/
def db6_9_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d7475b) (.leaf
      (words [0xd71f087be0334087, 0x8c2a2d889de1f747, 0x238c8431c8c7031b, 0x6405100e3b28d793,
      0x15ed579501]))) (.leaf 0x20cd67059ab)) (.fork (.fork (.leaf 0x19c12ec4b61)
      (.leaf 0x4010c903208c7c29d07e11f307c51f08107)) (.leaf 0x58f4b4f1f0c0cd))) (.fork (.fork
      (.fork (.leaf 0x45dc81b) (.leaf
      (words [0xd61f307c304240cb, 0xcc282d0ca6a1f807, 0x224c843208c7c311, 0x136c0da735e0c913,
      0x12a447d0063fc8de, 0xa976a5d5574c5c65, 0x66ad9a361]))) (.leaf 0x1064416900b35ac087)) (.fork
      (.leaf 0x1719405cffb) (.leaf 0x611d0123ff8c923234c8731d0c712d087e11f300c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x139a4e613964e51392) (.leaf
      (words [0x7423b07e11f280c3, 0x8b632d30b432bd4a, 0x21cc7c31ecc7831b, 0xe3b50ed237ecc8d3,
      0x6254ff]))) (.leaf 0xde22e28a5e24c8806)) (.fork (.fork (.leaf 0x10053b7ce97)
      (.leaf 0x3b90ed0369cc7b1f340cb)) (.leaf 0x19a45cfcc7529a88061f5c77b))) (.fork (.fork (.fork
      (.leaf 0xc4927c49c9)
      (.leaf 0x61e986d5d5962958756173208c732d58a7429ac7de1f607d61f287c2041c0c1))
      (.leaf 0x1f896661884620988061e17525d21740379cda53240c7229809c724cc900)) (.fork
      (.leaf 0x17694ae5255) (.leaf 0x18773798daf31f0c723118a601f647cc1f0c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31d4c73) (.leaf 0x113a357cc863208c742bd48290304084))
      (.leaf 0x66898765d2961e37a8a69)) (.fork (.fork (.leaf 0x621cc87) (.leaf
      (words [0x32242c8ec1f887c2, 0x8c9031e0c2929849, 0x8a0f2e3c28ed8357, 0xb5d217435c4562c5,
      0x186]))) (.leaf 0x188c3218c8223f87dc1f647c81ef80cd))) (.fork (.fork (.fork
      (.leaf 0xf23251c8b1) (.leaf 0x162937ecde1324cc8731e8b4e2bd493120607d31f0c0c1))
      (.leaf 0x587cdf01efc77b)) (.fork (.leaf 0x15db449d123)
      (.leaf 0x19a0620519044e90063a5cd7431f0c7431c8b462d107d71f040c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x48dc0a3) (.leaf 0x620575558b962c37e8df73208b9e2d88af2041c0c1))
      (.leaf 0x19b6622975e)) (.fork (.leaf 0x186f3c3cedd)
      (.leaf 0x19ad5d6d71945091403ff8ffc3c98ed031e0ba22d307cf))) (.fork (.fork (.fork
      (.leaf 0x20c92a14a71) (.leaf
      (words [0x1b1f8c7e01f240c1, 0x89de23f88b222408, 0xd84b4f29d0a6c299, 0x23240c8c31ccb922,
      0x6237acde7357cc9, 0x919a36665629585d, 0x8319f927e259a666]))) (.leaf
      (words [0xec20b08191f3c0c3, 0x4b622d10a6a24108, 0x1f0c7130acb9e2e6, 0x37c0de03354c893,
      0x9a866999a0620d76, 0x82f99c666e1]))) (.fork (.leaf 0x19a35d2571b)
      (.leaf 0x1e5d7954de129d4818)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5)
      (.leaf 0x10612ecc8c222b8890)) (.leaf 0x7b61eb07a21de8753)) (.fork (.fork
      (.leaf 0x1057334cc3d) (.leaf 0x1fa07e699c761ed74b5c3d621324cc8531e4b6024208f41f640c3))
      (.leaf 0x79d1e6a3c40de12e30a60))) (.fork (.fork (.fork (.leaf 0x19a120447e1)
      (.leaf 0xc8631f0af2)) (.leaf 0xde5)) (.fork (.leaf 0x18814135007)
      (.leaf 0x171944b11293b38c903218c3c2d40b4e2c409f423101090304087)))) (.fork (.fork (.fork
      (.fork (.leaf 0x621d883) (.leaf 0x61b17405cf96295848c8c320cc732d808191f5c7c1))
      (.leaf 0x199861b17403780a5f)) (.fork (.fork (.leaf 0x16233c74ec5)
      (.leaf 0x19a432248fe1f300cd)) (.leaf 0x66a173f4024c8629a87e0))) (.fork (.fork (.fork
      (.leaf 0x44ec9f1) (.leaf 0x668d8755d2d628404900e4010de63234c8731ecc7531c07cd04180c1))
      (.leaf 0x45a903e3c48b8e)) (.fork (.leaf 0x19a558755ed)
      (.leaf 0x620187e58b15e53b6cec93a5cdae3218c8231f0c7a2e8ca7124207d21f387c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3fd4ff3) (.leaf 0x83351274128bb329dc9e025148fb22b889020cc087))
      (.leaf 0x8329f9e79c8ce3256882e)) (.fork (.fork (.leaf 0x113b36ecd73)
      (.leaf 0x3240c8d2d80084)) (.leaf 0x44c4fcb3b6cc83))) (.fork (.fork (.fork (.leaf 0x4f64951)
      (.leaf 0xc902bc80c1)) (.leaf 0x14ae5290fec3fa0ec03af0c853190b3c2ce0a13)) (.fork
      (.leaf 0x186f45a5131) (.leaf 0x45c10383c98f1c3798d60311cc3427789dc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2d947e3) (.leaf
      (words [0xf523207cc1f080c3, 0x4c7b31ccc472d5ca, 0x4e911f37e8c88321, 0xe667186f45a91404,
      0x19a4668199]))) (.leaf 0xb63242c7df)) (.fork (.leaf 0x113d403cfcd)
      (.leaf 0x11293b90ece3a84d602d308af1f340c3))) (.fork (.fork (.fork (.leaf 0x14b32d4cb3f)
      (.leaf 0x184558a4ee73234c863214c7f31e8c732d5c7e11f307ca1f107c204200c3)) (.leaf
      (words [0xf5230882d1f747c3, 0x4cd4324cc90311ca, 0x4b111f4050f3135d, 0x658f919146311364,
      0x19c]))) (.fork (.leaf 0x1e5361e586b) (.leaf
      (words [0xde1f487cd1f14085, 0xb62206c80f1f807, 0x218c7b31c8c702e5, 0x43798de136b8c8e3,
      0x74b5c456285878ec, 0x6685])))))))

/-- A part of `db6_9`. -/
def db6_9_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8) (.leaf
      (words [0xf21f807d7030c085, 0x4c722e78b1a2bcc9, 0x6bcc923240c8e321, 0x4018eda37dcde63,
      0x7535c3d5ed579513, 0x6205]))) (.leaf 0x44a0ffc3b40c782d307cb)) (.fork (.fork
      (.leaf 0xec531bcc35) (.leaf
      (words [0xd91f587cd030c087, 0x4c792d5cb1a1f747, 0x85cee8324cc90321, 0xa5da57415c3d61d5,
      0x79d187]))) (.leaf 0x66e163d4020ff032188321f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x17191f747c9) (.leaf
      (words [0xc81f107c204240c1, 0x8b4323d88f41f647, 0x1f0c7b31c8b592d3, 0x257b4c913218c833,
      0x587161]))) (.leaf 0x163858d9634)) (.fork (.leaf 0x17634175001)
      (.leaf 0x5d0d73e5c6562b58491273f2ced031e4c7431c4c472d3c7cd032c084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x58fd63d) (.leaf 0x1e555848c7323b47c1))
      (.leaf 0x19c666f0df837b8de436ecd7635b0d622d9890e)) (.fork (.fork (.leaf 0x13853b5ceb7)
      (.leaf 0x44d4e971f5c0cb)) (.leaf 0xc8d31c4b562d30b482d18b42))) (.fork (.fork (.fork
      (.leaf 0xf2729dc9e1) (.leaf 0xffc3fc8e973240c8d31f0c7a31c89f21f340c1))
      (.leaf 0x17603690d7631f8c782d30af51f200c3)) (.fork (.leaf 0x174958755db)
      (.leaf 0x61dd7493798daf3210c7d31d0c723118b9c29807de1f0c085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37c4deb) (.leaf
      (words [0xc620a07c91f04779, 0xb632d24b1b2c208, 0x1c0c3430acb9f2e7, 0x435acd6031e8c743,
      0xede3b10ea137dcdf, 0x70fd83f48f2f3ba0, 0x3ff8ff63fb0fe23f, 0x22586112a4489121,
      0x163f58d962c58a56, 0x1e55623]))) (.leaf 0x14fe53d14ea31947b6)) (.fork (.fork
      (.leaf 0xedd36c4d61) (.leaf 0x61fd86c3230c872d80a601f0c0c1)) (.leaf 0x3b147c2))) (.fork
      (.fork (.fork (.leaf 0x111f23ac8c3) (.leaf 0x189436c0c892d607d41f480cb))
      (.leaf 0x18475d9175e3ff8ee435d4b602c1c9f5276c9011f847d61f307c5)) (.fork (.leaf 0x1747459d127)
      (.leaf
      (words [0x1b201c7cc1f280c3, 0xb8e298c9f424c48, 0x590d6031f4c4730d, 0x245a8eea3b4cde13,
      0x668199b61dd61]))))) (.fork (.fork (.fork (.fork (.leaf 0x624c0cb)
      (.leaf 0x61e974b58a8dfa35e0c913208af229807d21f3477904240c1)) (.leaf 0x3c48f103c38f0a)) (.fork
      (.leaf 0x19a73c6ceeb) (.leaf 0x162b5864c7e31d0c711f30107))) (.fork (.fork (.fork
      (.leaf 0xff52d14b13) (.leaf
      (words [0xf51f847c21f00108, 0xb582d18b4229808, 0x6c4da53590c8d31c, 0xd3fe8eca37e8de73,
      0x5e544d10084010ff, 0xe17445c6d61b5861, 0x666588261])))
      (.leaf 0x19c558f55ed4644ff03240bb3256c82d1f747c3)) (.fork (.leaf 0x1f995d8d74f)
      (.leaf 0x19a461e162837c4c7531c08111f787d41f087c01ef877a)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d1cb45) (.leaf
      (words [0xae1e90779041c0c1, 0x87cf1f287c21ee07, 0x3b489120cc7d81f5, 0xc2d8c9c7243c8f62,
      0xc8d31ccc2b2e88b9, 0x88ecd3b28df43348, 0x66dd63644ecff53f, 0x83359c7])))
      (.leaf 0x3230c8231e0c6e30a09c9)) (.fork (.fork (.leaf 0x5864c75)
      (.leaf 0x170f3b60c8531f4b1d230c7d7041c0c3))
      (.leaf 0x10123b98dae3218b622d38b4423f87dd1f487c3))) (.fork (.fork (.fork (.leaf 0xb8924c4891)
      (.leaf 0x1fa079d187f5da163c3388ce03378c8d)) (.leaf 0x18993cb8edf357c9de)) (.fork
      (.leaf 0x19ab414d013) (.leaf 0x8309f9679a8cd8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20ce83320ca83220c6) (.leaf 0xee53594c8331f0b602bd47e00304087))
      (.leaf 0x26fc94f2244887)) (.fork (.fork (.leaf 0x17453c4ced5) (.leaf 0xc88))
      (.leaf 0x17575cf8dec31f40c1))) (.fork (.fork (.fork (.leaf 0x588ca6d)
      (.leaf 0x15e5379cd5e320cc7b31cc7d71f0877a04200c1)) (.leaf 0x19a1587cff031c49f51f540c3))
      (.fork (.leaf 0x1f9f58fd621) (.leaf
      (words [0x823f87cf1f080c1, 0xcc712e2cb5229a89, 0x8b161b5860dec31f, 0x466e59ad66918785,
      0x79a1e6])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x44d5131)
      (.leaf 0x66f17645d80f313b50dfa3594d603364c7c31ecc7831ccb4c2bd47e1030c087))
      (.leaf 0x79c1e66378cb882970930)) (.fork (.fork (.leaf 0x186f378cdb1) (.leaf 0xc712d147c3))
      (.leaf 0x5cfd61e35e4c462d888ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x187524ec901)
      (.leaf 0x175258a4c903234af2)) (.leaf 0x18475d850093b28c322c209db22c07e11f307c2)) (.fork
      (.leaf 0x19a145d513d) (.leaf
      (words [0xd81f587cf1f300c3, 0xb4e23207e01f747, 0x1f0c7a31c4c472d6, 0xe3fc8e973798c903,
      0x13a44cd11f4018ff, 0xd877585d16a4501, 0x19a0667999c62]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3cbc829) (.leaf 0x586d16a4478ff236bcb8e27cc7e21f607d61f507ce))
      (.leaf 0x19b0669999c243890c24207e3)) (.fork (.leaf 0x161740f4ff1)
      (.leaf 0xfcb3b44c791f340c3))) (.fork (.fork (.fork (.leaf 0x17532e7cb53)
      (.leaf 0x18765d216123798c903234c8731f8b4c29d07e11f287c81dec0c3))
      (.leaf 0x58f55ed450113a4195014404900e3fc8ff032347c3)) (.fork (.leaf 0x1fa3626587b)
      (.leaf 0x1747586cf133b28ec41f3c0c1))))))

/-- A part of `db6_9`. -/
def db6_9_80 : Bank ℕ :=
  .fork db6_9_78 db6_9_79

/-- A part of `db6_9`. -/
def db6_9_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f887e01f787dc)
      (.leaf 0x7e257525d2173f58a8df0379877b)) (.leaf 0xd7435a8d6030a877b)) (.fork (.fork
      (.leaf 0x1f9f2eccb95) (.leaf 0x10123240c8631eca601f587c41f08107))
      (.leaf 0x671963d4020ff0321883220b47dd1f0c0cd))) (.fork (.fork (.fork (.leaf 0x14bd1f647bb)
      (.leaf 0xc863208c7c2bc87d6)) (.leaf 0x4640f352ec882d)) (.fork (.leaf 0x1749411cffd)
      (.leaf 0x15e54488ed931c8b4627d07c1)))) (.fork (.fork (.fork (.fork (.leaf 0x53ad4e9) (.leaf
      (words [0xd91f587d4032c087, 0xc822d58af524007, 0xc48f0e3b60dfa36c, 0x961c0f313c84f1c3,
      0x625987]))) (.leaf 0x17585d397443380cd632b8ca43268c7b23e07cc)) (.fork (.fork
      (.leaf 0x11313b7cea1) (.leaf 0x61b8d743218c7431c88fe1f080cd))
      (.leaf 0x669986d5cfcc882d107d61f4c7c4))) (.fork (.fork (.fork (.leaf 0x3b349df)
      (.leaf 0x79757575d0c7cb)) (.leaf 0x4024ff231fc9db1f847c5)) (.fork (.leaf 0x163f543d4a9)
      (.leaf 0x112a448100e3798db035d0c491f307c204180cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3584d5f) (.leaf 0x3578c863208af520a07e10304087)) (.leaf 0x29c8a6829789c9222075c))
      (.fork (.fork (.leaf 0x19c7338cc93) (.leaf 0x18743234c8729787c30304084))
      (.leaf 0x669999c3ff0ff23b98d6f3220c863210c7e31d0c3d24307e3))) (.fork (.fork (.fork
      (.leaf 0x100723fc8b9)
      (.leaf 0x795587961d974c45a9133447cffd3b50d783234c8731f0c4723207ce1f0c0c3)) (.leaf
      (words [0xe11f587cc1f107c2, 0xc8f31e0b622bd07, 0xff8ed43b48d7635b, 0x744c912c40190003,
      0x184]))) (.fork (.leaf 0x162945e511f) (.leaf 0x61dd6123798daf3118084)))) (.fork (.fork
      (.fork (.fork (.leaf 0x578c0cb) (.leaf 0x19a466858785d20dfa3244c893218c8231c8b891f800c1))
      (.leaf 0xa5d24c4805)) (.fork (.leaf 0x187f3c9cedd)
      (.leaf 0x5c3d00437e8c8331f4c711f5c7cc04200c3))) (.fork (.fork (.fork (.leaf 0xe9f2c6cb07)
      (.leaf 0x83320c6671d9b36204db12d80b5624208fe)) (.leaf
      (words [0xd51f3c7c31d480c3, 0xc8ff20b08111f747, 0xe38b4f2d0c932242, 0xc3348c8931e4c712,
      0x70f37c4de73780cd, 0x8189a61cd7685d11, 0x82f9f9c66]))) (.fork (.leaf 0x1e6b5d9573f)
      (.leaf 0x18775848de623fc7e1041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29b4a6b) (.leaf 0x113a357cc8d3218c822bd489120a47d90304084))
      (.leaf 0x15024f592aa37e8945)) (.fork (.fork (.leaf 0x45dcc49)
      (.leaf 0x19aa620575644a8c8531cca601f08086)) (.leaf 0x11344020edc3210b58))) (.fork (.fork
      (.fork (.leaf 0x20c720cc81b) (.leaf 0x61e187461a8c8723fc7d3))
      (.leaf 0x5db976831e88291f307ca1f200c1)) (.fork (.leaf 0x199b40ed013)
      (.leaf 0x7e257565d317485d04c7d31e00c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19bc66e99b866d99b4) (.leaf 0x37e8d5f2d80af20304084)) (.leaf 0x20be7e48cd92538822))
      (.fork (.fork (.leaf 0x163d3ce4ec5) (.leaf 0x797d9ab668d7555d048fe041c0cb))
      (.leaf 0x186a611d12c448900f3f2cdfb3590c8d321cb1a1f840cb))) (.fork (.fork (.fork
      (.leaf 0x49bc9fd) (.leaf 0x5d20c9031f07e11f080c1)) (.leaf 0x590963c58e08ef)) (.fork
      (.leaf 0x1e6b58dd619) (.leaf 0x104f3784d7535a8c3e30a0b1d2798931206c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x104841190444109040) (.leaf
      (words [0x281f80779030c084, 0x8b4c2bd49c723a88, 0x21cc8231e4c7431c, 0xf37d0d643580c8e3,
      0x576cf2]))) (.leaf 0x13ea4f80d872cd0a08)) (.fork (.fork (.leaf 0x1613378cd9b)
      (.leaf 0x66c1135379cc902d807e2)) (.leaf 0x9332064805))) (.fork (.fork (.fork
      (.leaf 0x163f256c8ed) (.leaf 0xff035e0c902bc87e2)) (.leaf
      (words [0x5b23d48871ee80cb, 0xcb242a14a0427189, 0x370c7e31f0b532ca, 0x64ac126835f0d763,
      0x76e54413ea4f9938, 0x1]))) (.fork (.leaf 0x188145e5133) (.leaf
      (words [0x181f887e01f640cb, 0x8b0724c490e24308, 0x784c9231d0b9c2e4, 0xc41090063c80f163,
      0x9b0666d88461dd62, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0xdf7206c77b)
      (.leaf 0x186f37e8df73240c853208c7c31e8c73311caf21f607ca1f080c3)) (.leaf 0x831c819)) (.fork
      (.leaf 0x15db3fecff3) (.leaf 0x18815d617523220c8431d0b582d587dd1f4c7cd1dec0cb))) (.fork
      (.fork (.fork (.leaf 0x163f2eccb45) (.leaf
      (words [0xcc1f1077b041c0c3, 0xa6a24047d31f3c7, 0x1ecc732d34b0729d, 0xe37b0dea3210c7c3,
      0x87461bd711587104, 0x81f967e4188461e9, 0x7e])))
      (.leaf 0x5dbd18c4629126448100a3234c863210c7a31bcc492d80b4c27a89001f0c0cb)) (.fork
      (.leaf 0x1e73625d86f)
      (.leaf 0x19a261dd74858a8ffc3fc8e973798c9131e8c7931c8c70206c7cd1f080c1))))))

/-- A part of `db6_9`. -/
def db6_9_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2414901) (.leaf
      (words [0xea22fc8291f300c1, 0xb622d60b562c449, 0x218c8231f0c4730d, 0x135b8c90323cc883,
      0xc40290083b10ea, 0x40590144049]))) (.leaf 0x116a40f8f122e38805)) (.fork (.fork
      (.leaf 0xff331bcc3d) (.leaf 0x5c44ede3218c822d68b561f587d31f340c3))
      (.leaf 0x163d57b50083fc0c861f0c0cd))) (.fork (.fork (.fork (.leaf 0x186d20147d3)
      (.leaf 0xc8631f0af21f580c1)) (.leaf 0x4dbcc5d)) (.fork (.leaf 0x187340f5005)
      (.leaf 0x2d98b5c2d48b48)))) (.fork (.fork (.fork (.fork (.leaf 0x5d9575f)
      (.leaf 0x18754138f123ba0ed43b28d6030d0b08251c8af)) (.leaf 0x11824158cd22e98829)) (.fork
      (.fork (.leaf 0x15e53b6cec5) (.leaf 0x1f08084))
      (.leaf 0x61bd73f44a4c8d31c4a6a1f847d61f08107))) (.fork (.fork (.fork (.leaf 0x103f29849e9)
      (.leaf 0x19aa669575458856133784c8d31f0c7329d0a6a1f847d61f081080304087))
      (.leaf 0x17113ff8f383ba0ee4369cc9032189db23d88ef1f300c3)) (.fork (.leaf 0x1877587d5e3)
      (.leaf 0x1e5366998775d2d0383fc4f1c37c4811))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xeea3ba0ee63b90ee2) (.leaf 0x242890823d88ef1f547c9)) (.leaf 0x621987c61c8c8524107d8))
      (.fork (.fork (.leaf 0x100536bcd6f) (.leaf 0x187444f51353240c7c1f24084))
      (.leaf 0x5c6cee531f4c782d8cb4c2bcc7e11f300c1))) (.fork (.fork (.fork (.leaf 0x118525448c5)
      (.leaf 0x11333240c8631b8c472bc87c2)) (.leaf 0x54213dc4ac0cd4)) (.fork (.leaf 0x175345f512f)
      (.leaf 0x199b37847df)))) (.fork (.fork (.fork (.fork (.leaf 0x9312014751)
      (.leaf 0x19a43240c893218c8231f0c732bc87d81f080c1)) (.leaf 0x323cc2b)) (.fork
      (.leaf 0x21f73cdcf2d) (.leaf
      (words [0xe11f307c9041c0c3, 0xb4e2c1ca6024ec7, 0x1f0c7a31c4c292d4, 0x24010ff03b40c8d3,
      0x8755d617525d0101, 0x6205])))) (.fork (.fork (.fork (.leaf 0x11312d64b1b)
      (.leaf 0x666586f5d24df7379cc832d80a741f5c7ca1f000c1))
      (.leaf 0x19c658d518c44f511f35d4cd43238c472c689ee24287dc)) (.fork (.leaf 0x199961b5845)
      (.leaf 0x61dd6123798c9031f8c7c31c87cd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e54b93) (.leaf
      (words [0x9120a07ca1f040c1, 0x90824048f623188, 0xd08b1b2c209ea251, 0x42e88b9c2d8cb602,
      0xdf43580c843124c3, 0x1cf2f3ba0ed43a84, 0x464113d44b100840, 0x8335e55624176e])))
      (.leaf 0x126c498925849389f9)) (.fork (.fork (.leaf 0x5d3cc7f) (.leaf 0x5d20c901f107c2))
      (.leaf 0xc913208c7831b87dc))) (.fork (.fork (.fork (.leaf 0x3a9c8b5) (.leaf
      (words [0x911f387c30304085, 0xcb4e2d1090823f88, 0x234c8731f0c71311, 0xe586112c379cd783,
      0x668d87561bd76]))) (.leaf 0x18966230db135d8d6c2d60900)) (.fork (.leaf 0x20cd419d051)
      (.leaf 0x1877588113444790403798daf35d0c8231c0b592980084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10050334085) (.leaf 0x5d5cc7c31ecc471f847cf1f301090304085))
      (.leaf 0x19b866acba32d887dc)) (.fork (.fork (.leaf 0x17533c9ced1) (.leaf 0x1628))
      (.leaf 0x162b5864c7431c4b5623c07c4041c0cb))) (.fork (.fork (.fork (.leaf 0x61d4a6d)
      (.leaf 0x1f9261e57645874f263b74de73220c86320890023f88b41f480c1))
      (.leaf 0x668561f31e8c781f540c3)) (.fork (.leaf 0x18755d3d711)
      (.leaf 0x18775848de631c47e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x494524f)
      (.leaf 0x5d2173e44a90123ff8dfa3234c8531ccb571f847c91f087c104200cb)) (.leaf 0xaf226f0890))
      (.fork (.fork (.leaf 0x7e44deb) (.leaf
      (words [0xc920407d7041c0cd, 0x4c3527d09ea27848, 0x5b8d6431f0c78312, 0x63b5cecd37a8d743,
      0x74c5d2961c44ccf2, 0x19a56689]))) (.leaf 0x66f575e588cdf0324cc8331c4b9629a87c5))) (.fork
      (.fork (.fork (.leaf 0x1f89251493b) (.leaf 0x2bc87c2)) (.leaf
      (words [0xba1f847cc1f207c2, 0xa7427b89db23d88, 0x594c4630d4b9c2c2, 0xe44d90384024de63,
      0x758587517e45e116, 0x1884611d]))) (.fork (.leaf 0x19c7464d143) (.leaf
      (words [0x901f5c7cf1f080c3, 0x8b8e2c689f423248, 0x214c7c31c0c6e311, 0x23a5cde635c8c913,
      0x179410100e3fe8ff, 0x61dd62c5795]))))) (.fork (.fork (.fork (.fork (.leaf 0x4154829) (.leaf
      (words [0xf223187d71f080c3, 0xb582d10b1d2bc89, 0x244c8631f0c7231c, 0x845a91224478de73,
      0x668199]))) (.leaf 0x36740cd)) (.fork (.leaf 0x16294134ff3)
      (.leaf 0x175e5c3d62858795e53694c8931d0b4c23bc7e21f380cd))) (.fork (.fork (.fork
      (.leaf 0x18852e8cb5b) (.leaf 0x5d20c901f847d61f107c2))
      (.leaf 0x19c658f50083b709eb256490120c882d1f587d21f0c0cd)) (.fork (.leaf 0x1e75671599d)
      (.leaf 0x66ad8815da971144c112a3798db031f8c7c31c87d71f3c7c104180cb))))))

/-- A part of `db6_9`. -/
def db6_9_83 : Bank ℕ :=
  .fork db6_9_81 db6_9_82

/-- A part of `db6_9`. -/
def db6_9_84 : Bank ℕ :=
  .fork db6_9_80 db6_9_83

/-- A part of `db6_9`. -/
def db6_9_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147c1)
      (.leaf 0x16295848de631d08191f5c0cd)) (.leaf 0x21f583260bf)) (.fork (.fork (.leaf 0x700cba3)
      (.leaf
      (words [0x822d307e11f140c3, 0xdf43580c863210c, 0x8b0f233b4ced03b1, 0x662117535d2162e5,
      0x83199ad668188]))) (.leaf 0x3fc0c712d147c3))) (.fork (.fork (.fork (.leaf 0x12651f647a7)
      (.leaf 0x57951363218b5a27d07d81f587c3)) (.leaf 0x12b82c909f8)) (.fork (.leaf 0x173f40fcffd)
      (.leaf 0xc9331f4c702d848eb1f747cb1f140c3)))) (.fork (.fork (.fork (.fork (.leaf 0x52a54a5)
      (.leaf
      (words [0xe11f307c9030c087, 0xcc7c31ecc6e2bd47, 0xb60ed437e8d60321, 0xc5d917603cc4ee73,
      0x19b]))) (.leaf 0x37e8d780420086)) (.fork (.fork (.leaf 0x11153af4e9f)
      (.leaf 0x16121f08108)) (.leaf 0x173f5c6d62344ececa3b10dfa37c4c8f31c490f23b4107))) (.fork
      (.fork (.fork (.leaf 0x35e49f3) (.leaf 0x174a58a4c7c31e8c7829d08f023b87dc1f487cf1dec0c1))
      (.leaf 0x5d950584159054400cc7f)) (.fork (.leaf 0x17614f75383)
      (.leaf 0x10063b68e973218c822d587d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x323cc8d)
      (.leaf 0x164258f0cd931f47c9041c0c1)) (.leaf 0x66b98825d5962a37d8a77)) (.fork (.fork
      (.leaf 0x669cc91) (.leaf
      (words [0xf41f8c7d41f280c3, 0x49f224c490023f88, 0xa0b602d38b4c2c7, 0x23234c7d31c8c493,
      0x70f44e11364498ff, 0x19a46665]))) (.leaf 0x4020ff03218a601f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xff323ac8b9) (.leaf 0x112b447cb4f1f0c0cd)) (.leaf 0x626989636c4d7635b0b5c2d608ff))
      (.fork (.leaf 0x161345ad11f) (.leaf 0x44c10123b94ea13218c8231c8c6e31249f3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e5c0a5) (.leaf 0x5c3d00635e0c8d2d347cd0304085))
      (.leaf 0x1e536684b92)) (.fork (.leaf 0x18753c6cedd) (.leaf 0x162b5864c7431c47ce1f10107)))
      (.fork (.fork (.fork (.leaf 0xc832d5caf3) (.leaf
      (words [0xce1f307c2041c0c1, 0x8a62206c7e01f5c7, 0xe20b612d64b0729a, 0x323cc7c31e8c732,
      0x4e37c4d5f3248c9, 0x717515d0d6214189, 0x66]))) (.leaf 0x199924247dd)) (.fork
      (.leaf 0x1e555d2573f)
      (.leaf 0x1f8961dd7575c456173b70df637b0deb36b8c282d087e11f107c2041c087)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2848a102838a0c)
      (.leaf 0x83320c666a989a620976e5d597555878c7d2e88b42242890023d87be))
      (.leaf 0x52913784930d9c31c08ed)) (.fork (.fork (.leaf 0x11313224c47) (.leaf
      (words [0xd71f307c41f040c3, 0x8c732d348911f807, 0xff8ec937e8c7c31e, 0x661a975858a561e3,
      0x9b066a9895620587, 0x20ce8319]))) (.leaf 0x5d80da431f8c782d30af51f200c3))) (.fork (.fork
      (.fork (.leaf 0x1e53203c805) (.leaf 0x66915e53240c7c31e0af21f4c7c41f080c1))
      (.leaf 0xfff31ecb4f)) (.fork (.leaf 0x18974185005)
      (.leaf 0x66918475d0173e5c64de036c0c903238c8c3210c7d2d8cb6029808ea1f100cb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x667599b) (.leaf 0xee43b10dfa357cc8331f0c342d80b081f801070304084))
      (.leaf 0x53d14ea31947b6)) (.fork (.fork (.leaf 0x162b3c84ec5) (.leaf 0x587cb940424087))
      (.leaf 0x5cfcc871f84106))) (.fork (.fork (.fork (.leaf 0x117f29d49f3)
      (.leaf 0x1748379cc9031f0c731f847c204200c1)) (.leaf 0x176e5909193450d139)) (.fork
      (.leaf 0x1e535875613) (.leaf 0x66b587f3ffcec936c4d5e3248c90321cc7431c87c9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x402d007) (.leaf 0x357cc863208c742bc87d4041c084))
      (.leaf 0x418905835acb1227988ba)) (.fork (.fork (.leaf 0x1237361cd7d)
      (.leaf 0x19b157b5176450113a447cff035e4c923240b8a2d6090b)) (.leaf 0x173f57947d71efc0cd)))
      (.fork (.fork (.fork (.leaf 0x15e323fc8eb) (.leaf 0x66e589061b8de13240c8d3224b592bc87d9))
      (.leaf 0x611d7614024f2f3b28d5f30d4b08276c7e11f307c2)) (.fork (.leaf 0x187545c5133)
      (.leaf 0x79558773b4cde636bcc7d311c7e31f5c7cc1de4085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3384833) (.leaf 0x61bcdfa3240c853208c7c31e8c73311caf21f887d81f287c21de80c3))
      (.leaf 0x18825d5962a37d8a74)) (.fork (.leaf 0x13eb419cfe5)
      (.leaf 0x19985d0d12737c0c8e2d58b1d2988a60242c8eb1f747cd))) (.fork (.fork (.fork
      (.leaf 0x16132e2cb49) (.leaf
      (words [0xd21f3c7cc1f200c3, 0x494723b07e11f507, 0x1b8c282e58b632d3, 0x93208c7c31e8c783,
      0xee73b4cec43590c8, 0xa56134138f1c3c58, 0x7e4188161f586f58, 0x7e59f92])))
      (.leaf 0x67199bc58f519344810613ce4d74338cc9031f8c712d1095b1f787dc1f0c085)) (.fork
      (.leaf 0x1e5d61fd871) (.leaf 0x66a8de63244819))))))

/-- A part of `db6_9`. -/
def db6_9_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48eb)
      (.leaf 0x112640390083fe8ff03b40ea136c4d5e321cc4930f40cd)) (.leaf 0x44c10043b607d7)) (.fork
      (.fork (.leaf 0xed9321cc35) (.leaf
      (words [0xcd1f107c2041c0c3, 0xa6027707e31f4c7, 0x224c8431ccb612d3, 0x83b4cde7357cc8f3,
      0x998418904e3baced, 0x66a9]))) (.leaf 0x1f9c7e699c766999a2668176b5d2171b3590c7d0304084)))
      (.fork (.fork (.fork (.leaf 0x175320647cd) (.leaf 0x15ed35e0c913218c832bc87e01f0c0c1))
      (.leaf 0x58a4df5)) (.fork (.leaf 0x18454055005) (.leaf 0x5c6cde731f0c352d58b131f84109))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d3d74b) (.leaf 0x666187e61b17435cf970f5848dfa36bcc87))
      (.leaf 0xfea3af8c662ce87bb)) (.fork (.fork (.leaf 0x15093cb4ebf)
      (.leaf 0x35d48eb1f107c21f000c1)) (.leaf 0x61b973f4484c8631c48f61f8c7c3))) (.fork (.fork
      (.fork (.leaf 0x3fec9eb)
      (.leaf 0x666186e5d317485c6561357bd0123240c8d3218c7c29d07e11f081080304087)) (.leaf
      (words [0xc41f547bf1dec0cb, 0xca74276c90023b48, 0x1f0c6e311cc352c1, 0xe3fc8ed135b8c903,
      0x75644ed133447904, 0x1]))) (.fork (.leaf 0x176158d55db)
      (.leaf 0x62498776115757585d16544a511f4158de635d4c7d31d0c472bd4a7404240c1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b0cebd) (.leaf
      (words [0xc21ee07a4041c0c3, 0x48281f847c91f107, 0x3c08ee23188c4224, 0x92c6cb08271c8f62,
      0xb9c2d8cb562d34b4, 0xd0c7030d0c282e7c, 0x37d0d6b3580c8531, 0xca3b10eb03a84df7,
      0xfd83f48f2f3b78e, 0xff8ff63fb0fe23f7, 0x857b55db44891213, 0x63658b1629588961, 0x1])))
      (.leaf 0x5d697505d18c7923e87ce)) (.fork (.fork (.leaf 0xfcd35d4d6b)
      (.leaf 0x611517835e0c903234c8731fcc4930f49f01f30084)) (.leaf 0x161732247e11f647d404240cd)))
      (.fork (.fork (.fork (.leaf 0x113123fc8c9) (.leaf 0x170f4500fff35e0c902d90af227c87e21f807c2))
      (.leaf
      (words [0xd23218c702d24901, 0xcedf3ad8eb03378c, 0xfd8fec3fa8fe63cd, 0x94989122419d0573,
      0x63f58e562c58894a, 0x1]))) (.fork (.leaf 0x174945cd129) (.leaf 0x4478ff22d087bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7e4c107) (.leaf 0xdfa3224c863208c7c2bc80c1))
      (.leaf 0x540950053f14fa)) (.fork (.leaf 0x1e5f3c8cf0f)
      (.leaf 0x1e5561d586f37acc8731e0b4c24288ec1f2c0c3))) (.fork (.fork (.fork
      (.leaf 0x103b2e2cb13) (.leaf 0x1749379cc832d80a741f707d71dec0c1))
      (.leaf 0x66e963e57bd18c44f511f35d4cd4324cc472bd49ee23087c3)) (.fork (.leaf 0x20bf5d7d755)
      (.leaf 0x31f8c7c31c8c7031bcb582d38b4423b07ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d74b5b) (.leaf
      (words [0xbc22e08b11f147c0, 0xb4c2c4490123b08, 0xa5cc8430fcba92d8, 0x85d8164244d10083,
      0x19b]))) (.leaf 0x405100a4000ff635b09e5)) (.fork (.fork (.leaf 0x1643338cc75)
      (.leaf 0x6204de73240c8729807c41f08107))
      (.leaf 0x1f89668587a61e187437e8c8231f8b672d10a6023a87dd1f380cd))) (.fork (.fork (.fork
      (.leaf 0x321c905) (.leaf 0x176844acffc3b149f41f2c0c1)) (.leaf 0x189a6240db135d8d6c2d70904))
      (.fork (.leaf 0x19c1419500f) (.leaf 0x61dd61f5795044410100a4010ff029ac9e9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3c54109) (.leaf 0xd643218c7e31f08f61f28106030c084)) (.leaf 0x66dd75f))
      (.fork (.fork (.leaf 0x174d3c64ed3) (.leaf 0xc2))
      (.leaf 0x187f61155ed44a8dfa321cc72311cb612d187e11efc107))) (.fork (.fork (.fork
      (.leaf 0x5d44a6b) (.leaf 0x186e4020f193224c821f587d41f480c1))
      (.leaf 0x66851273b68de6311c9de1f74084)) (.fork (.leaf 0x186b5d1570f)
      (.leaf 0x187761b96123798de331c47e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x117445c917045b916c) (.leaf 0xd5e3218c822bc8a7420a07e11f507cc030c087))
      (.leaf 0x5d8974e5d117305c9938449610003b500c1)) (.fork (.fork (.leaf 0x19a137bcdbb)
      (.leaf 0x113b)) (.leaf 0x173f58a8df435e07d70334086))) (.fork (.fork (.fork
      (.leaf 0x19a124ec90b) (.leaf 0x5d4d749)) (.leaf
      (words [0xe11f607d61f307c4, 0xb1a2c1c9db23d87, 0xb90ed231c8c352d8, 0x75d850063ff8f2e3,
      0x184]))) (.fork (.leaf 0x19b345fd143) (.leaf
      (words [0xe923b47cc1f087be, 0xb44298ca6027d09, 0x5e4c9131fcc7c2e3, 0xc44d0ff23798daf3,
      0x61dd16]))))) (.fork (.fork (.fork (.fork (.leaf 0x40147d9)
      (.leaf 0x58ad61b2e70b942e48b8f2d18b42)) (.leaf 0x79d1e723784b8c2e28a602978932)) (.fork
      (.leaf 0x161d4114ff3) (.leaf 0x37e87cc1f081080304085))) (.fork (.fork (.fork
      (.leaf 0x18712e3cb5b) (.leaf 0x15ef4010ffa3fccff03234c8531f47e1041c0c3))
      (.leaf 0x58f4ff53cd8f353a7cd723590bb2279895b20c882d1f0c085)) (.fork (.leaf 0x20cf626d887)
      (.leaf 0x187945d11303fc0df13798daf2e608111f807d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_87 : Bank ℕ :=
  .fork db6_9_85 db6_9_86

/-- A part of `db6_9`. -/
def db6_9_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c883020b882c)
      (.leaf 0x19bc669163758ad61858495ef3788de13248c9031c0b632980932243881b))
      (.leaf 0x11183fb0ec02cf07b7)) (.fork (.fork (.leaf 0xd913194c29)
      (.leaf 0x1e7479c189461e961d585cce23370c852d5c7d91f580c3))
      (.leaf 0x19b266c19a866998745d2161c57bcd78242c8191f747cb1f0c7530334086))) (.fork (.fork (.fork
      (.leaf 0x161d20447bf)
      (.leaf 0x66817485cf95ed44e900635e0c913218c83311cb1d1f587d41f347c20304085)) (.leaf 0x4dbd243))
      (.fork (.leaf 0x175b4134ffb) (.leaf 0x58acc742d10107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x588561d) (.leaf
      (words [0xdd1f647ca041c087, 0x4a7423d88f420647, 0x1ccb632d80b4c2bd, 0x53580c933214c793,
      0xdfa379cdaf369cd6, 0xa97565c64ee83b50, 0x624988a61d986c5d])))
      (.leaf 0x12ba4ac0df837b8de435fcd7635b0d622c989fa)) (.fork (.fork (.leaf 0x124f3b34ead)
      (.leaf 0xee7379c7c41f080cd)) (.leaf 0x19a35cfd5ed3230c892d607e31f58107))) (.fork (.fork
      (.fork (.leaf 0x3bac9df) (.leaf 0x19a561d9874611574a5d2161e3798a60))
      (.leaf 0x3b94c8d311cb632c749e622e87e1)) (.fork (.leaf 0x20cd5455501) (.leaf
      (words [0xd61f487ce1f307c3, 0xd7193798da71f607, 0xd697585d597495d0, 0x666919a061f98775,
      0x1f8966a99a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3648d90)
      (.leaf 0xeca324cc903218c852d8cb572bd4a7427788291f887e01f281070304087))
      (.leaf 0xf263c70f1230d48b4)) (.fork (.fork (.leaf 0x21f7337ccd5)
      (.leaf 0x187e61b17483240c8d31f0b601f300c1)) (.leaf
      (words [0x722b87e21f640cd, 0x8c352e20b4e2d10b, 0xb94ec53798c8931e, 0xb5c3cff83fd8ff03,
      0x186e5cfd71])))) (.fork (.fork (.fork (.leaf 0x104324ec8b9) (.leaf 0x31f0af2))
      (.leaf 0x4048ee530d4b632c687e1)) (.fork (.leaf 0x17194505127)
      (.leaf 0x10133b9490e24308c222ec890)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4c0c1)
      (.leaf 0x19ab5d551363ff0ff235e0c913218b5a1f807d81f587d51f340c1))
      (.leaf 0x1e5f79559a12e4893b2044109)) (.fork (.leaf 0x18953cd4edb) (.leaf
      (words [0xaf1f847ce041c0c3, 0xa6d29a89de23e88, 0x580c8d3224b9c2d3, 0x33c98ed83b40df03,
      0x611d75])))) (.fork (.fork (.fork (.leaf 0xedb2d5cb07) (.leaf 0x17483240c7c1f080c1))
      (.leaf 0x15ed3b78de63224c792d64b4327c87dd1f547c304180c3)) (.fork (.leaf 0x1f895d5d749)
      (.leaf 0x10123f2cdb13578c8327787e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c74b1b) (.leaf 0x626989062391364028ede3224c861f600c1)) (.leaf 0x7e01f587cc1f0875d))
      (.fork (.fork (.leaf 0x13e7337cc5d) (.leaf
      (words [0xd71f307c41f08107, 0x8c7831ccb6029a87, 0x798c903218c8531e, 0xc61bd7465d116133,
      0x667999]))) (.leaf
      (words [0x181f747ca1f0c0cd, 0x8b622d80b4f25108, 0xfc0c923238c8c321, 0x66857575cf90083,
      0x19b])))) (.fork (.fork (.fork (.leaf 0xa852564887)
      (.leaf 0x1e6d79a999c623587f5d0973e35e0c75243890c24207e30304086))
      (.leaf 0x3b90ed035e0d6e320cc4730ccb1d27809de)) (.fork (.leaf 0x19a14115015)
      (.leaf 0x7e2599b3788de12e2490e24308061f887e0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x79d5e71) (.leaf
      (words [0x191f5c7c1041c0c1, 0x90822c48ae20908, 0xd98b602d48b4e29d, 0x3320cc7c31ccb9c2,
      0xf0a3b34dfa3594c9, 0x1764584904e3c50]))) (.leaf 0x1e703784b882970930)) (.fork (.fork
      (.leaf 0x170f3b64ed5) (.leaf 0x19a435d4c891f607cc)) (.leaf 0x1f8b2044805))) (.fork (.fork
      (.fork (.leaf 0x529ca13) (.leaf 0x17113b50c7c31e0b502d307d71f387cc1f280c1))
      (.leaf 0x3a5cd6a311cc3e2c1c9e622e8085)) (.fork (.leaf 0x1f8b58a561d)
      (.leaf 0x61e18455d497485848c9031c49331f807de1f507cc1f080cd))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4465115) (.leaf 0x57b4d5e3234c731f8477a)) (.leaf 0x176e5d90da52d488fa))
      (.fork (.fork (.leaf 0x174b37acda5)
      (.leaf 0x66b59a461d974c37b0de13240c862d60a6a24c48111f88085)) (.leaf 0x173f2d887e31f5c0cd)))
      (.fork (.fork (.fork (.leaf 0x1753251c8f5) (.leaf 0x57bcc90323caf2))
      (.leaf 0x671d7695c653814af92b83cecee73b44ce2337095b243c8b5)) (.fork (.leaf 0x18994645139)
      (.leaf
      (words [0xdf232089104180c3, 0xcaf52988a6127d49, 0x7a8de63234c472d8, 0xa3ba0ed83b4ce973,
      0x12640e10063fc8f0, 0x3974845a913344b1, 0x1e535d617525d]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b647d3) (.leaf 0x170f3b4cd783234c851f5c0c3)) (.leaf 0x2e9c9bd2244750)) (.fork
      (.leaf 0x15e54014ff9) (.leaf 0xc7830a4a751f747cd04200cb))) (.fork (.fork (.fork
      (.leaf 0x173f2e24b53) (.leaf
      (words [0x7b1d7075204240c3, 0x7d91f587c21f047, 0xd60a7424008fe23b, 0x3798c8531ccb5c2,
      0xdf]))) (.leaf 0x671963d447cc4627a895b20c882d1f8c7c3)) (.fork (.leaf 0x1f976235875) (.leaf
      (words [0xcf1f107c21d44085, 0xa6a2980944201c7, 0x244c7b2e70b8929c, 0x244c512837dcde63,
      0x7645d617565d1d74, 0x669199b61e1])))))))

/-- A part of `db6_9`. -/
def db6_9_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x254494f)
      (.leaf 0x1e55414104e4128df435bcb9f23088ae224077b)) (.leaf 0x46090563ca8cd22e98823)) (.fork
      (.fork (.leaf 0x10053224c3f) (.leaf 0xc8431e8c7329d07d51f107c2041c0c3))
      (.leaf 0x666189461e17114020edc37d0dea3780c8629808331f887cb1f100cd))) (.fork (.fork (.fork
      (.leaf 0x187f206c7d9) (.leaf
      (words [0x721f5c7c21ef8107, 0x8ff235d0c9131f0c, 0x64113a44d113044a, 0x5611564258ad5e54,
      0x189]))) (.leaf 0x2d8890920947e21f80751)) (.fork (.leaf 0x187d410d005)
      (.leaf 0x5d597193234c7c31ccb4f1f847d804240c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61c586f) (.leaf 0x620d87561b0daf2d74107)) (.leaf 0x3b60ece3b109df)) (.fork (.fork
      (.leaf 0x16133c3cecb) (.leaf 0x35d0c8931f08fe1f600cd))
      (.leaf 0x66a19a4668199c666999957bcc8c31d0c7230a87e0))) (.fork (.fork (.fork (.leaf 0x448c9f3)
      (.leaf 0x5d2161c3240c8d31f07c204200c1)) (.leaf 0x45d10483c70b98)) (.fork
      (.leaf 0x187f58bd5e5) (.leaf 0x448111f3ff0c8c321cc7f31e07e21f807dc1f0c0c1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c9cf21) (.leaf 0x357cc8231f0af21f847ca041c084))
      (.leaf 0x82f9f927998cd32538822)) (.fork (.fork (.leaf 0x4154d6f)
      (.leaf 0x19b340490103c98ee63b94c8d2e8890e))
      (.leaf 0x173f3220c8631d4b63298490523b47e31f807c01efc0cd))) (.fork (.fork (.fork
      (.leaf 0x4dd48eb) (.leaf 0x3240af21f880c1)) (.leaf
      (words [0xe11f647c91eb87a2, 0xc8ed230c88720a07, 0xbd0a1328189db23f, 0x530d4bb22e9cb492,
      0xd5f3378cd23220c8, 0x98ee73b08e9f35ac, 0x419d0573fb0fea3f, 0x7b4aed264461511a,
      0x950c54214b052a53, 0x18475da5761543]))) (.fork (.leaf 0x1769462d12f) (.leaf
      (words [0xc81f8c7de1f200c3, 0xcc332d8c90424088, 0x578c9031f0c71311, 0xc5d2970f45a912f3,
      0x18835d4974]))))) (.fork (.fork (.fork (.fork (.leaf 0xa71206475b)
      (.leaf 0x1e74668589b621d62944e512937ecc89)) (.leaf 0x6694ded)) (.fork (.leaf 0x11314014fcb)
      (.leaf 0x113044a90064010d74320cc712d647d7))) (.fork (.fork (.fork (.leaf 0x118b2ec4b1d)
      (.leaf 0x1f89795574131e0b4c20640c3)) (.leaf 0x671976b58f4ff035e09bd256c83220b87e21f7c7c3))
      (.fork (.leaf 0x19a361d5847) (.leaf 0x117845c116e23248c2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x30a8c28) (.leaf
      (words [0x7723b48b120cc7ae, 0x4eca31c0b9f2d24a, 0x48910e403cf2f3b3, 0xc58896184fad3ce4,
      0xcd82fd64058d562, 0x2]))) (.leaf 0x53014b652b14a23640a13)) (.fork (.fork
      (.leaf 0x1847323cc85) (.leaf
      (words [0xc01de4108030c087, 0xa601f887e01f347, 0x1c8c7130d4b6029d, 0x337e8df7321cc793,
      0x79558815878ed]))) (.leaf 0x19a16664b92))) (.fork (.fork (.fork (.leaf 0xed123d48af) (.leaf
      (words [0x5829808ff23b07e0, 0x961236c4c8d31fcb, 0x1b175e5d5d740585, 0x9625988161d586f6,
      0x8309f8]))) (.leaf 0x464118645f0d7527c88c6)) (.fork (.leaf 0x13dd461510d)
      (.leaf 0x18774111040402100429ac9e9)))) (.fork (.fork (.fork (.fork (.leaf 0x417c085)
      (.leaf 0x620d62931cc90a23d88ec)) (.leaf 0x19c7324c7e3)) (.fork (.leaf 0x176f3cd4ecf)
      (.leaf 0x5c6d14245010043fe8ff03f2cc8d3210c7d31c4c472d60b4c1f300c1))) (.fork (.fork (.fork
      (.leaf 0x6684a6d) (.leaf
      (words [0xd71f3c7c2041c0c1, 0x8c7831cca6a1f807, 0x238c86320cc7c31e, 0xe40490083fe8fcb3,
      0x6699748584d04]))) (.leaf 0x668574358b16285878ed83b28ec43798c7431c88f41f747cd1ef80c3))
      (.fork (.leaf 0x18875d4d711) (.leaf 0x61dd6123798c71))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12be4af12ba4ae12b6) (.leaf 0x19aa61f904e3b44a75)) (.leaf 0x2cd0a081ec00a5)) (.fork
      (.fork (.leaf 0xff13b14e97) (.leaf 0x1e5f7954807))
      (.leaf 0x5d94f2c3b68ed23b38d5e3240b641f887dd1f5c0c1))) (.fork (.fork (.fork
      (.leaf 0xb1d27c49bf) (.leaf 0x666574257bd0123b5cde735bcc8d31f0c7831ccb4e1f847cf1f080c1))
      (.leaf 0x611d7604024f2130d4b08276c7e11f307c2)) (.fork (.leaf 0x136d4905237)
      (.leaf 0x1f9e625d17044d50383784daf3210b5829807d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44bc7cd) (.leaf 0x19ab5d317465d1174231e4b6224148ec23a87ce1f300c3))
      (.leaf 0x3124c352c1caf5)) (.fork (.leaf 0x170f402cffb)
      (.leaf 0x187a61d18473fe8f123b84c8d31f4c7122c07e1041c0c3))) (.fork (.fork (.fork
      (.leaf 0x199f2e3cb67) (.leaf 0x79558816114dfa321cc782d30a7429808191f840c3)) (.leaf
      (words [0xd31f307c31d400cd, 0x89e420c882d1f607, 0xfc0eda3208b582d5, 0xd464101440390003,
      0x19c65c3d63]))) (.fork (.leaf 0x1fa167059a1)
      (.leaf 0x19ab66919a361e11793fc8de131d490823f87d21f387cc1f14751))))))

/-- A part of `db6_9`. -/
def db6_9_90 : Bank ℕ :=
  .fork db6_9_88 db6_9_89

/-- A part of `db6_9`. -/
def db6_9_91 : Bank ℕ :=
  .fork db6_9_87 db6_9_90

/-- A part of `db6_9`. -/
def db6_9_92 : Bank ℕ :=
  .fork db6_9_84 db6_9_91

/-- A part of `db6_9`. -/
def db6_9_93 : Bank ℕ :=
  .fork db6_9_77 db6_9_92

/-- A part of `db6_9`. -/
def db6_9_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x424107) (.leaf 0x19ab37988191f5c779))
      (.leaf 0x20c566ed9b1)) (.fork (.fork (.leaf 0x19ab2e7cb67)
      (.leaf 0xc903208c7c2d30a741f847cc1f247c51f08107))
      (.leaf 0x19c6671563d46410134020c8e2d889ea256483220b47e31f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x450c7e1) (.leaf 0x6680de03244c893210c8231f0c472bc8a601f587cc1f0c0c3))
      (.leaf 0x3b64ec5)) (.fork (.leaf 0x17114015003) (.leaf 0x58acdfa31d0c712e78107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e1d385) (.leaf 0x1e55666d8956245883611cc872d8c0c3))
      (.leaf 0x36b8c822d588fe1f480cd)) (.fork (.fork (.leaf 0x10073b6ce95)
      (.leaf 0x66656123c8cee73b40d743218c8231248af1f347c204200c3))
      (.leaf 0x3784b9c29c09312060807))) (.fork (.fork (.fork (.leaf 0xc33276c9c7)
      (.leaf 0x1754578d0124020ff43224c7c31ccc3f2d64b4d27a090a1f3c7c2041c0c1))
      (.leaf 0x30ccb632c247e1)) (.fork (.leaf 0x16414af524f) (.leaf 0x6691877611cc9124047dd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ccc6f) (.leaf
      (words [0xc81f0877a0304084, 0x883220a47cc1f287, 0xacbb32c1ca7422b, 0xf3590c903218c493,
      0x19aa626900]))) (.leaf 0x66898765d2961e37a8a67)) (.fork (.fork (.leaf 0x61ecc89)
      (.leaf 0x5c44dfa321cc7827808ff1f34108030c087)) (.leaf 0x186d6114c911f7c7d3))) (.fork (.fork
      (.fork (.leaf 0xee7242c8b1) (.leaf 0x1875587d5e335e0c9031f0c712d90b522c74af224f48fa1f880c1))
      (.leaf 0x3b00eb63ab08af)) (.fork (.leaf 0x15db449d11f) (.leaf 0x1192464118c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45c4109) (.leaf 0x3208c7c2bc87e1))
      (.leaf 0x67019b137dccd63350c8d2e80b6029d0908)) (.fork (.leaf 0x18473b9cedd)
      (.leaf 0x58ad61931f8c7431c4b4e1f10107))) (.fork (.fork (.fork (.leaf 0x1f9329eca67) (.leaf
      (words [0x9020a08191f8c750, 0x94724388b222c08, 0xd84b0829d09de277, 0x3b4cdf7357cb922,
      0x9b36675896585cf1, 0x20cc79d1])))
      (.leaf 0x66b575f5d6563558a95ef3230c7931c4b622d80a741f540c3)) (.fork (.leaf 0x19a55d25719)
      (.leaf 0x3b94eda3b40c2927787e11f70087)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27849dd) (.leaf 0xede357cc8d3224c8231ccb592bd48291f847d80304087))
      (.leaf 0x11904190f38338082f)) (.fork (.fork (.leaf 0x4104c3f) (.leaf
      (words [0x71f587ca041c0c3, 0x893124248f623b08, 0x1f8c7c2d5ca6a298, 0xa3784c883218c823,
      0x99e667187061bcde, 0x1]))) (.leaf 0x4ae92b02c989fa))) (.fork (.fork (.fork
      (.leaf 0x19a120447dd) (.leaf 0x19a03218c7c2bc87d6)) (.leaf 0x46310603cd0cdc2ec0832)) (.fork
      (.leaf 0x1881414d005) (.leaf 0x10123b98c8e2d887e0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x620d881) (.leaf 0x37e8d5f2bc89011f84084)) (.leaf 0x14b852b94a43648a0d)) (.fork
      (.fork (.leaf 0x161f3c74ec5) (.leaf 0x379c8fe1f300cd))
      (.leaf 0x5cfcd5e3248c903224c6e30ccb442c1c8fe1f587d2))) (.fork (.fork (.fork (.leaf 0x44e49f3)
      (.leaf 0x3784c903234c7c1f847c204240c1)) (.leaf 0x19a05d2161c35b8d642d74a6b298090924040cd))
      (.fork (.leaf 0x19a158755ed) (.leaf 0xff130d49ee22bc7c3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xfee3fb0fea3fa0fe6) (.leaf
      (words [0x7a1d6c753030c087, 0xc8251f347c41f047, 0x7c08eb22c489120c, 0x431c0b492bd4a772,
      0xeca3b20d6431e4c7, 0x615d953e8ffa3cbc, 0x5da563658b162258, 0x83360bf])))
      (.leaf 0x8321f9c79c0cdf256082c)) (.fork (.fork (.leaf 0x113136c4d73) (.leaf 0x3240c7c))
      (.leaf 0x3b68d5e2d84b591f5c0cd))) (.fork (.fork (.fork (.leaf 0x4e6490d)
      (.leaf 0x186f5d5561f3234c892d60b562bc8a7424389081f8c7d31f0c0c1)) (.leaf
      (words [0x8720a07e11f647c9, 0x89c923fc8c322d48, 0xd3cb492bcca10281, 0xf3234c5b30f4c352,
      0xee13b28ec93a5cd5, 0x98fd83f48f373b9c, 0x415cff63fb0fea3f, 0x3944bd1224485067,
      0x150752c125849451, 0x2458475da5761590, 0x21f76]))) (.fork (.leaf 0x184744ed139)
      (.leaf 0x18775d317435cf97194018fff3798da731f4c71311cc351f307c30418085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d6c7d7) (.leaf 0x188358a55e531cc901)) (.leaf 0x19a05d20daf29ac109))
      (.fork (.leaf 0x113b403cfcd) (.leaf 0x44acece31c47cd))) (.fork (.fork (.fork
      (.leaf 0x138f2d6cb35) (.leaf 0x1f8979558815d0561d37d0c8631e0b602d60b4c2d0894424087d91f580c3))
      (.leaf 0x19c658f518a44810024000fcb35d0ce3311cb1d256c7e21f0c085)) (.fork (.leaf 0x19ad61fd847)
      (.leaf
      (words [0xe01f747cd1f107c2, 0x8b4e206080f1f887, 0x208c7231c0b942d8, 0x63788dae3238c893,
      0x12a40e0ffc3fc8de, 0x2d711587916e44c1, 0x66c19a1621d7575d])))))))

/-- A part of `db6_9`. -/
def db6_9_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48af)
      (.leaf 0x19b066b58475d4d74858716123798c903214b9e2d84b572d387d7))
      (.leaf 0x4478ff23b18c6e2d087c5)) (.fork (.fork (.leaf 0xeab314cc35)
      (.leaf 0x162a58a4c8c3218c8431f8c7c31ccb602d5ca7429808f61f387ca1f100c3))
      (.leaf 0x66e170f58f4ff035e0c923240c862d608321f4c7cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x163f20bc7c1) (.leaf 0x57b4d783218c7c2bc87d61f080c1)) (.leaf 0x164231c08eb20a47c5))
      (.fork (.leaf 0x175b414d003) (.leaf 0x3f34c352c74af3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58dd635) (.leaf 0xdfa3578c863208af51f807d4030c087))
      (.leaf 0x18966230df837b8de436c4d7635b0d622d60900)) (.fork (.fork (.leaf 0x137b3b34eb1)
      (.leaf 0x6685134379c7cc1f107c2)) (.leaf 0x3224c8224048fe1f640c1))) (.fork (.fork (.fork
      (.leaf 0xf1d29b49e1) (.leaf 0x7e25e553788b9f2978819))
      (.leaf 0x188a5da8c702d5890a23d88ec23a87c0)) (.fork (.leaf 0x1745584d5db) (.leaf
      (words [0xca1f0c7c00418085, 0x48111f8c7e01f707, 0x1c4c462d10b1d24c, 0x636bcc9031f4c723,
      0x87a58895d937a8de, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde3)
      (.leaf 0x189a623563e2d70b4424207c91f040c3)) (.leaf 0x117e45d116a31248c8)) (.fork (.fork
      (.leaf 0xed3369cd61) (.leaf
      (words [0x1b1f707d81f0c0c1, 0x4b602d5893124048, 0x784c8831f8c7c312, 0x6668d120447cdfb3,
      0x19a]))) (.leaf 0x19a261d974a58a8de631f4a7429a87cb041c0cd))) (.fork (.fork (.fork
      (.leaf 0x444c8c3) (.leaf
      (words [0x6324f48ee23b07e1, 0xc6e2e50b922bc8a, 0x18ffd3b10c8d31c, 0x9576d17044d512a4,
      0x61cd7535d2d71]))) (.leaf
      (words [0xba1f847d61f247c5, 0x8b1a27d49db26fc8, 0xb90e9f35b0c6e311, 0xe41890584018ffe3,
      0x18475d8175]))) (.fork (.leaf 0x17434595127) (.leaf 0x61dd6123ff8de636bcd5e311c9f3))))
      (.fork (.fork (.fork (.fork (.leaf 0x187904240cd) (.leaf 0x5d58dfa3218c8231f0af21f080c1))
      (.leaf 0x3ab8eac3aa8ea6)) (.fork (.leaf 0x19a13c6cee7)
      (.leaf 0x19b95d9571b3cb8ed03b38ec435c8c4630a4b612d4cb1a27a88c21f840cd))) (.fork (.fork (.fork
      (.leaf 0xfd72c9cb13) (.leaf 0x19a05d24de73590c8d31c8c6e24c88f623d48061f847d91efc0c1))
      (.leaf 0x5cf961236bca6124c8806)) (.fork (.leaf 0x1f975d85749) (.leaf
      (words [0xe01f787dc1f507cd, 0xb562d3ca6820447, 0x694c792e78b942d9, 0x3a5cdf13798de13,
      0x12640e0ffc3fc8ed, 0xfd87a61e17555d01, 0x7e259ad66a59a461]))))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d20b462d10b42) (.leaf
      (words [0xa41e887a01de8751, 0x48331f3c7c11eb07, 0x1f8c2b2d4c95923d, 0x84fa93863388c8d3,
      0x671d4c452f94b]))) (.leaf 0x3230c8231e0c6e30a09c7)) (.fork (.fork (.leaf 0x584cc71)
      (.leaf 0x18955c3d19044e113644d112635d0c7d31c8b4627c87e31f040c3))
      (.leaf 0x10083fc0c8631f0a601f747ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0xb5723fc891)
      (.leaf 0x625975e36c4c8c2d60b4324208f423b47dc)) (.leaf 0xf29)) (.fork (.leaf 0x19ad4135011)
      (.leaf 0x666d7413230c782d80b4c243890c24200c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x83060bf) (.leaf
      (words [0xd71f287c804240c1, 0x8f623b07e01f747, 0x20cc7c30d0b4d2c2, 0x41110123ba0ee63,
      0x794d62]))) (.leaf 0x2e88a75)) (.fork (.fork (.leaf 0x17433c44ecf) (.leaf 0xc7f))
      (.leaf 0x66657435c6c7e21f807cb))) (.fork (.fork (.fork (.leaf 0x5874a67)
      (.leaf 0x83198873c84edb357cb57276890424008ae1f640c1)) (.leaf 0x3fd4c7130f4b45)) (.fork
      (.leaf 0x1f9d58fd61d) (.leaf 0x5d497483788c7d24c8806))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44b512b) (.leaf 0x8334d5e3234c862bc8a7420a07e11f507cc1f04778030c087))
      (.leaf 0x19c666f0dbb2d9890e)) (.fork (.fork (.leaf 0x184736ecdb1) (.leaf 0x19b03240108))
      (.leaf 0x57bd1334484fcb3b9cedd3580c49277090b1f5c7c0))) (.fork (.fork (.fork
      (.leaf 0x186b24c4901) (.leaf 0x5d2513335e0c902bc8a60))
      (.leaf 0x611d7614024eca30c8b08276c8b0224c7e11f307c2)) (.fork (.leaf 0x19a345d513b) (.leaf
      (words [0xf21f707d80418085, 0x4c472e28a6229849, 0x6bcc90321cc7c31c, 0xe3b98dea3798de13,
      0x16a45991654000ff, 0x8199c620d6175849, 0x797de5366]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3c54811) (.leaf
      (words [0x3d24007dd1f380c3, 0xb8e2d5ca6a27cc9, 0x478ff237b0c91321, 0x611d74c586d16a4,
      0x66919a]))) (.leaf 0x7e2cdec2e50a6824c4807)) (.fork (.leaf 0x15ef403cff7)
      (.leaf 0x188261d0ff031d0c7129d4a6c1f347c0041c0cb))) (.fork (.fork (.fork
      (.leaf 0x17552e74b4d) (.leaf 0x5d20c903218c8229d07e11f587cc1f107c2))
      (.leaf 0x19c666f163d4644ffa3b14ea135bcce33230c3c30ac9e422c08921f8c087)) (.fork
      (.leaf 0x1fa1626d875) (.leaf
      (words [0x71f3c7c41d44085, 0xc7c2e24a6020448, 0xd091313798c91322, 0xb62058785d917565,
      0x669199])))))))

/-- A part of `db6_9`. -/
def db6_9_96 : Bank ℕ :=
  .fork db6_9_94 db6_9_95

/-- A part of `db6_9`. -/
def db6_9_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d3) (.leaf 0x187458a561237987d7))
      (.leaf 0x27d09ea278075d)) (.fork (.fork (.leaf 0x1f892e74b93)
      (.leaf 0xee83b2cc902d907dd1f347c2)) (.leaf 0x611563e578cff03238c832d887dc1f0c753))) (.fork
      (.fork (.fork (.leaf 0x14a51f047b7) (.leaf 0xc863210c8231f0c78311caf21f587cc))
      (.leaf 0x4ae92b037e0dee3790d7635b0d622c989fa)) (.fork (.leaf 0x174d410cffb)
      (.leaf 0x161c5848b9e2d147d7041c0c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c653114c253014be) (.leaf
      (words [0xdd1f387c11de0107, 0x4b0829d08eb20647, 0x594d6031ccc3430a, 0x13ba0ed43b10dfa3,
      0x66dd7644138f3]))) (.leaf 0xce03358cae3290c9a29c8a6829789c9222075c)) (.fork (.fork
      (.leaf 0x11313b74e9f) (.leaf 0x379cd751f080cd)) (.leaf 0x611513b3b78c862d689e01f607d6)))
      (.fork (.fork (.fork (.leaf 0xebd28349db) (.leaf
      (words [0x9c2d589de2240108, 0x8de73234c8231ecb, 0xf2cf183c48eda37e, 0x4404900840190043,
      0x5e344c1126405901, 0x199b5885]))) (.leaf 0xd7835b8d64)) (.fork (.leaf 0x15e552e54a5) (.leaf
      (words [0xce1f307c21ef8106, 0xb4223d08ec1f707, 0x1c8c703124b4e2d3, 0xf35d0ce0324cc743,
      0x1264478ff23798da, 0x5c3d])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x338ccdd) (.leaf
      (words [0xdc1f307cb041c0c1, 0x4c3f27a08c41f887, 0x578c8e3224c8231f, 0xa44ed0124020edc3,
      0x19a]))) (.leaf 0x19c6626976e5908a87)) (.fork (.fork (.leaf 0x19bb3364c91)
      (.leaf 0x7e11f0c0c1))
      (.leaf 0x66c19aa621187e61b55ed3fc0c7d2e20b4329b493123d47e31f2c7c31d440cd))) (.fork (.fork
      (.fork (.leaf 0xffb23dc8bf)
      (.leaf 0x174c585d12c40190043fc8d783234c7f31f0c71311cb431f807cf1f0c0c3))
      (.leaf 0x611d7603ff8ed23240c8631e0c722d307d4)) (.fork (.leaf 0x161d45bd121)
      (.leaf 0x1877584912636bcd7835c8d653208c462d589e91dec084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14ff) (.leaf 0x175637e8c863208c7c31ccaf21f080c1))
      (.leaf 0x83098825d6575658f963858d161e366cce331d4a74251c7be)) (.fork (.leaf 0x187f3c8cedb)
      (.leaf 0x795573e31f490a23b07d71f2c0c1))) (.fork (.fork (.fork (.leaf 0x37e4ba3)
      (.leaf 0x5d20c9031f0c731f081080304087)) (.leaf
      (words [0x891f747d51f0c0c3, 0xc9f2271c90b22488, 0xacb8e2d88b5a298, 0x43fc0de73238c863,
      0x161757b513]))) (.fork (.leaf 0x1e5d5d4d743)
      (.leaf 0x186a58ad61e58716124020c702d10a74206c7e11f107c2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29aca67) (.leaf
      (words [0x3220a47c20304087, 0xa7424008c222448, 0x1ccc4930d0b572c2, 0x9403cea1357cc8d3,
      0x66f189a624113]))) (.leaf 0x530139449a0db8323090b)) (.fork (.fork (.leaf 0x113b324cc49)
      (.leaf
      (words [0xcc1f107c2041c0c3, 0xcc2a29d0a6a1f5c7, 0x24cc863214c7831c, 0xa5d4970f5870de63,
      0x199]))) (.leaf 0x58f50083fc0c861f0c0cd))) (.fork (.fork (.fork (.leaf 0x20bf208c819)
      (.leaf 0x66915e53240c7c31e0af21f080c1)) (.leaf 0xc872d700cd)) (.fork (.leaf 0x199940fd00f)
      (.leaf 0x61cd16a40f8edc3b60c892d607d41f480cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19b266c19ae66b19aa) (.leaf 0xd64320c9001f501060304084)) (.leaf 0x1d2e7490caf))
      (.fork (.fork (.leaf 0x16393cbcecb) (.leaf 0x6690de732247cc))
      (.leaf 0x188361d586c37b0b9429a0107))) (.fork (.fork (.fork (.leaf 0x49649fd)
      (.leaf 0xc8c1f84085)) (.leaf 0x79a98705d116184f0129445a903e40f0b8d)) (.fork
      (.leaf 0x1e6958e5613) (.leaf 0x19ad61dcffc3fd4ff23b14db135bcc923240c871f247c3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x40ed039) (.leaf
      (words [0xe01f547ca030c084, 0xa7424308f623b07, 0x230c8731f8c7c2d8, 0x6667170f588cd643,
      0x66c19a]))) (.leaf 0x12b84ab8d7f2c909f8)) (.fork (.fork (.leaf 0x15e336bcd9b)
      (.leaf 0x66c55ed450113a447ce9735e4c923240b8a2d6090b)) (.leaf 0x6718b662d8890d))) (.fork
      (.fork (.fork (.leaf 0x162925148eb) (.leaf 0x199935e0c902bc87e2))
      (.leaf 0x13ea4af9193460d1184448f3b3b00ce23348c4730d4b07276c95b1eb87ac)) (.fork
      (.leaf 0x188145dd131) (.leaf 0x620d8775d20ffe3798daf3244c84311cc3529809df1f807d91f30085))))
      (.fork (.fork (.fork (.fork (.leaf 0xdbb1f7c77b)
      (.leaf 0x5c3d130403100a4018fff3fc8ff036bcd783234c851f807cc)) (.leaf 0x1613201c7c0)) (.fork
      (.leaf 0x15db3ff4ff1) (.leaf 0x44a50144048ed03240c7130ccc292c74a6b27a87dd1f347c5041c0cb)))
      (.fork (.fork (.fork (.leaf 0x162d2e8cb47) (.leaf 0x5764c8d3210c732d307d41f200c3)) (.leaf
      (words [0xba22e08321f8c7c3, 0x4c3427a895b24288, 0xb10d6e3590c93312, 0x2402900940190043,
      0x76f463118a419106, 0x625d]))) (.fork (.leaf 0x1e6d6245873) (.leaf 0x113444a512031e4c2b))))))

/-- A part of `db6_9`. -/
def db6_9_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24048ff) (.leaf
      (words [0xe21f607cc0304087, 0xcc8631f08b120a47, 0xb28ec43a5cc90323, 0x44cd00b3cc4ee73,
      0x66f189]))) (.leaf 0x44e900e3b887e1)) (.fork (.fork (.leaf 0xfcd3124c3f) (.leaf
      (words [0xe01f707d61f107c2, 0x4c732d98a7424007, 0x87561757bd5e5321, 0xa5d5975458a96295,
      0x666576]))) (.leaf 0x15ed404d00e3fc0d7431f47cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x176f20cc7cf) (.leaf 0x66919a057b4c8631f0af21f580c1)) (.leaf 0x9e723108b02248752))
      (.fork (.leaf 0x186d40ed005) (.leaf 0x5c6d62b3f2cc7430f0c352d38b102bcc7d71f307c2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d6d759)
      (.leaf 0x187e61b17565cf970f5848dfa36bcc8731f08f620147dd1f547ca)) (.leaf 0x4138f222e78819))
      (.fork (.fork (.leaf 0x15db3b3cecd) (.leaf 0x35d4c891f080cd))
      (.leaf 0x19ac66a99995d5973f31c4a7424c08ee1f847c2))) (.fork (.fork (.fork (.leaf 0x403c9eb)
      (.leaf
      (words [0xc41f081080304087, 0x87e11f487ce1f307, 0x7c4de13590c8d2e2, 0x644c100a3c38dfa3,
      0x74358a5621584d13, 0x19ac66a99a561dd]))) (.leaf 0x45b90423c58b92)) (.fork
      (.leaf 0x186f585d5e5) (.leaf 0x111f3fd4fcd2c4c7c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b7cedb) (.leaf 0x100a3cbcd6f357cc8731fcc742d08af227707e11f28107030c084))
      (.leaf 0x621987c61c8c8324107d8)) (.fork (.fork (.leaf 0x100536c4d69)
      (.leaf 0x44d511f3240c7e31f0b601f30084)) (.leaf 0x3b94ec430a4b612d4caf31f840cd))) (.fork
      (.fork (.fork (.leaf 0x116524c48c3) (.leaf
      (words [0xc422408101f5c107, 0x9be24f090523188, 0x108df137b09f0272, 0x95d3962245d11304,
      0x669987]))) (.leaf
      (words [0xd91f247c11ee0779, 0xa1027fc8ff23b47, 0x95924c35f8c8831c, 0x52c13904de126a4,
      0x53114c]))) (.fork (.leaf 0x175545e5129) (.leaf 0x666d8743b9cee03b78c8730d40cb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x8ff1f4c751) (.leaf
      (words [0xd31f347c20304085, 0xc73311cb4d1f607, 0x240c893218c8231f, 0x46681878450cdfb3,
      0x19a]))) (.leaf 0x79d9e7479c9e70)) (.fork (.leaf 0x1fa13ce4f1b) (.leaf
      (words [0xeb20147e1041c0c3, 0x4b4c29c0a6024ec8, 0xb40c8d31fcc7130a, 0x240490043fe8ff03,
      0x620586a5d0112])))) (.fork (.fork (.fork (.leaf 0x11272d34b1d)
      (.leaf 0x5d24ff03240c821f807d71f140c1)) (.leaf 0x19a729d8a74)) (.fork (.leaf 0x20cf5db5759)
      (.leaf 0x7e4974d58e562537c4b4e2d108f623b00c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e34b8b) (.leaf 0x113b357cc863208af20304084)) (.leaf 0x113a44c112644709f3)) (.fork
      (.fork (.leaf 0x5d24c7b) (.leaf
      (words [0x71f8c7d51f347c2, 0x490e243081b203c8, 0x9a8a62277894724c, 0x92e20b612d3cb072,
      0xd5f3248c9031d4c2, 0x7904e3c58df13784, 0x620587658ad62558, 0xc68309f92797599c, 0x20])))
      (.leaf 0x66acdf6))) (.fork (.fork (.fork (.leaf 0xe9f230c8af)
      (.leaf 0x8309e6a61d57653234c7f31c4b4e2d108f623b00c1)) (.leaf 0x8309f9679a8cd3)) (.fork
      (.leaf 0x1f894135043)
      (.leaf 0x61dd62044d111e41110404010ff036bcd7431c0c6e2d10a6b27787d61f0877b)))) (.fork (.fork
      (.fork (.fork (.leaf 0xffb030c085) (.leaf
      (words [0xf61f847cc0304085, 0xcc73311cb562d488, 0x84911f3208c7c31e, 0x55d617545d296295,
      0x1e5]))) (.leaf 0x611d71b)) (.fork (.fork (.leaf 0x17573c9cecf) (.leaf 0x1759))
      (.leaf 0x5d4d70f3c58ed831f4c712d84b592d18b421f5c7cc1f040cb))) (.fork (.fork (.fork
      (.leaf 0x61c4a63) (.leaf 0x19b05d5961d585d0123c64de0324cc9031cca601f807d81f587c2041c0c1))
      (.leaf 0xec53798c863208b5927d07d504180cb)) (.fork (.leaf 0x18795d2570f) (.leaf
      (words [0xe11f307c21ef80c1, 0xc7429a893d20447, 0x794dec3234c7a31e, 0x8611562e58b16185,
      0x19a461fd87])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x48e1236)
      (.leaf 0x3360c923234c7b31e0c732d5cb4c2bd47e21f500c3)) (.leaf 0x8902218750)) (.fork (.fork
      (.leaf 0x79acde7) (.leaf 0xde735e0c7c1f081080304087)) (.leaf 0x5cfc9331de40c1))) (.fork
      (.fork (.fork (.leaf 0x1e5d2514931) (.leaf 0x3240af2))
      (.leaf 0x117e45d0de63124b9c2e48af327d48b822b8890)) (.fork (.leaf 0x19c54645141)
      (.leaf 0x4059014404900e4008ffa3a7cd5e3244c7c30fcc3327848c922bc7cf1f200c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x410480f) (.leaf 0x61bd16a44c0de72e389f027209be24148c9230889022207d7))
      (.leaf 0x79c9e682984932)) (.fork (.leaf 0x162b414cff1) (.leaf 0x10051f587d4))) (.fork (.fork
      (.fork (.leaf 0x187f2e8cb57) (.leaf 0xce23380cde2e2ca69224c887))
      (.leaf 0x19c666f19b83238c8c1f70753)) (.fork (.leaf 0x1e6966e599b)
      (.leaf 0x7e2574d3798c91201c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_99 : Bank ℕ :=
  .fork db6_9_97 db6_9_98

/-- A part of `db6_9`. -/
def db6_9_100 : Bank ℕ :=
  .fork db6_9_96 db6_9_99

/-- A part of `db6_9`. -/
def db6_9_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f047bf)
      (.leaf 0x184544c4ee83240b6427807dd)) (.leaf 0x1f9579a5e55)) (.fork (.fork (.leaf 0x6fe4b93)
      (.leaf
      (words [0xc91f14778041c0c3, 0xa6a29809de1f847, 0x224c7130d4b592d3, 0x3b34df43380c8d3,
      0x7535d20f233b84ed, 0x19b7620d8455d81]))) (.leaf 0x671963d404d0083220b6320a47e31f0c0cd)))
      (.fork (.fork (.fork (.leaf 0x12531f3c7a3) (.leaf 0x66acde135d0c9120447e01f0c108))
      (.leaf 0x44911223b24ea12d0cb09)) (.fork (.leaf 0x174340e4ffb)
      (.leaf 0x18745c4562b3240c721f307c11de40c1)))) (.fork (.fork (.fork (.fork (.leaf 0x4fad3e7)
      (.leaf
      (words [0x9120947d51d4c0c3, 0x4b582d3cb48243c8, 0x8f16193cb8ee73b8, 0x9623986f5d916425,
      0x79d199]))) (.leaf 0x20c87e21f387ba03300a4)) (.fork (.fork (.leaf 0x10453c64e97)
      (.leaf 0x666cd781f08108)) (.leaf 0x5cfd71b44e8dfa2d84b451f84108))) (.fork (.fork (.fork
      (.leaf 0x35b49eb) (.leaf 0x5d21629379cde03240c8d3224c7c1f587c204200c1))
      (.leaf 0x44a4c7d311c8c404240c1)) (.fork (.leaf 0x16354f75379)
      (.leaf 0x5d2d62157647c91f107c2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x321cc85)
      (.leaf
      (words [0xf1f601090304087, 0xb882d68b4d2c209, 0x580d5e3234c8630d, 0x944ed12c40590143,
      0x666d71]))) (.leaf 0x66c18845d6162c37e0a73)) (.fork (.fork (.leaf 0x667cc91)
      (.leaf 0xc902d808f61f107c2)) (.leaf 0x19b06698de0298093123fc8f623b07dc1d4c0cd))) (.fork
      (.fork (.fork (.leaf 0x3f9c8b9) (.leaf 0x111f3fc4c8d321cc472bd47c3041c0c1))
      (.leaf 0x670176058d0c8c2d8090820a07ca1f0077a)) (.fork (.leaf 0x15ef44ed123)
      (.leaf 0x61aca60)))) (.fork (.fork (.fork (.fork (.leaf 0x4ddc0a3)
      (.leaf 0x5c451363b38d783234c8631ecb5a1f607d61f340c1)) (.leaf 0x19a05d20a6b04240cb)) (.fork
      (.leaf 0x18793c6ced9) (.leaf
      (words [0x562d3c9091f4c0c3, 0xde63208c792e74b, 0xff0f163b58ed437c, 0x144b912c40090003,
      0x171])))) (.fork (.fork (.fork (.leaf 0xc6f2d0caf3) (.leaf
      (words [0xe31f807d7041c0c1, 0x88f422c889020b07, 0xe20b612d3ca6a277, 0x323cc7f31ccc292,
      0xed737c4d5f3248c9, 0x7199a5d5d63f3c70, 0x831a0c266c19ac66, 0x20cc])))
      (.leaf 0x66819993244b97242c7dd)) (.fork (.leaf 0x19b95d8571b)
      (.leaf 0x18775848de63590c75041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27fc9f9) (.leaf 0xd5f3234c863208b592bd48290304084)) (.leaf 0x444910843f88c7)) (.fork
      (.fork (.leaf 0x112731f4c49) (.leaf
      (words [0xd61f107c2041c0c3, 0xca6a29887e01f787, 0x214c732e58b612d3, 0x33c60f1437a8c863,
      0x870611574d5d0561, 0x66a9]))) (.leaf 0x17645d80da431fcb4c1f307ca1f200c3))) (.fork (.fork
      (.fork (.leaf 0x19bd20a47e3) (.leaf 0x66915e53240c7c31e0b442bc87d31f080c1))
      (.leaf 0x113335cc9f3)) (.fork (.leaf 0x18914155009) (.leaf 0x45c10443c60b94)))) (.fork (.fork
      (.fork (.fork (.leaf 0x199e667199a6661996) (.leaf 0xf393bacc9320b87dd))
      (.leaf 0x3c80f1630d48ae)) (.fork (.fork (.leaf 0x16233c54ecd)
      (.leaf 0x19a16660de735d4c8923f87cc)) (.leaf 0x61e173f5794edb3218c8231c0c6e2d807e11f087be)))
      (.fork (.fork (.fork (.leaf 0x117929c49ef) (.leaf
      (words [0xd61f3c7c204200c1, 0x4a7424287de1f707, 0x1f0c7a31ccb562c7, 0xf3c48de7323cc823,
      0x100]))) (.leaf 0x44a91263b44ece31e0c492c247cd)) (.fork (.leaf 0x19ab58b55ef) (.leaf
      (words [0x311f3c7c30304085, 0xc7f30d0b5227789, 0xb78ed23b38de6358, 0x44a8f263c70ee83,
      0x117])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x100c40290084019004) (.leaf
      (words [0xd41f487cd1f080c3, 0xcc2b2d088ea1f807, 0x590cd93218c8231c, 0xd40490043ff8ff03,
      0x83359b362695e]))) (.leaf 0xf383cb8d5f27788b2)) (.fork (.fork (.leaf 0x461cd79)
      (.leaf 0x66c170f3b4cec53240c8d2d8c085)) (.leaf
      (words [0x4e2d08a77243c7bf, 0x8df136c4d64320cb, 0x3900a3fe8fcb3b4, 0xf57b55e544c50144,
      0x5cfd70])))) (.fork (.fork (.fork (.leaf 0x543c959)
      (.leaf 0x66657435cf97193234c7d24008fe23b08ea1f887e0)) (.leaf
      (words [0x331f847ce1f1077b, 0xcb1a276c9c926fc8, 0x1c0c5d30d4c292d8, 0x73b28d6431f8c743,
      0x76158d95074024f3, 0x1890611d]))) (.fork (.leaf 0x187945bd131)
      (.leaf 0x794d8775888ed33798daf31f4c471f807d71f30085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x32447e3) (.leaf 0x186f37e8c903214c8231f0c7a31ccc472d8caf21f887d81f287c21de80c3))
      (.leaf 0x5d4cdf837d8da7)) (.fork (.leaf 0x137b3fd4fdd) (.leaf
      (words [0xca1f207c01ef8107, 0x8f623b08c41f807, 0x21cc71311ca60243, 0x161d512737e8df03,
      0xf8966c19a6667188, 0x1])))) (.fork (.fork (.fork (.leaf 0x16132e3cb43)
      (.leaf 0x61155ef3b70d6f3210c722d60b462d089de27707e11f547bf))
      (.leaf 0x19c658f4ce33248c9031c4b622d107c3)) (.fork (.leaf 0x1e5d620586d)
      (.leaf 0x162b37dc81b1f107c2))))))

/-- A part of `db6_9`. -/
def db6_9_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c7) (.leaf 0x19a05848de632087d7))
      (.leaf 0x44e100c3b80c882d707d3)) (.fork (.fork (.leaf 0xed9321cc33)
      (.leaf 0x17413c48de73590b8e1f340c3))
      (.leaf 0x671189a58f563557b5190462913a3fc0cdd3220c8631f47cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x1753206c7c9) (.leaf 0x6680d793244c8631f0c7b2bc87cd1f080c1))
      (.leaf 0x175658b962c2e7094423b47d51efc77b)) (.fork (.leaf 0x176f4195001)
      (.leaf 0x111e35c8d5e324cc8431fc7c2)))) (.fork (.fork (.fork (.fork (.leaf 0x5d15743) (.leaf
      (words [0xd61f507c21f040c3, 0x8071f807de1f647, 0x218c822d80b4c242, 0x34048ee637ecd5e3,
      0x9aa66919a25d3161, 0x1f9e7e25]))) (.leaf 0xfd23a987a5)) (.fork (.fork (.leaf 0x14a93b34ec3)
      (.leaf 0xc2a1f307c2)) (.leaf 0x18455c6cffd3b78dfa3234c8631c4b5a1f847d81f58108))) (.fork
      (.fork (.fork (.leaf 0x3fec9e5) (.leaf 0x57bd134447cdfa3234c7b1f84108)) (.leaf
      (words [0xb022447d61f200c3, 0x49db242890022ec8, 0x1f8c7d31e0b082bd, 0xc3690c923234c823,
      0x543ff8ff93ba0ed, 0x5c4513b4159]))) (.fork (.leaf 0x175358a55db) (.leaf
      (words [0x4723208c623087de, 0xcda535d4c7d31d0c, 0x5c116544d1129447, 0xe5cfd61746451744,
      0x89261dd86a611575, 0x79f89797d9a46259, 0x7e])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xeb83ad8eb43ac8eb0) (.leaf
      (words [0xc21ee07ae041c0c3, 0x889120cc7e11f107, 0x71c8f423c08ee23a, 0x30a0b9c2d24a702,
      0xdf43348c8531d0c7, 0x38ff63f88ecd3b28, 0x58615ed4df912244, 0xb358d962c58a5622,
      0x20cd66dd9]))) (.leaf 0x58a161e5850c7523a87be)) (.fork (.fork (.leaf 0xf2737ecd65)
      (.leaf 0x11344480c9031f8c7c31e0b601f30084)) (.leaf 0x19a261d974a5878b9829b0a6a))) (.fork
      (.fork (.fork (.leaf 0x113323fc8c3) (.leaf 0x1f9679a9e6462298735d857535d0cc75))
      (.leaf 0x16394940c742d24b352c98af428488eb224c833)) (.fork (.leaf 0x174d45bd127)
      (.leaf 0x3fe0ff43fc87c5)))) (.fork (.fork (.fork (.fork (.leaf 0x794c107)
      (.leaf 0x66919a161e17484480dfa3248c863208c7431c8b622bc87d91f300c1)) (.leaf 0x49b926c49a9268))
      (.fork (.leaf 0x19c53ce4ee9) (.leaf 0x17645d7912c3b50ed231fcb4c23dc8931f240c3))) (.fork
      (.fork (.fork (.leaf 0x10112d84b11) (.leaf
      (words [0xe11f607d61f14108, 0x8c862d84b4e20887, 0xb78ed23b40ece37e, 0xd3fe8ff03cc4f2e3,
      0x8455c6d0124020ff, 0x6241]))) (.leaf 0x19ba66e118344f4cd4324cc47)) (.fork
      (.leaf 0x20bf5d95753)
      (.leaf 0x187f5d54ffc3fc8ed63b50ed03a5cde63694c7b311cc352e78b612c74106)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d6cb57) (.leaf
      (words [0xd31f2c7a00304087, 0x88f522c483320947, 0xf98f2f3b5cc7e31e, 0x844490674000fec3,
      0x4ba52d138245fd11, 0x117305c9951753e9, 0x82fd89b5d8974e5d, 0x20cd])))
      (.leaf 0x3b90eda3b40ec635789df)) (.fork (.fork (.leaf 0x16393364c75) (.leaf
      (words [0x9320b88061f8c7e0, 0x8b4229d094724308, 0xe50b922e3cb612d1, 0xb586d618379cc8f2,
      0x9a666718705d1162, 0x8319f897955]))) (.leaf 0x174931f0c7a))) (.fork (.fork (.fork
      (.leaf 0x31f48f9) (.leaf 0x7e81f9679d1e6a61fd63c58d0ce03234c7f31c4b522d108fa23b00c1))
      (.leaf 0xdf9)) (.fork (.leaf 0x19b94165013)
      (.leaf 0x187736bcc8831c8c702d64af329807d81f587c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b640cd) (.leaf 0x66c1884620975a5d617524138dfb23d48b120607cb))
      (.leaf 0x7e78ce23380bb32e2c893)) (.fork (.fork (.leaf 0x174b3c5ced1) (.leaf 0xcd))
      (.leaf 0x112a37e8da731e8b4d1f34108))) (.fork (.fork (.fork (.leaf 0x5d24a69)
      (.leaf 0x7e25e55666562a31cca741f487ce1f307c81f080c1)) (.leaf 0x19a1587cc792d147d51f0c0c3))
      (.fork (.leaf 0x21f758fd635) (.leaf 0x18775848de63784c9031c4c29))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x45a5165) (.leaf
      (words [0xd61f307c11dec0c3, 0xa7422b88281f847, 0x218c7a31e0c2a2d3, 0xa3b44dfb3578c8d3,
      0x83310123ff8f0]))) (.leaf 0x20cc8308df72e80a74)) (.fork (.fork (.leaf 0x6224db1)
      (.leaf 0x19a9)) (.leaf 0x19aa668173f58a513135e0c923240c4630a4b621f747d71f2c0cd))) (.fork
      (.fork (.fork (.leaf 0x199924c4909) (.leaf 0x5d2161e3240c8d2bc8108))
      (.leaf 0x18475d61622588161e5870c8731eca7423e08f61f307ca)) (.fork (.leaf 0x19b145f5141)
      (.leaf 0x4488eca3b24e9736bcc7431c8c7030d09f423b07d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40047cf) (.leaf 0x19a161156123fc0d783244c853208c6e311c7e01f5c7cc030c085))
      (.leaf 0x32209041f5c0cb)) (.fork (.leaf 0x161f4114ff1) (.leaf 0x5c64ee53b38b612d3c7cd)))
      (.fork (.fork (.fork (.leaf 0x186b2e3cb57) (.leaf 0xc903210c8229d47e11f307c41f08107)) (.leaf
      (words [0x321f787dc1f0c085, 0xc2b2ecc9e4256c8, 0xb58ed43b38d64324, 0xa3fd4f383b78edd3,
      0x14044e91204028ff, 0x199bc5c6563d5795, 0x67]))) (.fork (.leaf 0x20c96255881) (.leaf
      (words [0x101f5c7cf041c0c3, 0x8a6624f08f423ac8, 0x1b8b9e2e70b8829d, 0x37c4d743244c7c3,
      0x74c5c4562245d113, 0x188161157585d39])))))))

/-- A part of `db6_9`. -/
def db6_9_103 : Bank ℕ :=
  .fork db6_9_101 db6_9_102

/-- A part of `db6_9`. -/
def db6_9_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a08262090822)
      (.leaf 0x19b8668187961156123798c8531d4b601f5c0cd)) (.leaf 0x4458fea3af8c662ce87b5)) (.fork
      (.fork (.leaf 0xd7d3144c29) (.leaf 0x67197694498ee832407dd1f340c3))
      (.leaf 0x19c4624171b58f4ff03238c712d887e21f807cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x161320147c1) (.leaf 0x5c6514044990063ff0ff23b40da535e0c933240c8331ec9f21f807cd))
      (.leaf 0x136d314cc2b)) (.fork (.leaf 0x1755413cffb)
      (.leaf 0x5d557195c44d743244c8e3224c722d88b462d10b4223ac7dd1f347c1041c0cd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5865617)
      (.leaf 0x1e70625189261c576a4138dfa379cc732e70a74256c90122b88191f64107))
      (.leaf 0x464118637e0dee3790d7327c88c6)) (.fork (.fork (.leaf 0x11793c84e9f)
      (.leaf 0x66a8de71f080cd)) (.leaf 0x17575cfc107))) (.fork (.fork (.fork (.leaf 0x3b849df)
      (.leaf 0x119044c0ffc3fc8e973240c8d31f0c7a31c89f21f340c1))
      (.leaf 0x17645d80da435d8c7f1f307ca1f200c3)) (.fork (.leaf 0x19b3540d4c7)
      (.leaf 0x61dd11f3798daf35e0c933218c7d31c8c703118c2a2d087dc1f087bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35e4d77) (.leaf 0x3218c822bc87e10304084)) (.leaf 0xf223c60f0e30cc8b0))
      (.fork (.fork (.leaf 0x831ccdf) (.leaf 0x186c5d597483240c8d31f0b601f300c1))
      (.leaf 0x1f8b620974d58a8a74201477b))) (.fork (.fork (.fork (.leaf 0x100f242c8bf)
      (.leaf 0x5c65133447cffc3ba8ee8323cc7831c4c352d307cc))
      (.leaf 0x611d760404900e4018ed43b48c7831c8b612c249e01f847be)) (.fork (.leaf 0x171144c5129)
      (.leaf 0x1877587104e41110123ff8ea137a8d6f3578c72311cc3f27cc9e81dec0c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x174904240c1) (.leaf 0x3244c8230a47d81f580c1))
      (.leaf 0x20cc8308df729d8a74)) (.fork (.leaf 0x18953ce4ed9) (.leaf 0x19a544ecf1c3c58b97)))
      (.fork (.fork (.fork (.leaf 0xecf2d4cb09) (.leaf 0x3240c8c31f0c7b31c8b601f807c204240c1))
      (.leaf 0x8331fa37e817685d7d7583388ce031e48fa1f3c0c3)) (.fork (.leaf 0x1e755db5745)
      (.leaf 0xc8331ecb602d3cb42)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c24b07)
      (.leaf
      (words [0xca1f207c21de80c1, 0x48281f847d41f307, 0x7c09e827209be22e, 0xa3590c8d3218c3f2,
      0xf2f3b78ec83a5cd6, 0x35133404900a4020, 0x62]))) (.leaf 0x7e01f587cc1f0875b)) (.fork (.fork
      (.leaf 0x136f319cc5d) (.leaf 0x5d20c903218c7329807cc1f107c2))
      (.leaf 0x19a34020ff03218a601f747ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0xa712514887) (.leaf
      (words [0xcd1f147c01de40c1, 0x8b452c747e01f4c7, 0x11cba32e78b9c2d8, 0x3248c903238c873,
      0x17845c116e35d4ce, 0xf971958e16375849, 0x669187861b17655c, 0x7e79f89])))
      (.leaf 0x46350664190ce3311c087)) (.fork (.leaf 0x19a1411d013) (.leaf 0x162b31d0c471f840c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x1e6c79a9e687999e64) (.leaf
      (words [0xe01f5c7c1041c0c1, 0x490822b882820647, 0x1f0b9c2d80b562bd, 0xe4048ee637e8c833,
      0x104]))) (.leaf 0x5420d912ce8a0e)) (.fork (.fork (.leaf 0x17113b7cecf)
      (.leaf 0x19a435d4c8923f87cc)) (.leaf 0x19aa66817485d197445d0561c37ecc8729dca6b1f240c3)))
      (.fork (.fork (.fork (.leaf 0x13d729dca09) (.leaf 0x1896621d629324cc731f807de1f707d21f2077b))
      (.leaf 0x668561f27d47d51f380c3)) (.fork (.leaf 0x1e755905619) (.leaf 0x11213b24c71)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4195063)
      (.leaf 0x5c650123f2ceda3b38ec436bcd6135787e1)) (.leaf 0x164258e0d9b2d208f0)) (.fork (.fork
      (.leaf 0x173f379cda5) (.leaf 0x19b04590d753240b60)) (.leaf 0x5cfcb6220187e31f5c0cd))) (.fork
      (.fork (.fork (.leaf 0x174924ec8f7) (.leaf 0x5878de035e0c902bc8a60)) (.leaf
      (words [0x871f847c81f107ae, 0x49c9256c8f522d48, 0x1b8c352d4cb0729f, 0xc3364cd431f0c7b3,
      0xfe23cececa3388cd, 0x8925844bd1223fd8, 0x5db94b04af92b849, 0x6705847]))) (.fork
      (.leaf 0x18954635133)
      (.leaf 0x44f10104000ffe3b90ed63b48c8731f0c7831c4b442c1caf51f807dd1f300c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3b3c7cf) (.leaf 0x7e259a466696133234c7c31e8b6624007e21f3c0c3))
      (.leaf 0xc8e3210c7a31c0c2a)) (.fork (.leaf 0x15e54014ff3)
      (.leaf 0x79559b058ad62431d0c7129b0a611f347c41efc0cb))) (.fork (.fork (.fork
      (.leaf 0x173f2e3cb4f)
      (.leaf 0x5d2161c57b4de63240c8d3218c7a2d5ca741f847d61f487cc1f247c21dec107))
      (.leaf 0x3b4cc7d30cc8ae041c0c3)) (.fork (.leaf 0x1f936235875)
      (.leaf 0x7e797655d1d1683784ce02e30a60224c8071f3c751))))))

/-- A part of `db6_9`. -/
def db6_9_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b)
      (.leaf 0x323cc883208c7d31d4b562bd48280304087)) (.leaf 0x117e4148f262e88819)) (.fork (.fork
      (.leaf 0x10053224c3d) (.leaf
      (words [0xb22407e31f08750, 0xb882d84a74251c9, 0xb78ed837dcc92324, 0x73c60f163c50eeb3,
      0x9ac667187d5884f3, 0x9fa07e699c666c1, 0x83]))) (.leaf 0x187861dd86d3224b5624000cd))) (.fork
      (.fork (.fork (.leaf 0x1883206c7d5) (.leaf 0x5848c91320cc7c29807e01f587c2030c085))
      (.leaf 0x66dd88d20a08261f747ca1f0077a)) (.fork (.leaf 0x18774125005)
      (.leaf 0x2d8cb522d30b1d2c4c7d70418084)))) (.fork (.fork (.fork (.fork (.leaf 0x61bd86b)
      (.leaf 0x584cc72)) (.leaf 0x4f992ba3378959)) (.fork (.fork (.leaf 0x161b3c3cec5)
      (.leaf 0x8eb)) (.leaf
      (words [0x2b29a87e11f58108, 0x90083ff8d6e3218c, 0x8795e344f5132404, 0x55d3574a5cfd7115,
      0x61f975])))) (.fork (.fork (.fork (.leaf 0x10612a149e5) (.leaf
      (words [0xcb37c4d643234c7b, 0x10044000ffa3fc0f, 0x1010164051012402, 0x35d3d719588513b4,
      0x19a]))) (.leaf 0xc7a31e07cd)) (.fork (.leaf 0x187f58ad5e3) (.leaf
      (words [0x6229a893220187c3, 0x8c8e3210c7a2d90b, 0xfd4ec53798de235a, 0x447d04840e10113,
      0x87a5d3962a585917, 0x19a96699])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c74f19)
      (.leaf 0x611d0123ff8d643234c8731d0c721f847cc1f140c3)) (.leaf 0x66b99a46668c9324287de)) (.fork
      (.fork (.leaf 0x104d37d4d69) (.leaf 0x175858a55d944a0ffe3fccf262e888191f3c0c3))
      (.leaf 0x188261e186e3220c8624007d4))) (.fork (.fork (.fork (.leaf 0x498c905)
      (.leaf 0xc902bc87c2)) (.leaf 0x3afceb53194c35)) (.fork (.leaf 0x176f4645127)
      (.leaf 0x100e3fe8ff03b38ec4321cc3f30cc9f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa5d201475b) (.leaf
      (words [0xd51f287c51de80c1, 0x48f623b089120147, 0xd80b582d14a6024c, 0xa79916193230b8b2,
      0x1e6]))) (.leaf 0x611cdb1)) (.fork (.leaf 0x11274004fcd)
      (.leaf 0x58ad61931fcc711f847cc1f14107))) (.fork (.fork (.fork (.leaf 0x11712e54b1d)
      (.leaf 0x1e5566f175f5d2d6293cc4ed43b20c7c31ecc732d308191f847c41f080c3))
      (.leaf 0x671963d3fc0d7826f095b20c882d1f887e01f707c3)) (.fork (.leaf 0x19a761d5845)
      (.leaf 0x5d5d74e5d1162931f0c782d48b4e23d87d81f487ce1f307c41de00c1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e8cba1) (.leaf 0x357cc863208af220a07ca0304084))
      (.leaf 0x14c452e94b05298a0d)) (.fork (.fork (.leaf 0x176b337cc7b) (.leaf
      (words [0xe21f807d41f1477a, 0x4b602d4c90023f87, 0xc656295870c8831f, 0x85d4d74c5d0d73e5,
      0x7e259a4666587]))) (.leaf
      (words [0x622d0c7df1f3c0cd, 0x4c8e320cc7831c4b, 0xfd8ff03c40f0a3b1, 0x458611244488ff83,
      0x66e599b5db976])))) (.fork (.fork (.fork (.leaf 0xec523b48b5)
      (.leaf 0x8319f8979d59b1668cded3784b922e28b662998a5e24e8932243880f201c7e3))
      (.leaf 0x5420d9135d8d6c2ce8a0e)) (.fork (.leaf 0x138f44e510f) (.leaf 0x448912035d09f3))))
      (.fork (.fork (.fork (.fork (.leaf 0x412c085) (.leaf
      (words [0x71f3c7cc1d440c1, 0xb8c29808f6224c8, 0x5a0de13380c7c31e, 0x85d5174e5d1d7444,
      0xf9e66e59a35d8975, 0x1]))) (.leaf 0x587cd9b29ac7bf)) (.fork (.leaf 0x17633cbced7)
      (.leaf 0x162b5864c7431c48f01f10107))) (.fork (.fork (.fork (.leaf 0x6674a63)
      (.leaf 0x5d915e544e8edd3b10c923240c8632087dd1f5c0c1)) (.leaf
      (words [0xee1f747cd1f080c3, 0xc7227d09de23d08, 0xb60ecd3798d6531d, 0x35c4562c3c38ee43,
      0x19a161cd74]))) (.fork (.leaf 0x187f5d55711) (.leaf
      (words [0x1b1f5c7c21ef80c1, 0xcc712e8cb8e24208, 0x5a91244488ff231f, 0xf586d618585916f4,
      0xf8958b1622588161, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x49bd26d)
      (.leaf 0x3578c8d3218c822bd4a7420a47e11f507cc030c087)) (.leaf 0xd723118b1a27b88c2)) (.fork
      (.fork (.leaf 0xfd73aace97)
      (.leaf 0x199958491274420e9535c8d6a35a0c86311c9e822f08301f08107030c087))
      (.leaf 0x173f5c455e33fe8c903238c7130a4b621f807dd1f5c7c5))) (.fork (.fork (.fork
      (.leaf 0xb0927749bf) (.leaf
      (words [0xe11f487c204200c1, 0xc7c31ccb5829d07, 0x19004379cc8d321, 0xd58a561d57b500a4,
      0x9a361e586d5d5974, 0x1]))) (.leaf 0x18475d810093c84c352c209f5276c7e11f307c2)) (.fork
      (.leaf 0x20cd464d17d)
      (.leaf 0x61dd04040e100e4018ffa3fc8e973798daf3218c7c31c8c4629807cf1f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x449c7cb) (.leaf 0xc863208c7c2bc87c2)) (.leaf 0x101340290003fd89e5))
      (.fork (.leaf 0x163f418cff5) (.leaf
      (words [0xd61f507d21f140cb, 0x8c712c6890f20cc7, 0x48fcb36c0d64320, 0x944ed05440590144,
      0x62418475d8563])))) (.fork (.fork (.fork (.leaf 0x6624b67) (.leaf
      (words [0x471f307ca1f200c3, 0xc7a31e0b4e2c1c9, 0xb60ed33b34d6431f, 0xe3c70f163c38edc3,
      0x86b5d09638576d04, 0x66f1]))) (.leaf 0x671518c4629141)) (.fork (.leaf 0x1f9766e59a1)
      (.leaf 0x66ad8813fc0de636bc7d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_106 : Bank ℕ :=
  .fork db6_9_104 db6_9_105

/-- A part of `db6_9`. -/
def db6_9_107 : Bank ℕ :=
  .fork db6_9_103 db6_9_106

/-- A part of `db6_9`. -/
def db6_9_108 : Bank ℕ :=
  .fork db6_9_100 db6_9_107

/-- A part of `db6_9`. -/
def db6_9_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e8c7a1)
      (.leaf 0x668187458a961c5848de63590c7430a48191f5c0cd)) (.leaf 0x20cd671d9b1)) (.fork (.fork
      (.leaf 0x6b24b8d) (.leaf
      (words [0xf41f547c51f080c3, 0x8b4c2d20a6a23e88, 0x7a8c8d31fcc712d4, 0x866dd86b5d4574a3,
      0x7e59f947e419b]))) (.leaf 0x4484ff13b247c3))) (.fork (.fork (.fork (.leaf 0x462c833) (.leaf
      (words [0xd41f307ca1f0c085, 0x89081f807dd1f587, 0x1c4b602d64b4329a, 0x735e0c8c3224c7c3,
      0x63b68df136bcda, 0x31719579513344c1, 0x666d86c61157565d, 0x19ab]))) (.leaf 0x9f227a09de))
      (.fork (.leaf 0x171b403cffd) (.leaf 0x184758acc7431c4107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13d64f513d24f413ce)
      (.leaf 0x1876587904e3c58ed137e8c8731f0c7b31b8c332d0cb0724ec8ff1f840c3))
      (.leaf 0x37a8b92299893a2038109)) (.fork (.fork (.leaf 0x100f3b9ce95)
      (.leaf 0x1625586d0523fe48be)) (.leaf 0x189a625176e5908c931f5c0c1))) (.fork (.fork (.fork
      (.leaf 0xc5d28149c9) (.leaf 0x45d116a450113644b1122413904c35e4c462c689f2))
      (.leaf 0x44a0ffc31f47cc1f200c1)) (.fork (.leaf 0x18974aed261)
      (.leaf 0x111e3fc8c6e2d087c2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc79)
      (.leaf 0x113b37e8d5e1de8108)) (.leaf 0x19a061d17485870a6b)) (.fork (.fork
      (.leaf 0x188d3354c85) (.leaf
      (words [0xe21f807d51f287c0, 0xb4429d0a6023d87, 0x7dcda7321cc7e31f, 0x958795e5576cdfa3,
      0x88161f986c5d5971, 0x7955]))) (.leaf 0x66e99a6667139849b10143ba0b67))) (.fork (.fork (.fork
      (.leaf 0xfcd23148bb) (.leaf 0x669174a58a962057bcdfb324cc7c23d07d31f0c0c1))
      (.leaf 0x7e79f9437b4d7635b0b9429a093c)) (.fork (.leaf 0x15e544d5121)
      (.leaf 0x44c90063b68c822d587d6)))) (.fork (.fork (.fork (.fork (.leaf 0x49740cd)
      (.leaf 0x620575b5c3d1783b6cc842e78b9c2d6081b1f340c1)) (.leaf 0x20c37e48cd22538829)) (.fork
      (.leaf 0x18733c2cedf) (.leaf 0x90f23ec8f1))) (.fork (.fork (.fork (.leaf 0xc352c24af5)
      (.leaf 0x186d3c48de73590b8e1f5c0c1)) (.leaf 0x19a366647dd)) (.fork (.leaf 0x19ab5d65719)
      (.leaf 0x15e53b28db135e4c8331ecc7231b89de1f5c7c1)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27d09f227c09ee) (.leaf 0x189a464118c44dd0073cd0bb020c80c1))
      (.leaf 0xb3a2cc0b262bd0893)) (.fork (.fork (.leaf 0x11153194c47) (.leaf
      (words [0xd41f107c21f04107, 0xa6a2988a5e1f587, 0x218c8531e4b882d8, 0x33c50edc3798c903,
      0x99e667187061bd61, 0x1]))) (.leaf 0x626989636c4b5c2d608ff))) (.fork (.fork (.fork
      (.leaf 0x19ad20647dd) (.leaf 0x5c3cedd35d0c2a1f340c1)) (.leaf 0x112a4004ed231fcb4e)) (.fork
      (.leaf 0x187f413d00b) (.leaf 0x5c64c871f807cc0418084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x624588b) (.leaf
      (words [0xd71f081070304084, 0xb602c20a7427787, 0x57cc8331f0c7330d, 0xc61b100e3b9cdfa3,
      0x669999]))) (.leaf 0x18825d5962a37d8a73)) (.fork (.fork (.leaf 0x16213c64ec9)
      (.leaf 0x8fe1f300cd)) (.leaf 0x187861b973f5c6cf2e3b9ced73230c892d707e1))) (.fork (.fork
      (.fork (.leaf 0x45049f5) (.leaf 0x113b3f2cd6432307e1)) (.leaf 0x1711321cc7b23d07c8041c0cd))
      (.fork (.leaf 0x19a1588d5ef) (.leaf
      (words [0xf622c08181f487c3, 0xc3327789dc24c88, 0x788dae3580c8631f, 0x13c98edb3b24de63,
      0x87858815e545c0ff, 0x6201])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10024000ffe3ff0ffa) (.leaf
      (words [0xd41f10779030c087, 0x89c724308281f807, 0xe7cb9c2d5cb4c2bc, 0x63208c7931d0c732,
      0xdf43590d603238c8, 0xd984558a4f2f37dc, 0x79559bc669999c61]))) (.leaf 0x83220a077b)) (.fork
      (.fork (.leaf 0x1167378cd75)
      (.leaf 0x19b066717114641176449911f3240c8d2d609f524008fe1f8c7e01f487ca))
      (.leaf 0x173f31d4b592d148ae1f5c7bf0334084))) (.fork (.fork (.fork (.leaf 0x52ac8fb)
      (.leaf 0x199c666986e5c456295868de73240c8d3224b582bc87d9)) (.leaf 0x4dbcd89)) (.fork
      (.leaf 0x186d4595133) (.leaf 0x44ec9f2)))) (.fork (.fork (.fork (.fork (.leaf 0x31d47c3)
      (.leaf
      (words [0xd71f307c4030c085, 0xc7e21f807de1f607, 0x1e8c472d8c90523d, 0x35e0c903214c7c3,
      0x18454500ff]))) (.leaf 0x29cc947206c751)) (.fork (.leaf 0x1183415cfcb)
      (.leaf 0x112a449cdfa369cc913230c8231b8b1b1f34108))) (.fork (.fork (.fork
      (.leaf 0x15db2d3cb45) (.leaf
      (words [0xca1f107c21de00cb, 0x9de20647e11f307, 0xe28b882d58b0729b, 0x43234c853208b942,
      0x6173ff8f18379cd6, 0x8d99b611d6295875, 0x1e5566b19aa66])))
      (.leaf 0x671963d4480ff1256c83220b47e21f807c3)) (.fork (.leaf 0x1e5561f586b)
      (.leaf 0x188061f962b36b8c892e80b9c2d88b5a2d58b4e1f507d2))))))

/-- A part of `db6_9`. -/
def db6_9_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb)
      (.leaf 0x44c0c853124b572bd47d7)) (.leaf 0x4498ffa3b387cd)) (.fork (.fork (.leaf 0xecf31f4c33)
      (.leaf
      (words [0xd61f507c41f080c3, 0x4b5729a0a601f807, 0x218c8431e8c732d8, 0x958a96293c58df03,
      0x668187]))) (.leaf 0x626988c32248fe1f640cd))) (.fork (.fork (.fork (.leaf 0x173f20147cb)
      (.leaf
      (words [0xe01f347c11d4c0c1, 0x8a6024c889020187, 0x244c7b31c8b462bc, 0x95860de035e4d6e3,
      0x19985d0d71]))) (.leaf 0x14a44de124c31c08eb)) (.fork (.leaf 0x17694194ffb)
      (.leaf 0x58acfcb31d0c472bcc7cd)))) (.fork (.fork (.fork (.fork (.leaf 0x590d63f) (.leaf
      (words [0x51f887d61f500cb, 0x90b240890020888, 0xd8cb0729809de251, 0xc3b10df436c0c332,
      0x4e3c58ee53b4cec, 0x4174e5d217195875, 0x621188361e57615d, 0xaa66a19a66681896,
      0x83320c67e499]))) (.leaf 0x1f9c7e48df837c4de435d8d6c3588b92299893a)) (.fork (.fork
      (.leaf 0x13913b84eb9) (.leaf 0x379c7cc1f107c2)) (.leaf 0x19a8668d86e5cfd62829a8107))) (.fork
      (.fork (.fork (.leaf 0xfcd27c49e7)
      (.leaf 0x5d515ef578d11f4020ee43234c8431f0c7b31cc7e11f3c7c2041c0c1))
      (.leaf 0x6240db035d8c84320890424007d91f500cb)) (.fork (.leaf 0x174b58755db)
      (.leaf 0x44d112a31188c51f0c085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37dcdf5)
      (.leaf 0x5c64ee73b74ed3)) (.leaf 0x58b16225860c6f23b87c2)) (.fork (.fork (.leaf 0xf0b3784d65)
      (.leaf 0x5d20c9031f8c7c1f300c1))
      (.leaf 0x19c766a973f3b74ecb3590c8931c4b07298490023dc8ee1f0877b041c0cd))) (.fork (.fork (.fork
      (.leaf 0x112923d48c3) (.leaf 0x66a91333224c8631b8af21f847c2))
      (.leaf 0x5d8505841590543ff8ff93ba0ee43b28d7835d8d6c31e8b4e2c209db1f2c0cb)) (.fork
      (.leaf 0x17414595129) (.leaf 0x187344c103f40210063b60a6327a09e41f507d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6694109)
      (.leaf 0x19a461e174b5d2162a37e8c913224c863208c722bd4a601f647cd1f080c1))
      (.leaf 0x44191044409100)) (.fork (.leaf 0x19ab3c84ee7) (.leaf 0x1719403ced431f0b5027807c9)))
      (.fork (.fork (.fork (.leaf 0xffb2d44b13)
      (.leaf 0x5d557495c6513644c11264488ffd3c60ed2379cd643234b942d387e1))
      (.leaf 0x671563d4504ff0256c83220b47c3)) (.fork (.leaf 0x1fa15dbd749)
      (.leaf 0x44a11263ff0ed03a5cda531ec7cd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d3cb4d) (.leaf 0x1890623188a44d10083cbcee83b50eca36c4d603210c342c20901))
      (.leaf 0x3b90eda3b40ec635789db)) (.fork (.fork (.leaf 0x5894c73)
      (.leaf 0x3220c8431f8c7330a8b5823d07e31f200c3)) (.leaf
      (words [0xdd1f647cb1d4c0cd, 0x8fe23d889120647, 0x20cba02d38af329d, 0xd5d250083c64df73,
      0x1887621186])))) (.fork (.fork (.fork (.leaf 0xb9f251c893)
      (.leaf 0x669199a61d186f5cf8d783240c8d321cb632d38b4c298c9081f807c30304085))
      (.leaf 0x188d5d8d638)) (.fork (.leaf 0x19b3414d017)
      (.leaf 0x11353b80ede3798c492d6490504180cb)))) (.fork (.fork (.fork (.fork (.leaf 0x87da1f4)
      (.leaf
      (words [0xe01f5c7c21f000c1, 0xcb0829d0a6023b47, 0x1f4c342d80b592d0, 0xa3580c8c3220c863,
      0xf163c48ee83b98df, 0x25743587904e4048, 0x17555d]))) (.leaf 0x87dc9bd2244889)) (.fork (.fork
      (.leaf 0x174b3c64ecf) (.leaf 0x7d5)) (.leaf 0xdf629d40c1))) (.fork (.fork (.fork
      (.leaf 0x58bca75) (.leaf 0x66a9999620161d585d5ef3590c8c31ecc732d587e01f3c7c21de81070304084))
      (.leaf 0x3b24c7130ccb45)) (.fork (.leaf 0x1fa3590d625)
      (.leaf 0x61dd6123798de13240c7130a4109))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44e5135) (.leaf 0x83320c24138dfa31cca7422b8107)) (.leaf 0x7e71f9237acb92299893a))
      (.fork (.fork (.leaf 0x187537acdb1) (.leaf 0xc93))
      (.leaf 0x19aa668188d5d9573f58a561c3cb8eda3578c902d907e21f747d71f2c0cd))) (.fork (.fork (.fork
      (.leaf 0x188125148ff) (.leaf 0x188061a97115848c903238c8d3224c7d2d60b4324008fe1f807de1f480c3))
      (.leaf
      (words [0xd41f4c7c41f080cb, 0x8f523b48b11f607, 0x1c0c492d70b582d1, 0x43b80db03248c743,
      0x61745f912f4030ff, 0x17425875]))) (.fork (.leaf 0x19ad45f513b) (.leaf
      (words [0xf71f807dd04180c3, 0x4c472d90b6027c88, 0xa5cde63240c8c31e, 0x23ba0ed43b30eca3,
      0x5ed450113c4018ff, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x3fc47c5)
      (.leaf 0x186a58495ef3244c8531f07e01f587cd030c085)) (.leaf 0x7dc1f487c81ef8778)) (.fork
      (.leaf 0x161340ecff3) (.leaf 0x171140490043ff8ff03f2cc8e321cc8231c4b622d607dd1f340cb)))
      (.fork (.fork (.fork (.leaf 0x17692ec4b4d)
      (.leaf 0x62090624138f16357cc8731c0c6e29d09de1f4c0c3))
      (.leaf 0x671963d3b48ece3b14ce331e0c2b1f30087)) (.fork (.leaf 0x20c3622d87f)
      (.leaf 0x58491313798ce03244c7c201c7d71f3c751))))))

/-- A part of `db6_9`. -/
def db6_9_111 : Bank ℕ :=
  .fork db6_9_109 db6_9_110

/-- A part of `db6_9`. -/
def db6_9_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f847df) (.leaf
      (words [0xd41f307c21f000cd, 0x8ec20187e01f787, 0x788c903230c7d2d8, 0x55d4974858495ef3,
      0x66e199961e184]))) (.leaf 0x11063f68eae2ca87a1)) (.fork (.fork (.leaf 0x21f52ec4ba7)
      (.leaf 0x1e5561d974a58a56215878df73798c8c31ccb6029a87c41f0877b))
      (.leaf 0xc8c2d8090e243090823dc7c9))) (.fork (.fork (.fork (.leaf 0x151720cc7bb)
      (.leaf 0x45010063ff0ff235bcc902d909f21f887e0)) (.leaf 0x4db4d7f316cc2b)) (.fork
      (.leaf 0x1749411cfff) (.leaf 0x58acc741f30107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5435507) (.leaf 0x4138ee83b78ed437e8de73594d6031ccc342c208181f04107))
      (.leaf 0x3ce0f2e3c90dee3790d5f27788b2)) (.fork (.fork (.leaf 0x113b3b9ce9f)
      (.leaf 0x44d11263ff0ff23b40e9735d0c7b31b890123ac7cd)) (.leaf 0x830df9279a0cd22e54891)))
      (.fork (.fork (.fork (.leaf 0x3b3c9dd) (.leaf
      (words [0xdc243c8b0224c108, 0x8c7b2d58b1a27789, 0xb68dfa3580c8d320, 0x840190043f2cf1c3,
      0x4e4059014404900, 0x95877585d1304499, 0x66]))) (.leaf 0x587511e3fc8c7031b87c2)) (.fork
      (.leaf 0x176554354b3) (.leaf 0x18775d250063fc8e973798daf3234c852d4c7d7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35acd69)
      (.leaf 0x621173e58495e537e8c8d3220c8631cc90a24087de1f580c1)) (.leaf 0xb9e2e50b8a2bcc892))
      (.fork (.fork (.leaf 0x79d4ce3) (.leaf 0x199a620586c3240c8d321cc7c2d38b4d1f787d31f300c1))
      (.leaf
      (words [0x6223d87e31f0c0cd, 0x8c862e20b4e2d0ca, 0xc6d5ed3fc0ee6379, 0xc666186e61b573f5,
      0x199])))) (.fork (.fork (.fork (.leaf 0x100524048bf) (.leaf 0xffd3240c7e31f0af2))
      (.leaf 0x163c5794c9031f08fe23ac7d51f107c2)) (.fork (.leaf 0x163f462d11f)
      (.leaf 0x10043fc0da735a49e9)))) (.fork (.fork (.fork (.fork (.leaf 0x1627)
      (.leaf 0x66ad7555c6561b3fd8eca3b10df135e0c91311cb4d23248901f807cd0304085))
      (.leaf 0x621188261e987861c186e320c7d9)) (.fork (.leaf 0x187f3c8cee1)
      (.leaf 0x162b5864c9331f8c7d31c47cc1f14107))) (.fork (.fork (.fork (.leaf 0xec52d14b07) (.leaf
      (words [0xe21f807d71f3c0c1, 0xc8c3218c7a31cc7, 0xb98edd3b10de1324, 0xa666571b57950123,
      0x1f89669199]))) (.leaf 0x17603788de136bccd23224c712d70a6024c890b241089120c882c2018753))
      (.fork (.leaf 0x1e6b5d8d747) (.leaf 0x61dd6123798c82041c084)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29d4a73) (.leaf 0x62351333fc8f2f3b78c8627747e11f3c7c2))
      (.leaf 0x15084f712b03350951)) (.fork (.fork (.leaf 0x12393174c53) (.leaf
      (words [0xf420147cc1f280c3, 0x4b0729b0a6025108, 0x788de031f0b922d3, 0xc4138f1637e8df43,
      0xf8979559985d3974, 0x1]))) (.leaf
      (words [0xd21f307ca0334085, 0x4b0722e88b01f507, 0xd4b5a2d60b4c2c7, 0xa3224c78311cc3e3,
      0xff63c88edd3a7cd6, 0xc1048405100a401c, 0x61f58785c3d13644])))) (.fork (.fork (.fork
      (.leaf 0x9dd22c4889) (.leaf 0x66919993234b582d38b4324c48fe23d07de)) (.leaf 0x163d3cd0ec5))
      (.fork (.leaf 0x19a3411d00f) (.leaf 0x5d2562b31d0c4730cc7e1030c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x66ed9b9) (.leaf
      (words [0xdd1f5c7c21de4087, 0xcb6227788191f787, 0x238c8331f0c732e7, 0xb4038eca36c4d643,
      0x8705d2962958495d, 0x199c61e5]))) (.leaf 0x1f9e79c8ce3256882e)) (.fork (.fork
      (.leaf 0x163f3cecec5) (.leaf 0x1e5f62198845d5574137e8d743220b9e241090004200cb))
      (.leaf 0x62298755da95e537ecde736bcda73380c8d31fcc712d60b522d1090023e88ec))) (.fork (.fork
      (.fork (.leaf 0x12bb2a1c9fb) (.leaf 0x1e55668d6133788c8c2e28b601f707d21f20778))
      (.leaf 0x66dd9a1587cc7127d47d51f380c3)) (.fork (.leaf 0x1e6d58e561b)
      (.leaf 0x19a061d161c5848ffc31e0a7423107cc04240c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1052414104e413104a)
      (.leaf 0x3cbcdf43590d603238c873208c7931d0c722d30af5271c8281f80779030c084))
      (.leaf 0x15105418d912ce0a0c)) (.fork (.fork (.leaf 0x161f37acd9b) (.leaf 0x66c0de73240b60))
      (.leaf 0x5cfd1314048b62201c7e31f5c0cd))) (.fork (.fork (.fork (.leaf 0x171b242c8f7)
      (.leaf 0x19995d0d7193230c7d2e247e21f807d41f0077a)) (.leaf 0x49a125e4964d7c27f09f8)) (.fork
      (.leaf 0x188d460d131) (.leaf 0x19a661e962237a8de13248c7431c8b9220447d704240c3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3b147bf)
      (.leaf 0x61bcdfa37dcc903214c8231f0c7a31ccc472bc87d81f080c3)) (.leaf 0x20c8828)) (.fork
      (.leaf 0x15db3fecff7)
      (.leaf 0x1e5566c19a66671875448101137acc87312490c23d88ec1f807dc1de40cb))) (.fork (.fork (.fork
      (.leaf 0x171b2d8cb4f) (.leaf 0x19aa3798c8d3218c8231f0c7b31cca741f847d61f307c41f080c3))
      (.leaf 0xf3835c8d643380c462eccb1a27a89e0256c82d)) (.fork (.leaf 0x1f896215875)
      (.leaf 0x31f8c7c31e8c7231c0c6e2d80b562d388f51f5c0c1))))))

/-- A part of `db6_9`. -/
def db6_9_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2434909) (.leaf
      (words [0xf423248290304087, 0xb622d60b562c6c9, 0x220c863208c7c30d, 0x43a5cd783240c8f3,
      0x142450113844d8ec, 0x1]))) (.leaf 0x116e4108f162e4880f)) (.fork (.fork (.leaf 0xffb31ecc3d)
      (.leaf
      (words [0xc41f0877b041c0c3, 0xa6a24248f61f287, 0x210c7931ccb6029d, 0xc61bd61c3798c8c3,
      0x667999]))) (.leaf 0x163d4020ff03240c8631f47c30334084))) (.fork (.fork (.fork
      (.leaf 0x1877203c7d3) (.leaf 0x19a061f987461a95ef44a0c8c3220c7c31ccb4e29d07d71f307c20304085))
      (.leaf 0x111323188c4)) (.fork (.leaf 0x186b40e5009)
      (.leaf 0x5c6d62b3f2cea131d0c3c30d4b072bcc7cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x176e5db176a5da1766) (.leaf
      (words [0x3327789da24c8806, 0x8edc3b68ed83788c, 0x138f313c84f183c4, 0x27e41e5f62458754,
      0x7e51f9]))) (.leaf 0x10623cd8cde2ec8833)) (.fork (.fork (.leaf 0x15e53b64ecb) (.leaf 0x7c5))
      (.leaf 0x173f5c651294478c8d31c07e11f14086))) (.fork (.fork (.fork (.leaf 0x104729b49e9)
      (.leaf
      (words [0xd61f507cf04200c1, 0xa6a23c08ee1f847, 0x218c7c31d0b8a29d, 0xa3fc0dfa3798c8d3,
      0x4e40d90124020ff, 0x8999958a5621584d, 0x1e5d66]))) (.leaf 0x4024c7d30d49db1f847d5)) (.fork
      (.leaf 0x187558755e5) (.leaf
      (words [0xdc1f607d61f307c3, 0xc7a277893220447, 0x5a8d603578c93321, 0xc3b24de63788db13,
      0x170447d0384048f1, 0x1e5561fd74d5c3d])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ba4ee7) (.leaf 0x3b78d6f357cc8231f0b4e2bc88281f847ca041c084))
      (.leaf 0x66b19a26660c8d24207dc)) (.fork (.fork (.leaf 0x100f36ecd6d)
      (.leaf 0x18455d6d12835c8c9031f8c7c3118c3d30d4b4c2c689e81f3c7cc1dec084))
      (.leaf 0x1012403900a40210003ff8d683590c8d30d4b0722e07e1))) (.fork (.fork (.fork
      (.leaf 0x493c8ef) (.leaf 0x19a05d0113331d0c72311cb442bc8a6024207d71f000c3)) (.leaf
      (words [0xe11f507c91ee87b8, 0x48ed230c88720a07, 0x2b94a93fb0ec02d2, 0x52e94b852d94b05,
      0x516543950c54214c, 0x21f75da5]))) (.fork (.leaf 0x175f460d129)
      (.leaf 0x18775848fff3798daf31f0c471f287c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9452064751) (.leaf 0x19a43218c8231f0c732bc87d81f080c1)) (.leaf 0x403cd6d)) (.fork
      (.leaf 0x111f3fc4fcd) (.leaf 0x6204df71f707c81ef877b))) (.fork (.fork (.fork
      (.leaf 0x11352d64b1d) (.leaf 0x66817493590c8329d07e01f080c1))
      (.leaf 0x671963d4644ff035d4b1127a09bc256c8321f887df1f707c3)) (.fork (.leaf 0x199961ad847)
      (.leaf 0x669187757b4dec3784db13248c90321cc7231c0a6a1f707ce1f307c5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e64b95) (.leaf
      (words [0x791d747510304087, 0x7d81ee07ae1e807, 0x7209bd22c489320a, 0xb2d24af52a1c9e62,
      0xce23378c893218c2, 0xbcecd3a5cd643580, 0x40290073f88fdc3c, 0x8e4e2137b4615067,
      0x671d89a62353]))) (.leaf 0x49a125e495124a35f09ff)) (.fork (.fork (.leaf 0x5d6cc7d)
      (.leaf 0x66817403a5cd743230c8631f4c282d807d71f140c3)) (.leaf
      (words [0xae1f807dc1f280cd, 0x8c712d0ca7429808, 0x238c86320cc7431c, 0x63fc0f0a3b14df63,
      0x9aa44911223fe0ff, 0x1])))) (.fork (.fork (.fork (.leaf 0x3ac48b5)
      (.leaf 0x31fcc7a2d48b4e1f3c0c1)) (.leaf 0x19a661e974e5888a67)) (.fork (.leaf 0x125b44bd107)
      (.leaf 0x187758491213798daf35d0c492d64084)))) (.fork (.fork (.fork (.fork (.leaf 0x403c085)
      (.leaf
      (words [0xe21f607cb1f080c1, 0x4a6b27cc947206c7, 0x248c902e38b6329c, 0x845bd16a3fc8df63,
      0x7e2561c586d61]))) (.leaf 0x173e5848db029849001f500cb)) (.fork (.fork (.leaf 0x17533c9ced3)
      (.leaf 0x0)) (.leaf 0x7e61f947e48cd9))) (.fork (.fork (.fork (.leaf 0x61fca71) (.leaf
      (words [0xdc1f5c7cf041c0c1, 0xb8c2d64b4920447, 0x24cc8631f0c7a31e, 0x961b174d5d096293,
      0x66a19a6668199]))) (.leaf 0x668561f1f540c3)) (.fork (.leaf 0x187b5d25711)
      (.leaf 0x61dd6123798c9031c47cd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4965257)
      (.leaf 0x3b9ced43b48dfa3594d60323cc7831ccb4c2bd48291f847cc030c087)) (.leaf 0x30a0778)) (.fork
      (.fork (.leaf 0x7e6cdf1) (.leaf 0x3fe8c492c747cd1f200c3)) (.leaf 0x671d76858f0cde324cc83)))
      (.fork (.fork (.fork (.leaf 0x20bf253c945) (.leaf 0xaf5))
      (.leaf 0x18475d8161d4024f2130d4b08276c7e11f307c2)) (.fork (.leaf 0x1e694615167)
      (.leaf 0x464114344ccff03798daf3380c8330fc7e01f5c7cf1f30106)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4194833) (.leaf 0x5d3174b5d096215764c7c31e8c781f887d81f307c41f080c3))
      (.leaf 0x164258f0d9c31d48291f007be)) (.fork (.leaf 0x16354164ff5)
      (.leaf 0x18875da57555c3cdfb324c7cc1f080cd))) (.fork (.fork (.fork (.leaf 0x18872e8cb5d)
      (.leaf 0x83199c766b19aa5db57585d5975258f56295764c7431c8a6b23b87c2))
      (.leaf 0x671963d40290083b709eb256490120c882d1f0c0cd)) (.fork (.leaf 0x1f8b66b59a1)
      (.leaf 0x1e64620574e5d316123798c7c31c8a60201c7d71f3c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_114 : Bank ℕ :=
  .fork db6_9_112 db6_9_113

/-- A part of `db6_9`. -/
def db6_9_115 : Bank ℕ :=
  .fork db6_9_111 db6_9_114

/-- A part of `db6_9`. -/
def db6_9_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f347c9) (.leaf
      (words [0xca1f107c21de00c1, 0x88181f807d71f307, 0xd80b4c2d0890023d, 0x631f0c7831d0b942,
      0xee53b74eda37d0de, 0x6d61d44d10123f2c, 0x62597585d5174a5c, 0x1f8979559a3])))
      (.leaf 0x8c422e88b02248753)) (.fork (.fork (.leaf 0x74bcba3) (.leaf 0x174832407e11f587c2))
      (.leaf 0xc8c2d808f51f887e01f707cb))) (.fork (.fork (.fork (.leaf 0x136d1ed47ab)
      (.leaf 0xdb03224c8432088ff1f647d41f480cb)) (.leaf 0x4ef0d6e3590c671ed8106)) (.fork
      (.leaf 0x174340ecfff) (.leaf 0x113444c112a35d0b572d147d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52cd4af) (.leaf 0x104e3ff8ed137ecc8731c0c332c1c90a1f887d5041c0c3))
      (.leaf 0x37e0de420b8824204077b1d70752)) (.fork (.fork (.leaf 0x11273b4ce9f)
      (.leaf 0x100435d4c8631d0c7223f87cd1f080cd)) (.leaf 0x61b573f37e8df63230c8927787e11f58107)))
      (.fork (.fork (.fork (.leaf 0x37bca6d)
      (.leaf 0x666174d58a4de23780c903234c8831f0c731f587c2041c0c1)) (.leaf 0x57bceea3ba0ec93234c71))
      (.fork (.leaf 0x18734f0538f) (.leaf 0x18775d250053b90de636bcb94))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x324cc8f) (.leaf 0x188d3cb8d7920a08221f5c0c1))
      (.leaf 0x19b6622975e58c8a7d)) (.fork (.fork (.leaf 0x66acc8d) (.leaf 0x5c3cc901f107c2))
      (.leaf
      (words [0xe31f387cb1d4c0c1, 0x88ec23a8891203c7, 0x9c094424208fe23d, 0xc2d80b4e2d10a742,
      0xc893208c742e80b9, 0xa50123b98df737d0, 0x669999c666173f58, 0xc679559b366c19ac, 0x20]))))
      (.fork (.fork (.fork (.leaf 0xff723bc8bf) (.leaf 0x113d4018ff235c8c8d27b88c21f340c3))
      (.leaf 0xc332c1c9db)) (.fork (.leaf 0x16134595123)
      (.leaf 0x669199a45010143ba0c903230b632d807de)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f9c0a5) (.leaf 0x4480ffc3a5cc7a1f340c1)) (.leaf 0xa7629d09472224753)) (.fork
      (.leaf 0x187b3c6cedf) (.leaf 0x176a5d5570f5864dfb324cc7d31c4b4e2d308ec1f887d71f140c1)))
      (.fork (.fork (.fork (.leaf 0xcd32e9caf3) (.leaf
      (words [0x7b1d70750041c0c1, 0xc8101f787d71f087, 0xc1ca6a297893c23d, 0x6323cc732e20b592,
      0xdec37a8de63380cd, 0x39743588504e37e8, 0x1f8b6fb9ac25d]))) (.leaf 0x668c90920647dd)) (.fork
      (.leaf 0x1e535d2d741) (.leaf
      (words [0x56201c7d61f507c2, 0x8c923208c7431ccb, 0x85d5e34020edc36b, 0xc61dd7575c456295,
      0x795588]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c)
      (.leaf 0x163458a962937d0ba22e80b9c2d10a7424208fe23dc8f023b88321f040c1))
      (.leaf 0x52b93824958da631e88f5)) (.fork (.fork (.leaf 0x11313224c49)
      (.leaf 0x19a666817525d2170f3230c863214c7831ccc2a2d80a7429807d71f300c3))
      (.leaf 0x31f0c7a31e08fa23d07cf1f200c3))) (.fork (.fork (.fork (.leaf 0x1e692094807) (.leaf
      (words [0xdf1f707cd0304085, 0xcb1d29809011f807, 0x240c8c321cc7b311, 0xc5c3d1703780d783,
      0x186]))) (.leaf 0x3244b66)) (.fork (.leaf 0x1899419500b) (.leaf
      (words [0xe823e87e11f380c3, 0x8c3c30d4b102bcc9, 0x57cc893218c7431c, 0x75c6513b44c0ece3,
      0x184]))))) (.fork (.fork (.fork (.fork (.leaf 0x66959a1)
      (.leaf 0x37dcba02e70b632d64b4829d0a7025108f0224482820647cb1f14753)) (.leaf 0x161c5848c73))
      (.fork (.fork (.leaf 0x162f3c84ec5) (.leaf 0x19ab668d74c5d08c8931f08fe1f607cc))
      (.leaf 0x18785d2161f58716173218c7e31f4a6b1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x118329ec9ef)
      (.leaf 0x66999a25d3974a58a5622588517437e8dec3798d783594a6a1f107c21dec108))
      (.leaf 0x8fa1f387c81dec0c3)) (.fork (.leaf 0x1e55588d613)
      (.leaf 0x7e2587f61bcde124cc90424087dc1f207be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10164051012404100e) (.leaf 0x1619448104e3fecc873124c3d22e87dd1f287c01de40cb))
      (.leaf 0x463118235d4b1a27b88c2)) (.fork (.fork (.leaf 0x12533694d7f)
      (.leaf 0x19b06670ec43780c903234085)) (.leaf 0x199a61f573f5c45131324cb942e488111f8c0c1)))
      (.fork (.fork (.fork (.leaf 0x161324cc8eb) (.leaf 0x170f3230c7d2d0c90823fc0c3)) (.leaf
      (words [0xdb256c8eb22d47d3, 0x8ba72cb8a1028389, 0x388c7431c0c6430c, 0x63ceced13640d5e3,
      0x5074df12be4488ff, 0x162c588960e5811, 0x19b759]))) (.fork (.leaf 0x187545d5135)
      (.leaf 0x18775d317485d0d73e5c650383b68ed33798da731f4c71311c7cc1f0c106)))) (.fork (.fork
      (.fork (.fork (.leaf 0xd891eb477b) (.leaf
      (words [0xce1f287c91f080c3, 0x89f523f88c81f487, 0x214c7c31ccc472d4, 0xa44cd11f37e8df13,
      0x9a461bd8455d3113, 0x66a9]))) (.leaf 0x1f887e01f547c41f0875b)) (.fork (.leaf 0x14c7403cfed)
      (.leaf 0x62057585d49130449cdf43238c8731d0c712c6ca6b23ac7dd1f347c51de0107))) (.fork (.fork
      (.fork (.leaf 0x161d2e64b45)
      (.leaf 0x5d4961c37e8df437a8c863214c7f31ccb4c29a87e11f307c21f0477a041c0c3))
      (.leaf 0x187f5794ee73b84c9330cc90a22c08ae1f787c3)) (.fork (.leaf 0x1e69624586b)
      (.leaf 0x19a2587961c3798c9123b4109))))))

/-- A part of `db6_9`. -/
def db6_9_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e88f823d88f4)
      (.leaf 0x113a4020ed03a5cd5e321c7cc1f080cd)) (.leaf 0x44d10083b70c842d607d9)) (.fork (.fork
      (.leaf 0xee7323cc35) (.leaf 0x576d13444a91263b38c7931ccc2b1f347c2))
      (.leaf 0x671163d58d55ed3fc0c8631f4bb320cc7cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x175f208c7c9) (.leaf 0x19ab578d1704000df135bcc86320caf21f0c0c1))
      (.leaf 0x176e5da0c7a2d388291f307ca1f200c1)) (.fork (.leaf 0x18454045007)
      (.leaf 0x61fc93d23fc7d3)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574f)
      (.leaf 0x164258f15db369cc7b31c8c6e1f007be)) (.leaf 0x111e3fc8c6e2d087c3)) (.fork (.fork
      (.leaf 0x15d93b4cec5) (.leaf 0x35d47c41f080cd)) (.leaf 0x19ac66899983248c9024207dc))) (.fork
      (.fork (.fork (.leaf 0x402c9e9) (.leaf
      (words [0xe01f387c4041c0c1, 0x4c892e88a6a277c7, 0xc3cdea3784d60323, 0xc666d7434048f263,
      0x19b366c199]))) (.leaf 0x1e5d620d86c321c7d5)) (.fork (.leaf 0x184757bd5e5)
      (.leaf 0x187e58a15e53fc8ff01f0c0cd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xed63b50ed23b40ece) (.leaf 0x17113ba0ee13b78ed3357cc8930d0b4e2c209de20a00c3))
      (.leaf 0x5d697505d18c7b23e87ce)) (.fork (.fork (.leaf 0xff1366cd6b)
      (.leaf 0x15db35d4c9031fcc7c2d109f223187cf1de0084))
      (.leaf 0xeda320cc292d84b092bd49de1f840c1))) (.fork (.fork (.fork (.leaf 0x113b243c8c3)
      (.leaf 0xd783240c863208c6f2d5caf227c87c2)) (.leaf 0x16343cbcecb)) (.fork
      (.leaf 0x174945c512d) (.leaf 0x61dd61240fcfff3798daf31fcc7c311c9e923d48ae1f3c7ca)))) (.fork
      (.fork (.fork (.fork (.leaf 0x20bd) (.leaf
      (words [0xd31f347c10304085, 0xcb4d2d10a6a23207, 0x7c0c8d3224c70311, 0x25871613450d11f3,
      0x8785d0d62b589162, 0x19aa61f9]))) (.leaf 0x58b962c58a9628)) (.fork (.leaf 0x1e6d3cc4f13)
      (.leaf 0x67199c0626964231fc7e1))) (.fork (.fork (.fork (.leaf 0x104b2e8cb13)
      (.leaf 0x18765d256124038d6429d07d71f107c20304087)) (.leaf 0x3cd8cde2ec8b1127a89e826f482e))
      (.fork (.leaf 0x20c75dbd753) (.leaf 0x4488c722d189f427c87bf)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2d9cb61) (.leaf
      (words [0xc81f08751041c0c1, 0x8f41f607cc1f2c7, 0x224c7d31d0c3f27a, 0x24020edd35a8c8d3,
      0x162c44ed01]))) (.leaf 0x100e4010ffa3fc09e9)) (.fork (.fork (.leaf 0x171b323cc7b) (.leaf
      (words [0x6120648071f8c7de, 0x4b0729d0a702998a, 0x788c8f30a4b9f2d8, 0x24138f1637e8df43,
      0x87658a9622587961, 0x559ac66a999a61e9, 0x1f9279])))
      (.leaf 0x66a19a6667999c62055e337dcc291f747cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x324c90d)
      (.leaf 0x625976f3234c7f31c4b662d8090e24207e3)) (.leaf 0xdfa37d8df4)) (.fork
      (.leaf 0x19c54195015) (.leaf 0x1f8958b962a588511e4134df731c8c7030a47c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0xf33) (.leaf 0x5764c7e31f0c7323d87ca04240c3)) (.leaf 0xdfa37c0de6))
      (.fork (.fork (.leaf 0x174f3c74ed5) (.leaf 0x1718))
      (.leaf 0x611d12a3b68ed037e8c8231c4b612d38b462d109de22d07e11f587d41efc108))) (.fork (.fork
      (.fork (.leaf 0x5d64a75)
      (.leaf 0x5d356174010de03230c8331f0c7b31cca601f807d91f347c21de81080304087))
      (.leaf 0x668574358495db3fd8ff03b28ec431e4c7127d09de242c7dd1f340c3)) (.fork
      (.leaf 0x186b5d1d711) (.leaf 0x187761b96123798c711f847cc))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x117e45f117a45e1176) (.leaf
      (words [0xd61f487c11de80cb, 0x90224008fe1f847, 0xd80b4f2d30af529d, 0xe3234c863214c7c2,
      0x7645d1173e369cd5, 0x833589a5da9]))) (.leaf 0x19ba669999c662197e4e6126c4050ee8)) (.fork
      (.fork (.leaf 0x19ab37ecdbb) (.leaf 0xb63)) (.leaf 0x578cdb131bc7d7))) (.fork (.fork (.fork
      (.leaf 0x19ab251c909) (.leaf 0x19a35da9749587d19044bd11f37b4b922d80b582d5cb4e24e890b24208ea))
      (.leaf 0x113a3cb8d5f3234c352c689db26fc7e1)) (.fork (.leaf 0x19b9460d13b)
      (.leaf 0x61dd16c44d10383fc8e973798daf35e4c9131f0c7231c0c3429809f41f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x403c7dd) (.leaf 0x111f3244c863208c7c31c8c471f807d71f307c2030c085))
      (.leaf 0x299c93b203c753)) (.fork (.leaf 0x16214114ff5) (.leaf 0x100f1f887e0))) (.fork (.fork
      (.fork (.leaf 0x18732e3cb5d) (.leaf
      (words [0xd41f24107030c087, 0x8a60277890023c07, 0x1d4b4c2d20b0829a, 0x357cce03234c853,
      0xf233b34df037b0de, 0xa999b62098475d4c, 0x1e7479]))) (.leaf
      (words [0xb01f787dc1f0c0cd, 0xb4e27909dc23d88, 0xa5cd64357cc90322, 0x23cd8ee73b70ed43,
      0x12040350003ff0ff, 0x19c666f17685c65]))) (.fork (.leaf 0x1e53668599b)
      (.leaf 0x794d8795d3962244c10383fc0df13798daf3244a6820447d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_118 : Bank ℕ :=
  .fork db6_9_116 db6_9_117

/-- A part of `db6_9`. -/
def db6_9_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20cc831) (.leaf
      (words [0xe24287d704180cb, 0x8b572d38b4224c89, 0x240c8d3214c7d31b, 0x85848de63788ce03,
      0x86e6115638587d61, 0x1f8979919b96691]))) (.leaf 0x4478ff23b18c6e2d087bf)) (.fork (.fork
      (.leaf 0xda731ecc2b) (.leaf 0x833188458a561d3c58dfb3590c8531ccba22d709001f607d61f340c3))
      (.leaf 0x36b8c843208b5920a47d9))) (.fork (.fork (.fork (.leaf 0x161d203c7c3)
      (.leaf 0x66817485c3d16c44a4ecf35e0c913218c832d34a601f807d51f341090304086))
      (.leaf 0x590963c31d48291f007be)) (.fork (.leaf 0x17554134ffd) (.leaf 0xc472c6caf5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5895623) (.leaf
      (words [0x191f647c1041c0cb, 0xa7024108eb22b88, 0x1ccb9c2d70af529d, 0xe37e8daf3214c793,
      0x74b5c6570f584d04, 0x176a5da5]))) (.leaf 0x163e58d0df837b8de4366cd7635b0d622d108ec)) (.fork
      (.fork (.leaf 0x126b3b9ceab) (.leaf 0xde71f080cd)) (.leaf 0x58a161e23a87be))) (.fork (.fork
      (.fork (.leaf 0xf11298c9df) (.leaf 0x3240c8d31f07d71f080c1)) (.leaf
      (words [0xea23108ba1f300c3, 0xc8fe23e88f623b08, 0x240c7f2c20af3276, 0x83b20da735d8d5f3,
      0x5c450623ff8ee]))) (.fork (.leaf 0x171157955db)
      (.leaf 0x187740390063fc8e973798daf3218c7d31c8c6e3118b431f807c2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36c0dae) (.leaf 0xedd321c8ae041c0cd)) (.leaf 0x104c410903830fc8b8))
      (.fork (.fork (.leaf 0xea135d4d61) (.leaf
      (words [0x601f387cc1f0c0c1, 0xc7f31e8c702e70b, 0x4ad11f3ff0c8e321, 0x958a519044c91304,
      0x9ad61fd7545d2971, 0x7955]))) (.leaf 0x15e3401cff83fd8ff0320cc71))) (.fork (.fork (.fork
      (.leaf 0x105925448bb) (.leaf 0x66a988261b971158a8d783224a60030c086))
      (.leaf 0x611d7605d7d01240390063b90c8d30d4b07276c7e11f587c5)) (.fork (.leaf 0x171b44ed129)
      (.leaf
      (words [0x4730fcb8e201c7dd, 0xea13798de13244c, 0x4890133fc8ee53b1, 0x2579516744f51244,
      0x8785d31748587161, 0x259ab669188061f9, 0x7e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d9c0c1) (.leaf 0x171944a4ffb35e0c912d5caf51f800c1)) (.leaf 0x19ad5d55629)) (.fork
      (.leaf 0x189b3ce4edf) (.leaf 0x669513b3c70df131f4b98041c0c3))) (.fork (.fork (.fork
      (.leaf 0xee72d8cb09) (.leaf 0x5cfcc8c31f47e11f080c1)) (.leaf 0x66e18915d80cd23224c71)) (.fork
      (.leaf 0x1f8b5d55749) (.leaf 0x18775848de61f5c084)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cacb25) (.leaf 0x3590c730418084)) (.leaf 0x90823f88f423a8889)) (.fork (.fork
      (.leaf 0x53ecc67) (.leaf 0x112a37e8c8531cc7c20420086))
      (.leaf 0x4020ff03218c7c29809441f747ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0xb1122e4891)
      (.leaf 0x79a9e645d0d639586cb4e2d108f623b00c1)) (.leaf 0x4190f3835c89e8276c8bc20a4779)) (.fork
      (.leaf 0x19a14115017) (.leaf 0x1130311cb592bd47d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f987e59f947e49f90) (.leaf 0x62097405cf962958495e33230c8331ccb6024008191f5c7c1))
      (.leaf 0x8318df9)) (.fork (.fork (.leaf 0x17193ba4ecf) (.leaf 0x19a423f87cc))
      (.leaf 0xa6c29a8a5f))) (.fork (.fork (.fork (.leaf 0x150929f4a0f)
      (.leaf 0x199b5d2161c3590c903218c7c31ecc731f081070304087)) (.leaf
      (words [0xcf1f207c31f000c3, 0xc7027c890b1f747, 0x76d1404488d7631f, 0x25d0d62058495ed5,
      0x668575]))) (.fork (.leaf 0x1f9758d561d) (.leaf 0x31fcc712d208f61f847d81f100c1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x448d121) (.leaf 0x37ecc8631ccb572d3c90a23b07d2041c0c3))
      (.leaf 0x18946228daf2d588fe)) (.fork (.fork (.leaf 0x175337dcda5) (.leaf 0xd783240107))
      (.leaf 0x173f587914037c4d793118b6224388ea1f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x175f253c8f5) (.leaf 0x58a4d783240c892bc8a60)) (.leaf 0x49792593234c2927e09c9))
      (.fork (.leaf 0x199945ad13b) (.leaf
      (words [0xf21f8c7c304180c3, 0xcc472d8ca6229849, 0xa5cdea3798c90321, 0xc40e10063fc8ed33,
      0x7525d3974845a912, 0x1e535d61]))))) (.fork (.fork (.fork (.fork (.leaf 0x3b7c7d9) (.leaf
      (words [0xe21f5c7ca1f080c3, 0xcb622d5caf223207, 0x240c853208c7c31c, 0xe667186f5d3161c3,
      0x1f89669199]))) (.leaf 0x29f49bf2218750)) (.fork (.leaf 0x15ed405cff1)
      (.leaf 0x17114038ff03b68dfa3208c7931c4b561f547cd04200c3))) (.fork (.fork (.fork
      (.leaf 0x174b2e4cb4d) (.leaf 0x20cc4138c8431cca7425388ae20a47d4041c0c3))
      (.leaf 0x67199bc625d6424480d74338cc9031c4bb32d1095b1f787dc1f0c085)) (.fork
      (.leaf 0x1f99623d87b) (.leaf
      (words [0xcf1f107c21d44085, 0x8a602510811201c7, 0x1f0b9c2e24a7029a, 0x944c4df73798c913,
      0x75a5d617565d0917, 0x19a4666d8785d91])))))))

/-- A part of `db6_9`. -/
def db6_9_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0x625119144dc0c1))
      (.leaf 0x46110583cb0cd42ea0825)) (.fork (.fork (.leaf 0x10113234c3d) (.leaf
      (words [0xf61f787ca1f08107, 0xca6a243090a24108, 0x224c792e58b612d3, 0xa37a8cd23240c8f3,
      0x89a621d87d61bcdf, 0x6671]))) (.leaf 0x83320c23c90df72e80a74))) (.fork (.fork (.fork
      (.leaf 0x189120a47d9)
      (.leaf 0x7e259985d3174b5c3d170448503837c0c86320cc7c31c8c70206c7d71f300c3))
      (.leaf 0x5d94cd43248c8d31f09001f0c0c1)) (.fork (.leaf 0x1877410d007)
      (.leaf 0x58acc74311cb522d3caf3)))) (.fork (.fork (.fork (.fork (.leaf 0x61e5875)
      (.leaf 0xdfb3230c872d808f61f547ce041c0c3)) (.leaf 0x113444a912035d09f1)) (.fork (.fork
      (.leaf 0x161b3c44ecb) (.leaf 0x6691748379cc8623fc0cd))
      (.leaf 0x66a173f4024dfa3218c2b29a87e0))) (.fork (.fork (.fork (.leaf 0x449c9f1)
      (.leaf 0x57bd13b3578c731f0877a)) (.leaf 0x23c07c3)) (.fork (.leaf 0x189758fd5e5)
      (.leaf 0x669587761147e21f807d3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cbcf2d)
      (.leaf 0x10623378a87256c8b120cc752)) (.leaf 0x8301f9479a0cd52540824)) (.fork (.fork
      (.leaf 0x417cd6f) (.leaf 0xc903234c7c2d807cc)) (.leaf
      (words [0xd21f387cc1d400cd, 0x8fe23dc8291f707, 0xd70b5a2d30b45240, 0x631e8c7030a8b622,
      0x58d0cd53220c8])))) (.fork (.fork (.fork (.leaf 0x4dfc8fb) (.leaf
      (words [0xc6230889122247d3, 0x8a7129a89f227b88, 0x5d4c89311cb962bc, 0x845cd16844e4df03,
      0x623188]))) (.leaf 0x671d9b74f6ca08281090f)) (.fork (.leaf 0x18454505131)
      (.leaf 0x44ccfff3798daf3244c85311c9f223147c50418085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa8520b475b) (.leaf 0x5d5d17e4498dfb3694d782e887cd)) (.leaf 0x67019b62d80908)) (.fork
      (.leaf 0x11354024fcd) (.leaf
      (words [0x6024008ec041c0c1, 0xc7a31e0c7129a0a, 0xb50d6f3244c8331f, 0x83fd8ff03f2cf1c3,
      0x4e404900c402900, 0xf917c44c512e44b1, 0x61f98795d0d71145, 0x1881])))) (.fork (.fork (.fork
      (.leaf 0x12512d24b2b) (.leaf 0x5c3d1204048ffd3590c871f840c3))
      (.leaf 0x4484ff03f2cd6e30ac7c3)) (.fork (.leaf 0x19ab620d845)
      (.leaf 0x5d5d17e37ecde62e887cd04180c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30f8c3c) (.leaf
      (words [0xd61f307cb1f00751, 0x8ec23a87e11f607, 0x590c8d31e0b4c23d, 0xc44d10124020ed03,
      0x611563]))) (.leaf 0x66718705d116183790a5d)) (.fork (.fork (.leaf 0x61ccc87)
      (.leaf 0x10124038ffe3fc0fcb321cc7130ac7cd04240c3)) (.leaf
      (words [0x43298c7df1f3c0cd, 0x8c8331e0c712d88b, 0xfd8ff03c28ec5323, 0xe5d911244488ff83,
      0x19b9666d76])))) (.fork (.fork (.fork (.leaf 0xed723ec8b5) (.leaf
      (words [0xfe1f807cc1f0c0c1, 0xcc8731e8b4e24208, 0x5d912b447cffc324, 0xf5db976859091934,
      0x666987]))) (.leaf 0x10604158d7635a4b1027908b8)) (.fork (.leaf 0x150145f5119)
      (.leaf 0x6254daf2d70b582410900)))) (.fork (.fork (.fork (.fork (.leaf 0x111d)
      (.leaf 0x20cc8319884620187658a561d57b4c8631d0b5c2d60b4223b47e11f500c3))
      (.leaf 0x1f807d61f307c2)) (.fork (.leaf 0x176f3ce4ed5)
      (.leaf 0xc9331d0c7230a4b622d387ce1f347c4))) (.fork (.fork (.fork (.leaf 0x66aca71) (.leaf
      (words [0xc21de01070304087, 0x8fe1f8c7e01f487, 0x1ccb5c2d68a74240, 0xc3220c863208c7a3,
      0x3b74c8]))) (.leaf 0x19a15d9163858d07e01f540c3)) (.fork (.leaf 0x199b5cfd719)
      (.leaf 0x6691878585cdb13240c6f1f307c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4db936c) (.leaf 0x621988461f8dfa31d490123a87dc1f207be1dec107))
      (.leaf 0x31d0b4823c07c4)) (.fork (.fork (.leaf 0xff73b14e97)
      (.leaf 0x44a4fcb3b90d60311c8af1f340c3)) (.leaf 0x669573f324cc711f5c7c5))) (.fork (.fork
      (.fork (.leaf 0xb8b297c9bf) (.leaf
      (words [0xd81f587c204200c1, 0xc7c31ccb922d607, 0x7bd006379cc8d321, 0xa66959995d097195,
      0x19a]))) (.leaf 0x18474024de630d4b63276c7e11f30106)) (.fork (.leaf 0x15db495d24d)
      (.leaf 0x187744810384018de636bcc8631f0c7231c0c4929807c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44dc7d7) (.leaf 0x15ed5794edf3b68d783244c79311c9f21f807c3))
      (.leaf 0x3f2cec53a84d602bd49dc)) (.fork (.leaf 0x17114034ffb) (.leaf 0x6204df736bc7d3)))
      (.fork (.fork (.fork (.leaf 0x19a52e54b63) (.leaf
      (words [0xcc1f247c504200c3, 0x8b4c29d0a681f847, 0x234c8731fcc6e2e4, 0x63b10dfa37dcde73,
      0x86f611d61e57b4f1, 0x1f8979559996205]))) (.leaf 0x19c658f500a40209eb256483220b47e01f0c0cd))
      (.fork (.leaf 0x1fa3671d9a9) (.leaf 0x19ab611500536bcd7430a877b))))))

/-- A part of `db6_9`. -/
def db6_9_121 : Bank ℕ :=
  .fork db6_9_119 db6_9_120

/-- A part of `db6_9`. -/
def db6_9_122 : Bank ℕ :=
  .fork db6_9_118 db6_9_121

/-- A part of `db6_9`. -/
def db6_9_123 : Bank ℕ :=
  .fork db6_9_115 db6_9_122

/-- A part of `db6_9`. -/
def db6_9_124 : Bank ℕ :=
  .fork db6_9_108 db6_9_123

/-- A part of `db6_9`. -/
def db6_9_125 : Bank ℕ :=
  .fork db6_9_93 db6_9_124

/-- A part of `db6_9`. -/
def db6_9_126 : Bank ℕ :=
  .fork db6_9_62 db6_9_125

/-- A part of `db6_9`. -/
def db6_9_127 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21c085)
      (.leaf 0x448911e40490083b28d6a3238c8431c0c3f30a49e51f087be)) (.leaf 0x20c166dd9ab)) (.fork
      (.fork (.leaf 0x19a92e64b67) (.leaf
      (words [0xca1f147c21d4c0c3, 0x819201c7e11f547, 0x9c094424c490023d, 0x12d3cb4c2d0ca742,
      0xdec3234c7f31f0c7, 0x716183c70f1637dc, 0x61e5742588161e58, 0x907e2d9b7669987a, 0x7e49f])))
      (.leaf 0x671971b404d00135b8d64324cc8e20a47e304180c1))) (.fork (.fork (.fork (.leaf 0x44ec7dd)
      (.leaf
      (words [0xcf1f307c31de40c3, 0x8a6027207e01f547, 0xd5cb522d30af229a, 0x3244c8931e4c712,
      0x19ab5d0cde]))) (.leaf 0xd9d)) (.fork (.leaf 0x170f4014fff)
      (.leaf 0x162b44a1126403cfcb37e8d7435c8d6031d0c7130f48c622bc107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4df5379) (.leaf 0x3cb8ed137e8d603234c872bc88281f847d4030c087))
      (.leaf 0x3690c782d308f41f200c3)) (.fork (.fork (.leaf 0xffd3b44e95)
      (.leaf 0x19a261d9748588961c45e112937b0c8931e8c703124b1d24f08c92040107))
      (.leaf 0x66959a261bd73f588961c31c8b632d5cb4929a88ea1f2c7be))) (.fork (.fork (.fork
      (.leaf 0xb9f29cc9bf)
      (.leaf 0x669599858a55ef40190043234c8431f0c7831ccb922d607e11f607c2041c0c1))
      (.leaf 0x18474024c32276c7e11f307c2)) (.fork (.leaf 0x161b4a55249)
      (.leaf 0x57b50063fc8e973798daf3244c7c31e8c712d609001f3c7cc1f0c106))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3148c50) (.leaf 0x3248c9031d0c7231c0b6323b07c0))
      (.leaf 0x666986e5d096163788a5f)) (.fork (.fork (.leaf 0x61d4c83)
      (.leaf 0x5c44fcb37e8c872d34b1d2c249e023fc7cd04200c3))
      (.leaf 0x5cf8ec53220c863208c7431c8c6e22b87dc1f280cd))) (.fork (.fork (.fork
      (.leaf 0xed924148b1) (.leaf 0x61d186c3240c7c2bc80c1)) (.leaf 0x3ce0f2e3c90d5f27788b2)) (.fork
      (.leaf 0x1507460d115) (.leaf 0x40490043fc0ee53218c7230f49e9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44c40cb) (.leaf 0x19a061b17565d2161c37ecdec2d74b4429ac107))
      (.leaf 0x1886621187e5d58dec2e50a7629d0a6223fc8ed20407d51dec107)) (.fork (.leaf 0x18453baced9)
      (.leaf 0x58ad619324cc7e31d0c712d387ce1f10107))) (.fork (.fork (.fork (.leaf 0x66c4a75)
      (.leaf 0x20cd66ccdf72e70b6129c09bf251090b22448191f8c753)) (.leaf 0x44d112a4480d74)) (.fork
      (.leaf 0x19a15d25719) (.leaf 0x18775848df13798b9f041c084)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27809de27709da) (.leaf 0x670176f3224c8231ccb591f3c0c1))
      (.leaf 0x46310603cd0cdc2ec082d)) (.fork (.fork (.leaf 0x100f324cc3f) (.leaf
      (words [0xa1f747cd1f08107, 0xc8e3230b642d889, 0xb78ed83b4cec8324, 0xa61f57644048f143,
      0x1f967e4199]))) (.leaf 0x114044d912c44889ef))) (.fork (.fork (.fork (.leaf 0x189920cc7d7)
      (.leaf 0x66ad8765d555ed3244c883218c8431e0c2b2bc87e01f587d21f307c81f0c0c3))
      (.leaf 0xb632d3490b23f88ea)) (.fork (.leaf 0x18794115009)
      (.leaf 0x58acc8731d0c472d38af31f847ce)))) (.fork (.fork (.fork (.fork (.leaf 0x61ed879)
      (.leaf 0xc822bc8084)) (.leaf 0x113444a912035d09f5)) (.fork (.fork (.leaf 0x16193c2cecd)
      (.leaf 0x19a46685878379c8fe1f300cd)) (.leaf 0x187861b8c891f647d41f480cd))) (.fork (.fork
      (.fork (.leaf 0x449c9f5) (.leaf 0x175458a4de13240c8d31f0c731f847d81f3c7c204240c1))
      (.leaf 0x4478c492d107c3)) (.fork (.leaf 0x199f584d5ed)
      (.leaf 0x5d5174a5d1973e44b10384000fff3c38ed431f0c7a2e3cb4e1f200c1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3ce4f35) (.leaf
      (words [0xd21f347c11de80c3, 0xc8ea22c48281f807, 0xd08af229c09dc271, 0x531ccb9c2d5cb4c2,
      0x8454188f2c3218c8, 0x20cd66c19aa61d9]))) (.leaf 0x82f9f927998cd92538822)) (.fork (.fork
      (.leaf 0x110d3624d75) (.leaf 0x11213240c8731f8b662d887e01f387cc)) (.leaf 0x3c98f1c3c488b4)))
      (.fork (.fork (.fork (.leaf 0x4e24901)
      (.leaf 0x8309f9666e188a5d7973f36c4c8d3224c712d70b5624108fe)) (.leaf
      (words [0x8720a07e11f647c9, 0xa06276c8ff230c8, 0xd3cb492bd0a10282, 0xd3220c5d30f4c352,
      0xeca3b24e97357cc8, 0x98fd83f48f373b9c, 0x415cff63fb0fea3f, 0x3944bd1224485067,
      0x576159014b049611, 0x87dd8475da]))) (.fork (.leaf 0x184744ed133)
      (.leaf 0x61dcfff3798daf3244c86311c9f21f14085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d1c7c5) (.leaf 0xc863208c7c2bc87d81f080c1)) (.leaf 0x3230b6024207dc)) (.fork
      (.leaf 0x113b4054fcb) (.leaf 0xfcb3a7cd7227b88c2))) (.fork (.fork (.fork
      (.leaf 0x125b2d4cb2b) (.leaf 0x5d20de73240c8231eca741f847cc1f107c2))
      (.leaf 0x19c65dad642464d120447cd793124bb3256c7e21f7c7c4)) (.fork (.leaf 0x19ad6205845) (.leaf
      (words [0xd21f347c41f08106, 0xa6b24208ec20607, 0x208c7231c0b582d2, 0x237ecde636b8d783,
      0x5e345b913644c0ff, 0x69887621175758a5, 0x19b062])))))))

/-- A part of `db6_9`. -/
def db6_9_128 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2248890)
      (.leaf 0x19a061156123798c822d807d7)) (.leaf 0x4478ff23b18c6e2d087c1)) (.fork (.fork
      (.leaf 0xdbb323cc2b) (.leaf
      (words [0x824007d91f580c3, 0x8b602d70b5824389, 0x348c933218c852d9, 0x661e976058756173,
      0x1e6a79919c]))) (.leaf 0x189458f95ed3fc0b5824008fe23d87dc1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x162b206c7c1) (.leaf 0x4018d783218c7c2bc87d61f080c1)) (.leaf 0x5874df1)) (.fork
      (.leaf 0x1753414cfff) (.leaf 0xc472d34af31f340c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58b5629) (.leaf 0x19a466690123b98c8c2d80af51f8c7e0))
      (.leaf 0x17685d78df837b8de4369cd7635b0d622d308f4)) (.fork (.fork (.leaf 0x12b53cbcead)
      (.leaf 0x19a15d10c7c23dc7d71f3c7c1032c087)) (.leaf 0x173f5c6d13a3590c8d31c47e1))) (.fork
      (.fork (.fork (.leaf 0xf13298c9e1) (.leaf
      (words [0xd81f087be0304085, 0xcb5824109021f707, 0x240c8d3210c7c31e, 0xa61d56215794d743,
      0x1f89669199]))) (.leaf 0x5db97644000ed4369cd7631fcb512d380c3)) (.fork (.leaf 0x1743584d5d9)
      (.leaf 0x5d2c8f520447c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3798de43788de0)
      (.leaf 0x10623cd8ce233789c726fc833)) (.leaf 0x117845b9164311c8c2)) (.fork (.fork
      (.leaf 0xec53674d5f) (.leaf 0x17483240c8d31f0b601f300c1))
      (.leaf 0x5cfd00d4018ff03784c932d70b4e2d30b431f7c7dc1f647c30334085))) (.fork (.fork (.fork
      (.leaf 0x44148c9) (.leaf 0x19aa61b97113224c863208af21f847d91f040c3))
      (.leaf 0x18475d8175e4018ed43b48c7c2d80b4c2c689e01f847d81f307c5)) (.fork (.leaf 0x171b44ed12d)
      (.leaf 0x7e257433798de231f4b8920180c3)))) (.fork (.fork (.fork (.fork (.leaf 0x61b40cb)
      (.leaf
      (words [0x9220447c41f08109, 0xb9e2d20a6a29988, 0x230c8231e0c7230a, 0x658b16223798de13,
      0x7e81f9]))) (.leaf 0x19a666919a0667199a3248c8e2d98a77)) (.fork (.leaf 0x199d3c44eeb)
      (.leaf 0x170f58ad6193b28c8931f4c712d4c7cc041c0c3))) (.fork (.fork (.fork (.leaf 0xf2d2ea4b09)
      (.leaf 0x5d20c901f080c1)) (.leaf 0x19a261d974f5878dea29a8a66)) (.fork (.leaf 0x1f895d4d74d)
      (.leaf 0x18785d4974831f47c20334085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cacb29) (.leaf
      (words [0x9120a07e10304087, 0x4a7427a09c723dc8, 0x1ccba22e80b9c2bd, 0x43b38df4357cc7c3,
      0xe555db962a44eced, 0x1]))) (.leaf 0xb622d60b4e2d109bd)) (.fork (.fork (.leaf 0x15e3320cc6f)
      (.leaf 0x5c3d0043ff4c8531e47d7)) (.leaf
      (words [0xb1f747ca1f000cd, 0x8b4f2d0ca6024c49, 0x780c8e3218c712d8, 0x63fc0ec537c0dea3,
      0x71b44911223fe0ff, 0x6661])))) (.fork (.fork (.fork (.leaf 0xb1d2314893)
      (.leaf 0x4488c722d189f427c87c1)) (.leaf 0x31c0c6e2d0c7c5)) (.fork (.leaf 0x19ad413d00f)
      (.leaf 0x79d895924c4832201c751)))) (.fork (.fork (.fork (.fork (.leaf 0x7e5df95)
      (.leaf 0x41390123b94ec437e8d65320cc7c30d0b602d58b082bd47e01f5c7c2041c0c1))
      (.leaf 0xa7429a8a60)) (.fork (.fork (.leaf 0x171b3ba4ecf) (.leaf 0x7cc))
      (.leaf 0x3b74c8530ccb59))) (.fork (.fork (.fork (.leaf 0x584ca5f)
      (.leaf 0x15e544c0d64320cc7b31cc7d71f080c1)) (.leaf 0x66855ed44ccd6931bc9f523fc7dd1f0c0c3))
      (.fork (.leaf 0x1f9758dd623)
      (.leaf 0x797d9ad668187761b16123798c7130a4a6a251c93d20647e10424085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x44ad127) (.leaf 0x8334d5e3234c7b31ccaf523ac8281f847d41f3077b030c087))
      (.leaf 0x18946228db12d588fe)) (.fork (.fork (.leaf 0x175337ecda7) (.leaf 0x58a4b9e1f0c087))
      (.leaf 0x114040510123240c8c2d888f51f887e01f707cb))) (.fork (.fork (.fork
      (.leaf 0x176b256c8f7) (.leaf 0x666d8793788db03210b582d38b44297893220440cb)) (.leaf
      (words [0xb0221c7e11f307c4, 0x4b082bd09db230c8, 0x578ce23234c322ec, 0xd3b9ced23b44eca3,
      0x8475d9100f3ff8ff, 0x21f766dd]))) (.fork (.leaf 0x199b45ad13b) (.leaf
      (words [0xce1f307c304180c3, 0x8a6229849f21f8c7, 0x21cc7c31c4c472d3, 0x23a5cdea3798c903,
      0x12c40e10063ff8ff, 0x1e5345a9]))))) (.fork (.fork (.fork (.fork (.leaf 0x3ba47e3) (.leaf
      (words [0xc81f5c7ca1f080c3, 0x8c7c31ccb572bc88, 0xd1161c3240c85320, 0xc61bd7525d317465,
      0x7e259a4667999]))) (.leaf 0x37d0dea3780c29)) (.fork (.leaf 0x15ed4044ff3)
      (.leaf 0xc893210b5c2d607d41f480cb))) (.fork (.fork (.fork (.leaf 0x174f2e64b51)
      (.leaf 0x5d80c863210c7831ccb4c29d07dc1f487c81f1077b041c0c3))
      (.leaf 0x176b44b10003b50cd931fc7cb)) (.fork (.leaf 0x1f9d625d875)
      (.leaf 0x117045b8f1d2e50b92))))))

/-- A part of `db6_9`. -/
def db6_9_129 : Bank ℕ :=
  .fork db6_9_127 db6_9_128

/-- A part of `db6_9`. -/
def db6_9_130 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7cb)
      (.leaf 0x58a56123798c741f5c0cd)) (.leaf 0x27c89e8277875b)) (.fork (.fork
      (.leaf 0x1e5d2e74b89) (.leaf 0x3234c731f807cd1f080c3))
      (.leaf 0x671963d4020ff03218b6320c882d1f0c0cd))) (.fork (.fork (.fork (.leaf 0x13911f647b1)
      (.leaf 0x19a15d197445d08de035e0c913224c843208c471f807d61f307c3030c085))
      (.leaf 0x11043f60eac27f87a3)) (.fork (.leaf 0x174740fd003)
      (.leaf 0x795573e58acc7d24288ec1f5c7cc1f040c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52e54b7) (.leaf 0x3578c822bc87e1030c087))
      (.leaf 0x11364028ede3218b5a20c08261f547b81eb87a4)) (.fork (.fork (.leaf 0x11273b44ea1)
      (.leaf 0x1884620987861c186e41110424101008401900435bcc832e607d9))
      (.leaf 0x173f4020ec4323cc8431c4b612d607e1))) (.fork (.fork (.fork (.leaf 0x37eca75) (.leaf
      (words [0xc41f0877b0420087, 0xa7427a08f023b87, 0xfccd7835a0c3c2c4, 0x240290083fd8ff43,
      0x8825d59629405101, 0x1]))) (.leaf 0x10093fc8c87276c7e11f14085)) (.fork (.leaf 0x19b74f6d395)
      (.leaf 0x11323798db031247d704180cb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3354cd3)
      (.leaf 0x19bc62417605c64d7835b8c7f31e8c731f887e01f787d8041c0c1))
      (.leaf 0x19c0625176858f0a85)) (.fork (.fork (.leaf 0x66ccc91) (.leaf 0x170f32407c2))
      (.leaf 0x199c666186e5cfd5ed3fc0ee63798b602d38b442c1c8f61f8c7c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0xffd23d48b9) (.leaf 0xc90321cc7c1f807c2030c085)) (.leaf 0x18474024ee5323cb612c247e1))
      (.fork (.leaf 0x161d45b511f) (.leaf 0x585d14040590143fecff33a5cc8730f4b631f78106030c084))))
      (.fork (.fork (.fork (.fork (.leaf 0x52bc0c3)
      (.leaf 0x175637e8c8d3218c8231f0c732d8caf21f080c1))
      (.leaf 0x7e6975958e562a3670cd93248c792d10a74251c90a23d88871f807cc1f000c3)) (.fork
      (.leaf 0x187b3c6cee1) (.leaf 0x5c450123b68ece3578c903238b5323d88eb1f887dd1f5c0c1))) (.fork
      (.fork (.fork (.leaf 0xcdf2eccaf5)
      (.leaf 0x5d2961e37e8df13590b882d84a7629a8a6227848901f5c0cd)) (.leaf 0x44d4c892d747d51f0c0cb))
      (.fork (.leaf 0x1e555d35743) (.leaf 0x18775848f2e3b6cece3798c7c31d07e1041c087)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2984a5f) (.leaf
      (words [0xb820a47ca0304087, 0x90a24008f623248, 0x57cc3f30ccb4e27a, 0x3cc4ec83b10d6a3,
      0x66f189]))) (.leaf 0x52a937e49488f9)) (.fork (.fork (.leaf 0x113b3244c47)
      (.leaf 0xee03b78c863214c7b311c8f604180c3))
      (.leaf 0x19a4668199861e17485d016205870dfa298093d24c490823dc8ea))) (.fork (.fork (.fork
      (.leaf 0x1f89206480f) (.leaf 0x5c3cedd3b28d7831ecc472c749011f340c1))
      (.leaf 0x3b14c702d108b5)) (.fork (.leaf 0x1899417d00d)
      (.leaf 0x5c6512c44a8d5e3234c742d38b4c1f847cf1f30109030c087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x669d9a3) (.leaf 0x19ba4e6126c4050ee8324cb65)) (.leaf 0x19a46668c8d24287de)) (.fork
      (.fork (.leaf 0x16353cc4ec5) (.leaf 0x19a13780c8923fc0cb))
      (.leaf 0x173f5874df62e50a7429a07c2))) (.fork (.fork (.fork (.leaf 0x49249f9) (.leaf
      (words [0xcc1f0877b04200c1, 0x8b6129d07e21f707, 0x1f0c7a31e0c73311, 0x13b9cedb3798c823,
      0x13d44e904e403cf3, 0x3187261c16134501, 0x19bc666d89062]))) (.leaf 0x3234c7e31f0c71)) (.fork
      (.leaf 0x1e555875619) (.leaf
      (words [0x111f4c7c31de4085, 0xcc923240c8724c48, 0xb14df13784db135b, 0xf61e11704000ff53,
      0x669187])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4055011) (.leaf
      (words [0xe01f08779030c084, 0xb4c2d08b0823a87, 0x208c7931d0c7230d, 0x43590d603238c873,
      0x833570f3cbcdf]))) (.leaf 0x118a4600d77)) (.fork (.fork (.leaf 0x139736ecd89)
      (.leaf 0x19b0667111f40e10093b24e973784d7535b8c9032347e01f78086)) (.leaf 0x5cfc7d71efc0cd)))
      (.fork (.fork (.fork (.leaf 0x161324cc8f1) (.leaf 0x666562935e0c902bc87e2)) (.leaf
      (words [0xb51f4c7ae1dec087, 0xc9c9256c90123ac8, 0xe9cb072bcca10276, 0x431c0c5c30c8c292,
      0xd5e3388cd23218c7, 0xd8f3b3b7ced135d4, 0x58396044df11223f, 0x66dd64058b1622]))) (.fork
      (.leaf 0x187b45d5137) (.leaf
      (words [0x471f587d4032c085, 0xc82311cc3e2e489, 0xc88f1636c0d6a321, 0x75d250144028ff63,
      0x620d87]))))) (.fork (.fork (.fork (.fork (.leaf 0xd9b1efc779)
      (.leaf 0x19a4668199a58ad61c57b516a450cc9331ccc4724208c8201c7de))
      (.leaf 0x5db97685d9175e369cb4f)) (.fork (.leaf 0x1507415cfe9)
      (.leaf 0x4048eda3b40c9330cc7e01f70778))) (.fork (.fork (.fork (.leaf 0x161d2e4cb49)
      (.leaf 0x66a8de63218c8231f0c7329d07e11f587cc1f107c21de80c3))
      (.leaf 0x19b35cf971945f912935b8d6431f4c4929808c8)) (.fork (.leaf 0x1e65622d86f)
      (.leaf 0x45c11652e24893))))))

/-- A part of `db6_9`. -/
def db6_9_131 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f5)
      (.leaf 0x10063248c903230c8231f0af520a07780304087)) (.leaf 0x45010143ba0c902d907dd)) (.fork
      (.fork (.leaf 0x3c54c33) (.leaf
      (words [0xd41f347c21f040c3, 0x4b5629807e01f647, 0x210c7931ccc2b2d8, 0x7357cc933224c863,
      0x43c58ed337acde, 0xa19a6668187958a5, 0x66])))
      (.leaf 0x58f563557b4ff03218c7d20cc7cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x176320a47cd)
      (.leaf 0x19a035e0c8631f0af21f580c1)) (.leaf 0x95b2544889)) (.fork (.leaf 0x1847404d009)
      (.leaf 0x19a741110424101015)))) (.fork (.fork (.fork (.fork (.leaf 0x5d5d755)
      (.leaf 0x795586b24047d5)) (.leaf 0x10123b98c8e2d887df)) (.fork (.fork (.leaf 0x15db3b44ec5)
      (.leaf 0x23f87c41f080cd)) (.leaf 0x5cfd71b1f84085))) (.fork (.fork (.fork (.leaf 0x402c9eb)
      (.leaf 0x20cc83199b3625963d58a55ed32247e1)) (.leaf 0x10093b44c7530d49db24007e1)) (.fork
      (.leaf 0x1873584d5e3) (.leaf 0x18775848de631f47c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b54ed3) (.leaf 0x10144028ffe3ff0ffa3fd8da731fcb522c44af227c09dc27208bc22e87cf))
      (.leaf 0x5d5174a5d00c7f23d07c8)) (.fork (.fork (.leaf 0xffd3694d69)
      (.leaf 0x6115136447d0073240c7e31f0c2a2d807cf1f30084))
      (.leaf 0xeda3b10c8f320cb612d4cb422c247e11efc0cd))) (.fork (.fork (.fork (.leaf 0x113b243c8c7)
      (.leaf
      (words [0xd71f107c2041c0c3, 0xcb1d2bc89f223187, 0x1c8c702d60b442d0, 0xa4488de73234c863,
      0x7405c3d62c586116, 0x1]))) (.leaf 0x176431e0b4f20cc7cf1f300c3)) (.fork (.leaf 0x175145d512f)
      (.leaf 0x18775848fff3b44de636bcc7c311c9e91f287c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8891d74753) (.leaf 0x58acdf031cc7c21dec109)) (.leaf 0x667999c6669998)) (.fork
      (.leaf 0x1f953cb4f19) (.leaf 0x7e259a561d575b4129043404900a3ff8dfb37acd643234c3524ec7e1)))
      (.fork (.fork (.fork (.leaf 0x11012c94b1b) (.leaf 0x19a05d24de729d07e01f107c20304087))
      (.leaf 0x3580c472c44af327708b0)) (.fork (.leaf 0x20cd5dbd753)
      (.leaf 0x18775848de63240c8c31f8c7c31c8b4523b07cd)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d9cb65) (.leaf 0x19c7545d4ba52d1067404500b3fa8fe6243c0c1))
      (.leaf 0x44f913444a912035d09ef)) (.fork (.fork (.leaf 0x5d14c7d) (.leaf
      (words [0x4527708b004200cb, 0x8da7321cc79311cb, 0x38ffe3fc0ed337e, 0x144b912c44a90124,
      0x171]))) (.leaf
      (words [0xc1f747cb1f0c0cd, 0xb622d0ca6024389, 0x7e8c8e320cc7c31e, 0xe66717584020ff03,
      0x66ad9a8669999])))) (.fork (.fork (.fork (.leaf 0x35bc8bd)
      (.leaf 0x19b65db9768590919344c913044acffc2d8090823f87cb1f0c0c1))
      (.leaf 0x58f963435d8d6c2d108ec)) (.fork (.leaf 0x19c54195017)
      (.leaf 0x187758a562137dcdaf31c0c292d647c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0xfe10294087) (.leaf 0x37e8c7c1f84085)) (.leaf 0x199b242c7df)) (.fork (.fork
      (.leaf 0x174f3c6ced7) (.leaf 0x19a1)) (.leaf 0x5d2173e31c4b4d29d48191f847c4))) (.fork (.fork
      (.fork (.leaf 0x5d74a7d) (.leaf
      (words [0xc81f081070304087, 0x87e01f587ce1f287, 0x1e0c7329a89da22b, 0xf324cc8c3218c823,
      0xedb37e8dea3798d5, 0x1187058855ed3b9c, 0x1e5d666988762]))) (.leaf 0x668561f23d07d51f340c3))
      (.fork (.leaf 0x18755d2570f) (.leaf 0x1e5561dd73e3784db131c88071f847cc1f207be))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x118846191844609180)
      (.leaf 0x20cd6240d5e3234c863208af529d08241f847d41f307c1030c087))
      (.leaf 0x164058b16225839604529937a4488ff6)) (.fork (.fork (.leaf 0x1e5537b4de3)
      (.leaf 0x5d09740584903b40490083c4ced73b34d6f3220c7c31e0c3f))
      (.leaf 0x5cfd61e578cc702e64b6224c48ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x19b7253c909)
      (.leaf 0x17523fc0c903234af2)) (.leaf 0x611d0093b48ed13b2cd6531ccc352c209db1f847d81f307c2))
      (.fork (.leaf 0x19bd461d141)
      (.leaf 0x61dd16e4484de635e4c9131fcc7c3124b1d2c1c9f4277c7cc1f080c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x40547e1) (.leaf 0x18455d051703fc0d783244c7c31e8b4d1f807d71f307cb030c085))
      (.leaf 0x3380cd632b8ca43268a7229a0a5e222075c)) (.fork (.leaf 0x1625411cff7)
      (.leaf 0x44a0ffc3b40c782d307cc))) (.fork (.fork (.fork (.leaf 0x18752e64b59) (.leaf
      (words [0xf01f24107030c087, 0xb0829a8a6027788, 0x380c8d31d4b4c2d2, 0x33b34df037b0d5f3,
      0xe6a5d4d74158acf2, 0x79d1]))) (.leaf 0x15db44d112031ec7c3)) (.fork (.leaf 0x1e55668599f)
      (.leaf
      (words [0xc21f007be1d440cb, 0x931201c7d71f307, 0x244c7031b8b4c29c, 0x244c0de63784daf3,
      0x99b620574e5d0d62, 0x1])))))))

/-- A part of `db6_9`. -/
def db6_9_132 : Bank ℕ :=
  .fork db6_9_130 db6_9_131

/-- A part of `db6_9`. -/
def db6_9_133 : Bank ℕ :=
  .fork db6_9_129 db6_9_132

/-- A part of `db6_9`. -/
def db6_9_134 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec47ab) (.leaf
      (words [0x4724ec90c1f5c0cd, 0x8c8431d0c2929d09, 0x8a961d3b98de6323, 0x669999c61d974a5,
      0x19b]))) (.leaf 0x20cf671d9b3)) (.fork (.fork (.leaf 0x6b34b99)
      (.leaf 0x66b562e58b0f203b4ced03b10c8931f4a601f847c81f140c3)) (.leaf
      (words [0x4927a883220b40c1, 0xffa35c8c7a31bcc, 0x4c912041910003ff, 0xb5dad5e346311344,
      0x189])))) (.fork (.fork (.fork (.leaf 0x12491f147a3) (.leaf
      (words [0xdd1f587d41f307ca, 0xcaf229a890820447, 0x218c843208c7c311, 0x65d28df13788d783,
      0x66ad87]))) (.leaf 0x16423364c7231c0c6e2d0c7c0)) (.fork (.leaf 0x1719403d001)
      (.leaf 0x19a5404cb921f84107)))) (.fork (.fork (.fork (.fork (.leaf 0x4f753db)
      (.leaf 0x1f9262097655878c8d31fcba02d0caf529d08911ef80c3)) (.leaf 0xdfa2e88a76)) (.fork (.fork
      (.leaf 0x100f3ba4e97) (.leaf 0x199958956185848f263c58ee73b20ec422d07dd1f04779))
      (.leaf 0x668d73f3240c8c1f887e01f5c77a))) (.fork (.fork (.fork (.leaf 0xcdd2a149c7)
      (.leaf 0x666174d58a4de73780c903234c8931f0b581f587c204200c1)) (.leaf 0x171b57b5009276c7e1))
      (.fork (.leaf 0x14fd4f4536d)
      (.leaf 0x61dd5e544f513844d913244911224018c913218c823124b581f740c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31fcc7d) (.leaf 0x1e55414104e4128df42e7c9ea23088ae224077b))
      (.leaf 0x66918785d3162037b0a6d)) (.fork (.fork (.leaf 0x18953374c83)
      (.leaf 0x174b5c456254498f1c37c4d64321cc7930acb462d08b1d1f340c3)) (.leaf
      (words [0x911f8c7c31d4c0cd, 0x4a7424208fe23d88, 0x224c822e80b602d6, 0x2671d5ed37dcc8d3,
      0x1f9])))) (.fork (.fork (.fork (.leaf 0x3f648bf) (.leaf
      (words [0xf224f49091f0c0c1, 0xc712e88b4c2c74a, 0x50ff037ecd7831f, 0xa5c6562b587d1404,
      0x19b361d574]))) (.leaf 0x1e7479a903c3784d762e30a60)) (.fork (.leaf 0x15e544c5125)
      (.leaf 0x413904a40490043fc0fcb3b94daf3594a7527a477b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1291) (.leaf 0x620575b5c3d17844d91323218c843208ba32d5881b1f607d61f340c1))
      (.leaf 0x3354b9c2e48b88253c887)) (.fork (.leaf 0x18733c4cee1)
      (.leaf 0xc7f31c4b4f29808f11f107c21dec107))) (.fork (.fork (.fork (.leaf 0xc472c6caf3)
      (.leaf 0x5d21612418904e4048eda3248c9031f0c7a31ccb561f5c7ce1f307c2041c0c1)) (.leaf
      (words [0xec20b08191f3c0c3, 0x4b4429a890424008, 0x1c4b9e2e64b622d7, 0x3780cd53224c7c3,
      0x878611d76037d0df, 0x199a866999a0620d, 0x20be67]))) (.fork (.leaf 0x19b15d4d719)
      (.leaf 0x405901440490083b28d6f3234c7b31c8b4627787bf)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27cc9f1) (.leaf 0x100b3f2cf2e3b90edd3b10d5f30d0b582c200c1))
      (.leaf 0x3af8eb43aa8d6030d08b1)) (.fork (.fork (.leaf 0x112731ecc47) (.leaf
      (words [0x5c1f587c41f08107, 0xb6029a8a622978a, 0x240c863214c792e2, 0x4584cf143b70de63,
      0x99c61c186f5d1974, 0x6679]))) (.leaf 0x17603ff8ed231f40c3))) (.fork (.fork (.fork
      (.leaf 0x19ab206c7e1) (.leaf 0x5c3d12640190043ff0ff23798da53234c7b1f34106))
      (.leaf 0x45010143ba0b662d907dd)) (.fork (.leaf 0x1887414d00d) (.leaf 0x162b31d0c472d48af3))))
      (.fork (.fork (.fork (.fork (.leaf 0x189a62618966251892) (.leaf
      (words [0xd71f081070304087, 0xb0829d09de24207, 0x20cc7c31ccc342d8, 0x24038ee737e8d5f3,
      0x667187961c161]))) (.leaf 0x66d988a5d78a7b)) (.fork (.fork (.leaf 0x16233c6cecb)
      (.leaf 0x19a461d987437b0dea3784ce03224c7c2e58a6a24c490020447d61f480cd))
      (.leaf 0x5cfcf2e3b38ec43578c8631c4c3327787e11f58109))) (.fork (.fork (.fork
      (.leaf 0x116f299c9ef) (.leaf 0x15ef31cc7e11f08085)) (.leaf 0x61b186a584d5e3)) (.fork
      (.leaf 0x19a758755ef)
      (.leaf 0x18785d5d73e5c44de63788dae3218c7c31e8b622d38b4424c881b1f487cf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3ffcffd) (.leaf
      (words [0xc41de4107032c087, 0x88b120a07d41f347, 0x7709c7243090a23a, 0x12d60b562bc8a702,
      0xc7431ccc2b2e70b6, 0xd0db0369cd643208, 0x3cb0ece3b28ec837, 0xcd5da975b5c454ae, 0x20])))
      (.leaf 0xce23360c29)) (.fork (.fork (.leaf 0x117137b4d75)
      (.leaf 0x119044bcfff3b14c90230c7e3041c085)) (.leaf 0x5cfcc752d147d71efc0cd))) (.fork (.fork
      (.fork (.leaf 0x52ec905) (.leaf 0x66e199c66698735c4561f5868de73248c903224b582bc87d9))
      (.leaf 0x5db97643b50ed23b38da735d8b522d40b4e2c1c8b5)) (.fork (.leaf 0x186f459d135)
      (.leaf 0x7e25e55411501440290003784d6a31f4c4730f87e21f807d8030c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x31fc7cd) (.leaf 0x3208c7c31e8c7831b8c282d9890023b07e21f3c0c3))
      (.leaf 0x36bc0c1)) (.fork (.leaf 0x124d3fd4fd7) (.leaf 0x162b5864c7431c4b1b29b4107))) (.fork
      (.fork (.fork (.leaf 0x15ed2d84b43) (.leaf 0x5d20de73240c863208b6029d07e11f587cc1f107c2))
      (.leaf 0x3fc4c4730d47c3)) (.fork (.leaf 0x1e5361d586f) (.leaf
      (words [0xde1f507d21f347c5, 0x8a6c24c8908206c7, 0xe80b9c2d88b602d3, 0x236b8c8631c8c702,
      0x61257b55e54010ff, 0xe98785d0973e58ad, 0x799199b620187e61])))))))

/-- A part of `db6_9`. -/
def db6_9_135 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23148c3) (.leaf
      (words [0x6a29807d71de40c3, 0xc8c3208b602c44a, 0x18ffc3fc8de6359, 0x258a15ed41310384,
      0x188]))) (.leaf 0x44a8ffe3b48c7a2d387cf)) (.fork (.fork (.leaf 0xecf31e4c35)
      (.leaf 0x19c75da976858f07e31f4c7c1)) (.leaf 0xf203c588ae))) (.fork (.fork (.fork
      (.leaf 0x174920447c9) (.leaf 0x5c64d653244c8331ec7e01f340c1)) (.leaf 0x3fc4d6f)) (.fork
      (.leaf 0x176f4184ffb) (.leaf
      (words [0x562c407cc1f080cd, 0x8c9331f8c7830f0b, 0x110ffa3f2ce9536b, 0x25d2170f58715e54,
      0x66a987861d175]))))) (.fork (.fork (.fork (.fork (.leaf 0x17465d117425d0173e) (.leaf
      (words [0xd61f507cd1f040cb, 0xc90224007e21f747, 0x1ccc332d8cb4d2c1, 0x436c0da73578c903,
      0xee53b4cece3b10df, 0xa513a4138fcb3c58, 0x61d97615cf971958, 0x9279559a06211883,
      0x20cc8319f]))) (.leaf 0x20c882f8df737b8de435d8d6c3588b9c29c0944)) (.fork (.fork
      (.leaf 0x13e13cbceb7) (.leaf 0x379c7c2)) (.leaf 0x45e104e4130ba3))) (.fork (.fork (.fork
      (.leaf 0x3fc49e7) (.leaf 0x17545c455ef578d01240210043234c7c31ecc731f847c2041c0c1))
      (.leaf 0x173e45c5129369cd7831f4086)) (.fork (.leaf 0x175158755db)
      (.leaf 0x7e79f9a5da574b45cd12935d4b1a27c89ee23188c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf9) (.leaf
      (words [0x281f847ca030c087, 0xcb9f2e70b572bc88, 0x57cc863208c7f31c, 0x561d962937dcdf43,
      0x1e5]))) (.leaf 0x58a96205858c7123b07c0)) (.fork (.fork (.leaf 0xf1737acd5f)
      (.leaf 0x17483240c7c1f300c1))
      (.leaf 0x588d6173c58f143b74ecb37e8c892d8cb0729a8a6627788fe1f847d904200cd))) (.fork (.fork
      (.fork (.leaf 0x112723ec8c7) (.leaf 0x170f3fc0d783234c852bc87e01f5c0c3))
      (.leaf 0x112a3ff8ed231e8b4e1f387cc)) (.fork (.leaf 0x1743459d12b) (.leaf
      (words [0x11201c7ca1f247c2, 0xcc7d2e24b5324c48, 0xb44ec43798de1369, 0x744a51244488f133,
      0x612579517645c116, 0xf98785d3173e5871, 0x7e259a4668188061]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x19c3) (.leaf 0x797d9a4620574845c0dfa37c0c8632087d21f287c30304085))
      (.leaf 0x450914044f113a)) (.fork (.leaf 0x19ab3c8cee9) (.leaf 0x670589a5908cde3234c7f)))
      (.fork (.fork (.fork (.leaf 0x10052d64b11) (.leaf 0x379cc903234c861f847d61f080c1)) (.leaf
      (words [0x91221c7791d4c086, 0xc951242c8b822b88, 0xd90b622c689f526f, 0x4324cc3d30d4b662,
      0x18c35e0d7535bccd, 0x6719]))) (.fork (.leaf 0x1fa15db574f) (.leaf
      (words [0x622c7493d1f80106, 0xcc4730d4b9c2e50b, 0xa5cde63694c8e31e, 0xc3fd8ed63b50ed03,
      0x71945e10024000ff, 0xe587f5dad7575d2d, 0x66]))))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d44b4f) (.leaf 0x61155db44911223fd4edd31e8c7431c8c4730fcb4e1f847cc))
      (.leaf 0x3ba8ee03b58ecc35909db)) (.fork (.fork (.leaf 0x58b4c73)
      (.leaf 0x1f9266ccdf730a4b9f2d84a7429c0944242c8191f8c753))
      (.leaf 0x7e258825d5962a37d0b9c2510933201477b))) (.fork (.fork (.fork (.leaf 0xbb12564891)
      (.leaf 0x19a4666987461bd73e35e0c903234c872d8cb4c298c9081f807c30304085))
      (.leaf 0x1899416900b37e0d6e35a49e8)) (.fork (.leaf 0x19b7416d00f) (.leaf 0xc872d700cb))))
      (.fork (.fork (.fork (.fork (.leaf 0x3acc0a3) (.leaf
      (words [0x74243889120a47be, 0xcba02d98b432bd4a, 0x878f2437dcc93320, 0xc7e498825d797565,
      0x20c]))) (.leaf 0x833df9c79c0ce23370958)) (.fork (.fork (.leaf 0x174d3c74ecf) (.leaf 0xc85))
      (.leaf 0x58ad61931c4c2929a894723a88191f107c21d6c0c3))) (.fork (.fork (.fork (.leaf 0x5cfca63)
      (.leaf 0x66a999a5cf8d643230c8631ecc731f807cf1f081070304087)) (.leaf 0x668561f31c49f51f540c3))
      (.fork (.leaf 0x20c558e562f) (.leaf 0x61dcdf13590a6d278493c20407d7041c0cd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x450d13b) (.leaf 0x37ecd5e3234c8931ccb4e2d307e11f507cc030c087))
      (.leaf 0x7e79f9437b4b9429a093c)) (.fork (.fork (.leaf 0x188137d4daf) (.leaf 0x90d))
      (.leaf 0x173f58a4d783578c8f311cb6223a87dd1f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x187f251c905) (.leaf 0x666d61e3780c903234af229a8108))
      (.leaf 0x175658b962c58856132e70a7423b48051f547bf)) (.fork (.leaf 0x19ab45f513d)
      (.leaf 0x61dd0013ff8dea3798c9031f0c72311c9f2030c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fe47c3) (.leaf 0x6114ff035e0c913214c79311c7e01f5c7cc030c085))
      (.leaf 0x19a537c0dea)) (.fork (.leaf 0x161b40dcff5) (.leaf 0x3b90ed031ecc291f340cb))) (.fork
      (.fork (.fork (.leaf 0x18472d8cb59) (.leaf
      (words [0xca1f20778041c0c3, 0x8a7429a89de1f847, 0x1f8c7c31e0b632d3, 0xa357cc8d321cc823,
      0x3fe8ee737b0de, 0x4187961d986b5871, 0x1f967e]))) (.leaf 0x671963d256c83220b47e31f0c087))
      (.fork (.leaf 0x20c16235883) (.leaf 0x187961155e545d11224014df13244c722e60b461f04107))))))

/-- A part of `db6_9`. -/
def db6_9_136 : Bank ℕ :=
  .fork db6_9_134 db6_9_135

/-- A part of `db6_9`. -/
def db6_9_137 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2018804) (.leaf 0x19aa61d984529d47d7))
      (.leaf 0x4430fe03ad0c5c2cc07ab)) (.fork (.fork (.leaf 0xd6130d4c2b)
      (.leaf 0x19a05d2161c3218c7e31d0a6b)) (.leaf 0x58f50083fc0c8620c87ca1f0c0cd))) (.fork (.fork
      (.fork (.leaf 0x15e31f4c7bf) (.leaf
      (words [0xd61f507cd1f100c1, 0xb442bc88c822447, 0x5e0c93320cc7b31c, 0xc584d5ed45a91433,
      0x62e58b1624588961, 0x66a99a46681])))
      (.leaf 0x83320c65d2161c464d1763cd4e9f30cca6027d48ae041c0cd)) (.fork (.leaf 0x1749410d001)
      (.leaf 0x187f5c3cf163b74db135d0c722d84b4f2d187cd1f04085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57695d8) (.leaf
      (words [0xeb1f8c7e01f28087, 0xcb6029d093b23d88, 0x69cc8c31f8c7c31c, 0x95878f163b94dfa3,
      0x87661b17565d4971, 0x1]))) (.leaf 0x3ce0f2e3c68f1037e0d5f27788b2)) (.fork (.fork
      (.leaf 0x113b3ba4ea1) (.leaf 0x11263c58dea3780da535d0d6030a87cd)) (.leaf 0x83359c066cc7e3)))
      (.fork (.fork (.fork (.leaf 0x3b3c9e1) (.leaf 0x174858a4de73780c903234c7c1f587c204200c1))
      (.leaf 0x176444b112a4000ffe3b44da435d8c7f2d307cc1f280c3)) (.fork (.leaf 0x176f545d4b3)
      (.leaf 0x19a061dd6123798daf3234c701f807c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35bcd6d) (.leaf 0x3218c8231ccaf21f847ca0304084)) (.leaf 0xdf437a8de030a4778)) (.fork
      (.fork (.leaf 0x7e6ccdf) (.leaf 0x620586c5c44df037a8de03240c8d321cc7c1f300c1))
      (.leaf 0x18945db9642463118a450d13244c0c891f640cd))) (.fork (.fork (.fork
      (.leaf 0x100f243c8b9) (.leaf 0xff03240c7e31f0af2))
      (.leaf 0x611d009323cc332d889db1f847cc1f107c2)) (.fork (.leaf 0x170f44e5127)
      (.leaf 0x61dd61757bd14041390444048ee83b98daf35b8c8c321cc472d80b4c231077b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x170f032c0c1) (.leaf 0x17563b10dfa3224c863208c7c31c8b892bc87d81f340c1))
      (.leaf
      (words [0x221c7e01f080c1, 0x8b4e29d094724289, 0xd597113698c8331f, 0x5620987861b97605,
      0xc27e69896624988, 0x2]))) (.fork (.leaf 0x188f3cc4edf)
      (.leaf 0x795599b5d257435d00ed037c0c8d3210b4c2988a6023ac7e11f2c7be1de00cd))) (.fork (.fork
      (.fork (.leaf 0xecf2d3cb07) (.leaf 0x17483240c7c31cc7c20304087)) (.leaf 0xde63788b8924c8806))
      (.fork (.leaf 0x1e715dbd73f) (.leaf 0x5d5d629576c8f723c08ee)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29f0a7a) (.leaf
      (words [0xa41e8877a1d6c753, 0xc8eb20cc7c11eb07, 0x1c0b492c449eb256, 0x83f48ecd3388c743,
      0x378464d0673fd4fd, 0x13ea4df1]))) (.leaf 0x15104f912b8337095b)) (.fork (.fork
      (.leaf 0x125331ecc51) (.leaf
      (words [0xd71f307c41f080c3, 0xb602d5ca601f807, 0x1e0c7330d4ba22e7, 0x23780c8231f0c7a3,
      0x123ff8ed937e8de, 0x66a98814139]))) (.leaf
      (words [0xd21f307ca0334085, 0x48ba22c07d91f507, 0xd30b432c74b0723d, 0x931e0c7130f8c352,
      0xe9f35e0d7235a8c8, 0x290073fd8f223b74, 0x4491122412101440, 0x61f58785c3d130])))) (.fork
      (.fork (.fork (.leaf 0x9f12314889) (.leaf 0x19a4667199a61fd8453234b6629887e0))
      (.leaf 0x30a0af2224082c2088750)) (.fork (.leaf 0x19a5412500f)
      (.leaf 0x19a3666d62b588961845a90133fc8c7430d4b8e2d8c7c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x67159c1) (.leaf
      (words [0xd71f2c7c21d400c1, 0x889120a08191f807, 0x7789c7251090823d, 0x82bd4a702980a5f2,
      0xb9c2d84b592d38b0, 0xcc7831c8c342e80, 0x37dcde0357cc9032, 0x445d0d0124020ff0,
      0x19b35d257]))) (.leaf 0x118435d4b1c27c08c4)) (.fork (.fork (.leaf 0x16433ce4ecb)
      (.leaf 0x668500435e0c7931c47cc)) (.leaf 0xb582d58b532d10b42))) (.fork (.fork (.fork
      (.leaf 0x4deca09) (.leaf
      (words [0xce1f081070304087, 0xa6a1f807de1f607, 0x230c7e31f0c732d8, 0x95884dea3798c903,
      0x797599c61b971]))) (.leaf 0x58b16225860c702d20b441f147c0)) (.fork (.leaf 0x1e73590d613)
      (.leaf 0x61dd86f5848df63798de131c493220607d70424084))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x414d04f) (.leaf
      (words [0xe01f707d51f140c3, 0x4bb32e7caf520a47, 0xb60ed3324cc8e31e, 0x85d4970f4048f393,
      0xc6830df92620575, 0x2]))) (.leaf 0x15105418d932ce0a0c)) (.fork (.fork (.leaf 0x170f36bcda5)
      (.leaf 0x66b55ed37c4c9020447d81f58109))
      (.leaf 0x7955896620987e61a98455cfd61e5794c882d8890020187e31ef80c1))) (.fork (.fork (.fork
      (.leaf 0x173f24c48f7) (.leaf 0x175358a50043fc0d783240c8d31c4af2))
      (.leaf 0x1268497925935f09fc)) (.fork (.leaf 0x188b460d133)
      (.leaf 0x66858775d317485c651303ff8ffa3b9c7d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b2c7c3) (.leaf 0x61b986a584c0cb)) (.leaf 0x19a361dc107)) (.fork
      (.leaf 0x15e54014ff1) (.leaf 0x5d24c7c))) (.fork (.fork (.fork (.leaf 0x5cc4b51)
      (.leaf 0x611cede3b68d643218c822d68b5627787e11f587d3)) (.leaf
      (words [0xde1f707530334085, 0x48c522b889120c87, 0xecca7d27a89e4254, 0x31f0c6f3124c332,
      0x43fc0ec535d0c9, 0xf163d464d11f4039, 0x19c666]))) (.fork (.leaf 0x1f8b61fd877)
      (.leaf 0x175745bcffc31f0c7a31e0c7231c094723d08ec206c7d71f300c1))))))

/-- A part of `db6_9`. -/
def db6_9_138 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90b)
      (.leaf 0xc923240c8c3218c822bd48290304087)) (.leaf 0x116e4108f162e48811)) (.fork (.fork
      (.leaf 0xffd31e4c3d) (.leaf
      (words [0xdc1f507cd1f107c2, 0x8b59242c7e21f807, 0x210c7a31ccb662d8, 0xe36bcda73590c893,
      0x43ff8eda3b4cec, 0x5c6512a4049]))) (.leaf 0x163d57bd1904628ff031f47c30334085))) (.fork
      (.fork (.fork (.leaf 0x187520447d7) (.leaf 0x19aa61d18455d0113140e0c911f5c0cd)) (.leaf
      (words [0x3327d490a1f780c1, 0x4e9f35b8c9331fcc, 0x871612464cf353b1, 0xc83199b95d9571b5,
      0x20c]))) (.fork (.leaf 0x187140f500b)
      (.leaf 0x171944850083ff8fcb3c5cece3a54dea3780c9130fcb621f807c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5db576b) (.leaf
      (words [0x823ec7d51f14087, 0xb432bd4a7425109, 0x1c4b632d80b4f2d3, 0xa37dcda7324cc793,
      0x7565d2d61e3c84df, 0x5588a620986b5da9, 0x1f9279]))) (.leaf 0x137449208ef)) (.fork (.fork
      (.leaf 0x15ed3ba4ec5) (.leaf 0xecb)) (.leaf 0x668973f37dca6a1f707be1dec107))) (.fork (.fork
      (.fork (.leaf 0x105129d49e9)
      (.leaf 0x66a99a558856133784c8d3218c7c31cca6a1f847d61f081080304087)) (.leaf
      (words [0xf323e08901f847cc, 0xcd6531ecb9c2d74a, 0x7bd5e53c28ee73b2, 0x85c4562158616125,
      0xe5561f187a61d975, 0x1]))) (.fork (.leaf 0x187558955e5)
      (.leaf 0x7955877404cfff3c38eda3b24de636c4d6e35a8d60324cc871f707c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3c4cf0f) (.leaf 0x3b78d5f3208c7c31d0af220a07e11f287c8041c084))
      (.leaf 0x66c99a86678c8d24387e2)) (.fork (.fork (.leaf 0x10393784d69)
      (.leaf 0x3ff8edd31fcb4c23fc7cf1f300c3))
      (.leaf 0x173f588961c4048c8530d4b6329849c923b47e11f587d21de00cd))) (.fork (.fork (.fork
      (.leaf 0x494c8f7) (.leaf 0x668174044ccc7431c8c472d10af229807d71f000c3))
      (.leaf 0x21f754555083fb0ec0364ca0e23b48c3221c8281f787d41f287b7)) (.fork (.leaf 0x17694645127)
      (.leaf 0x19a43798c911f807dc)))) (.fork (.fork (.fork (.fork (.leaf 0x9512094753)
      (.leaf 0x66a99a466818785d0d61c45a914335e0c893208c7b31ccaf223207d91f340c1)) (.leaf 0x44ecd77))
      (.fork (.leaf 0x11273ffcfcb) (.leaf 0x19ad413cdfa1f84108))) (.fork (.fork (.fork
      (.leaf 0x113b2d84b1d) (.leaf
      (words [0xca1f107c21dec0cb, 0xc7c31cca741f847, 0x47cde736c0d64321, 0xc5c4562a57bd12a4,
      0x18705d5974]))) (.leaf 0x67199c058f50673fc095b20c882d1f7c7c3)) (.fork (.leaf 0x19a161e5845)
      (.leaf
      (words [0x111f4c7cf1f300c1, 0xb8929a890424088, 0x788c7c31e8c7831c, 0x944ccffc37b0de63,
      0x87f61e176e5d9117, 0x1f896691]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e7cb9d) (.leaf
      (words [0x3d2d60b4424007c1, 0x4c8431f0c7a31c0c, 0xffa3b9cdb1336, 0x44481008401d0024,
      0x7625d7975c576d13, 0x6259]))) (.leaf 0x4e5938c4e093783620a03)) (.fork (.fork
      (.leaf 0x175f334cc79) (.leaf 0x66b58815d00df43240c862e787d71f140c3))
      (.leaf 0x66a19a66681884620187a6114c8323d88111f887e01f707ce1f0c753))) (.fork (.fork (.fork
      (.leaf 0xec523c48af) (.leaf
      (words [0x823a87e01f300c1, 0x8b4d2c74af529809, 0x21cc7f31e8b632d3, 0x8584912b379cc8d3,
      0x668187561b174]))) (.leaf 0x19b0621175858b0a71)) (.fork (.leaf 0x12b94635101)
      (.leaf 0x61cd1364028f263c70f123c38f0a3b70ed836bcc892d70b5a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40dc087) (.leaf 0x31f0c471f847c30304085)) (.leaf 0x58ad62125148ed)) (.fork
      (.leaf 0x17533c8ced7) (.leaf 0x171940090003b58ed437e8c8e31e4c712d88b4f2c247dd04200c1)))
      (.fork (.fork (.fork (.leaf 0x6214a75) (.leaf 0x66e57645c6cee73b5cd5f2c209de27708b222c00c1))
      (.leaf 0x17432e207cd030c085)) (.fork (.leaf 0x187f5d6570f)
      (.leaf 0x19a261dcde63244c7429808071f807d70304084))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12644989260497925c) (.leaf 0xdfb3578c8d31ecc732bd47e11f507cc030c087))
      (.leaf 0xd6427808b4)) (.fork (.fork (.leaf 0x831cdf7) (.leaf
      (words [0xe827708c222e8107, 0x8b4c2c68b1327b89, 0x5c8d6a3590c8931c, 0xe3f2cee13b70ecd3,
      0x5e544d104e4048ff, 0x6587861d986c5849, 0x66]))) (.leaf 0x3f2cd602d64af527708b01f5c0cd)))
      (.fork (.fork (.fork (.leaf 0x21f5256494f)
      (.leaf 0x79559b3625986d58a561757b4c8931cc7e11f607d61f507c2))
      (.leaf 0x5d817523ff8ee43798d7631f49db032c084)) (.fork (.leaf 0x1f97461d173)
      (.leaf 0x61dd0063fc8e973798daf3244c8631f0c4929809f51f5c7cf1f3077a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x44647bb) (.leaf 0x66856124478d783244c8531f0c472d5ca601f807d71f307c2030c085))
      (.leaf 0x3f2cc472c6caf5)) (.fork (.leaf 0x163d418cff1)
      (.leaf 0x171158ad61844c4c9331f4c711f307cb041c0c1))) (.fork (.fork (.fork
      (.leaf 0x18952ec4b57) (.leaf 0x19bc58e15db3b84ed33b34c7c31e8c782d387cf1f200c3))
      (.leaf 0x17685c64c8831f49001f707c31d4c0c1)) (.fork (.leaf 0x1f8966ad9a5)
      (.leaf 0x66ad8814644ff03798daf1f5c7cc1f04106))))))

/-- A part of `db6_9`. -/
def db6_9_139 : Bank ℕ :=
  .fork db6_9_137 db6_9_138

/-- A part of `db6_9`. -/
def db6_9_140 : Bank ℕ :=
  .fork db6_9_136 db6_9_139

/-- A part of `db6_9`. -/
def db6_9_141 : Bank ℕ :=
  .fork db6_9_133 db6_9_140

/-- A part of `db6_9`. -/
def db6_9_142 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d7075a)
      (.leaf 0x1e5f58ad61c58491343c98ecd35d0c8e3210c4930a8b1d251c8b42044107))
      (.leaf 0x20c9671d9ab)) (.fork (.fork (.leaf 0x19b92ea4b63) (.leaf
      (words [0xe11f547c91f147c2, 0xb4e29d0a6027707, 0x7e8d643240c872d8, 0x44010f163b84ed33,
      0x1e55620574]))) (.leaf 0x44a0ffc31f4c7a23d80c1))) (.fork (.fork (.fork (.leaf 0x45dc819)
      (.leaf
      (words [0xcc1f0c77a04240cb, 0x7de1f587d41f487, 0x42c90820647e21f8, 0xa311cb9e2e70b432,
      0xc893210c8231f0c7, 0x18de136c0da735e0, 0x5d5571944a911f40, 0xa6668d99b61a976a,
      0x1e5366ad9]))) (.leaf 0x100b3b70eda321cc822d60b56)) (.fork (.leaf 0x17194054ffb)
      (.leaf 0x31f0c7a31e08f71f3c0c3)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538f)
      (.leaf 0x625589137ecc8d321cc752d8c8ea1f847be041c0c3)) (.leaf 0x3248b6624387e2)) (.fork (.fork
      (.leaf 0x10053b6ce97) (.leaf
      (words [0xaf1f347c2041c0c3, 0xc863124b4c27848, 0xb9ced33b34de735d, 0x45d0562258716183,
      0x666d74]))) (.leaf 0x19a8668973f29a87d7))) (.fork (.fork (.fork (.leaf 0xc4727bc9c7)
      (.leaf 0x174d58a5006379cde03240c8d3224c7c2d647e11f587c2041c0c1))
      (.leaf 0x113b3a5cc352d847e1)) (.fork (.leaf 0x17614ac5257)
      (.leaf 0x7e7189a61dd8453798daf31f0c723118b5029807d91f0c085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31d4c71) (.leaf
      (words [0xcb1f08751041c0c1, 0x88f41f607d41f307, 0x234c8931f4c7431c, 0xc404900837e8d643,
      0x162]))) (.leaf 0x66a187c5d4162437c0a67)) (.fork (.fork (.leaf 0x6214c87) (.leaf
      (words [0xe23b07e21f747c2, 0xc7031b8b4d29849, 0xb98edc3b60d5e324, 0xf3cc4f2e3c28ee83,
      0x61ad7485d0d5e]))) (.leaf 0x10083fc0c8629807ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xf1524ec8b5) (.leaf 0xc8f2d60b4e2bc87c3))
      (.leaf 0x4488ff63b28c722d188301f047b81eb87a4)) (.fork (.leaf 0x15d9449d123)
      (.leaf 0x671d89561155e5464113a44d113044a8d7431c8b461f5c7c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x118f) (.leaf 0xdfa31cc1080304085)) (.leaf 0x7e25e5d2064807)) (.fork
      (.leaf 0x186b3c4cedd) (.leaf 0xc8731e8b4e24208ea1f2877b041c0c1))) (.fork (.fork (.fork
      (.leaf 0x20bf29eca71)
      (.leaf 0x8319f927e259b1668d89658a506237acd5f2e48b4f2d08a66277894522c87e3))
      (.leaf 0x794d9a866999a03780c7c29808f61f280c3)) (.fork (.leaf 0x19a15d2d71b)
      (.leaf 0x61dd622585cf2337c4de636c4d6429d47cc1f087c1041c087)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x27a49e5) (.leaf 0x189a44cd0644189060417900b3cd0bb020c80c1))
      (.leaf 0x7b61eb07a21de8751)) (.fork (.fork (.leaf 0x10553364c3d)
      (.leaf 0x19a03b94dfb3218c8231ccb602d307e01f647d61f507c2041c0c3))
      (.leaf 0x79d1e6a45a0de12e30a60))) (.fork (.fork (.fork (.leaf 0x19a520447df)
      (.leaf 0x3218c7c2bc87d6)) (.leaf 0xdef)) (.fork (.leaf 0x187f414d007)
      (.leaf 0x58acc74311cb522d30af3)))) (.fork (.fork (.fork (.fork (.leaf 0x6215883)
      (.leaf 0xaf21f84084)) (.leaf 0x199861b17403780a5d)) (.fork (.fork (.leaf 0x16233c5cec5)
      (.leaf 0x19a161d9845)) (.leaf 0x7e259a361e173f4024ff137d8d653240c8631c88c51f587c3))) (.fork
      (.fork (.fork (.leaf 0x44ec9ef)
      (.leaf 0x19aa668d88158a501240390043798c8d321cc7c31ec7cd04180c1))
      (.leaf 0x186c321ca601f747d51de40cd)) (.fork (.leaf 0x19a3587d5ed)
      (.leaf 0x188061f95e53b6cec93a5cdb13218c822e8cb5a2d147c3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3fe4ff1) (.leaf 0x83359b066a987661b18453218b572a1c8f423a88911f807de1f48752))
      (.leaf 0x8319f9a79b8ce1)) (.fork (.fork (.leaf 0x113136c4d79)
      (.leaf 0x19a74110ed33b14c901f547c9)) (.leaf 0x20c92e48b88256c890))) (.fork (.fork (.fork
      (.leaf 0x4f6494f) (.leaf 0x3240c892bc80c1)) (.leaf 0x541d3db)) (.fork (.leaf 0x186f4595131)
      (.leaf
      (words [0xd21f387cc1f007be, 0x9de1f8c7d61f507, 0xe70b922d80b4e2d1, 0x63210c4730d0ba02,
      0xde136bcd603578c8, 0x18f263b84ede3b28, 0x611d7495d0d04240, 0x66b19aa620d877]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2d947e1) (.leaf 0x44d500c4028ee03b78c85311c905030c085))
      (.leaf 0x66b0a752510818)) (.fork (.leaf 0x113b405cfcd) (.leaf
      (words [0x7120c07b81e900cb, 0xcdb035d0c863208c, 0xf70fcb3b78eb03a7, 0xf45c112a40290063,
      0x186])))) (.fork (.fork (.fork (.leaf 0x14b12d4cb3d) (.leaf 0x57bd12a35e4c8d3214c731f847c2))
      (.leaf
      (words [0xe21f807c3032c085, 0xcbb3277895b20b47, 0x38ccd43240c4730c, 0xf4050f3135d4d5e3,
      0x671963d464511]))) (.fork (.leaf 0x19c16255845)
      (.leaf 0x668571940e0ffb3b60ed03b10e973798da53238c7b311cb6227d07e01f34106))))))

/-- A part of `db6_9`. -/
def db6_9_143 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b3)
      (.leaf 0x620575344c10063fc8df73234c8530f4c292e787d7)) (.leaf 0x44b10003b50c7c2d407c9)) (.fork
      (.fork (.leaf 0xec531c4c33) (.leaf
      (words [0xf423b07d91f580c3, 0xb57242090023d88, 0x218c8531e4b662d8, 0x15c3d61d585cc933,
      0xe7479a9e6461e974, 0x1]))) (.leaf
      (words [0xb320b47cb1f0c0cd, 0x4ff03248c9031f4b, 0x26963d57b513a419, 0xc83199c467019b86,
      0x20c])))) (.fork (.fork (.fork (.leaf 0x17111f547cb) (.leaf
      (words [0xc81f107c204240c1, 0xca6023d88f41f647, 0x1f0c7b2d64b4e2d0, 0x58715ed3244c833,
      0x19a]))) (.leaf 0x590963837e0dee3790d7635b0d622d208f0)) (.fork (.leaf 0x1763416d001) (.leaf
      (words [0x4f1f34106032c084, 0xc7931d0c7130fcb, 0x4f4ffe3fe8fcb3b4, 0xe5c6561257bd1404,
      0x5d0173]))))) (.fork (.fork (.fork (.fork (.leaf 0x1642590163e58f163a)
      (.leaf 0x833d9bc66c19aa3c58ee53230b632d807dc))
      (.leaf 0x19c066d8df837b8de436ecd7635b0d622d80908)) (.fork (.fork (.leaf 0x13813b44eb3)
      (.leaf 0x6685134379cc701f307c2)) (.leaf 0x7e51f927e41637588d620587961c))) (.fork (.fork
      (.fork (.leaf 0xf2729d49df)
      (.leaf 0x669187861d186c5c3d6123234c8731ecc6e29807de1f4c7cd0304085))
      (.leaf 0x10093f2cc8c276c7e1)) (.fork (.leaf 0x174d58755d9)
      (.leaf 0x66e599b622988861b18473784c892e30b8a2980a5e24c87d9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37b4deb)
      (.leaf 0x626988d58a51393b84ea12e7cb5c2d10b422c6c90823188b222b87c91f040c3))
      (.leaf 0x13d04f193bc31747aa)) (.fork (.fork (.leaf 0xed936bcd61)
      (.leaf 0x187e5d20c9031f0b601f300c1)) (.leaf 0x10083fc0c861f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x44648c9) (.leaf
      (words [0x5824f48111f640c3, 0x8c7531c0c6e2e38b, 0x1900437c4de1321, 0x45a913544c90384,
      0xf9e66918735d3117, 0x1]))) (.leaf 0x611d7645d78ffe3b48b602d308fe1f847d81f3c7c5)) (.fork
      (.leaf 0x17474595127) (.leaf 0x61dd6123ff8fcd3798daf311c9f3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x622c0cb) (.leaf 0x797d9a366618815d2d70f3230c822d80b4d2998a601f4877904240c1))
      (.leaf 0x3ba8ee83b98ee4)) (.fork (.leaf 0x19a13c5cee9) (.leaf
      (words [0xc21f847d81f580cd, 0x4b532c689ea23b08, 0x594c8630a4b612d6, 0xb3b40ece3b10d723,
      0x71b58f95e54028fc, 0x19b96241])))) (.fork (.fork (.fork (.leaf 0xff12d0cb13)
      (.leaf 0x19a4668174937dcde029807e11f607d61f000c1))
      (.leaf 0x19c558f55ed44e8ff02ec883220b47c3)) (.fork (.leaf 0x1f955d8574d)
      (.leaf 0x61dcde636c4c9031f8c7c31e8c7231c07dc1f08085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d24b43) (.leaf 0x5da0c8d31e8b6323d88281f307ca1f200c1))
      (.leaf 0xc923220c7e31d09c7)) (.fork (.fork (.leaf 0x584cc75) (.leaf 0x5d20c9032187c41f08087))
      (.leaf 0x57b50134038ff037e8c7d1f2c7c304200cd))) (.fork (.fork (.fork (.leaf 0xb63242c893)
      (.leaf 0xc9031f0af21f080c1)) (.leaf 0x11364028ede3218b5a1f607d6)) (.fork
      (.leaf 0x19ab4145013) (.leaf 0x118b)))) (.fork (.fork (.fork (.fork (.leaf 0x830e0c1) (.leaf
      (words [0xd71f307bf041c0c1, 0xcb522d388f61f807, 0x7ecc8831f0c7330c, 0xe58f50123b98eda3,
      0x187]))) (.leaf 0x37d8dec3788c2b)) (.fork (.fork (.leaf 0x17453c44ed5) (.leaf 0x7d8))
      (.leaf 0x58ad62131c0b44))) (.fork (.fork (.fork (.leaf 0x588ca6b)
      (.leaf 0x57950123cb8ee83b68ec4324cc903230c863208c7831ccb641f807d71f3c0c1))
      (.leaf 0x668561f3fc0d6831c49f51f540c3)) (.fork (.leaf 0x1f9d58f561f) (.leaf
      (words [0x3223f881120187cc, 0xcc7f31c4b5329a89, 0x848dec3798de1321, 0x461dd62e58b16165,
      0x66b59a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x44cd131)
      (.leaf 0x3c98ec937e8d6531cc8b4)) (.leaf 0x1e7479a8de12e30a60)) (.fork (.fork
      (.leaf 0x186d3784daf) (.leaf 0x66c0c90)) (.leaf 0x173f5878d793118b6223d48ea1f5c0cd))) (.fork
      (.fork (.fork (.leaf 0x187724ec8ff) (.leaf 0xd783240af2)) (.leaf
      (words [0xae22487e11f3c7cc, 0x4b632c689e022c08, 0xb9cedf3b48d6530d, 0x75d9100f4018ffe3,
      0x66dd84]))) (.fork (.leaf 0x19a145c513d)
      (.leaf 0x66919a0667999c620d877585d5ef45a914044e9133324cc4723207dd1f607d6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ca4829) (.leaf 0x576d11e37e8c893218c8231f0af21f347c2))
      (.leaf 0x8319f9d7e259c666c59a3)) (.fork (.leaf 0x161740e4ff1)
      (.leaf 0x670189458fcce231e4c71))) (.fork (.fork (.fork (.leaf 0x17532e74b53)
      (.leaf 0x18765848de63240c8731c0b4429d08f51f8477b041c0c3))
      (.leaf 0x19c666f163d4010ffa3fc0ea1338cc2b279089220b47e31f0c087)) (.fork (.leaf 0x1fa1626587b)
      (.leaf 0x586d16a4478ff231b8b8e27cc7c5))))))

/-- A part of `db6_9`. -/
def db6_9_144 : Bank ℕ :=
  .fork db6_9_142 db6_9_143

/-- A part of `db6_9`. -/
def db6_9_145 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d7)
      (.leaf 0x7e25e5f37c0de1201c77b)) (.leaf 0xd7235a0d5e30a077b)) (.fork (.fork
      (.leaf 0x1f9d2ec4b93)
      (.leaf 0x620cee537ecc8c3218c843208c7c31ccb6024007e01f507ce1f107c2041c0c3))
      (.leaf 0x19c658f50083fc0c8620c882d1f707c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x14b71f4c7b5) (.leaf 0x15e544a912032147c3)) (.leaf 0x11903cd4ce32ec882d)) (.fork
      (.leaf 0x17494114ffd) (.leaf 0x3b80ede3b68c8530ccb59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x531d4c5) (.leaf 0xdfa31cc81b1f0477b))
      (.leaf 0x162c58896183380cd632b8ca43268c7123b87c2)) (.fork (.fork (.leaf 0x11313b6cea1)
      (.leaf 0x113435d0b581f347c50304085)) (.leaf 0x19a361b573f3230c892d647d61f10107))) (.fork
      (.fork (.fork (.leaf 0x3b2c9df) (.leaf 0x61fd87761b4c822d580c1))
      (.leaf 0x10093fc8c8d31fc9db1f847c5)) (.fork (.leaf 0x163d543d4a9)
      (.leaf 0x61dd11e3798daf31f4c723118085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3590d623580d5e) (.leaf 0xd5e3218c822bd48281f841070304087)) (.leaf 0x29d8a6c29889c7))
      (.fork (.fork (.leaf 0x19c5338cc91)
      (.leaf 0x1f89669199c66698755d5904e4020ff03b74c903238b63298c9081f700c1))
      (.leaf 0x171b3fc0edd31f4b0723d47cb1f0c75104200cd))) (.fork (.fork (.fork
      (.leaf 0x100524148b9) (.leaf 0x40390043fe8eda3b54d783234c4727c87c3))
      (.leaf 0x11324018eda3208b561f587d4)) (.fork (.leaf 0x161d45c5123) (.leaf 0x5cf96122d5ca61))))
      (.fork (.fork (.fork (.fork (.leaf 0x57640c1)
      (.leaf 0x19a461e17565d2162a37e8c913224c863208c722e247ca1f000c1))
      (.leaf 0x199861b17403780a60)) (.fork (.leaf 0x187f3c84edd) (.leaf 0x5c3d0053ff0ffa))) (.fork
      (.fork (.fork (.leaf 0xe972c4cb09)
      (.leaf 0x170f37e8d653218c8431ecc7329a893123d07d71f207c11dec75104240c1))
      (.leaf 0x666d89161cd760379ccd23224c71)) (.fork (.leaf 0x1e6b5d8573f)
      (.leaf 0x6114edb320c7e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a69)
      (.leaf 0x66f189a6241139403cd5f3348c8d3218c823124af5224483220a47d20304084))
      (.leaf 0x14e84ef12903780933)) (.fork (.fork (.leaf 0x45dcc47)
      (.leaf 0x1f8979558815d0562937e8c7f31e0b9c2d308eb20147cc1f040c3))
      (.leaf 0x668d73e4020ff03b70de23784c912d0ca6024c89081f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x20c920b4819) (.leaf 0x7e259a461e171135e0c8731f07d31f347c10304086))
      (.leaf 0x3b3cc7b2d3c9eb)) (.fork (.leaf 0x199b40fd00f) (.leaf 0x162b31d0c472d387e1030c087))))
      (.fork (.fork (.fork (.fork (.leaf 0x66cd9b1) (.leaf 0xdfa357cc7c2d80af20304084))
      (.leaf 0x1f907990cd7)) (.fork (.fork (.leaf 0x163d3cdcec5) (.leaf 0x6685998379c7cc))
      (.leaf 0x1875611d00e4000ffe3fe8ff0379cd642d58a7727989e423ec7e11f4c0c3))) (.fork (.fork (.fork
      (.leaf 0x498c9ff) (.leaf 0xede3b2cc862d687e11f607d61f4c0c1)) (.leaf
      (words [0xe63578c862e347d5, 0x8f383b90eca3b10d, 0x84913640f9038402, 0x961cd76958fd6165,
      0x189]))) (.fork (.leaf 0x1e6958d5617) (.leaf 0x17573784c7a31d0c7231c093123b081b1f000c1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x40fd03b) (.leaf 0x90123d08ea1f747d5))
      (.leaf 0x13e64f70d872cc0a04)) (.fork (.fork (.leaf 0x15ef36ecd9d) (.leaf 0xc902d80084))
      (.leaf 0x162b31f47c91f040c1))) (.fork (.fork (.fork (.leaf 0x163d25648eb)
      (.leaf 0x66c18815d6175637eca71)) (.leaf 0x151052c12b849a125e35f0cdc31f0b242a14a04256c8f5))
      (.fork (.leaf 0x187f45fd133) (.leaf
      (words [0x31206c7d91f307c8, 0xc742e48b622d109, 0x784daf3578c92321, 0xe41090063ff8f213,
      0x9ad620d8775c4504, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0xded204477b)
      (.leaf 0x61bcdfa3240c853208c7c31e8c73311caf21f887d81f080c3)) (.leaf 0x83220c667159b1)) (.fork
      (.leaf 0x15d93ff4ff3) (.leaf 0x1f897955999620586f5d61752321cc742d60b561f747cd1f000cb)))
      (.fork (.fork (.fork (.leaf 0x163d2ec4b43)
      (.leaf 0x57bd12a40490043ff8ffa3590c732d80b591f847c2))
      (.leaf 0x671963d3fc4c34256c90a20c882d1f8c7c3)) (.fork (.leaf 0x1e71625586d) (.leaf
      (words [0xd91f347c41f040c1, 0x4c7229c49f223ac7, 0xa5cdfb3248c7a31e, 0xb45c116c3ff0ff23,
      0x1f9e668574])))))))

/-- A part of `db6_9`. -/
def db6_9_146 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x240c901)
      (.leaf 0xc90323cc893208af50304087)) (.leaf 0x116640e8f0e2e28805)) (.fork (.fork
      (.leaf 0xff131d4c3d) (.leaf 0x5c44ffb3b78eda3218c822d68b561f607d6))
      (.leaf 0x176b59095ed3fc0f3535d0cdc324cc8631f4c6f2d088331f887cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x186b201c7d3)
      (.leaf 0x66858775d395ed464112c447cff235d0c8631f0b4d24047e01f387cc1f0c0c1))
      (.leaf 0x19c466c19a66649988530526e4501014324890b)) (.fork (.leaf 0x186f40fd005)
      (.leaf 0x101230d4b622c4c7e1)))) (.fork (.fork (.fork (.fork (.leaf 0x5d8d75f)
      (.leaf 0x66e176a4138f2137dcb9c2d3cb4829d0a7025108f020887d51f14753))
      (.leaf 0x11824158cd22e98825)) (.fork (.fork (.leaf 0x15e53b64ec5) (.leaf 0x1f080cd))
      (.leaf 0x66a97565cfd61e578d13b3208c7129d08ea1f847c20420086))) (.fork (.fork (.fork
      (.leaf 0x103d298c9e9) (.leaf 0x66999a25d3974a58a56225884dfa37b0de62e50a6a1f107c21dec107))
      (.leaf 0x100930d49db22447e1)) (.fork (.leaf 0x187558855e3) (.leaf
      (words [0x9e2d608111f707c3, 0x4de63694c8c31e4b, 0x4d11263ff0ff037c, 0xd669987f61dd7404,
      0x794d9a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b84edf) (.leaf
      (words [0x281f3c107030c084, 0x9dc24288f622f08, 0xd10b112bc8a7427c, 0x731fcc7831d0b482,
      0xa3ff0ffa357cc8, 0x17484051]))) (.leaf 0x621187a61c0c8524087d6)) (.fork (.fork
      (.leaf 0x100936c4d6b) (.leaf 0x401ce9f3240c7f31f07cf1f30084))
      (.leaf 0x17612d30b4523dc8321f387cc1d400cd))) (.fork (.fork (.fork (.leaf 0x1183253c8c3)
      (.leaf
      (words [0x23f87e01f780c3, 0x4b582d10b4329809, 0x248c903238c8d31f, 0x461a97405c44de03,
      0x1e6a79919a]))) (.leaf 0x16394af92512d249fe)) (.fork (.leaf 0x175345e512f)
      (.leaf 0x668d62157b47dd1f107c2)))) (.fork (.fork (.fork (.fork (.leaf 0x90b1f7c753)
      (.leaf 0x6684c90)) (.leaf 0x1f7c77b)) (.fork (.leaf 0x20c93cd4f21)
      (.leaf 0x184744e912a3590c8d321cc711f840cb))) (.fork (.fork (.fork (.leaf 0x112b2d3cb1d)
      (.leaf 0x19a05d24ffd3590c8329d07e01f080c1)) (.leaf
      (words [0x321f887df1f707c3, 0xc712ecc95b24288, 0x498ffa3cd4eea3ba, 0xd58d5191450113c4,
      0x671963]))) (.fork (.leaf 0x21f55da575f) (.leaf
      (words [0xde1f707cd0304086, 0xa6024c881920447, 0x1b8b9e2e70b632d1, 0x3240c7b31d4c703,
      0xe9737e8de63788ce, 0xe17554038ffc3fc8, 0x19b066b587f61]))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e60b962e50b92) (.leaf 0x3ba0edd3b50eca3580c342c20901))
      (.leaf 0x49a125e495124a35f09f9)) (.fork (.fork (.leaf 0x5d24c7f)
      (.leaf 0x18815d20c901f107c2)) (.leaf 0x10083b4cc863208c7931d0c721f707cb1f100cd))) (.fork
      (.fork (.fork (.leaf 0x3a9c8b1)
      (.leaf 0x7955747587d618576d17045a912c3fc0de735e0c7c2e50b531f387cc1f0c085))
      (.leaf 0x67019b635d8d6c2d80908)) (.fork (.leaf 0x20c9418504d)
      (.leaf 0x18775881134447904441010043fc0daf35d0c7030a4b4429ac9de1f587c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0xfff030c087) (.leaf
      (words [0xde1f507ca1f080c1, 0x8a7129ac8f6206c7, 0x488ff237d8c7c2e3, 0xc586d16f45a91244,
      0x7e257565d0961]))) (.leaf 0x19bf)) (.fork (.fork (.leaf 0x17533c94ed1) (.leaf 0x1754))
      (.leaf 0x184557951303b68ed83244c8e31c4b622d64b4d2d18b421f747d71f04107))) (.fork (.fork (.fork
      (.leaf 0x61d4a69) (.leaf 0x5d20c9031f0c7a31cc7d61f081070304087))
      (.leaf 0x668561f2d647d51f0c0c3)) (.fork (.leaf 0x18755d2d711)
      (.leaf 0x61dd6123798c711f847cc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x494524d)
      (.leaf 0x187661d1748587961c57b4dfa31cc7e11f247c1)) (.leaf 0x27209be222075c)) (.fork (.fork
      (.leaf 0x1f8b37dcded) (.leaf
      (words [0x783124b1d23108c2, 0x4de735d0c8831f0c, 0x4ccf0a3b9ced73b3, 0x862057405c6d1344,
      0x795599]))) (.leaf 0x18875da57555c3d64237ecc931f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x1e712564931) (.leaf 0xde02bc87c2)) (.leaf 0x117845b8de13118b1a27b88c2)) (.fork
      (.leaf 0x19c54645143) (.leaf 0x668517040f8f183798d6f2d9c8be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x412c81b) (.leaf
      (words [0xc61f5c7ca1f080c3, 0xb442c74af227c88, 0x218c7c31c8c702d6, 0xa448911e379cc913,
      0x9a3666d7445d0516, 0x66ad]))) (.leaf 0x19c666dcb61)) (.fork (.leaf 0x162f4134ff1)
      (.leaf 0x5c4562b44c0c7431c47cb041c0c1))) (.fork (.fork (.fork (.leaf 0x18832e7cb59)
      (.leaf 0x174832407e11f587cc1f107c2))
      (.leaf 0x671963d4020edc2d589eb256490120c882d1f587d21f0c0cd)) (.fork (.leaf 0x1e716705999)
      (.leaf
      (words [0x9e1f807d71f30106, 0x8daf3214c7e31f0b, 0xfc8ff03b68e97379, 0xb620571144c10063,
      0x19a])))))))

/-- A part of `db6_9`. -/
def db6_9_147 : Bank ℕ :=
  .fork db6_9_145 db6_9_146

/-- A part of `db6_9`. -/
def db6_9_148 : Bank ℕ :=
  .fork db6_9_144 db6_9_147

/-- A part of `db6_9`. -/
def db6_9_149 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f0c7c1)
      (.leaf 0x187658a8de631f4a74041c0cd)) (.leaf 0x20c97e75f89)) (.fork (.fork (.leaf 0x700cb9d)
      (.leaf 0x3b68ed035947e1)) (.leaf 0x40290084018ff136c49ea))) (.fork (.fork (.fork
      (.leaf 0x125f1f4c7a1) (.leaf 0x19a03218c843208c7c311caf21f587cc)) (.leaf 0x13d9)) (.fork
      (.leaf 0x173f40ecffd) (.leaf 0x44ec7e0)))) (.fork (.fork (.fork (.fork (.leaf 0x529d4a5)
      (.leaf 0x611504e3b74ecd37e8c8731ec8f822d08ae1f847cc041c0c3)) (.leaf 0x3798d6e3590106)) (.fork
      (.fork (.leaf 0x110d3ad4ea1) (.leaf 0x666d6121f08108))
      (.leaf 0x669986e5cfcc8c31c07e11f14107))) (.fork (.fork (.fork (.leaf 0x35dc9f5) (.leaf
      (words [0xd81f587c2041c0c1, 0xc9081f887de1f707, 0x234c7c31e8c7831c, 0xd58a561d585cc903,
      0x666186]))) (.leaf 0x15db4478ff23248c9031f8c7c31e07c5)) (.fork (.leaf 0x17194e55381)
      (.leaf 0x11333b68c863208c492c6c7d7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3248c903238c8c) (.leaf 0x3578c8d3218c8231ccaf520a07ca0304087))
      (.leaf 0x66b18805d5162837d0a77)) (.fork (.fork (.leaf 0x6684c8f)
      (.leaf 0x112a3fc8db035d0c6e3124b602d30b4224007d41f040cb)) (.leaf
      (words [0x191f707cb1f0c0cd, 0xca74298093122448, 0xd4ba02d10b1a29d, 0x73780c903218c823,
      0x123c64eea3ba0df, 0x6665])))) (.fork (.fork (.fork (.leaf 0xff123c48b9)
      (.leaf 0x3240c7c2d38af224200c1)) (.leaf 0x5d80d7635b0c7d1f200c3)) (.fork
      (.leaf 0x1613459d11f) (.leaf 0x18775848de636bcd743124084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x138b032c0a3)
      (.leaf 0x7e258785d0d629587113a37e8df73218c8231ccb632bc88c81f587cd1f080c1))
      (.leaf 0x1f89794c80f)) (.fork (.leaf 0x18753c5cedd)
      (.leaf 0x171144b912c40090003ff0c8e3208c7931c4b622d587e31f587d4030c087))) (.fork (.fork (.fork
      (.leaf 0xc7b2d3caf5) (.leaf
      (words [0xe01f5c7c9041c0c1, 0x88b2224081b1f8c7, 0xd3cb4c29a8a62277, 0xf31ccc292e20b612,
      0xd5f3248c90323cc7, 0x5d6213c70ed737c4, 0x7e259ac667199a5d, 0x20cc831a0c2])))
      (.leaf 0x668175f37c0c8931e4c712d3090823e88f41f547cf1f0c0c3)) (.fork (.leaf 0x1e535d3573f)
      (.leaf 0x10123f2ceda3b40d5e27787e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2824a05) (.leaf 0x113b4010d5f3348c8d31f4b582d58af529d08290304084))
      (.leaf 0x14a84df125031d08eb)) (.fork (.fork (.leaf 0x11313214c47)
      (.leaf 0x58a55d931f0c7a31e0c7329807dd1f5c7cc1f287c81f040c3))
      (.leaf 0x176e5d910003b50da731fcb512d380c3))) (.fork (.fork (.fork (.leaf 0x19c720cc7e3)
      (.leaf 0x670576b5c3d18c44990064010ffc3fc8da535e0bb020c87cd)) (.leaf 0xb1b2c44af3)) (.fork
      (.leaf 0x18954195005) (.leaf
      (words [0x6020387e004240c3, 0xc742e48b662d30a, 0x7a8de03234c7e31e, 0x65d4d74e5d2d6223,
      0x66c19a]))))) (.fork (.fork (.fork (.fork (.leaf 0x667d999) (.leaf
      (words [0xd71f3c7c1041c0c1, 0xa7427789081f747, 0xd0b632d80b562c2, 0xa357cc93320cc733,
      0x6124138ee63b90df, 0x61b5]))) (.leaf 0x4a9129a314c7a0)) (.fork (.fork (.leaf 0x16293c8cec5)
      (.leaf 0x7e259a161e574231f0c7a23f87d81f587cc)) (.leaf 0x66a173f3218a6a))) (.fork (.fork
      (.fork (.leaf 0x117d29dc9f3) (.leaf 0x1013323c7e1)) (.leaf 0x3fc8c7331248ec230c7c2)) (.fork
      (.leaf 0x19c158f55ed) (.leaf
      (words [0x3220447cf1f0c0c1, 0x8b9c2d60b4e27789, 0x578c923240c7f2e7, 0x937c4de63788d603,
      0x87745c0ff13c70ec, 0x66b59a461fd])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4025007)
      (.leaf 0x101232448ae1f80107)) (.leaf 0x418105635acb1027908b8)) (.fork (.fork
      (.leaf 0x4644d79) (.leaf 0x19b03b74c903234085)) (.leaf 0x66898765d2961e37a8a6a))) (.fork
      (.fork (.fork (.leaf 0x15db23dc8ed) (.leaf 0x1749587d00435e0c903234c71311cb942bc87e0)) (.leaf
      (words [0xe11f3c7c41f08778, 0xb4e2d24b07276c7, 0x57cc8d3210c352d6, 0x93cdcf2f3b48eca3,
      0x890611d76458d100, 0x66dd]))) (.fork (.leaf 0x187d45c5131)
      (.leaf 0x79558773b4cde636bcc7d31c8c4729807e01f5c7cc1f14085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3364827) (.leaf
      (words [0xe21f807d81f040c3, 0x90023b08c8201c7, 0x1e4c73311cc3f30a, 0x83214c8231f0c7a3,
      0x63a5cd783240c8, 0x7116a450d00c4029, 0x19a4666984758])))
      (.leaf 0x188061d8c8832147d81f5c0cb)) (.fork (.leaf 0x1391402cfe3) (.leaf
      (words [0x561f747d31f340cb, 0xcc883210c742d60b, 0xd597525c64db0369, 0xc83198815da97585,
      0x20c])))) (.fork (.fork (.fork (.leaf 0x16132e24b49)
      (.leaf 0x18815c65629584d5ed31f0b982e58b632d348f41f847c8))
      (.leaf 0x19c666f18974480d743240c7e31c4bb32d1095b1f787dc1f0c085)) (.fork (.leaf 0x1e5f620d86f)
      (.leaf 0x187758ad61e5848df737988191f347c4))))))

/-- A part of `db6_9`. -/
def db6_9_150 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23bc8eb)
      (.leaf 0x100e3a84d5e3224c843208c342d88b132bd48281f507cc0304087))
      (.leaf 0x44d900a3b78c862d687d5)) (.fork (.fork (.leaf 0xed9320cc35) (.leaf
      (words [0x4424048061f040c3, 0xcc732e48b0729a09, 0x8a504e3c58de2323, 0x461c18475d1162a5,
      0x1f8979559a]))) (.leaf 0x20cd832189a625188461f970f3b14df7320cc7d2e70a7023f87cb0334084)))
      (.fork (.fork (.fork (.leaf 0x1757206c7cb) (.leaf 0x3218c7c2bc87d61f080c1))
      (.leaf 0x5874ded)) (.fork (.leaf 0x1845404d005)
      (.leaf 0x171b58acfcb3a54d5e31fcc352d58b4e2c4c7cc1f08109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d3574b) (.leaf 0x4048ee63220c7e31cc7e01f607ce)) (.leaf 0x11123f987b9)) (.fork
      (.fork (.leaf 0x14bd3b84ec3)
      (.leaf 0x44d11293fc8d7835c8c8931b8c462d38b1a242c8fe23ac7d91f480c1)) (.leaf 0x11213b107c3)))
      (.fork (.fork (.fork (.leaf 0x400c9e9) (.leaf
      (words [0xbc1f587cf0304087, 0xb422c408f023b88, 0x218c7f31e8c3c2d8, 0x84050fff3fccece3,
      0x86e5d4571145d104, 0x188461c1])))
      (.leaf 0x66b17565d5162c37d8df42e70a7729d094423b47d51efc77b)) (.fork (.leaf 0x175758ad5db)
      (.leaf
      (words [0xc823188c21f780c1, 0x8d7531f4c74311c8, 0x595129447cdec379, 0x55d5d73f585d1704,
      0x9a4624987e61dd84, 0x1f9e7e25])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3afcebd)
      (.leaf
      (words [0xc61f847cf1f280c3, 0xcb522c6caf227988, 0xcbcede3b50d5f31f, 0x644a11264488fcb3,
      0x1764576d13]))) (.leaf 0x5d6174e5d10c7923e07cc)) (.fork (.fork (.leaf 0xfcb35ccd69)
      (.leaf 0x44d11203240c7e31f0b601f30084))
      (.leaf 0x173f4020ff03234c8931c8b0729847c41f087bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x113124148c7) (.leaf 0x44ccd783240c8631c0c6e2bc87c2)) (.leaf
      (words [0x4924048281f3c7c4, 0x8c8631c0c3d30d4b, 0xad8eb03ab0ea6334, 0x63f54f373b7cecd3,
      0xffd3fd8fec3fa8fe, 0x892584489067415c, 0x58e562c588937c49, 0x611d63f]))) (.fork
      (.leaf 0x174945c5129) (.leaf
      (words [0x342d4c9ea242c8bf, 0x4c9131c8c4730fcc, 0x18fff3fc4de6359, 0x958595e5403100a4,
      0x8775d3974c5d2171, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x7e2c109)
      (.leaf 0x669188161f58785d555db37b0b962d68b582d3cb4329a87c3)) (.leaf 0x53194c453014be)) (.fork
      (.leaf 0x1e553c54f13) (.leaf
      (words [0xe11f307ca1f140c3, 0xcc712d30a6023ac7, 0x48ed43b48c8d31f, 0x161d586f588512c4,
      0x1e5566c188])))) (.fork (.fork (.fork (.leaf 0x10132d8cb13)
      (.leaf 0xc8d31f4c782d307d71f300c1)) (.leaf 0x1066419105e2ecca8527949bd)) (.fork
      (.leaf 0x20c55d85753) (.leaf 0x3ff0ed03a5cc7b2d3c7cd)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d74b59) (.leaf
      (words [0xcb1de41070304087, 0x8b822448281f607, 0xc209c723d88ed22f, 0x630d0c2b2e7cb9c2,
      0xdf435a8d603224c8, 0x9105e3cbcec43a5c, 0x113b41]))) (.leaf 0x40490083ff8ff435a89e5)) (.fork
      (.fork (.leaf 0x1641338cc73) (.leaf 0x15db3b38eca31c8c6e2d18b421f347bf)) (.leaf
      (words [0xdd1f2c7be04180cd, 0xa60243890c23a87, 0x208c7e31e4b672d1, 0x45d2161c3b14dfa3,
      0x99e667187a61d175, 0x66ad9a86699])))) (.fork (.fork (.fork (.leaf 0x321c903)
      (.leaf 0x19a461d186c35e0c903234c7c2bc80c1)) (.leaf 0x189a6240daf35d8d6c2d70904)) (.fork
      (.leaf 0x19c1418d00f) (.leaf 0x187744d9134447904436bcc702d10a6b27787c21f00778)))) (.fork
      (.fork (.fork (.fork (.leaf 0xf0d) (.leaf
      (words [0xca1f08107032c084, 0xb0723d88ae1f807, 0x1f8c7c31e8c792d8, 0xf3238c8c3218c843,
      0x7485cf95d937e8d5, 0x61d186a5d59]))) (.leaf 0x959253c887)) (.fork (.fork
      (.leaf 0x17493c74ed3) (.leaf 0xc1)) (.leaf 0x19ab58acdfa31d0c712e8cb4920647c41efc107)))
      (.fork (.fork (.fork (.leaf 0x5d3ca6d) (.leaf 0x3780c8c2d80a6024c48051f4c0c1))
      (.leaf 0x161b576d16a45910024000ffa3fd8ff03c48c7930d4085)) (.fork (.leaf 0x186b5d0d70f)
      (.leaf 0x18775848de631c4c29))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45ad167)
      (.leaf 0x189a6250cd932249001f500c3)) (.leaf 0x1636588961858115fa4de924e3fd8eca)) (.fork
      (.fork (.leaf 0x19a137acdbb) (.leaf 0xb66)) (.leaf 0x10053b68d783238b621f740cd))) (.fork
      (.fork (.fork (.leaf 0x19a324ec909) (.leaf 0x17485878c903234af2)) (.leaf
      (words [0xc41f607d61f3c7cc, 0x4b602d3090123d88, 0x21cc7831d4c70312, 0x75d851333348c8e3,
      0x19aa625584]))) (.fork (.leaf 0x19b145f5143)
      (.leaf 0x61dd16e45b10003b50de635e4c9131fcc7c2d3c8ed1f300c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40147d5) (.leaf
      (words [0x6023f88ea1f300c3, 0xc8231b8b6229b0a, 0x8e0df437a8de0323, 0x861b986a5d3974c5,
      0x666d99]))) (.leaf 0x1e5524cc807)) (.fork (.leaf 0x16214124ff1)
      (.leaf 0x162b31d0c711f34107))) (.fork (.fork (.fork (.leaf 0x186f2e2cb59) (.leaf
      (words [0xcc1f207c41f080c3, 0x90a22c88b01f487, 0x1d4b4c2c209de277, 0x33b28df7357cc853,
      0x62e58b0f243b9ced, 0x66b58765d4d]))) (.leaf
      (words [0x2d1f787dc1f0c085, 0xbb3279095b20c88, 0xb58ed43b38d64324, 0xa3fd4f383b78edd3,
      0x120403500a4000ff, 0xf55e5576514044e9, 0x67199bc58]))) (.fork (.leaf 0x20cd6265887)
      (.leaf 0x187945d100537c4de636bcb982044106))))))

/-- A part of `db6_9`. -/
def db6_9_151 : Bank ℕ :=
  .fork db6_9_149 db6_9_150

/-- A part of `db6_9`. -/
def db6_9_152 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4827)
      (.leaf 0x19b8668187a5d4962058495ef3798c702d80a6b1f5c0cb)) (.leaf 0x4458fea3af8c662ce87b7))
      (.fork (.fork (.leaf 0xd893174c2b) (.leaf 0x19b8324cc8c1f787dc))
      (.leaf 0x626d87e5d595ef35e0ce33244959251490b23fc7c30334086))) (.fork (.fork (.fork
      (.leaf 0x1613201c7c5) (.leaf
      (words [0xd41f347c20304085, 0xcc472c74a601f587, 0x18de035e0c91320, 0x35cf962157b513a4,
      0x66ad9a]))) (.leaf 0x189a5da571959091933cd4edd3b38e9f27d49df)) (.fork (.leaf 0x1757414cffb)
      (.leaf 0x66ad75635e07cd04200c1)))) (.fork (.fork (.fork (.fork (.leaf 0x16245889620587961c)
      (.leaf
      (words [0x191f747d9041c087, 0x90823d88f422b88, 0xd8cb602d30af529d, 0x7324cc8531e4c732,
      0x70f37e8de736bcda, 0x4988a5da97445d05, 0x62])))
      (.leaf 0x12ba4ac0df837b8de435f4d7635b0d622c989fa)) (.fork (.fork (.leaf 0x124d3b24eab)
      (.leaf 0x19ab620562c44d0ee73b38d7431c8c7031b890123f87cd1f107c20304085))
      (.leaf 0x1e555cfd63d58a55ed37dcce03230c8925107e3))) (.fork (.fork (.fork (.leaf 0x3ba49df)
      (.leaf 0x19a261d974a5878de629a8a60)) (.leaf 0x4024ff231fcc70276c7e1)) (.fork
      (.leaf 0x20bf541d4fd) (.leaf 0x61dd6123798daf2d087c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3620d86) (.leaf 0xeca324cc8531ccb632d5caf527788291f887e01f281070304087))
      (.leaf 0xf223c60f0e30d48b0)) (.fork (.fork (.leaf 0x833cce1) (.leaf
      (words [0x4c1f307c30304085, 0x8de13234c872d80b, 0xd417485cf9624588, 0x9668d87561b17575,
      0x1f8]))) (.leaf 0x173f3b14de135e0c7a2d38b0722b81080334086))) (.fork (.fork (.fork
      (.leaf 0x103b24cc8bb) (.leaf 0x113a44ccc9232207e21f607cd030c085))
      (.leaf 0x100f3b94c352d8c90f)) (.fork (.leaf 0x171944ed127) (.leaf 0x18775848de636bc084))))
      (.fork (.fork (.fork (.fork (.leaf 0x174d04240c3)
      (.leaf 0x187a61d186d5d58dfa3244c863208c7c2bc8a6023147d81f587d21f340c1)) (.leaf
      (words [0x7423d87ca1f200c1, 0x8da6366cc7f2d10a, 0xd8174a5c3d63458a, 0x2625988562097645,
      0x20c]))) (.fork (.leaf 0x18973ce4ed9)
      (.leaf 0x7e79e745d4cdec37acce23378b942d30af429a08fa22408281f3877b041c0c3))) (.fork (.fork
      (.fork (.leaf 0xed92d74b07) (.leaf 0xffc3fc8e9731e87cd1f140c1)) (.leaf 0x29a493d2044751))
      (.fork (.leaf 0x1f895d4d749) (.leaf 0x66918785d216124048fcb36c4d5e320cc7231c0b5627787d7))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c70b1a)
      (.leaf 0x44ecd5f3218c822bc87d90304084)) (.leaf 0x1f787d41f287c01de875d)) (.fork (.fork
      (.leaf 0x13953234c5b) (.leaf
      (words [0xcc1f107c21ef8087, 0x8944203c8071f5c7, 0x1e8c7831ccb6029a, 0xa37dcdea3240c853,
      0x86f5d197445878df, 0x5599e667188161d9, 0x79])))
      (.leaf 0x19a141310133fc0f2235d4c8c3218c352d80b0722e87dd1f287c30334085))) (.fork (.fork (.fork
      (.leaf 0xa7d2544889) (.leaf 0x19a4578cc90321cc7c31e0c72311cb4d2d147e01f4c7c20304085))
      (.leaf 0x3b90eda3b40c332bc89db)) (.fork (.leaf 0x19a1410d015) (.leaf 0x162b588561831d07c5))))
      (.fork (.fork (.fork (.fork (.leaf 0x79cde71)
      (.leaf 0x8335f947e497615d14f2e3c74f123c28ed43b40ece37dcb9c29c094422c4824))
      (.leaf 0x66e0dbb2d8890a)) (.fork (.fork (.leaf 0x17113b74ed3)
      (.leaf 0x669162935d4c891f607cc)) (.leaf 0x2ecc94f2240750))) (.fork (.fork (.fork
      (.leaf 0x13e72a1ca05) (.leaf 0x17114014ed43b40c7c31e0b502d307c9))
      (.leaf 0x189a590914044e906441850113ce0d7635a4ce03124c3530acb132c1c7cf)) (.fork
      (.leaf 0x1f8958ad61d) (.leaf 0x19a43798c9124cc751))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x111a44611164451112) (.leaf
      (words [0xd21f307c11de80c3, 0x4a7420a07e11f587, 0x214c782d80b4c2bd, 0x13578c8d3220c863,
      0xcd6268ffe3c28ed, 0x2]))) (.leaf 0x176a5d80da52d388f6)) (.fork (.fork (.leaf 0x174937c4da5)
      (.leaf 0x66c17523240b60)) (.leaf 0x16285878c7223a87be))) (.fork (.fork (.fork
      (.leaf 0x174924ec8fb) (.leaf 0x175358a500435e0c903234af2))
      (.leaf 0x671d7695c653814af92b83b9ced13ae0ce2337095b243c8b5)) (.fork (.leaf 0x189b4645137)
      (.leaf 0x187757950003ff8ee737a8de63240c7c31c8c471f807cc030c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b5c7cd) (.leaf 0x5c3d12c3ff8d783234c8531fcc7a2d307d71f3c7cc1f280c3))
      (.leaf 0x3234c852d88b4e2d107e1)) (.fork (.leaf 0x15e54014ff7)
      (.leaf 0x162b31d0c711f347c4041c0cb))) (.fork (.fork (.fork (.leaf 0x17452e3cb51)
      (.leaf 0x58f8b5c2d1090423b08101f647c11dec75c1d480c3))
      (.leaf 0x19c658f511f3118bb327a895b20c882d1f8c7c3)) (.fork (.leaf 0x1f97622d875)
      (.leaf 0x17585d597445d08c7b23d47cf))))))

/-- A part of `db6_9`. -/
def db6_9_153 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x254094e) (.leaf 0x35c8d68357877a))
      (.leaf 0x117e4148f262e8881b)) (.fork (.fork (.leaf 0x1005321cc3f) (.leaf
      (words [0xd41f347c41f08107, 0x8a6a29849001f707, 0x210c7a31ccb612d5, 0x337c4d5f3240c893,
      0x61bd6134010ed]))) (.leaf 0x171958f50083fc0f213b9cc9131f08331f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x187f20647d9) (.leaf 0x66ad5ed44850383218c8331f0c7231c07d71f300c3))
      (.leaf 0x19c05d816343230b60242082820987ca1f0077a)) (.fork (.leaf 0x187b410d005)
      (.leaf 0x5c6562b3a84c7430fcc352d48b4f2c74af31f807cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61cd86d) (.leaf 0x3b94dfa3594c872bd47e0030c087)) (.leaf 0xee43b68ed035789dd)) (.fork
      (.fork (.leaf 0x16173c3cec9) (.leaf 0x6685748379cc8923f80cd)) (.leaf 0x66a173f29a8107)))
      (.fork (.fork (.fork (.leaf 0x111b284c9f5) (.leaf 0x17485870c903234c7c1f847c204200c1))
      (.leaf 0x3fecece31e0c492c6cb09)) (.fork (.leaf 0x187f58b55e5)
      (.leaf 0x61dd74e3fd4ec53798dae324cc871f8c7dc1f0c109))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c94f21) (.leaf 0xd5f321cc7c31d0af520a47e11f28107030c084)) (.leaf 0x74b9d247468caf))
      (.fork (.fork (.leaf 0x105337ecd6f) (.leaf 0xc9031f8c7c2d807cc))
      (.leaf 0x5cfcc883218c752d8ca6124148ed1f8c7e01f007bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x4ab494f) (.leaf 0x19ad5d5d71931f47dd)) (.leaf 0x138c4e0937b4dbcee73ae0d9328188b5))
      (.fork (.leaf 0x176f464512d) (.leaf 0x61dd6123ffcde636bcc7c311c7ca)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa69204475d) (.leaf
      (words [0xca1f147be1de80c1, 0x87e21f807d51f487, 0x4308fe23d88c6224, 0x22d80b45298090e2,
      0xc8231c0c6f2e50b6, 0x58dfb35d4c8c3224, 0x5d59754587913941, 0x6479559ad668599b,
      0x1e7479a9e]))) (.leaf 0x6684df1)) (.fork (.leaf 0x112b3ffcfcd)
      (.leaf 0x188144c112a3c8cf163b68daf35d0d5f320cc712d649051f5c085))) (.fork (.fork (.fork
      (.leaf 0x118d2ec4b1b)
      (.leaf 0x7e2599b611d75658a96173788db03210c732d8ca7429787d41f107c21dec0cb))
      (.leaf 0x671976b5c4563d3fc0d7830ac9bd256c83220b87e21f207c3)) (.fork (.leaf 0x19a161ed847)
      (.leaf 0x162931d0c7231c0a6b23c08ee1f107c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2eccbb1) (.leaf
      (words [0xd31f2c7a00304087, 0x88f522c483320947, 0xf98f2f3b5cc7e31e, 0x844490534000fec3,
      0x4ba52d1382464d11, 0x117305c9951753e9, 0x82fd89b5d8974e5d, 0x20cd])))
      (.leaf 0x14be52d14aa5280a11)) (.fork (.fork (.leaf 0x18453234c83)
      (.leaf 0x4138e97321cc7931c4c3529807dd1f347c01de40c3))
      (.leaf 0x66e59ab6664dfa3238c8c3220b441f287c81f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xecf23ec8af) (.leaf 0x20c27e59e6866f19a6624186c5d016165848de73234c7f29b0a6024307e0))
      (.leaf 0x118c4608d7535b0b1a27b88c2)) (.fork (.leaf 0x1399450d10f) (.leaf 0x5cf96122d64a61))))
      (.fork (.fork (.fork (.fork (.leaf 0x4154087) (.leaf 0xc8231f0af21f840c1))
      (.leaf 0x18965da963e)) (.fork (.leaf 0x176b3ce4ecf) (.leaf 0x1e5524f4819))) (.fork (.fork
      (.fork (.leaf 0x6684a69) (.leaf
      (words [0xcf1f087c1041c0c1, 0xcc7f31e8c731f5c7, 0xf2cee737e8c86320, 0xe404900e4020ffa3,
      0x9a66201613579504, 0x1]))) (.leaf
      (words [0xee1f747cd1f080c3, 0xde631d0c7223d08, 0x7bcee73b60eca3b1, 0x161cd7435c4562c5,
      0x19a]))) (.fork (.leaf 0x18855d4d711) (.leaf 0x112b31c47cd0304085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4ad52b1) (.leaf 0x66acc90)) (.leaf 0x2cd0a081ec00a3)) (.fork (.fork
      (.leaf 0xff53b14e95) (.leaf 0x7e2599b5d5574d5d217195764ee7379cb8a278493222d07ce1f08107))
      (.leaf 0x19995cfd7114014dec35e0c902d8c8eb1f887e01f5c108))) (.fork (.fork (.fork
      (.leaf 0xb1b27bc9bd) (.leaf 0x19a45d356294018de73780c903234c8931f0b581f587c204200c1))
      (.leaf 0x18475d810093c84de630d4b08276c7e11f307c2)) (.fork (.leaf 0x21f54635183)
      (.leaf 0x18775848de636bcc7c1f307c2)))) (.fork (.fork (.fork (.fork (.leaf 0x44b47cf) (.leaf
      (words [0x791f287c01de80c3, 0x96123244c8931f0c, 0x1e574c5d11742585, 0xa79919ab668d99b6,
      0x7e59e6]))) (.leaf 0x30fcc352c1caf5)) (.fork (.leaf 0x170f4024ffb) (.leaf
      (words [0xf22c0893041c0c3, 0x4c712c68af327709, 0xfe8ff03f2cf1231f, 0xb41390124010ffe3,
      0x199b61e513])))) (.fork (.fork (.fork (.leaf 0x199b2e2cb63) (.leaf 0x176031f8b511f380c3))
      (.leaf 0x15ed40590144038ff3)) (.fork (.leaf 0x1f9966f59a9)
      (.leaf 0x3248c8824208fe1f347c5))))))

/-- A part of `db6_9`. -/
def db6_9_154 : Bank ℕ :=
  .fork db6_9_152 db6_9_153

/-- A part of `db6_9`. -/
def db6_9_155 : Bank ℕ :=
  .fork db6_9_151 db6_9_154

/-- A part of `db6_9`. -/
def db6_9_156 : Bank ℕ :=
  .fork db6_9_148 db6_9_155

/-- A part of `db6_9`. -/
def db6_9_157 : Bank ℕ :=
  .fork db6_9_141 db6_9_156

/-- A part of `db6_9`. -/
def db6_9_158 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x19ab379881920407d7))
      (.leaf 0x20bf66dd9ad)) (.fork (.fork (.leaf 0x19ab2e74b67) (.leaf
      (words [0xc91f147c204200c3, 0xa7429847e11f307, 0x21cc7f31f0c6e2d3, 0x958a961e3c58c8d3,
      0xf9279559a3620987, 0x7e69])))
      (.leaf 0x5da10134020ff13ba8ede3b24d64321cb0827788fe1f8c7c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x45047e3) (.leaf 0x57b4ff135d0c9130a87e0)) (.leaf 0x9f427a89e0)) (.fork
      (.leaf 0x170f4015003)
      (.leaf 0x44c900e4010ffa3fc0fcb37e8d6a3580c7c31e0c7127a09de22bc7e104200c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e1d383) (.leaf 0x164258f0c8f31e0c722d30af524287e21f607d31f300c3))
      (.leaf 0xc882d709041f600cb)) (.fork (.fork (.leaf 0x10053b74e95) (.leaf
      (words [0xaf1f347c2041c0c3, 0xc6e3124b4c23188, 0xb40d743218c8231c, 0xc58616123c8cee73,
      0x1999588961]))) (.leaf 0x620187661b0c8623f87d2))) (.fork (.fork (.fork (.leaf 0xbb32a1c9bf)
      (.leaf 0x666174d58a4de03240c8d3224c7c2d647e11f587c2041c0c1)) (.leaf 0x44ed127)) (.fork
      (.leaf 0x163f4aed24d) (.leaf 0xc863210b582d5caf31f640cb))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31c4c6f)
      (.leaf 0x83320c666c19aa626963d58a500f35d0c733124bb320a47cc1f287c81f080c1))
      (.leaf 0x666186c5d016143780a63)) (.fork (.fork (.leaf 0x61d4c89)
      (.leaf 0x100e3fc0ed8321cc292d80a7429808ff1f747cd1f14107030c087))
      (.leaf 0x189a624188c32088fe1f480cd))) (.fork (.fork (.fork (.leaf 0xee524248af)
      (.leaf 0x61d561f45c0ffc3fc0d783240c712e50b642c74af227c89ee24f47e21f807c3))
      (.leaf 0x3b00eb63ab08b1)) (.fork (.leaf 0x15d944a511f) (.leaf 0x4178831)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45b4107) (.leaf 0xc872d84af21f840c3)) (.leaf 0xc7d2d480c3)) (.fork
      (.leaf 0x18453b94edb) (.leaf 0x31f8c7c31c47e1))) (.fork (.fork (.fork (.leaf 0x1e732a1ca5f)
      (.leaf 0x8310951251c8282064753)) (.leaf
      (words [0xd51f3c7c31de80c3, 0x8a7424008fa23d07, 0x1c4b622d80b4c29d, 0xa37c0c8c3224c7a3,
      0x9ad620175e5c4562, 0x1]))) (.fork (.leaf 0x19a35d2d719) (.leaf 0x79a1e645d8d745)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x277c9dd)
      (.leaf 0x113b3b78d5f3234c893208c732d64af520a47d80304087)) (.leaf 0x46390623cd8cde2ec882f))
      (.fork (.fork (.leaf 0x4104c3d) (.leaf 0xc903218c8431e8a6a29847d61f107c2))
      (.leaf 0x15082ce8a0e))) (.fork (.fork (.fork (.leaf 0x199b201c7df)
      (.leaf 0x66815ed3218c7c2bc87d6)) (.leaf 0x3b1490f23d88f4)) (.fork (.leaf 0x18814145005)
      (.leaf 0x171958ad1263fe8fcb3b38ea13a54c8630fcb522d38b071f807cc04180c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x620587f) (.leaf 0xdfa357caf224047e1041c084))
      (.leaf 0x1268497925435f09ff)) (.fork (.fork (.leaf 0x161f3c6cec5)
      (.leaf 0xde7320cc701f300cd)) (.leaf 0x797d88161b48ff))) (.fork (.fork (.fork
      (.leaf 0x44dc9f3) (.leaf 0xc8d1f84085)) (.leaf 0x3fc8c7331248c31f087c1)) (.fork
      (.leaf 0x199f584d5ef) (.leaf 0x170f3b6cec936b8c7e31f0c7a2d8890823f88ea1f487ce))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xfe43f88fe03f78fdc) (.leaf
      (words [0x7a1d6c753030c087, 0xc8251f347c41f047, 0xbd48eb22c489120c, 0x931d0c702ec4b492,
      0xeca3b20d643388c7, 0xb162258615d93cbc, 0x5dbd63658]))) (.leaf 0x20cc7e81e743374830)) (.fork
      (.fork (.leaf 0x1127369cd79) (.leaf 0xc9031f07cc))
      (.leaf 0x188d31e8c7030a4b622d30b421f8c7d70334087))) (.fork (.fork (.fork (.leaf 0x4e4c90f)
      (.leaf 0x11363b40d783234c86311cb5a27c87d81f587d31f0c0cd)) (.leaf
      (words [0x281f847d91f247b8, 0x88ff230c8b5221c8, 0xce0af3284ca10281, 0xd30f4c352d3cb492,
      0xeca3b24e97357cc8, 0x60fd23cdcee73b84, 0x44850673fd8fec3f, 0x6f496113944bd122,
      0x150853014b052953, 0xda57615901516543, 0x21f762458475]))) (.fork (.leaf 0x184544ed139)
      (.leaf 0x18775848fff3798daf31f0c47)))) (.fork (.fork (.fork (.fork (.leaf 0x2d4c7cd)
      (.leaf 0xc863208c7c2bc80c1)) (.leaf 0x19a35d2cdeb)) (.fork (.leaf 0x1143403cfcb)
      (.leaf 0x186e58ad61944a8c7431c4a6d2784107))) (.fork (.fork (.fork (.leaf 0x13852d4cb33)
      (.leaf
      (words [0xd91f507d21f307c2, 0x8c7325108eb1f847, 0x240c8d3218c8231e, 0xa37d0deb3788d5f3,
      0x124010ffe3c58df, 0x157505d397485d11, 0x7e25e5561e587661])))
      (.leaf 0x671963d464d120447d0024000fcb35d0ce331c4c472c7495b1f887c40334085)) (.fork
      (.leaf 0x19ab6215847) (.leaf 0x58a161e31d0c722d207cd1f100c1))))))

/-- A part of `db6_9`. -/
def db6_9_159 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22cc8af)
      (.leaf 0x62057535c3d13344c10063fc8eda3798daf3214c472e78b612c747d704180c3))
      (.leaf 0x4478ff23b18c6e2d087c3)) (.fork (.fork (.leaf 0xea13124c35)
      (.leaf 0x10123590c903218c792d80a601f587c41f08107)) (.leaf 0x57b4c923240c6f))) (.fork (.fork
      (.fork (.leaf 0x163d20b47bf)
      (.leaf 0x668171b4020ffb3ba0ea135e0c91320cc7c31ecaf229807d51f340c1))
      (.leaf 0x175658755e52d10a7429ac7d5)) (.fork (.leaf 0x175b4145001)
      (.leaf 0x113240490043ff8ffa3fd0ff035a8c903238c8c31f0c7230fc0cb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x163858d963458c9630) (.leaf
      (words [0xd61f507c21f040c3, 0x9081f807de1f647, 0x218c8231e4b602d3, 0x23b98dfa37c4d5e3,
      0x8705d3170f576d01, 0x79f8966919a26669, 0x7e])))
      (.leaf 0x18946228df837b8de436bcd7635b0d622d588fe)) (.fork (.fork (.leaf 0x136f3afceb5)
      (.leaf 0x6684de71f5c7c41f08087)) (.leaf 0x19a8668d86e5cfd62829d0a6a1f28107))) (.fork (.fork
      (.fork (.leaf 0xf1b29ac9e1) (.leaf 0x188458a4de03240c8d31f07c204240c1))
      (.leaf 0x4024c7f276c7e1)) (.fork (.leaf 0x1743585d5db)
      (.leaf 0x57650064010ff23ba0e973798daf3234c7d31c47e01f0c106))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3794de3) (.leaf
      (words [0xae20a07c91f04779, 0x4b112c208bc22c88, 0xe7cb9c2d8cb5c2d2, 0xa31d0c7030d0c2b2,
      0xdf436bcd753580c7, 0xa0ee13b78ec437dc, 0x3ff8ff53f48f2f3b, 0x184439108441100d,
      0x5622586112a44891, 0x26963f58d962c58a, 0x1e556]))) (.leaf 0x117a45c116631248c4)) (.fork
      (.fork (.leaf 0xecf3694d61) (.leaf 0x187e58acc903230c8731f0b601f300c1)) (.leaf
      (words [0xae1f8c7d81f580cd, 0x8c7a31b8b4e2c1c8, 0x870ec53798c93320, 0x461f98745cfd7195,
      0x199c666988])))) (.fork (.fork (.fork (.leaf 0x443c8c9) (.leaf 0x61d98745d2570f))
      (.leaf 0x184741890583ba0ee43b4ce9f31b8c462c689f5276c9bf22e87d61f487c5)) (.fork
      (.leaf 0x174145ad127) (.leaf 0x18775848ffe3b94de636bcd5e311c9f3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1875041c0cd) (.leaf 0x175637e8c893218c8231f0af21f080c1))
      (.leaf 0x625988c2d60900)) (.fork (.leaf 0x19a13c5cee7)
      (.leaf 0x79557495d0d70f44f51294048ed036b8c8d3224c7d31c4b4c23ac7e11f300cd))) (.fork (.fork
      (.fork (.leaf 0xfd52c94b11) (.leaf 0x171b40290083ff4da53590c8d23d47e1))
      (.leaf 0x20c9830de5558a4df43348a7025108ea20c880f)) (.fork (.leaf 0x1f975d7d749)
      (.leaf 0x66b59a461e174058b962c37b0c7929a894724f48f423b47c8)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2cfcb3b) (.leaf 0x4950c8d30ac9fc271c7d31e84779))
      (.leaf 0xb662d70b522d209bf)) (.fork (.fork (.leaf 0x584cc6f)
      (.leaf 0x19ad6219884620162e58b16123240c86320cc7d1f787dc1f5c0c3))
      (.leaf 0x4020ff03218c7c2d3ca601f747ca1f0c0cd))) (.fork (.fork (.fork (.leaf 0xb4f23dc893)
      (.leaf 0x61b0de0321ca6024240c1)) (.leaf 0x17605d7975c3cbced5)) (.fork (.leaf 0x19ab414d011)
      (.leaf 0x17565d04c7d04240c3)))) (.fork (.fork (.fork (.fork (.leaf 0x20c4830a0c082fa0bc)
      (.leaf
      (words [0xdd1f5c7c81f040c1, 0xb4d2c2081b1f807, 0x580c883218c7c30d, 0xe4048ee83b98dfb3,
      0x186c5c3d04]))) (.leaf 0xb9829ac107)) (.fork (.fork (.leaf 0x17433c2cecf) (.leaf 0xc7d))
      (.leaf 0xd643580c342c208af))) (.fork (.fork (.fork (.leaf 0x586ca61)
      (.leaf 0x621d70f44d913040290043230c7c31ecc731f347c21de81080304087))
      (.leaf 0x19a1587d61831c09f51f540c3)) (.fork (.leaf 0x1f9958e5625)
      (.leaf 0x18775848de63784c9031c4c291d44109))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44bd129) (.leaf
      (words [0xc11de0108030c087, 0x7e11f507d21f247, 0xd3cb4c2bc88ec20a, 0x53234c863214c732,
      0x89a5d90ee73b78d6, 0x8335]))) (.leaf 0x19c266e0dbb2d8890a)) (.fork (.fork
      (.leaf 0x184536e4daf) (.leaf 0x19b0379cc90))
      (.leaf 0x173f58a914135e4c492d8890f23d47dd1f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x186d24c48ff) (.leaf 0x5d2561f45c111f3fc4eda35e0b942d84af5))
      (.leaf 0x17643ff8ed235d8ce331f0c7a31e08fa1f300c3)) (.fork (.leaf 0x19a345c513b) (.leaf
      (words [0xe21f807dc1f3c106, 0xcc902e28b642d387, 0xfc8eda3798de1369, 0x44a8ffe3fe0ff63,
      0x73e5c65617459914, 0x199e66717465d11]))))) (.fork (.fork (.fork (.fork (.leaf 0x3c5480f)
      (.leaf 0x58495ef3244c893208c7c29807e01f587cd030c085)) (.leaf 0x1711576cda7)) (.fork
      (.leaf 0x15ed403cff7) (.leaf 0x5c44dfa3244c8e3224c8631e4c7130a0b622d5c7df1f34779041c0cb)))
      (.fork (.fork (.fork (.leaf 0x17532e8cb4d)
      (.leaf 0x19bc5d917195764f313b9ceca31cc8221f647c91f107c2))
      (.leaf 0x671963d27a895b20c882d1f8c7c3)) (.fork (.leaf 0x1fa1625d875) (.leaf
      (words [0x71f3c7c41d44085, 0x4c7c2e24a6020448, 0x121042404cde6324, 0x85d9174245e51314,
      0x66ad9a4666d87])))))))

/-- A part of `db6_9`. -/
def db6_9_160 : Bank ℕ :=
  .fork db6_9_158 db6_9_159

/-- A part of `db6_9`. -/
def db6_9_161 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f5c7d3)
      (.leaf 0x668187458a561237987d7)) (.leaf 0x27c89e8277875d)) (.fork (.fork
      (.leaf 0x1e732eccb8b) (.leaf 0x1719449cee83240b6427807dd))
      (.leaf 0x671963d4054ff03218b6220c882d1f0c0cd))) (.fork (.fork (.fork (.leaf 0x13eb20cc7b1)
      (.leaf
      (words [0xd31f307c81f0c0c3, 0x8b1d2bc87e01f587, 0x244c8631e0b5a2d5, 0xf57b513344bcd783,
      0x9a15db970f590961, 0x1]))) (.leaf 0x5da112c44a10003ff0ed41f2c0c1)) (.fork
      (.leaf 0x174d4104ffb) (.leaf 0x162b31d0b611f30107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52f54bb) (.leaf 0x7e2d04e3c84f1c3c48f0e37b0c33277493c2040107))
      (.leaf 0xce03358cae3290c9a29c8a6829789c7222075c)) (.fork (.fork (.leaf 0x112b3b4cea1)
      (.leaf 0x186d3780d7531c0c6e1f080cd)) (.leaf 0x5cfd71b3b94c8c27787e1))) (.fork (.fork (.fork
      (.leaf 0xeb3280c9db) (.leaf 0x5d21629379cde03240c8d31f0c731f587c204200c1)) (.leaf
      (words [0x352c409db1f84087, 0xecd3b28c8730f0c, 0x24ff93c98f163b9, 0x8587961c414904c4,
      0x668187661d174]))) (.fork (.leaf 0x21f74f9d3dd)
      (.leaf 0x1f8966918775d5974c5d0d73e5c6561c4478de6369cc7d31bcc492d0c931))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3388ce03378cdc)
      (.leaf 0x1740576d04e4020edb36b8c8d3218c8231ccb561f847cb1f080cd))
      (.leaf 0x19c2625976a58f8a87)) (.fork (.fork (.leaf 0x19b93354c8f) (.leaf 0x32407c2))
      (.leaf 0x19b06210ec531f4b0723d48ae1f2c751041c0c1))) (.fork (.fork (.fork (.leaf 0xffb23d48bf)
      (.leaf 0x15d944b0ffe35e0c8d31fcc472d307cf1f0c0c3)) (.leaf 0x44c9006321cc821f500cb)) (.fork
      (.leaf 0x161f45bd11f) (.leaf 0x18773b44daf3594c3c2d58a6b27a4087)))) (.fork (.fork (.fork
      (.fork (.leaf 0x53d4109) (.leaf 0x7e258825d5962e58b162a584cb8a29d077b)) (.leaf
      (words [0x8720447e01f300c3, 0x8a7429ac94724288, 0x364c9231e4b8b2d8, 0x658e56185848ded3,
      0x99b5d917595d2d74, 0x1e6d797d]))) (.fork (.leaf 0x18833c84ed9)
      (.leaf 0x58ad619324cc7e31f4c711f307c51dec107))) (.fork (.fork (.fork (.leaf 0x37c4b97)
      (.leaf 0x5d20c9031f0c7a31cc7cc1f081070304087)) (.leaf 0x82f8cd9299c94e2224822)) (.fork
      (.leaf 0x1e5f5d4d741) (.leaf 0x6114edb2d5c7e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29a4a67) (.leaf 0x35d0c492eccb42242890023d88c51f280c1))
      (.leaf 0x14bc4e412643220901)) (.fork (.fork (.leaf 0x113b3244c49)
      (.leaf 0x668174857b4c933218c8231e0c732d30a7429807d71dec0c3))
      (.leaf 0x66610083fc0df437a8de03244b4e29809081f787ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x1f9d20b480f) (.leaf 0x61b117035d4c8e3230c8729809f21f547c80304085))
      (.leaf 0x324cb631f787dc)) (.fork (.leaf 0x199940f500f) (.leaf 0x17495d04da72d4c109)))) (.fork
      (.fork (.fork (.fork (.leaf 0x66a59a7) (.leaf 0x3b90dfa357cc832d80af51f801070304084))
      (.leaf 0x1acc6b08c9b)) (.fork (.fork (.leaf 0x16373cbcecb) (.leaf 0x19a4379cc891f607cc))
      (.leaf 0x199e61c97465868de62988a60))) (.fork (.fork (.fork (.leaf 0x494c9fb)
      (.leaf 0x17483240c7c31cc7e11f081080304087))
      (.leaf 0x19b9668561f58591404050ee83784c712e287d51f140c3)) (.fork (.leaf 0x1e5f58ad617)
      (.leaf 0x7e259a461dd1704000ff53b14de636c4d6f3248c871f707c81f0c085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x103e40f103a40e1036) (.leaf
      (words [0x281f80779030c084, 0xcb482bd49c723b48, 0x1e4c7431c8b602d3, 0x43580c8e321cc823,
      0x9b35c3cf2f37d0d6, 0x1]))) (.leaf 0x12be4ad0d7d2ca89fe)) (.fork (.fork (.leaf 0x15db369cd9d)
      (.leaf 0x66c0c903234085))
      (.leaf 0x666573f5c6503e405d012401ceda35a0c8e320cc702d887e30334084))) (.fork (.fork (.fork
      (.leaf 0x161d24ec8f1) (.leaf 0x6664ff035e0c902bc87e2)) (.leaf
      (words [0xcf1ee07ae032c087, 0x48ec22c08931f587, 0xbd09db243c8f623d, 0x431ccc322d24b082,
      0xd5e3234c893218c8, 0x28ec936bcd753594, 0x3fe4ff63b7ced13b, 0xb76251634448910e, 0x19])))
      (.fork (.leaf 0x187d45d5139)
      (.leaf 0x620d8775d20ffe3798daf3244c84311cc3529ac9df1f807d91f30085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xdb11f5477b)
      (.leaf 0x186f6114dfa3240c883214c7c31e8c7831ccc472d8caf21f607ca1f080c3)) (.leaf 0x83220b882c))
      (.fork (.leaf 0x15db3fecff1)
      (.leaf 0x19a866997505d396213cb8f1a3b78ed83b4cc7130ccb091f347c5041c0cb))) (.fork (.fork (.fork
      (.leaf 0x162b2e7cb45) (.leaf 0x66a95ed3798c8d3224c8631cca741f847c41dec0c3)) (.leaf
      (words [0xe31f587d51f0c0cb, 0x890a22e88b822b87, 0xccb5827a89de276, 0xe3590c933210c493,
      0x94018edc3b60d6, 0xd913244b911f4029, 0x1894611d61244]))) (.fork (.leaf 0x1e6b623d873) (.leaf
      (words [0xf223ac7cd1f040c1, 0x4c722d0ca7129ac9, 0xa5cdfb31e8c7931d, 0xa5d2d17045b0ffc3,
      0x7e79f9])))))))

/-- A part of `db6_9`. -/
def db6_9_162 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x241090224008fe)
      (.leaf 0xc8f3224c822bd48280304087)) (.leaf 0x45010143ba0c902d907df)) (.fork (.fork
      (.leaf 0xfcb311cc3d) (.leaf 0x1e5557bcc9331ccb6624008f61f707c1))
      (.leaf 0x58f56344020ff032448331f787cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x176d20cc7cd)
      (.leaf 0x19a035bcc8631f0af21f580c1)) (.leaf 0x2ca89fe20cc829)) (.fork (.leaf 0x1847403d00d)
      (.leaf 0x5c6d62b3f2cc7430f0c352d58b4e2c407d71f307c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d6d757) (.leaf 0x3b94dfa321caf51f807dc030c087)) (.leaf 0x45910382e20807)) (.fork
      (.fork (.leaf 0x15db3b3cecb) (.leaf 0x5d317422e60b451f080cd)) (.leaf 0x19a861b973f29a8107)))
      (.fork (.fork (.fork (.leaf 0x405c9e9) (.leaf
      (words [0x8a2d3093b1f847c9, 0xd643234c782e48b, 0x290083c58f0e3b4, 0x95d0d71b44ed0124,
      0x669599]))) (.leaf 0x187c61e987661c987061b184558855ef57950524024c3f24048be22447e1)) (.fork
      (.leaf 0x186d584d5e5) (.leaf 0x66999a461e98785d617545d397445d00df131e4a671f307c8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b74edb)
      (.leaf 0x1845588cd64321ca741f847d51f24107032c084)) (.leaf 0x621187a61c0c8324087d6)) (.fork
      (.fork (.leaf 0xffb369cd6f) (.leaf 0x669987444d512935e4c9031f0b071f74084))
      (.leaf 0xec43220c863210c7a31c0c292d84b531f840cd))) (.fork (.fork (.fork (.leaf 0x1143243c8c9)
      (.leaf 0x187945d0ed937c4b9827c09c826f89052308890)) (.leaf
      (words [0xd91f247c41ee00cb, 0x90f23d88eb22d47, 0xd4b4f2d10af3284, 0x63234c8831ccc3d3,
      0xee13b34eca3a5cd7, 0x98fd83f48f373b9c, 0x415cff63fb0fea3f, 0x3658d12584489067,
      0x98945da576159016, 0x626]))) (.fork (.leaf 0x175345fd129)
      (.leaf 0x18774044ee73b80ede37a8d6a3240c7c31c8c4730d49e0032c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x8f71f2c753) (.leaf
      (words [0xd31f347c10304085, 0xa6a23208921f607, 0x1ecc472e28b4d29d, 0x935e0c903224c863,
      0x62c588561345a913, 0xa987e61e17585d0d, 0x7e25e5d66]))) (.leaf 0x79b1e6a79a1e64)) (.fork
      (.leaf 0x1f993cc4f1d) (.leaf 0x184744ed0124010ffe3fe8ff03f2cdfa321cc712c6890f04200cb)))
      (.fork (.fork (.fork (.leaf 0x11292d34b1b)
      (.leaf 0x5c4500e3ff4ff03cb8ee83b38dfa3240b572d387dd1f5c7c504200c1)) (.leaf 0x1f8924cc753))
      (.fork (.leaf 0x20cd5dbd759) (.leaf 0x18775848de63240c7e31f0c722d147cd)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e3cb89) (.leaf
      (words [0xd61f307cb1f00751, 0x48f423b07e11f607, 0xfcb4c2d0cb11251, 0x83b40d643234c783,
      0x62a44d1053404900, 0x184558b1]))) (.leaf 0x450113644b112235d89f1)) (.fork (.fork
      (.leaf 0x5d24c79) (.leaf 0x188237ecc8c321cb602d30a7423d87ce041c0c3))
      (.leaf 0x4020ff037d8c91320cc7c2d0ca601f747cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xe9722ec8b1) (.leaf
      (words [0x81f807cf1f0c0c1, 0xc7a2d8cb4e2d309, 0x7ecd783234c8731f, 0x61d586c44a511f3,
      0x19a]))) (.leaf 0x1fa07e58df02e58a6a)) (.fork (.leaf 0x1e6d417503f)
      (.leaf 0x61dd61f44d104441010043fc0daf35d0a6b27787d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fc4087) (.leaf 0x1e555d5d629576cc731f2c7c2)) (.leaf 0x6114db9)) (.fork (.fork
      (.leaf 0x17573c84ecf) (.leaf 0x175b)) (.leaf 0x5d2173e58acc7431c4b462d08a751f847c41f04107)))
      (.fork (.fork (.fork (.leaf 0x61c4a61) (.leaf 0x66a974a58a4c8731f07e01f080c1))
      (.leaf 0x19a1587c8f41f540c3)) (.fork (.leaf 0x18775d2d70f)
      (.leaf 0x187f3b90ed03798b9e0418087))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464518d)
      (.leaf 0x20cc37e8d5e3364c8d3218c822bd4a741f847d41f307c1030c087)) (.leaf 0x77a1d70752)) (.fork
      (.fork (.leaf 0x7994de7) (.leaf
      (words [0xb22e88b822d0753, 0xcc3f2c4ca6a27849, 0x1390073c98ecd379, 0x8620574058615ef4,
      0x199]))) (.leaf 0x5cfd61e2d888ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x1e5524f4933)
      (.leaf 0x189444c900636bcb5b2d600cb)) (.leaf
      (words [0x4c1f847d21f307c4, 0x4c8d3218c7330d4b, 0xb84ed43b48ecb359, 0xe4000ffe3c84ee73,
      0x611d61c44b104]))) (.fork (.leaf 0x19c1463513d)
      (.leaf 0x66918785d31043404cff53798c911f107c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40dc807) (.leaf 0x61bd16a3b64de72e389f027209be24148c2224075d)) (.leaf 0xcd83350cd2))
      (.fork (.leaf 0x162b4134ff1) (.leaf 0x5c4562b44c112a31d0c711f807cb041c0c1))) (.fork (.fork
      (.fork (.leaf 0x187d2e64b5d) (.leaf 0x20cd66b4df73378c8d2e70a702510908))
      (.leaf 0x19c658f495b20c882e1f807c3)) (.fork (.leaf 0x1e6566dd99b)
      (.leaf 0x1e645d3974c588961244c0de631f0c72201c7d71f3c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_163 : Bank ℕ :=
  .fork db6_9_161 db6_9_162

/-- A part of `db6_9`. -/
def db6_9_164 : Bank ℕ :=
  .fork db6_9_160 db6_9_163

/-- A part of `db6_9`. -/
def db6_9_165 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f107c21f007be)
      (.leaf 0x16295848de63210c7430a48191f5c0cd)) (.leaf 0x1f937995e55)) (.fork (.fork
      (.leaf 0x6fd4b8d) (.leaf
      (words [0x871f847c51d4c0c3, 0x8a60278494722bc8, 0xd64b482c1ca6a299, 0x13784ce03224c712,
      0x8905d4d7435c44ee, 0x1]))) (.leaf
      (words [0xf20a47cc1f0c0c1, 0x8c712d8cb582d589, 0x4cee83b74c8d31e, 0x6625184558f51344,
      0x189])))) (.fork (.fork (.fork (.leaf 0x12551f247a1) (.leaf 0xde132447e01f707d21f207be))
      (.leaf 0x1013402cc7930d4c29)) (.fork (.leaf 0x174140fcffb) (.leaf 0x5d5d62b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4fad3e5) (.leaf
      (words [0xdc1f547c51d4c0c3, 0xa70251090f20647, 0xd80b4f2d30af529d, 0xd321cc712e7cb9c2,
      0xdfa3364c923240c8, 0xf0f2e3c90ee73b84, 0x61d98475d9174e58, 0x1f9a66b199b])))
      (.leaf 0x20a07d81f107a603000a2)) (.fork (.fork (.leaf 0x10433c5ce95)
      (.leaf 0x666d7555c6562e58b1622587961c58616125764f263b9ceca3b10c702d108b4))
      (.leaf 0x5cfd71b44ecdfa3230c883218b4527789041f847d30420087))) (.fork (.fork (.fork
      (.leaf 0x35b49e9) (.leaf 0x174d58a4de73780c903234c8931f07e11f587c204200c1))
      (.leaf 0x15db40249db1f847c1)) (.fork (.leaf 0x15ed4e65375)
      (.leaf 0x3b68c863208c332d587d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c83)
      (.leaf 0x3578c8d3224c8631ccaf520a07d81f281070304087)) (.leaf 0x66b98825d5962a37d8a73)) (.fork
      (.fork (.leaf 0x6674c91) (.leaf 0x174832407c2)) (.leaf
      (words [0x191f707cb1f0c0cd, 0xa6024c48fe22448, 0x208ba02d10a7729d, 0x837dcde03240c863,
      0x62310123c64ee])))) (.fork (.fork (.fork (.leaf 0x3f8c8bf)
      (.leaf 0x61fd629578d12c44a10423fc0c923240c8731c48fa1f2c7c30304085))
      (.leaf 0x19b95d788281f7c7d3)) (.fork (.leaf 0x15ed44ed123)
      (.leaf 0x18775848de636bcd743124a6127a4084)))) (.fork (.fork (.fork (.fork (.leaf 0x4dbc0a5)
      (.leaf 0x4018ecf35e0c8d2d348fb0304085)) (.leaf 0x36940c3)) (.fork (.leaf 0x18793c54ed9)
      (.leaf 0x10024000ffc3c58ed63b50ed037c0de62e74b4f24240c3))) (.fork (.fork (.fork
      (.leaf 0xc672cecaf5) (.leaf 0x7e25629588494523c08ee))
      (.leaf 0x670589b5d7d7585d38de73224c7929808fa1f747d51f3c0c3)) (.fork (.leaf 0x19b75d7d719)
      (.leaf 0x61155ed405d012403100a4020ee43590c8c320cc7b31c0c6e2d809de1f747c5)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27ec9f9) (.leaf 0x118d2ecc8b822b8890))
      (.leaf 0x1118443910435d88c5)) (.fork (.fork (.leaf 0x112731e4c49) (.leaf
      (words [0xdc1f587c41f080c3, 0xb5629887e01f787, 0x214c732e64b662d6, 0xa3c60f163c50c863,
      0x87461c18455d0562, 0x75e5566a987861d9, 0x79]))) (.leaf 0x17643690c7f2d48b4c1f307ca1f200c3)))
      (.fork (.fork (.fork (.leaf 0x19b920947df) (.leaf 0x61b4c8704240c1))
      (.leaf 0x27809dc27688b4)) (.fork (.leaf 0x188d4165009)
      (.leaf 0x6691999611d7435c64db03240c8e3230c8431f4b632d808ea1f100cb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x626d897) (.leaf
      (words [0xfe22b88282064107, 0x8a74251090e24208, 0x1ccb9c2d98b602d5, 0xa37dcdb1324cc833,
      0x79c18774138df]))) (.leaf 0x3c80f1630cc8ae)) (.fork (.fork (.leaf 0x161d3c6cecd)
      (.leaf 0x1f300cd)) (.leaf 0x173f3cb8ece3b10d5e3218c7127787e11f58109))) (.fork (.fork (.fork
      (.leaf 0x117529b49f5) (.leaf
      (words [0xde1f081080304087, 0xcb6129d090f1f887, 0x218c8231f0c7a31c, 0x23b9cedb379cc8f3,
      0x144048f313c50f1, 0x5d3513b4059]))) (.leaf 0xece31e8c332c247cd)) (.fork
      (.leaf 0x19ab58a55ef) (.leaf
      (words [0xe01f707cc1f287c3, 0xc8c321cb602d487, 0xb48ece36b8c92324, 0x447cffc3c98f1c3,
      0x669171b5c3d12])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x400cfff)
      (.leaf 0x15db404900e4010ffe3fc0d643214c7330ac7cd1f080c3)) (.leaf 0x3cd8f2c357cb0827708b0))
      (.fork (.fork (.leaf 0x117f37ecd79) (.leaf 0x19b0667170f3b4cec53240c8d2d8c085))
      (.leaf 0x5cfd5e323d47d71efc0cd))) (.fork (.fork (.fork (.leaf 0x53ec947)
      (.leaf 0x199e66717535c64c8d243890c1f887e0))
      (.leaf 0x163f58b162258396044df12bb4488ff63cdcecd31d0c7023ac8b5)) (.fork (.leaf 0x187745d5131)
      (.leaf
      (words [0xc91f00779030c085, 0xcc3e23e88f81f807, 0xb98de135a8c70311, 0x40290003fd8f183,
      0x7465d1162157bd17, 0x794d7505d39]))))) (.fork (.fork (.fork (.fork (.leaf 0x32447e1)
      (.leaf 0x61bcdfa3240c853208c7c31e8c73311cb4e2bc87d81f287c21de80c3))
      (.leaf 0x1e743798de13388a6024c8805)) (.fork (.leaf 0x12bf419cfdb)
      (.leaf 0x7e25e55666586f37dc7dd1f287c0))) (.fork (.fork (.fork (.leaf 0x583cb49)
      (.leaf 0x5794daf321c7c41f08779)) (.leaf 0x19c658f4ce33248c9031f8c7431c4bb32d88b44)) (.fork
      (.leaf 0x1e5f620586b) (.leaf 0x61dd6123798c7b1f34106))))))

/-- A part of `db6_9`. -/
def db6_9_166 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c5)
      (.leaf 0x66816123798c822bc87d7)) (.leaf 0x44d900a3b78c862d687d3)) (.fork (.fork
      (.leaf 0xed93214c33) (.leaf 0x17413fecf12379cda73590b8e))
      (.leaf 0x671176558f563557b5190462913a44911223fd4ec531c47cb0334085))) (.fork (.fork (.fork
      (.leaf 0x1749203c7cd) (.leaf 0x66ad5db448904240e0ecf35b8c9131c8b4623ec7e01f04107))
      (.leaf 0x163c2d088ea)) (.fork (.leaf 0x176d419d001)
      (.leaf 0x66a971b3f2cc7e31e0c7430f0c352d34b101f30106)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d1d741) (.leaf 0x19b766cd75537ecda72d98b4c24388f4))
      (.leaf 0x83320c24140f2437dcd762e80a74)) (.fork (.fork (.leaf 0x14a73b34ec1)
      (.leaf 0x7cc1f107c2)) (.leaf 0x666d73f37e8d643234c711f84108))) (.fork (.fork (.fork
      (.leaf 0x3fdc9eb) (.leaf 0x17545c655ef578d0124010c8d31f0c7329d07e11f081080304087))
      (.leaf 0x113b3cb0ecb3590d602c209db23b48bc22c08912090779)) (.fork (.leaf 0x175558a55d9) (.leaf
      (words [0xe231f4c7424c87de, 0x913444c1129447cd, 0x5b1165450113a44d, 0x7464517f45d11704,
      0x87761a98455cfd61, 0x25e5f66918966249, 0x1f9e7e])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ab4eab) (.leaf 0x19c7545d4ae4df13783214c7431c0c282d248ed20cc7e11f047b8))
      (.leaf 0x58a161e5850c7323a87be)) (.fork (.fork (.leaf 0xf2337dcd61)
      (.leaf 0x66718746114c9031f0c7b30d4a6623e07dd1f30084))
      (.leaf 0x5cfd1234020ff03234c8931c8a6127787c41f087bf041c0cd))) (.fork (.fork (.fork
      (.leaf 0x113124148c3) (.leaf 0x5d49711379cd783248c903218c752bc890c1f807de1f5c0c3))
      (.leaf 0x11844160f2c2ea0828)) (.fork (.leaf 0x174b45d5127) (.leaf
      (words [0x3120448071f287c9, 0x4c7d311cb5329809, 0xb10de63784da7323, 0x6405100e3ffcff23,
      0x124448904a40fd01, 0x61612579516744a5, 0x5d3173e5c6561c58, 0xa4668188061f9878, 0x7e259])))))
      (.fork (.fork (.fork (.fork (.leaf 0x7494107) (.leaf 0xdfa3218c8231f0af21f600c1))
      (.leaf 0x4649190463118a)) (.fork (.leaf 0x19c13cd4ee5) (.leaf
      (words [0xf01f847ca1f247c5, 0x8b4c2d20a6024048, 0x7d0df0369cc872d5, 0xa5d7971958855e53,
      0x88161d586f61b176, 0x559c066c19aa6229, 0x79])))) (.fork (.fork (.fork (.leaf 0x100f2d8cb11)
      (.leaf 0x1f92622d756588504e4020f163b6cc923208c7e2d58a741f640c1)) (.leaf
      (words [0xdd1de47530424086, 0x4b60230c8b022487, 0x5e0d7535bccd430f, 0x6668113d4174f2d3,
      0x67019b066a99a]))) (.fork (.leaf 0x20bf5d85753) (.leaf
      (words [0xdc1f347be1d68752, 0xcb1d2bd49c71f7c7, 0x230c7b311cb9e2e4, 0x535e0ce03358c903,
      0xffc3fc8ed03798da, 0x3971b58a112640e0, 0x669987f61e97555d, 0x1e5374b9c02]))))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d64b57) (.leaf 0x137b4438fe23b34b491ec07ae))
      (.leaf 0xee23b60ece3b109df)) (.fork (.fork (.leaf 0x16373364c73)
      (.leaf 0x5d297403c98dfb3780d642e48b6129808901f340c3))
      (.leaf 0x4020ff03218c7d29807dd1f0c0cd))) (.fork (.fork (.fork (.leaf 0x31d48ef)
      (.leaf 0x1f9679a987f5d9575e58d0c7f)) (.leaf 0xd6a311cc3e2c749e622e8085)) (.fork
      (.leaf 0x19b7415d011) (.leaf 0x19a461e174c590963c37a8c7531c0c6e2d10a60204477b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3b440c1) (.leaf 0x161237ecc8331f4b4429d07d7041c0c1))
      (.leaf 0x1f9c7e48b9229ac93a)) (.fork (.fork (.leaf 0x17493c74ed1) (.leaf 0x66a999b))
      (.leaf 0x37e8c923238c8631d0c7130a4b622d80b522d087e21f747d71f10108))) (.fork (.fork (.fork
      (.leaf 0x5d24a67) (.leaf 0x1999585cc8c3220c7e31ccb602d387d81f380c1))
      (.leaf 0x19a157b4ff031c4b451f747c3)) (.fork (.leaf 0x20cd590562d)
      (.leaf 0x15ef44890124020d6f3580c712d80b4f2bcc9de27708b01f847dc))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x459d165) (.leaf
      (words [0xd61f487c1041c0c3, 0xa74242890822b87, 0x1fcc732d80b4f2d3, 0x137ecc8d3218c853,
      0x833189a5d90ed]))) (.leaf 0x832a0c037dcb9e29c8946)) (.fork (.fork (.leaf 0x6224daf)
      (.leaf 0x19a7)) (.leaf 0x5cfd13d31d47c50304085))) (.fork (.fork (.fork (.leaf 0x1897256c901)
      (.leaf 0x5d2161e3780c903234af2)) (.leaf 0x187c61e9876611d7585884c7b23e08f61f307ca)) (.fork
      (.leaf 0x19ab45fd141) (.leaf 0x187445c0daf321cc723118085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40047cd) (.leaf 0x668111f3244c863208c7c31c8c471f807d71f307c2030c085))
      (.leaf 0x794cde12e48a66)) (.fork (.leaf 0x161b40fcff9)
      (.leaf 0x19c05c3d64257b4da73388c7931c4b4c2d10b4324208f423c08ec))) (.fork (.fork (.fork
      (.leaf 0x6174b5d) (.leaf 0x19aa3208c7329d49de1f847d41f480cb)) (.leaf
      (words [0x5b1f787dc1f0c085, 0xcc9030acbb327909, 0xb58ed43b38d64338, 0xa3fe8ff53b78edd3,
      0x5ef450113a448100, 0x19c666f171958f5]))) (.fork (.leaf 0x20cd626d87f)
      (.leaf 0x66998825d6174e5d317115888c7c29d8a6923d07d71f3c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_167 : Bank ℕ :=
  .fork db6_9_165 db6_9_166

/-- A part of `db6_9`. -/
def db6_9_168 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x206c819) (.leaf 0x3b90edd32140c1))
      (.leaf 0x4450fe83af0c642ce07b5)) (.fork (.fork (.leaf 0xd753124c2b)
      (.leaf 0x5d6d629576d1273c80c732e707c2)) (.leaf 0x10104018ffc3fc8d6f))) (.fork (.fork (.fork
      (.leaf 0x1613201c7bf) (.leaf 0x5c6514044990063ff0ff23694d6f3240c8e27c87e21f807cd))
      (.leaf 0x35f4c5d314cc2b)) (.fork (.leaf 0x17534134ffb) (.leaf
      (words [0x572d3cb4624147c1, 0xce9735d0c722e78b, 0x90003ff0ff23b3, 0x1576d13440290044,
      0x19ab5d5571]))))) (.fork (.fork (.fork (.fork (.leaf 0x585d613) (.leaf
      (words [0xf422b88911f64107, 0xaf529d090e24208, 0x1e4c732d98b602d3, 0xe37e8da7324cc853,
      0x76a5d0570f585d04, 0x1e74624988a61c5]))) (.leaf 0x118c4608df837b8de435d4d6c3588b1a27b88c2))
      (.fork (.fork (.leaf 0x11713c64ea1) (.leaf 0x19aa379c7c41f080cd))
      (.leaf 0x66e59a361b573f32307d61f10107))) (.fork (.fork (.fork (.leaf 0x3b7c9df) (.leaf
      (words [0xec23ac7de1f340c1, 0xcc7531b8b582d108, 0x5d0ce03234c7c31e, 0x53ff0ff23a5cdf13,
      0x9a461fd7565c6d62, 0x1f9279d1]))) (.leaf 0x5d917603690d7631fcb4c1f307ca1f200c3)) (.fork
      (.leaf 0x189b545d4bd) (.leaf 0x450d11f35e0c462c6890c242890823f88f4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35e4d75) (.leaf 0xd5e3218c822bd47e11f2c1070304087))
      (.leaf 0xf203c58f0c30cc8ae)) (.fork (.fork (.leaf 0x831ccdd)
      (.leaf 0x61b175657bcc903234c8731f0b601f300c1)) (.leaf 0x19984020ff032187e31f0c0cd))) (.fork
      (.fork (.fork (.leaf 0x100f24248bf) (.leaf
      (words [0xde1f707ce1f30085, 0xc472d40a6127c87, 0xff4ffa3240c8c31f, 0x9585d12c40510043,
      0x669171]))) (.leaf 0x4048c8d2d847e1)) (.fork (.leaf 0x170f44cd129)
      (.leaf 0x18775d3104e41110123ff8ee53a84dea35bcc72311cc3f27cc9e81dec0cb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5cfc0c3) (.leaf 0x186d35d0c913208c282bc88fe23147cd1f000c1))
      (.leaf 0x5db976b5d916343698d9b31e8b441f280c1)) (.fork (.leaf 0x18953cdced9)
      (.leaf 0x20cc79d0ce23380cde2bcca5f224c887))) (.fork (.fork (.fork (.leaf 0xecf2d34b09) (.leaf
      (words [0xde1f707d31f340c1, 0xcc492d3890e24107, 0x7ecc933220c7c31e, 0xf450113a44a4ff23,
      0x66b19aa669186]))) (.leaf
      (words [0x1920447cf1d4c0c3, 0xc8ff23e88ec20b08, 0xd88b4429a8932242, 0x13224c7931c4b962,
      0x75f5d60dec3788de, 0x199a461e18735da1, 0x82f9fa07e71f9a67]))) (.fork (.leaf 0x1e735dad743)
      (.leaf 0x17545d28c7c31e8c7823d87cf1f200c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c20b06) (.leaf 0x188d44cd00a3fc8f2f3b78ec832189f027209be1f847cf1f107c2))
      (.leaf 0x1f787d41f287c01de875b)) (.fork (.fork (.leaf 0x136d3194c5b)
      (.leaf 0x1e5558a4df731cc7c41f087c0)) (.leaf 0x17525cf8c7d20447ca))) (.fork (.fork (.fork
      (.leaf 0xa6924f4889) (.leaf 0x17194500ecf3240c8e2d90b621f807df)) (.leaf 0x26fc94f2244823))
      (.fork (.leaf 0x19a1410d013) (.leaf 0x666d1703a84c8c31f0c7a311cc342d40b4c2bd4a6a1f840c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x7979e5c) (.leaf
      (words [0x191f5c7c1041c0cd, 0x4a7424208ae20a08, 0xe70b632d80b562bd, 0x13694c90320cc7c2,
      0x74a5d0104e37e8db, 0x6201]))) (.leaf 0x4ae0d7f2c909f8)) (.fork (.fork (.leaf 0x17113b6cecf)
      (.leaf 0x6690c8923f87d81f3c7cc)) (.leaf
      (words [0x6b23b07e11f280c3, 0xcc712d58b4329dca, 0x8715ed44d100f37e, 0x85d197445cf96285,
      0x9aa66818815d4974, 0x7955])))) (.fork (.fork (.fork (.leaf 0x4e64a09) (.leaf
      (words [0xc81de81070304084, 0x7e01f607d41f287, 0x1ecc732d88b4e2d3, 0x1584cd643230c883,
      0x9a3666d8875c6562, 0x66a9]))) (.leaf
      (words [0xf524c881b1f147c0, 0x4c702d48b5029d09, 0x76d1294138ffb378, 0x25d5974358616125,
      0x668588]))) (.fork (.leaf 0x1e7358fd617) (.leaf 0x11213fd4c71))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4195061) (.leaf 0x357cc822bc8084)) (.leaf 0x163e58d0d9b2d108ec))
      (.fork (.fork (.leaf 0x173f378cda5)
      (.leaf 0x7e259b066717523784d783240b8924c490e24308071dec085))
      (.leaf 0x1e555cfcb6220187e31f5c0cd))) (.fork (.fork (.fork (.leaf 0x174b24ec8f5)
      (.leaf 0x3780d783240af229807d4)) (.leaf
      (words [0xf522d48871f107b8, 0xc9db272495b243c8, 0x234c7030c8b532c1, 0x13b28d5e3388cdc3,
      0x1223fd8fec3fa8ed, 0xb94b14af926244bd, 0x87dd9c466dd8475d]))) (.fork (.leaf 0x189b4645131)
      (.leaf 0x171957b50003ff8ffa3b9c7c3)))) (.fork (.fork (.fork (.fork (.leaf 0x3b3c7cb) (.leaf
      (words [0xcc1f287c4030c085, 0xc9051f887e01f5c7, 0x214c7c31e8c472d8, 0x3fc0de135e0c903,
      0x8455d317465d1114, 0x667999c61bd]))) (.leaf 0x188061d986c3218c8223f87d2)) (.fork
      (.leaf 0x15e3401cff3) (.leaf 0x66c162b31d0c7123bc7cd1f107bf041c0cb))) (.fork (.fork (.fork
      (.leaf 0x17412e24b4d) (.leaf 0x19aa5d2d61c57b4c883218c7f31cca741f847d61f2477b041c0c3)) (.leaf
      (words [0x5b20c87e31f0c085, 0xcbb32e9c9ea27909, 0x5d0c6f3124c3d30c, 0x658f5193447cff03,
      0x19c]))) (.fork (.leaf 0x1f8961fd87d) (.leaf
      (words [0x1b201c7cc1f08751, 0x8c7029d094724208, 0x268c9131f0c7a31c, 0x13380cd632b8ca43,
      0xffc3fc8df63798db, 0x1877588961844c4])))))))

/-- A part of `db6_9`. -/
def db6_9_169 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a)
      (.leaf 0x1638323cc883208c70311cb612d58b452bd49de20a07ce0304087))
      (.leaf 0x117a4138f222e78819)) (.fork (.fork (.leaf 0x1005321cc3d)
      (.leaf 0x20c2671d9ac66a90623c90f1037dcd5f2d64b4f29d09de22c88191f8c7c1))
      (.leaf 0x199862518775db97685c450083fc0df437a8c912d388331f0c1060334084))) (.fork (.fork (.fork
      (.leaf 0x187f20647d5) (.leaf 0x6680c91320cc7c29807e01f587cd030c085))
      (.leaf 0x113444a912035d09f4)) (.fork (.leaf 0x1877411d005)
      (.leaf 0x171958acfcb3a84c7430fcc352d48b4f2c1c7e01f307c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61b586b) (.leaf 0x16123ba0ee637e8d65321cb602bd4a741f807dd1f54107030c087))
      (.leaf 0x54193da3348951)) (.fork (.fork (.leaf 0x16173c4cec5) (.leaf 0x1613))
      (.leaf 0x578cc89320890a23d88eb1f640c1))) (.fork (.fork (.fork (.leaf 0x105929f49e7)
      (.leaf 0x66a8c92321cc7c31d07cf041c0c1)) (.leaf 0x1009276c7e1)) (.fork (.leaf 0x187d58755e5)
      (.leaf 0x61dd74e404cff53b14de636c4c93321c7dc1f0c109))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c74f17) (.leaf 0x3b78d5f3208c7c2bc88281f847ca041c084)) (.leaf 0x66a99a06658c91))
      (.fork (.fork (.leaf 0x104937c4d6f) (.leaf 0x4480c9031f07cc))
      (.leaf 0x19a4585d5ef3248c9023b47de))) (.fork (.fork (.fork (.leaf 0x498c903)
      (.leaf 0x3240c862bc87c2)) (.leaf
      (words [0xba1ee07b01eb87a2, 0xc8281f787d41f247, 0xcc0a1323b48c3221, 0xb357ccde3198bb22,
      0x10c3fb0ec23b00d6, 0x214c052d94a24aed, 0x87dd769545950e54]))) (.fork (.leaf 0x176f4635127)
      (.leaf 0xfcb3b14af5)))) (.fork (.fork (.fork (.fork (.leaf 0xa0f1edc75d) (.leaf
      (words [0xe21f807d21f140c1, 0x8f623b08eb23187, 0xd5c9f224cc90e243, 0x93208c702e50b622,
      0x9a1666d05635d4c8, 0x20c27e25e6a7955]))) (.leaf 0x5c6cda7)) (.fork (.leaf 0x11273ff4fcd)
      (.leaf 0x5c6d13b40490083f2ced43590c7f31c4b502d38b1a243c7cc1f200c1))) (.fork (.fork (.fork
      (.leaf 0x11672e2cb1d) (.leaf 0x61e574b3b44c863210c782d80b421f847d41f100c3)) (.leaf
      (words [0xa1f887e01f707c3, 0x4c352eccb07256c9, 0xb58ed4338ccd431c, 0xa3ba0ee03b78ed83,
      0x8975908f353cb4ee, 0x6719]))) (.fork (.leaf 0x19a561d5845)
      (.leaf 0x5d6174e5d10c7e31f0c782d487ce1f300c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e8cb9f) (.leaf
      (words [0xca1f107c21de40c1, 0x88ba22448281f307, 0x40890023c08ee231, 0xb2c20a70271c90a2,
      0xc342e70b632d24b1, 0x88c8d31d0c703124, 0x3a84df735d0d6033, 0x2f3ba0ede3b20ec4,
      0x900f401cffa3f48f, 0x64114044e5136418, 0x658b162958896184, 0x8321e55626963])))
      (.leaf 0x53094b852b94a43648a0d)) (.fork (.fork (.leaf 0x17693374c79)
      (.leaf 0x6114c8630acb611f807d71f140c3)) (.leaf 0x4020ff03218c8329807cb1f0c0cd))) (.fork
      (.fork (.fork (.leaf 0xec523ac8b5) (.leaf 0x1875587cd753234c87311c7c30304085))
      (.leaf 0x15105418d9335d8d6c2ce0a0c)) (.fork (.leaf 0x138b44cd10b) (.leaf
      (words [0x7527a4819201c084, 0xb5a2d58b102bc8a, 0x224c7130f4c342d7, 0x13798de136bcd743,
      0x61244810083b70ea, 0x61dd]))))) (.fork (.fork (.fork (.fork (.leaf 0x10450424087) (.leaf
      (words [0xd41f287c21d440c1, 0x4a6b224c81b1f847, 0xe38b622d60af229c, 0xb45bd16a31f0c6e2,
      0xf895d59742587161, 0x1]))) (.leaf 0x58916225880a6d1f547bf1dec0c3)) (.fork
      (.leaf 0x17653cbced5) (.leaf 0x162b31d0c712d5cb4f2d08a75251c8eb20647d71f10108))) (.fork
      (.fork (.fork (.leaf 0x6674a61)
      (.leaf 0x5d2161241390124020ffa3f2cc9031f0c7a31cc7d71f3c7c2041c0c1)) (.leaf
      (words [0xee1f347c81f080c3, 0x8c7831d0c7223d08, 0xb90ed83b34de6357, 0x244d51273c38f0a3,
      0x61cd74358b162]))) (.fork (.leaf 0x18875d4d70f)
      (.leaf 0x5d41621586116f3ff0df631fcc71206c7e21f787d71f307c81de80c1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x49b5269) (.leaf
      (words [0x221f847d61f300c3, 0xb4c2bd4a6123d08, 0x218c8531e8c782d8, 0xe3c28ed13578c8d3,
      0x890611574c584cff, 0x20cc830999b6661]))) (.leaf 0x35b89ea22f8087)) (.fork (.fork
      (.leaf 0xfcd3a84e97) (.leaf 0x61d8c862e787d7032c087)) (.leaf 0x100535e0c8e2d887dd1f5c0cd)))
      (.fork (.fork (.fork (.leaf 0xb07276c9bd) (.leaf 0x1f387cc1f107c21de40c1))
      (.leaf 0x184758710093c84c8631f0c352c209f5276c7e11f307c2)) (.fork (.leaf 0x20bf460d179)
      (.leaf 0x66919a061e174c410d016405100e3fd4ec83798c9131c0c6e23b88b5201c7c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x449c7c9) (.leaf 0x3218c8231f0af21f307c2)) (.leaf 0xce23378cdc)) (.fork
      (.leaf 0x163d4184ff3) (.leaf 0x19b857b4c9331f4c7123ac7cc1f1477a041c0c3))) (.fork (.fork
      (.fork (.leaf 0x6624b65) (.leaf
      (words [0xd51f307c81f140c3, 0x4a6a29889001f847, 0x1e0b962d8cb582d3, 0xe5870dea31f0c7a3,
      0x86b6115752588161, 0x20c666a988161d9])))
      (.leaf 0x671576e5da15ed44d10143fc0f3831bcb642d80b4e24208321f607cc1f0c0c1)) (.fork
      (.leaf 0x1f9766dd9a1) (.leaf 0x19ab6204ff03798daf31187d71f30106))))))

/-- A part of `db6_9`. -/
def db6_9_170 : Bank ℕ :=
  .fork db6_9_168 db6_9_169

/-- A part of `db6_9`. -/
def db6_9_171 : Bank ℕ :=
  .fork db6_9_167 db6_9_170

/-- A part of `db6_9`. -/
def db6_9_172 : Bank ℕ :=
  .fork db6_9_164 db6_9_171

/-- A part of `db6_9`. -/
def db6_9_173 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e987a41e887a0)
      (.leaf 0x187458a96123798c7d31c4a7420647cc041c0cd)) (.leaf 0x20cd67159b1)) (.fork (.fork
      (.leaf 0x6b0cb8f) (.leaf 0x3cb8ee73b70ed83b50c7e31f0c6e2d588fa1f847c91f140c3))
      (.leaf 0x67199c558f50134020c8e2d889ea256483220b47e31f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x462c82f) (.leaf
      (words [0x51f807dd1f307c3, 0xcd783230c712d809, 0x10ff23fc0df136b, 0x544f113040290064,
      0x66ad87357bd5e]))) (.leaf 0x2d60b562d4cb49)) (.fork (.leaf 0x17194044ffd)
      (.leaf 0x611d62b3230c7431c4107)))) (.fork (.fork (.fork (.fork (.leaf 0x4e6d399)
      (.leaf 0x666d7585c4561237e8c8731ec8f81f300c3)) (.leaf 0x37c0b9829b0107)) (.fork (.fork
      (.leaf 0x100b3b64e97) (.leaf 0x379c7c204200c1))
      (.leaf 0x668d99b5cfcc8832189001f887e01f50779))) (.fork (.fork (.fork (.leaf 0xc5b280c9c7)
      (.leaf
      (words [0xd81f587c2041c0c1, 0x4c8931f0a6b1f847, 0x85d0103b68c90323, 0x861b574d58a561d5,
      0x199]))) (.leaf 0x184557b513b40e0ee53694c8d30d4b07276c9c724008911f8477904240c1)) (.fork
      (.leaf 0x176f4afd25b) (.leaf
      (words [0x4329809ee23087c2, 0x8d723244c6e3118b, 0x4c11244488ff2379, 0x8579513d44e11364,
      0x66918775d3174])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f4c79) (.leaf
      (words [0xd61f2077a04200c1, 0x8b4d2c207e11f607, 0x578c8631ecc342d6, 0xa58a8ede3b50d603,
      0x174]))) (.leaf 0x66a187c5d4162437c0a69)) (.fork (.fork (.leaf 0x188b334cc83)
      (.leaf 0x5d20c902d807c2)) (.leaf 0x19b0669999c3248c9024307e0))) (.fork (.fork (.fork
      (.leaf 0xfcb230c8b9) (.leaf 0x19b3621188258a4dfb3784c932d3cb4324c490e20607dc))
      (.leaf 0xd7635b0cdc3348c2b2bc89c6)) (.fork (.leaf 0x15e344c5121)
      (.leaf 0x61dd61244c8ed137c0de636bcc863208c3f2d609e91dec084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49540c1) (.leaf 0x40108c51f5c0cd)) (.leaf 0x590963e58e163458ad61e366cc75251c7be))
      (.fork (.leaf 0x18713c4cedf) (.leaf 0x31fcb4f1f3c0c3))) (.fork (.fork (.fork
      (.leaf 0xc332c1caf3) (.leaf 0x186d4014f12379cdb13590b8e)) (.leaf 0x186f611cc911f747d5))
      (.fork (.leaf 0x19ab5d5d719)
      (.leaf 0x579500e3b28db13590c8e320cc7b31b8b6227787de1f747d71f087c11de4087)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27ac9e9)
      (.leaf 0x20cc7e498825d5961e3348ba02d0caf529d089120a47be)) (.leaf 0x2848a0827f8889)) (.fork
      (.fork (.leaf 0x105f338cc3f)
      (.leaf 0x6244f2e3b84ed337dcba02e70b6329d0a70251089120647d91f04753)) (.leaf 0xd6e35a8d68)))
      (.fork (.fork (.fork (.leaf 0x19ab206c7dd)
      (.leaf 0x1f9279d187f5d3562537c4ce03234c7b31d4b4e2d20b4423d88f023b00c1))
      (.leaf 0x40410063ff0ff235bc9e4)) (.fork (.leaf 0x187f413500b)
      (.leaf 0x58acc74311cb522bcc7e1)))) (.fork (.fork (.fork (.fork (.leaf 0x623588b)
      (.leaf 0x104e37e8df73694c732e70b632d80b5929d08fa22b882820647cf1f04107))
      (.leaf 0x18825d5962a37d8a71)) (.fork (.fork (.leaf 0x161d3c74ec9) (.leaf 0x35d48fe1f300cd))
      (.leaf 0x5cfd71b3b10d5e3218c8431c4c3327d49de1f847d6))) (.fork (.fork (.fork (.leaf 0x44ec9f5)
      (.leaf 0x5d20c903234c7c1f080c1)) (.leaf 0x187661b4c8704240cd)) (.fork (.leaf 0x19a1587d5ef)
      (.leaf
      (words [0x3220607d91f487c3, 0x8c7c3118b622d109, 0x798de236b8c89320, 0x545c11323fc4f263,
      0x9b0621d87858815e, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fe4ff5) (.leaf
      (words [0x7a1d6c753030c087, 0xc8251f347c41f047, 0x9dc8eb22c489120c, 0x931d0c702d24af52,
      0xf2f3b28d643214c7, 0x614fa44d900e3fe8, 0x5c4563658b162258, 0x20cd82fd769])))
      (.leaf 0x82e209077b1d70752)) (.fork (.fork (.leaf 0x11653784d73)
      (.leaf 0x66c199c3240c8d29d08fe1f807ca))
      (.leaf 0x66cd73f578d13037e8df13590c8331c8b461f5c7bf04200cd))) (.fork (.fork (.fork
      (.leaf 0x52ac8f5) (.leaf 0x666d86c5d0d74029807d41f0077a))
      (.leaf 0x19bc5d90f2f3b28c7c31d49db1f847c4)) (.fork (.leaf 0x186b45ad133) (.leaf
      (words [0xea1f887e01f500c3, 0x4c4730d0b9c27788, 0x580d5e3240c8431f, 0x63b78eca3798db03,
      0x62c45c10384048f2, 0xd8475d557495d0d, 0x188462]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x31cc7c5) (.leaf 0x611514044c10064010ffc3fc8ff036bcd783240b641f807dd1f5c7cc))
      (.leaf 0x5d4ca74)) (.fork (.leaf 0x11794134fcb) (.leaf 0x162b5864c7431c4a6d2784107))) (.fork
      (.fork (.fork (.leaf 0x15d92d34b43)
      (.leaf 0x199b611d0003ff8d6f3590c8d3214c822e20b562c1c9de24c47e11f4c0cb))
      (.leaf 0x19c5464118c46290644050b6420c87dd)) (.fork (.leaf 0x1e5561ed86b) (.leaf
      (words [0xde1f487cd0418085, 0x881b203c7e21f807, 0x1ecc7231c0b942d8, 0x43798de136b8c8e3,
      0x9a161dd7565d2cec, 0x1])))))))

/-- A part of `db6_9`. -/
def db6_9_174 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f48bb)
      (.leaf 0x620575344c100637dcde636bcc8d3214c3d2e78b572bd49c71f5c085))
      (.leaf 0x44b90023b58c7e2d487cb)) (.fork (.fork (.leaf 0xecf31ecc33)
      (.leaf 0x3240c8631e4c352d80a601f587c41f08108)) (.leaf 0x163d4020ff032188321f0c0cd))) (.fork
      (.fork (.fork (.leaf 0x174120147c9) (.leaf 0x576d1223b3cd6e31c8b4623ec8c222407c1))
      (.leaf 0x584cde7)) (.fork (.leaf 0x17654175003)
      (.leaf 0x1e5566a19a6669187c61e987861157405c6561f576cde031f8c742d34a60)))) (.fork (.fork
      (.fork (.fork (.leaf 0x590563f) (.leaf 0x1e5566e0c8c31ccb6024008f61f887e01f707c2))
      (.leaf 0x79d1e6a3c40de135d8d6c2e30a60)) (.fork (.fork (.leaf 0x138f3b7ceb9)
      (.leaf 0x66ad9a32424819)) (.leaf 0x66a19a361b973f58a0a7429a8107))) (.fork (.fork (.fork
      (.leaf 0xfcb27bc9e5) (.leaf 0x17483780c903234c7c1f080c1))
      (.leaf 0x189058e505841590543fe4ee136c0d783248c7e24008b022b87d91f500cb)) (.fork
      (.leaf 0x174958955db) (.leaf 0x61dd6123798daf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37e8df837d8df4) (.leaf 0x830df923348c7330a0bb32e70af229c0829))
      (.leaf 0x58a96205858c6f23b07c0)) (.fork (.fork (.leaf 0xf0b379cd5f)
      (.leaf 0x176844acffc31f0b5027d07cb1f0c0c1)) (.leaf 0xc89242890823f88f11f640cd))) (.fork
      (.fork (.fork (.leaf 0x112723ec8c3) (.leaf 0x3240c8631c0af21f847c2))
      (.leaf 0x611d7645d790063ff8ee430d4b602c68b0727d49db1f847d61f307c5)) (.fork
      (.leaf 0x173f45ad129) (.leaf 0x18775848ffe3798daf311c9f3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6684107) (.leaf 0x37e8c863208c7c2bc87d81f080c1)) (.leaf 0x3ce8f383cd8f34)) (.fork
      (.leaf 0x19ad3c84ee5) (.leaf 0x58ad61c57b4ed03230c8731fcc2929807e11f30107))) (.fork (.fork
      (.fork (.leaf 0xffb2d34b13) (.leaf 0x19a05d24df7379cc8d31c89de1f847d91dec0c1))
      (.leaf 0x671563d57b4ff02d9095b20c882d1f747c3)) (.fork (.leaf 0x1f9d5dbd749) (.leaf
      (words [0xc81f087be1de8085, 0x8111f847d81f507, 0x220c7e31f0c7b31c, 0x37c4de63240c8e3,
      0x5db45d91263ff0ed, 0x617525d0162e58b1, 0x61e186f611575a5d, 0x66b59a4]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d48b502d38b4c) (.leaf
      (words [0xca1f207c21f040c1, 0x48281f607d61f307, 0xfc9e823d88ed224, 0x24020d6a3234c733,
      0x188c44cd01]))) (.leaf 0xc923220c7e31d09c9)) (.fork (.fork (.leaf 0x588cc73)
      (.leaf 0x17483240c861f107c2))
      (.leaf 0x189161b574937dcc832e80b562d38a7423f88f622447dd1f647cb1d4c0c1))) (.fork (.fork (.fork
      (.leaf 0xb9524f4893) (.leaf 0x45e117045b88c9)) (.leaf 0x189a6258df836c4d7635b0b5c2d608ff))
      (.fork (.leaf 0x19b14145017) (.leaf 0x44e113644c0c83311cb59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x833e0cd) (.leaf 0x61157405884de0298093124248f51f5c0cd))
      (.leaf 0x21f729f49bd2244889)) (.fork (.fork (.leaf 0x17473c4ced7) (.leaf 0x7d3))
      (.leaf 0x1e552514819))) (.fork (.fork (.fork (.leaf 0x58b4a77)
      (.leaf 0x666575537d0c8c2d80b562d08a702510805)) (.leaf 0x668561f31c4b4427d48f41f540c3)) (.fork
      (.leaf 0x1fa35905623) (.leaf 0x666cb881f84085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44dd135) (.leaf 0x20cc37e8d5e3364c7b31ccaf529d07e11f507cc030c087))
      (.leaf 0x79c9e68379cb8a2978932)) (.fork (.fork (.leaf 0x187737acdaf) (.leaf 0xc8f))
      (.leaf 0x3ba0c902d909e01f887dd1f5c0cd))) (.fork (.fork (.fork (.leaf 0x187f251c8ff)
      (.leaf 0x5c44c7d24047d5)) (.leaf
      (words [0xc41f607cc1f100cb, 0x890a23e08f623b08, 0x118c2a2d70b1a27b, 0x245f90383238c733,
      0x66617585d3961]))) (.fork (.leaf 0x19ad45dd13b)
      (.leaf 0x5c6513c4000ffe3fe8ee93230b6027c87dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fc47c1) (.leaf 0x19ab61a95ef4020edc3244c7c29807e01f587cd030c085))
      (.leaf 0xc871f507d2)) (.fork (.leaf 0x161b40ecff1) (.leaf 0x5c451264480ee4321cb4d1f340cb)))
      (.fork (.fork (.fork (.leaf 0x17612ea4b4f)
      (.leaf 0x5d20de63240c8730a4b4c29d07e11f307c41dec0c3)) (.leaf
      (words [0x3f27c07c31de4087, 0xcce33248c903124c, 0xb58ed43b38e97357, 0x43fe8ee03b78ed83,
      0x1204195014403900, 0x1571958f514044e9, 0x87d59c661]))) (.fork (.leaf 0x20bf623587f)
      (.leaf 0x1f8958491313798ce03244c7c201c7d71f3c751))))))

/-- A part of `db6_9`. -/
def db6_9_175 : Bank ℕ :=
  .fork db6_9_173 db6_9_174

/-- A part of `db6_9`. -/
def db6_9_176 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f8c7dd)
      (.leaf 0x1e6866f19b861e9878611562a5848ee63798c903230b9c2d80a741f5c77b))
      (.leaf 0x11043f60eac2ca07a1)) (.fork (.fork (.leaf 0x20c92ec4b9d)
      (.leaf 0x1e5566dd76457b50123cc4ee83b98ed33240c8431ccb601f507cd1f107c2))
      (.leaf 0x176831f4b4e1f280c1))) (.fork (.fork (.fork (.leaf 0x150920947b7)
      (.leaf 0x19a46669845324c7d31f387c4)) (.leaf 0x9ea22f4085)) (.fork (.leaf 0x1749410cfff)
      (.leaf 0x6681881464118a44e90063a5cd7431f0c7431c8b462d107d71f040c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5425507) (.leaf 0x104e3c84dfa37d0b072510818))
      (.leaf 0xf363cb0df837b8de435d8d6c3594b0827708b0)) (.fork (.fork (.leaf 0x11353b74ea1)
      (.leaf 0x11263c84dea3780da535d0d6030a87cd)) (.leaf 0x5cfcc8c3220b581f847c4))) (.fork (.fork
      (.fork (.leaf 0x3b3c9db) (.leaf
      (words [0x901f847d804200c1, 0x89de27708b422c08, 0x220c8431f0b9c2d5, 0xd37dcde73580c8d3,
      0xf263b74eda3b5cec, 0xc103640210043f2c, 0x587161257bd5e344, 0x7c61e986d5d51748, 0x61fd8])))
      (.leaf 0x187e61d1620587961c58490524024ff93240c7c31c0c6e30f48be)) (.fork (.leaf 0x175f541d4ad)
      (.leaf 0x61dd6123798daf323cc702d087e01f707c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35b8d6c35a8d68) (.leaf 0x3694c7f2d488fa20a47cf)) (.leaf 0xb9c2e48b882bcc890)) (.fork
      (.fork (.leaf 0x79accd9) (.leaf 0x61d986c5d5974857b4c903234a601f300c1))
      (.leaf 0x187c61e186d3ff0ff236b8d6f3224c7831b8c3d2c448fe201c7dc1f207be))) (.fork (.fork (.fork
      (.leaf 0x100523fc8bf) (.leaf 0x5c6514044cd010369cc933240c8c31ecb582d10af51f807c3))
      (.leaf 0x184744b10003ff8ed43b48d7635b0c8f31e0b622d5caf41f847cc1f107c2)) (.fork
      (.leaf 0x163d463511f) (.leaf 0x18775848daf3594c4729d09e91dec084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x587c107) (.leaf 0x19ab5c6561b3b38eca3b10df135e0c9123247e01f340c1))
      (.leaf 0x624188c36b8c8923f87d21d4c0cd)) (.fork (.leaf 0x187f3c84ee1) (.leaf
      (words [0xcc1f08779041c0c1, 0xc8eb1f887e01f387, 0x20cc7831c4c282d4, 0x43fd8ff03240c8e3,
      0x9a65d257435c4500, 0x1])))) (.fork (.fork (.fork (.leaf 0xebd2ce4b07)
      (.leaf 0x669199a5794edd3b10c923240c8c3218c7a31cc7e21f807d71f3c0c1))
      (.leaf 0x795587d61ccde63788b962e48b5d24c8806)) (.fork (.leaf 0x1e6d5d8d745) (.leaf
      (words [0xe01f787d8041c0c1, 0xc863214c782d807, 0x138ee537d8c90323, 0x2623584558a96124,
      0x19a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71) (.leaf
      (words [0xcc1f207c21ef80c1, 0x8fe23d88bb20a07, 0x7a09dd2428908240, 0xd3218c8430fcb632,
      0xede35a8c903238c8, 0xcd0124020f2f3ba0, 0x188d44]))) (.leaf 0x15064f692ae3348951)) (.fork
      (.fork (.leaf 0x1237316cc51) (.leaf
      (words [0x661f5c7c41f080c3, 0xc7330d4c282e88b, 0xb94c8231f0c7a31e, 0x344e90124038f263,
      0x79559b]))) (.leaf 0x10144028ff63694d7535a8c3e30acb0722e87cc1f28085))) (.fork (.fork (.fork
      (.leaf 0x9db22bc887) (.leaf 0x669187861d186c5848c8d321cb4e2d0ca6023d07de1f4c0c1))
      (.leaf 0x11213fd4ec5)) (.fork (.leaf 0x19a3411500f)
      (.leaf 0x668d99b58a16185848f133b20ec423a87c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x66f59b7) (.leaf
      (words [0xc11de41070334084, 0x7de1f747d71f087, 0x7849de256093c20b, 0x331f0c6e2d88a852,
      0xdb13590cdf3238c8, 0x69618576d00e3b28, 0x58fd629589162258, 0xc8669988061b1740, 0x20])))
      (.leaf 0x20c67e68ce1)) (.fork (.fork (.leaf 0x163f3ce4ec5) (.leaf 0xde723f87cc))
      (.leaf 0x189661d576a37ecde736bcda73380c8d31fcc712d60b5224008fa))) (.fork (.fork (.fork
      (.leaf 0x12b92a149f9) (.leaf
      (words [0xd21f307c81dec107, 0xcc732e50a7423f87, 0x88561337b0de231e, 0x3620987a5d397445,
      0x66999a]))) (.leaf
      (words [0x7127d47d51f140c3, 0x903e40f10383784c, 0x909638587d618585, 0x162697695d8975e5,
      0x20be79d19a]))) (.fork (.leaf 0x1e6b58dd61b)
      (.leaf 0x187761151203798c9131c4c29206c7c20304085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4125045) (.leaf 0x1711449d00e40090003590c8731e4c71030c087))
      (.leaf 0x13ea4f80d892cd0a08)) (.fork (.fork (.leaf 0x161d37c4d9b) (.leaf 0x35e0c90041c086))
      (.leaf 0x5cfd1314048b62206c7e31f5c0cd))) (.fork (.fork (.fork (.leaf 0x171924248f5)
      (.leaf 0x66c19aa320cc7d23f88ea1f487be041c0c3)) (.leaf 0x138544bcfe23ad8b531ec07ae)) (.fork
      (.leaf 0x188b4615131) (.leaf 0x187758710133798c9131f0c72311c7e01f607c3030c085)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3b047bb)
      (.leaf 0x5c4512c403100a3fc0d783234c8531f0c7a311c90523d07e01f307cb030c085))
      (.leaf 0x199d2978a5c)) (.fork (.leaf 0x15d93fecff7) (.leaf
      (words [0xdd1f347c5041c084, 0xc712c74a6b23ac7, 0x4a4ffb3b10c9031d, 0x161d57585d496194,
      0x7e2588])))) (.fork (.fork (.fork (.leaf 0x17192d84b4d) (.leaf 0xc7329d07d51efc77b041c0c3))
      (.leaf 0x671963d3fc495b20c882d1f8c7c3)) (.fork (.leaf 0x1f89620d875)
      (.leaf 0x162b5878c7531c081b1f087be))))))

/-- A part of `db6_9`. -/
def db6_9_177 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x242c909)
      (.leaf 0x3248c903230c863208c472bd48290304087)) (.leaf 0x116a40f8f122e38807)) (.fork (.fork
      (.leaf 0xff531c4c3f) (.leaf 0xdaf3224b571f107c21de40cb))
      (.leaf 0x19c1626d87a61d176b5d217113590c7d2e7c8191f4c7cb0304084))) (.fork (.fork (.fork
      (.leaf 0x187520447d3) (.leaf 0x20cc831999961f97585c6561d578cc933230c7b31ccb6023d47d71f300c1))
      (.leaf 0x19c458f55ed464d14044e911f)) (.fork (.leaf 0x186d40e5007) (.leaf
      (words [0x132bcc7d704180cd, 0xcc352d88b522d30b, 0xf2ced036c4c7430f, 0x25d2170f3ff8ffa3,
      0x175]))))) (.fork (.fork (.fork (.fork (.leaf 0x5d95763) (.leaf
      (words [0xd51f14753030c087, 0x94424208191f807, 0xd58b4c2bd4a7429c, 0x93c84ee637dcb602,
      0x88261d574158795d, 0x7e49]))) (.leaf 0x118a4178831)) (.fork (.fork (.leaf 0x15e53b74ec9)
      (.leaf 0x7c1)) (.leaf 0x5cfd13644c111e3234c7029d07e11f007bf))) (.fork (.fork (.fork
      (.leaf 0x104729ac9e9) (.leaf 0x4020edc3224c821f640c1)) (.leaf
      (words [0xdb24048b91f307c2, 0xc893218c7e2d109, 0xba0ee43b20c92324, 0x1576511e3ff8f383,
      0x171]))) (.fork (.leaf 0x187d58755e3) (.leaf 0x1f89794d04840e0f1c37c4a6d2998109))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3bacee5) (.leaf 0x1845379cc8d321c90a1f787d51f240c3))
      (.leaf 0x620987861b8c8924007d4)) (.fork (.fork (.leaf 0x101336ecd6b)
      (.leaf 0x4480c9031f0b601f30084)) (.leaf 0x10084010ff031f4c782d8cb4c2d14af327787e11f300cd)))
      (.fork (.fork (.fork (.leaf 0x49248ed) (.leaf 0x576cc7d23a87be041c0c3)) (.leaf
      (words [0xc322d48331f847d9, 0xcb492bcc8ff23b48, 0x234c8830f4c352d3, 0xd3b28e973370cd43,
      0xfd23cdcee73b84ec, 0xd8fec3fa8fe63f60, 0x4489121419d0573f, 0x364ae918544e512f,
      0x21f7625d8475d856]))) (.fork (.leaf 0x17654615127) (.leaf 0x19a140f90113798d6f30f48be))))
      (.fork (.fork (.fork (.fork (.leaf 0x93d2044753)
      (.leaf 0x6690c903218c8231f0c732bc87d81f080c1)) (.leaf 0x404cd6b)) (.fork
      (.leaf 0x11213fc4fcb) (.leaf
      (words [0xe11f307c81ef80c3, 0x8b522c1ca7723b07, 0x788c8d31fcb582d5, 0x63fc0ed037ecdf03,
      0x88161d586a4488ff, 0x1])))) (.fork (.fork (.fork (.leaf 0x11312d74b1d)
      (.leaf 0x668174944a50043fc0c8329d09de1f807d71f140c1)) (.leaf
      (words [0x321f887df1f707c3, 0xc9f027b895b24288, 0xcd4eea3ba0c712ec, 0xd58d519144f0ffa3,
      0x671963]))) (.fork (.leaf 0x199f61ad845) (.leaf 0x18775848de63240c7e31f0c72)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e5cb95)
      (.leaf 0x671d51753114be3234c2b2bd483320947b81de475d)) (.leaf 0x1266497125249209fd)) (.fork
      (.fork (.leaf 0x5d64c7d) (.leaf 0xe9735d0c883218c842d80b4c24007d41f140c3))
      (.leaf 0x58f10083b14dfb3218c8231d0c7231c4a6022b87dc1f100cd))) (.fork (.fork (.fork
      (.leaf 0x3ac48b1) (.leaf
      (words [0xe01f387cc1f200c1, 0xcc7f2d8cb4d23a87, 0xd216185848c8d321, 0x4668d99a61d586f5,
      0x20c279a9e6]))) (.leaf 0x19a661e974e5888a69)) (.fork (.leaf 0x124d4485103)
      (.leaf 0x7e25e5d3784b9c29c0807)))) (.fork (.fork (.fork (.fork (.leaf 0x10090334087) (.leaf
      (words [0xec206c7c51f087c0, 0xc742e38b6329ac8, 0x4911223fc8c92324, 0xc586d61845bd16a4,
      0x1f8958ad61]))) (.leaf 0x19a05870db02d3ca6b24007d4032c0c3)) (.fork (.fork
      (.leaf 0x17533c94ed3) (.leaf 0x15db))
      (.leaf 0x187c61e974d5c6cc932d3ca68298093c24287de1f4c779041c0c1))) (.fork (.fork (.fork
      (.leaf 0x61f4a6b) (.leaf
      (words [0xe01f5c7cf041c0c1, 0x8c7c31e8c7329807, 0x24cc903230c86320, 0xd4048eda3b10de03,
      0x161]))) (.leaf 0x19a1611d5ed3b14de627d090b24148f51f540cb)) (.fork (.leaf 0x18795d35711)
      (.leaf 0x112a31c4c2b1f340c1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x496d255)
      (.leaf 0x4138ecc3b10dfa3594d6031ccc342c209e1)) (.leaf 0xc2a2bd09c8)) (.fork (.fork
      (.leaf 0x7e6cded) (.leaf 0xde71f081080304087)) (.leaf 0x2e60b942e48a6c))) (.fork (.fork
      (.fork (.leaf 0x1f9d256493b) (.leaf 0xaf2))
      (.leaf 0x611d61d4024f213590c8630d4b632c209eb276c7e1)) (.fork (.leaf 0x1e5f45dd165) (.leaf
      (words [0x6027d48fe1f507cf, 0x8c492d70b5a2c6ca, 0x798daf3244c88321, 0x75d211333b80ede3,
      0x187]))))) (.fork (.fork (.fork (.fork (.leaf 0x417c833)
      (.leaf 0x19a03218c8231f0af21f307c2)) (.leaf 0x19c666f0c8c2d8c7dc)) (.fork
      (.leaf 0x162f414cff9) (.leaf 0x162b44c0c7431c47cb041c0c1))) (.fork (.fork (.fork
      (.leaf 0x18852e84b5d) (.leaf 0x18473590c903234c8731d0c721f840c3)) (.leaf 0x32209041f5c0cd))
      (.fork (.leaf 0x1f8b66ad9a1) (.leaf 0x66ad8453798daf3210c7f1f5c7cc0418085))))))

/-- A part of `db6_9`. -/
def db6_9_178 : Bank ℕ :=
  .fork db6_9_176 db6_9_177

/-- A part of `db6_9`. -/
def db6_9_179 : Bank ℕ :=
  .fork db6_9_175 db6_9_178

/-- A part of `db6_9`. -/
def db6_9_180 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f2c7c9) (.leaf
      (words [0xca1f107c21de00c1, 0x8f620607e01f307, 0x1d0c332e50b63240, 0x23b68df43798c883,
      0x7545d2971b587501, 0x1f8979559a35d61]))) (.leaf 0x8c222e08ae2240753)) (.fork (.fork
      (.leaf 0x74bcb9d) (.leaf 0x4010c9032147e11f147c2)) (.leaf 0xc932d8c7e3))) (.fork (.fork
      (.fork (.leaf 0x12bf20cc7a7) (.leaf 0x20c279a9e6466857445d0961257bcc913224c7923a87dc1f300c3))
      (.leaf 0x14e84ef0de0)) (.fork (.leaf 0x173f40fcfff)
      (.leaf 0x3238c8c31f4c702d8490824008eb1f7c7cb1f140c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52c54ad) (.leaf 0x37e8d5e321caf51f847d5030c087)) (.leaf 0xd7e3148b2627e87a2)) (.fork
      (.fork (.leaf 0x11213b24ea1) (.leaf 0x666d86d61148ff))
      (.leaf 0x186d5cfcdf73230c8931c49de23b07e11f58107))) (.fork (.fork (.fork (.leaf 0x37bca6b)
      (.leaf 0x19a561b561d44d9130404900a40190043c58d643234b922e209de1f840c1))
      (.leaf 0x61f984537b4daf3234c8724287de)) (.fork (.leaf 0x176d4fad385)
      (.leaf 0x187744cd00e4018ff23a5cde636bcc863208c7d31b8c462d0c7c2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3244c8f) (.leaf 0x188d3cb8d6f20a08221f5c0c1))
      (.leaf 0x19bc624176458e0a7b)) (.fork (.fork (.leaf 0x669cc93) (.leaf 0x184736bcc8f3220c86))
      (.leaf 0x830de5566e19b358a4df737d0c8d2e70b6629c094424388ea203c7e3))) (.fork (.fork (.fork
      (.leaf 0xff123b48bf) (.leaf 0xc7c2bc80c1)) (.leaf 0x18474024ee632447d5)) (.fork
      (.leaf 0x1617459d121)
      (.leaf 0x19b845010124020ffe3ba0ee63240c8c2d88b602d60b4e2c4c9e822f87e0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f6c0a3) (.leaf
      (words [0x6a29a08c81f340c1, 0x8c8231ecb602bc8a, 0x5a913a447cc8c321, 0xe667174e5d0d6224,
      0x9b366999a4668199, 0x1]))) (.leaf 0x199861b17453780a60)) (.fork (.leaf 0x18753c74edf)
      (.leaf 0x5d5561945c0ffc324cc7d31c4b4e1f887d71f081080304085))) (.fork (.fork (.fork
      (.leaf 0xc8f2d8caf5) (.leaf
      (words [0xd71f0877b041c0c1, 0x893c23dc8101f787, 0x798c8f31ccb9429a, 0x35884dfa37b0dea3,
      0x5d3974]))) (.leaf 0x175f37c0c8931e4c712d308fa23d07e01f547cf1f300c3)) (.fork
      (.leaf 0x1e555d4573f) (.leaf 0x18775d3561d585cedb37d8dae3234c7431cca741f847c2041c087))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x284ca0f)
      (.leaf 0x404900835a8c3f2d389e8242890023d88bb1f280c1)) (.leaf 0x52b13804950da431e08f5)) (.fork
      (.fork (.leaf 0x1131321cc49) (.leaf 0x17483240c863210c731f107c2))
      (.leaf 0x176e5d911283ff0c7a31e0b4e1f3c0c1))) (.fork (.fork (.fork (.leaf 0x1e5f206c807)
      (.leaf 0x170f450112640190043ff0ff23694d783240b6427c87e21f807cd)) (.leaf 0x44d112a448cd74))
      (.fork (.leaf 0x1897418d009) (.leaf 0x170f23e87d31f380c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x668d9a1) (.leaf 0x1e5561d17555cf961e584904e3c84dfa37d0c7d2c1c9091f5c7cb1ef80c1))
      (.leaf 0x16285878c7123a87be)) (.fork (.fork (.leaf 0x162d3c84ec5)
      (.leaf 0x668d74c5d08df731f08fe1f4c0c3)) (.leaf 0x17485870c883218c7e31d0a6b))) (.fork (.fork
      (.fork (.leaf 0x117f29dc9f5) (.leaf
      (words [0xc21dec1080304087, 0x4b1029d09e823fc7, 0x28c7a31ccc3c2d6, 0x3584d13b40510124,
      0x666d87261c174]))) (.leaf 0x58e4c7031b87c5)) (.fork (.leaf 0x1e55587d613)
      (.leaf 0x18775848ff137987c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4035009)
      (.leaf 0x187c61e9876588d61e58491323fecd643208a7422e87dd1f587d5030c084))
      (.leaf 0x418905835bcb1227988ba)) (.fork (.fork (.leaf 0x1243364cd7f)
      (.leaf 0x19b066718473780c903234085)) (.leaf 0x61f573f2e50b92203c7d71efc0cd))) (.fork (.fork
      (.fork (.leaf 0x15ef242c8ed) (.leaf
      (words [0xea1f507d21f0077a, 0x4c712d58a6023f88, 0x6bcda7324cc8331f, 0xa5d0d7405c656123,
      0x622988061b176]))) (.leaf
      (words [0x1028389db23ac7d3, 0xc7431c0c642ce0a, 0x488ff63b44ebd364, 0x25839604530137c4,
      0x164058b162]))) (.fork (.leaf 0x187745bd133) (.leaf 0x18775848de636bcc7d311c7d7)))) (.fork
      (.fork (.fork (.fork (.leaf 0xd871eac779) (.leaf
      (words [0xdc1f5c7cf1f300c3, 0x8b4f2bc88eb1f787, 0x1f0c7a31d0c472d8, 0x35e0c8e3220c853,
      0x19a461bcff]))) (.leaf 0x66e19a666919a06664c8e29dc9311f70753)) (.fork (.leaf 0x14c14044fe9)
      (.leaf 0x19a05d21130449cc8e321cc7130a4b582d58b1b29ac90023ac7dd1f347c5))) (.fork (.fork (.fork
      (.leaf 0x161f2e4cb43) (.leaf
      (words [0xcc1f087c11ef80c3, 0xa5e1f847d91f487, 0x208c7c31e8c7330a, 0x43798c8d3218c843,
      0x99c5d1900437e8df, 0x6679]))) (.leaf
      (words [0xba20c87e31f0c085, 0x8c7f31189ea256c8, 0x90003f2cec435b, 0xd462906441890614,
      0x671963]))) (.fork (.leaf 0x1e5f61fd873)
      (.leaf 0x19a2620987e61dd7525d0162a587d5db3798c9131e48f4206c7c8))))))

/-- A part of `db6_9`. -/
def db6_9_181 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ef)
      (.leaf 0x611513a40210063224c3f1f307c2)) (.leaf 0x44c90063b68c822d587d9)) (.fork (.fork
      (.leaf 0xee53234c33) (.leaf 0x3b4cde7357cc923240c8431e4c7330d4b612d58a601f347c41f08107))
      (.leaf 0x175731f47cb041c0c1))) (.fork (.fork (.fork (.leaf 0x1753206c7cf) (.leaf
      (words [0xce1f307c41ef80c1, 0xcc7c31c8a761f807, 0x7e8df437a8c86320, 0xd5d1171958816163,
      0x9a4668d88461e174, 0x7e25]))) (.leaf 0x4f813de4f713da)) (.fork (.leaf 0x18474055005)
      (.leaf 0x19a461b171b3780c8d321cc7a2d8cb4e2d34a6023f88ea)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4574d) (.leaf 0x5c3cc8731f8c7c23d87ca04240c3)) (.leaf 0xff03b107c3)) (.fork (.fork
      (.leaf 0x15d93b3cec5) (.leaf 0xd7532247c41f080cd))
      (.leaf 0x19a261b973f3248c7229dca6a1f0c107))) (.fork (.fork (.fork (.leaf 0x40149e7)
      (.leaf 0x4044ee53234c35)) (.leaf 0x19ac62198845d5162c37ecb9c29dca7423fc8ed1f547bf1dec0c3))
      (.fork (.leaf 0x184557b55e3) (.leaf 0x7e25e5d3788b8a29cca5e24c4892))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3b2cec9) (.leaf 0x57bd12a4048ffe3590c8d3214c731f847c2))
      (.leaf 0x5d6174e5d10c7b23e07cc)) (.fork (.fork (.leaf 0xff3366cd69)
      (.leaf 0xd7835c8c713118b43231c7c3)) (.leaf 0x173f4020ff03224a611f107c21f000cd))) (.fork
      (.fork (.fork (.leaf 0x113924148c9) (.leaf 0x199935e0c9031d0c722d5caf227c87e21f807c2))
      (.leaf 0x611d7614024ed33b28d6c30d4b632d38b08276c7e11f107c2)) (.fork (.leaf 0x174945d512b)
      (.leaf 0x199b58696125794fff3fe0ff63fc8ed831c87de1f5c7ca1f000c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7e7c109) (.leaf 0x576d13344a511f)) (.leaf 0x58696185859612)) (.fork
      (.leaf 0x1e6b3cc4f11) (.leaf 0x19b0620576a5c64db03234c7f31c47e11f507c91f000cb))) (.fork
      (.fork (.fork (.leaf 0x104d2e74b11)
      (.leaf 0x5c455e3404900e4020ffd3fe8ff03b60eca36c4d6431c8b461f5c7bf))
      (.leaf 0x19c658f55ef463113d4054ff035e0c902ecc95b20b48291f747c3)) (.fork (.leaf 0x20c55d9575b)
      (.leaf
      (words [0xec1f787dc1f207c5, 0x8b4d2d14a6a23ec8, 0x1d4c7031b8b962d5, 0x135e0c903230c7b3,
      0x13044a511f37b0db, 0xe186f5cf961245c1, 0x66919a2668187f61, 0x1e64]))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d94b61) (.leaf
      (words [0xcb1de41070304087, 0x88bc22448281f607, 0xe70b112c209c723d, 0x93218c3430acb9f2,
      0xec437d0d6a3580c8, 0x113b419105e3cbc]))) (.leaf 0x405100a4000ff635b09e7)) (.fork (.fork
      (.leaf 0x17193234c79) (.leaf 0x7e2d87a61d974d588961e37b0dea2d3ca6a24c4807)) (.leaf
      (words [0xb01f747d91f2c0cd, 0x4c292d88b4423fc8, 0x238c893208c7f30d, 0x83b4cdfa37d0d643,
      0x18815d6900])))) (.fork (.fork (.fork (.leaf 0x324490f)
      (.leaf 0x79a9e645d95747585cb4e2d108f623b00c1)) (.leaf 0x18946228daf35d8d6c2d588fe)) (.fork
      (.leaf 0x19c14185011) (.leaf 0x1044410904029ac9e9)))) (.fork (.fork (.fork (.fork
      (.leaf 0xf2b) (.leaf
      (words [0xd41f487cd041c0cb, 0x8c8431e8c731f587, 0x6c0da73594c88321, 0x43c28ee13b4cdfa3,
      0x5d5971144a8f1]))) (.leaf 0x18906228db12d64901)) (.fork (.fork (.leaf 0x174f3c6ced5)
      (.leaf 0x8ff)) (.leaf 0x611d12a3b68ed035e4c8231c4b612d58b4627788b41f847d61f507bf))) (.fork
      (.fork (.fork (.leaf 0x5d4ca77) (.leaf 0x19b0669999a4048f19324c7e3))
      (.leaf 0x19a15c64ffb3580c342c209f4242c7dd)) (.fork (.leaf 0x186b5d15711)
      (.leaf 0x1e5366a99a061dd86e5870c8432080c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45d5171) (.leaf 0x20cd3578c7b31ccaf51f847d41f307c1030c087))
      (.leaf 0x623987a61c185c614938e498900a3b780cd)) (.fork (.fork (.leaf 0x19ab37d4dbb)
      (.leaf 0xb61)) (.leaf 0x173f578d0073fd8ff53fc0c712d8890823f88ea1f480c1))) (.fork (.fork
      (.fork (.leaf 0x19a124ec90f) (.leaf 0x161e3240af2))
      (.leaf 0xffe3b48c92321cc742d80b421f300cb)) (.fork (.leaf 0x19b7462513b)
      (.leaf 0x448911e3fd8ff23b28c6e1f787d41f287c41f08779)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40347d7) (.leaf 0x5c3d12c44a8ed931f0c7a2d40b4e1f307cb)) (.leaf 0x7e2ca6b24c4807))
      (.fork (.leaf 0x161d410cff5) (.leaf 0x58acc7f31f0c711f847cc041c0c1))) (.fork (.fork (.fork
      (.leaf 0x186b2e2cb5d) (.leaf
      (words [0xe11f247c1041c0c3, 0x4c7231b894722bc7, 0xb4cec43590c8531f, 0x258716184010ff03,
      0x66b562e58b162]))) (.leaf
      (words [0x2d1f787dc1f0c085, 0xbb3279095b20c88, 0xfe8ff53b74ec5324, 0x44e900a40110003,
      0x67199bc58f514]))) (.fork (.leaf 0x1e556685999)
      (.leaf 0x58a161e31c87de1f5c7ca1f087c01ef80c3))))))

/-- A part of `db6_9`. -/
def db6_9_182 : Bank ℕ :=
  .fork db6_9_180 db6_9_181

/-- A part of `db6_9`. -/
def db6_9_183 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20cc82f) (.leaf
      (words [0x2220608071f807d7, 0xa6027c893124288, 0xe48b622d14b1d29b, 0xd2e8cb9e2e70b942,
      0xde135d4ce03240c8, 0xbd17845c116e44c0, 0x58e162c586161257, 0x6e61b18455d91758,
      0x9e6466e59a462118, 0x7e7]))) (.leaf 0x4458fea3af8c662ce87bb)) (.fork (.fork
      (.leaf 0xda531e4c29) (.leaf 0x17553c98dfb3590ba21f340c3))
      (.leaf 0x171144e11363fc0c7d1f2c7c30334085))) (.fork (.fork (.fork (.leaf 0x162120447c1)
      (.leaf 0x5c3d0064010ffb)) (.leaf 0x11283ff0c7d1f2c0c1)) (.fork (.leaf 0x1753414cffd)
      (.leaf 0x161c5848b9e2d147cd041c0c1)))) (.fork (.fork (.fork (.fork (.leaf 0x588d621)
      (.leaf 0x7e7176a584d04e37e8ce23370c8531ccaf529d08ae2244107))
      (.leaf 0x15125420df837b8de43644d7635b0d622ce8a0e)) (.fork (.fork (.leaf 0x12653b84eaf)
      (.leaf 0x379c7c41f080cd)) (.leaf 0x19a8668d86e5cfcc8c29a8107))) (.fork (.fork (.fork
      (.leaf 0xf1129849df) (.leaf 0x3b74c8d32140c1))
      (.leaf 0x21f75da8f2f3b20ec43240c7c23f88f122d40cb)) (.fork (.leaf 0x21f7543d507)
      (.leaf 0x18775848de636bcb42))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3698da4)
      (.leaf 0xc863208af20304084)) (.leaf 0x1052412103e30f48be)) (.fork (.fork (.leaf 0xe9f35ccd5f)
      (.leaf 0x61b17483240c8d31f0b601f300c1)) (.leaf 0x66610083fc0c861f0c0cd))) (.fork (.fork
      (.fork (.leaf 0x104f251c8bb) (.leaf 0x35e0af204200c3)) (.leaf 0x18473cbcedf20887d5)) (.fork
      (.leaf 0x171944f5129) (.leaf 0x19ad44f504c3b94b89201c7dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d740c3) (.leaf 0x5d58ec437e8c893218c8231f0c722bc87d81f340c1))
      (.leaf 0x187529b0a6a)) (.fork (.leaf 0x18993cecedf)
      (.leaf 0x18473b68ed037e8c8c3208c7831b89de1f84108))) (.fork (.fork (.fork (.leaf 0xee52d84b07)
      (.leaf 0x668173f3234c7d1f080c1)) (.leaf 0x668d9993230b60)) (.fork (.leaf 0x1f8b5d4d749)
      (.leaf 0x79557525d216173788c7d29d07c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca4b25) (.leaf
      (words [0xe11eb87a40304087, 0x9c723dc89120a07, 0xb28d5f31ccaf529d, 0xb3fd4fe23f60ecd3,
      0x188d464d13]))) (.leaf 0x90a24008f623b0887)) (.fork (.fork (.leaf 0x14c13234c65) (.leaf
      (words [0xcc1f107c2041c087, 0xc732d84a6a1f5c7, 0x798c903214c7a31e, 0x161bd7485884dfa3,
      0x188]))) (.leaf 0x5cf90083fc0c8631f0b4f251080f1f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xb0922c4893) (.leaf 0x19a43240c7c31e0af21f080c1)) (.leaf 0x61150134024ff5)) (.fork
      (.leaf 0x19a9411d015) (.leaf 0x666c933243890c201c7dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7e29f88) (.leaf
      (words [0xe01f5c7c1041c0c1, 0x8b082bd490822b87, 0x20cc7c30d0b602d5, 0x83b98ec437e8d653,
      0x104e4048ee]))) (.leaf 0x20c037dcb9e29c8946)) (.fork (.fork (.leaf 0x17193b9cecf)
      (.leaf 0x19a432247cc)) (.leaf 0x2a149bd2240750))) (.fork (.fork (.fork (.leaf 0x150329dca13)
      (.leaf
      (words [0xcc1f0877b041c0c1, 0x7e01f787d81f387, 0x1f0c7b31ccb612d3, 0x15884fcb37c4de13,
      0x99c61b97465d1171, 0x66a9]))) (.leaf 0x62695ed450113a4488ff03798d763380c6f2d147cf1f0c106))
      (.fork (.leaf 0x1f9558e561d) (.leaf 0x666d86f6115617))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x448d11f) (.leaf 0x83315d93ff8ed237e8d5e31e0c732d308eb20a07e11f307c11de80c3))
      (.leaf 0x176e5d90da72d488fa)) (.fork (.fork (.leaf 0x174d37b4da7) (.leaf 0x3240b60))
      (.leaf 0x668173f58a55e34500d793118b6224388f51f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x1757251c8f7) (.leaf 0x19c66115753590962944d113344a112635e0c903218b5a2d58af21f607d6))
      (.leaf 0x671d847545d4b052a912f419cf3b2d4c90f20cc7b8)) (.fork (.leaf 0x199945a513b) (.leaf
      (words [0xf21f8c7c304180c3, 0xcc352d8ca6229849, 0x7a8de63240c87311, 0x84018ff23b4ce973,
      0x74e5d2116a44b103, 0x794d7585d49]))))) (.fork (.fork (.fork (.fork (.leaf 0x3b7c7d7) (.leaf
      (words [0xd71f0877a030c085, 0xcc4723207e21f807, 0x208c7c31e8c7931c, 0xa611d61c3240c853,
      0x1f89669199]))) (.leaf 0x66e4cd83358c923240ba72d84af3)) (.fork (.leaf 0x15ed4054ff1)
      (.leaf 0x1711449d0124038ff03b68dfa3208c712d58b4f23ec7d504200c3))) (.fork (.fork (.fork
      (.leaf 0x17492e64b4d) (.leaf 0x17483240c8d3218c8229d07e11f587cc1f107c2)) (.leaf
      (words [0x2d1f787dc1f0c085, 0x4c3d2c449ea256c8, 0xb50d64338cc9031c, 0x83b80ede3b60ed63,
      0xe3fd4f353ba8ee, 0xd13044b11264051, 0x67199bc58f519145]))) (.fork (.leaf 0x1f97623d87b)
      (.leaf 0x3798c911f5c1060334084))))))

/-- A part of `db6_9`. -/
def db6_9_184 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc)
      (.leaf 0x5d9105a3578c8d3224c73311caf51f847d80304087)) (.leaf 0x46090563ca8cd22e98825)) (.fork
      (.fork (.leaf 0x100f3244c3d) (.leaf
      (words [0xd61f507cd1de80c3, 0x4a6a24108fe1f8c7, 0x7c4d643224c792d8, 0xe584d0123b60ed33,
      0x61f587658a561]))) (.leaf 0x5858de229847c3))) (.fork (.fork (.fork (.leaf 0x188f20a47d7)
      (.leaf 0x1f89620975637c0de131c0b44206c779)) (.leaf 0x3cd8cde2ec89e726f482e)) (.fork
      (.leaf 0x18754125007) (.leaf 0xee43b40c7431ccb602d30b070418084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x61dd875) (.leaf 0x3b98dfb3230c872d80af51f807d4030c087))
      (.leaf 0x113444a912035d09ef)) (.fork (.fork (.leaf 0x16193c4cecb) (.leaf 0x44a0c7d1f300c1))
      (.leaf
      (words [0x3123208b8201c7d3, 0x4dfa311cc3f2c449, 0x50d13940e10113fc, 0x461f987a61e173f4,
      0x668d88])))) (.fork (.fork (.fork (.leaf 0x449c9ef) (.leaf 0x17483240c8d31f07c204200c1))
      (.leaf 0x5869618447cc4923c08ee230c7c1)) (.fork (.leaf 0x189558f55e3)
      (.leaf 0x61dcde636c4c871f0c108))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf303cb8f2c3ca8f28) (.leaf 0xd5f3208af21f84084)) (.leaf 0x82f9f927998cd52538822))
      (.fork (.fork (.leaf 0x417cd6b) (.leaf 0x18744484c903234c7c1f8c7c9))
      (.leaf 0x3354c8524008fe1f480cd))) (.fork (.fork (.fork (.leaf 0x4dfc8f5)
      (.leaf 0x117445c116e2e5cb92)) (.leaf
      (words [0xdb20a07e11f647c4, 0x4b632d3cb072bd09, 0xb34eca357cc3d30d, 0x7415d00f3cdcee73,
      0x8475d8518544bd06, 0x1]))) (.fork (.leaf 0x184544ed131)
      (.leaf 0x11334018fff3fc8daf3594c913214c4727c88c51f307c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa7d209475d) (.leaf 0x175745f8ecf37ecda535e0ba2)) (.leaf 0x14c04e51268323090b))
      (.fork (.leaf 0x11334014fcd)
      (.leaf 0x5d0117441310073c70dec35bcc9130fcb9329a0a6024f08b81f74107))) (.fork (.fork (.fork
      (.leaf 0x124f2d1cb2b) (.leaf 0x1f89795504e3c58dfa37d0de22e48b0729a0a5e272494424c88061d70750))
      (.leaf 0x176f58f519046291264480fcb3b14d742d609001f887df1f0c0cb)) (.fork (.leaf 0x19ab61fd845)
      (.leaf 0x5d5d17e3b3cdfb3798da52e88106)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30d4c33) (.leaf
      (words [0xcb1de41070304087, 0x9c722448281f607, 0x1f4c3430acb1b2c2, 0x437d0d643580c893,
      0x403d0073cbcec]))) (.leaf 0x666986e5d096163788a5d)) (.fork (.fork (.leaf 0x61c4c87)
      (.leaf 0xc8730a0b6029d07e21f807cd1f14107030c087)) (.leaf 0x5d24c7a1f287c8))) (.fork (.fork
      (.fork (.leaf 0xed523e48b5) (.leaf 0x61b0c903234c7c2bc80c1)) (.leaf 0x11904618d7327c88c6))
      (.fork (.leaf 0x14b344bd11b) (.leaf 0x620d86f20647d5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1117) (.leaf 0x83320c6620d62a5870df637b0c863208c7831cca741f84107030c085))
      (.leaf 0x2d488fa1f387ca1f200c3)) (.fork (.leaf 0x176d3ce4ed5)
      (.leaf 0x162b5864c7e31d0c712d8c7ce1f10107))) (.fork (.fork (.fork (.leaf 0x66a4a6b)
      (.leaf 0x830df922538829)) (.leaf 0xd77)) (.fork (.leaf 0x19995d05719)
      (.leaf 0x1878585cdb131bc7d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4afd2bb)
      (.leaf 0xc923220c732d60b562d307e21f600c3)) (.leaf 0xd9c31c0b4423b07c0)) (.fork (.fork
      (.leaf 0xff53b24e97) (.leaf 0x1127369cd74)) (.leaf 0x19995cfcc8c2d807e21f807dc))) (.fork
      (.fork (.fork (.leaf 0xb8929749bd) (.leaf 0x19b3450113a40510124038f263b94c8d311cba2))
      (.leaf 0x184744ed0124018d5e31c8c352d8c9db1f847cc)) (.fork (.leaf 0x15db4955249) (.leaf
      (words [0x81f607d61f0c109, 0x4b4e2980a5e24c89, 0x6bcc913218c7c2e2, 0x2447d00637a8de13,
      0x5ed464d13a44d913, 0x59e5361e963d5889, 0x20c27e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x44c47d9) (.leaf 0x19ab58a55e544c100b4010ff236bcd7831e4c712e787e01f307c3))
      (.leaf 0xfcb3a84d602c74af527708b0)) (.fork (.leaf 0x1711402cffb)
      (.leaf 0x112a36c0c7c31c47d7041c0cb))) (.fork (.fork (.fork (.leaf 0x19a12e64b63) (.leaf
      (words [0x191f547c51d4c0c3, 0x944243c8f422448, 0xd3cb4c2d20a7429c, 0xd31fcc712e80b9c2,
      0x9b761bd61937dcc8, 0x1e6a7991]))) (.leaf 0x19c5405d0143ce0ee83b98ce0324cc902d9082d1f807de))
      (.fork (.leaf 0x1fa367159a7) (.leaf 0x66acde61f5c106))))))

/-- A part of `db6_9`. -/
def db6_9_185 : Bank ℕ :=
  .fork db6_9_183 db6_9_184

/-- A part of `db6_9`. -/
def db6_9_186 : Bank ℕ :=
  .fork db6_9_182 db6_9_185

/-- A part of `db6_9`. -/
def db6_9_187 : Bank ℕ :=
  .fork db6_9_179 db6_9_186

/-- A part of `db6_9`. -/
def db6_9_188 : Bank ℕ :=
  .fork db6_9_172 db6_9_187

/-- A part of `db6_9`. -/
def db6_9_189 : Bank ℕ :=
  .fork db6_9_157 db6_9_188

/-- A part of `db6_9`. -/
def db6_9_190 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf
      (words [0xe827947c2041c0c1, 0xc8430fcc292c4c9, 0xb34eca37c4d6a322, 0x24020f233b50ece3,
      0x99b6205179448901, 0x66ad]))) (.leaf 0x20c366e59ab)) (.fork (.fork (.leaf 0x19ab2e8cb63)
      (.leaf 0x1e5558a96124138f1637e8df43788b9c2c1ca7429a0a612510931201c753)) (.leaf
      (words [0xe31f587cc1f0c0cd, 0x8c8e32209de20a47, 0xba8ee53b24d64324, 0x857bd0083ff0ff13,
      0x5db976])))) (.fork (.fork (.fork (.leaf 0x44ec7e3)
      (.leaf 0x19ab3780c913224c7c31c4c282d5cb4f2bc8a6a29807d81f587cc1f0c0c3)) (.leaf 0x1631))
      (.fork (.leaf 0x170f4015001)
      (.leaf 0x61f9876611562b58796185794dfa321cc7129d07e11f547ce1f307ca)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e15381) (.leaf 0x37e8c8731c48ea1f507be041c0c3))
      (.leaf 0x36b8c822d588fe1f480cb)) (.fork (.fork (.leaf 0xffb3b44e97)
      (.leaf 0x15ed448912140590143fe0ff63b28c6e1f747c2))
      (.leaf 0x66a19a4668973f3240a6a23b47de1f5c7c5))) (.fork (.fork (.fork (.leaf 0xba929f49bf)
      (.leaf 0x5d356294018de73780c903234c8931f0b581f587c204200c1)) (.leaf 0x57b4ff127807e1)) (.fork
      (.leaf 0x16434ae5249) (.leaf 0x625112036bcc863210c492d64b1d1f507d2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3198c64) (.leaf
      (words [0xba1f847cc1f2c0c1, 0xaf227989c723dc8, 0x234c7831c4c492d3, 0xe3b28d743590ce23,
      0x12240490083cbced, 0x188d44d9]))) (.leaf 0x66798725d1961a3798a5f)) (.fork (.fork
      (.leaf 0x61ecc87) (.leaf
      (words [0xcd1f14108030c087, 0x4b9229ac93b23fc7, 0xb60dfa321cc7830a, 0x25d357113c58f143,
      0x1f9]))) (.leaf 0x188c32248fe1f640cd))) (.fork (.fork (.fork (.leaf 0xedf240c8b5)
      (.leaf 0x186c3240c7c2d38af224200c1)) (.leaf 0xf383cb8f243c40d5f27788b2)) (.fork
      (.leaf 0x1515464d119) (.leaf 0x413904440e88ba)))) (.fork (.fork (.fork (.fork (.leaf 0x113f)
      (.leaf 0x620d86b36c0c87041c0cb)) (.leaf 0xb442d087c3)) (.fork (.leaf 0x18473ba4ed9)
      (.leaf 0x58ad6193248c8931f8c712d888ea1f847ce1f10107))) (.fork (.fork (.fork (.leaf 0x66cca75)
      (.leaf 0x66999a46664dfa3248c903230b922d848901f807de))
      (.leaf 0x5d795d937e8df03208c7a31c4b622d4c8f41f547cc1f0c0c3)) (.fork (.leaf 0x19a15d3d719)
      (.leaf 0x61dd74d5cfd6173784db131d4c7029847cc1f087c0041c087)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x277c9db) (.leaf 0xd5e3234c893208c732bc88290304087))
      (.leaf 0x11904190f38338082d)) (.fork (.fork (.leaf 0x40dcc3d)
      (.leaf 0xc903224c863210c7a29a8a611f587c41f08107)) (.leaf 0x101440290003fd89e5))) (.fork
      (.fork (.fork (.leaf 0x189b20cc7d9) (.leaf 0x66959a03218c7c2bc87d6))
      (.leaf 0x67018945da163c)) (.fork (.leaf 0x187b411d00d)
      (.leaf 0x171958a0ffe3f2cf143b38ea13a54de03244c3f2d38b071f807c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x61f587b) (.leaf 0x20c861b17695cf963f58495ed3590cdf31ccb57256082c1f84084))
      (.leaf 0x1268497925435f09fb)) (.fork (.fork (.leaf 0x161b3c4cecd)
      (.leaf 0x19a461e0de731c48fe1f300cd)) (.leaf
      (words [0x332c749e027788ae, 0xc863210c74311cc, 0x138f2635e0d6e322, 0xa668d73f450d0524,
      0x66b19a])))) (.fork (.fork (.fork (.leaf 0x44c49ef)
      (.leaf 0x3784c903234c7c31cc7e11f3c7c204240c1)) (.leaf 0x11293b58ed43b38c7930ccb522d40b09))
      (.fork (.leaf 0x199b585d5ef) (.leaf 0x5794ff23fc0c861f0c0cd))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3f30fca) (.leaf
      (words [0x7a1d6c753030c087, 0xc8251f347c41f047, 0x7c08eb22c489120c, 0x431c0bb12d24af52,
      0xec83590ce231e4c7, 0x615d93fe8f2f3b28, 0x5dbd63658b162258])))
      (.leaf 0x8321f9c79c0cdd256082c)) (.fork (.fork (.leaf 0x1127369cd73)
      (.leaf 0x611d1213240b612d607e3)) (.leaf 0x11343f2cedb2d5c7d7))) (.fork (.fork (.fork
      (.leaf 0x4e3c903) (.leaf 0x5c44c7d1f540c1)) (.leaf 0x5420d762ce8a0e)) (.fork
      (.leaf 0x184544ed137) (.leaf 0x31c4c472d147c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d447cd) (.leaf 0x2d88b582d388c51f287c30304085))
      (.leaf 0x67199bc37e0dee3790d7635b0d622d9890e)) (.fork (.leaf 0x113d4044fcb)
      (.leaf 0x449c9f2))) (.fork (.fork (.fork (.leaf 0x137b2d24b33)
      (.leaf 0x57bd0124010ffe3590c8d3218c732d308f41f847d91f080c3))
      (.leaf 0x19c658f51934480ee03b78ed835e4ce3311cc3530acb1d256c7e21f100cb)) (.fork
      (.leaf 0x19b361fd845) (.leaf 0x625576b5c6518c3feced03798da53238bb02d888321f80106))))))

/-- A part of `db6_9`. -/
def db6_9_191 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae)
      (.leaf 0x19a061d970f3798a6b1f5c0cb)) (.leaf 0x4488ff63b28c722d187c1)) (.fork (.fork
      (.leaf 0xe9730fcc35) (.leaf 0x15db44a91263b38da73590c8531e4c731f347c2))
      (.leaf 0x189a625170f58f51363fc0d783218c8231f4b5820c87d81f587cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x163720a47c3) (.leaf 0x66815ed35e0c8631f0af21f587d41f080c1)) (.leaf 0x584cde3))
      (.fork (.leaf 0x17534135001) (.leaf 0x66919a26680c91)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58b562b) (.leaf 0x576cd5e3214c731f347c21de80c3))
      (.leaf 0x176e5d90df837b8de43694d7635b0d622d488fa)) (.fork (.fork (.leaf 0x12bf3ceceaf)
      (.leaf 0x668574c5d1174231e4a6223f88ea1f300c3)) (.leaf 0x414904840f88be))) (.fork (.fork
      (.fork (.leaf 0xf1929a49dd) (.leaf 0x1f89797d87761bcde2321cb95297880f))
      (.leaf 0x3238c8431e8c731f087c0)) (.fork (.leaf 0x173f58655db)
      (.leaf 0x57bd5d944a8ff13ba0eda3b30eca3a5cde63234c7a31c4b4e1f30106))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3794de1) (.leaf
      (words [0xe11f3c7ca030c087, 0xb572bc8a7020a07, 0x218c8531fcc732e7, 0x258a4df737d0d5f3,
      0x8335e5561d975]))) (.leaf 0x117e45d116a311c8c8)) (.fork (.fork (.leaf 0xec5366cd65)
      (.leaf 0x15ef3240c8c321cc712d387de1f4c0c1)) (.leaf
      (words [0x71f8c7c30334084, 0x8c882e70b4e2d10b, 0xfc0f223b6cdf4379, 0xf5c4562a578d0083,
      0x79559a25d3573])))) (.fork (.fork (.fork (.leaf 0x44248c5) (.leaf 0x62097112bc87e11f040c3))
      (.leaf 0x66dd8475d8100e4024ee43234c352c1c9db1f847c5)) (.fork (.leaf 0x171b44ed12f)
      (.leaf 0x3c98f1c35b8c35298c9f427a88c9)))) (.fork (.fork (.fork (.fork (.leaf 0x187504240cb)
      (.leaf 0x5db963d578d143447cc891f640cd)) (.leaf 0x174924ec8f4)) (.fork (.leaf 0x19a13c74ee5)
      (.leaf
      (words [0xeb1f847cc1f14107, 0x4c7831b8a6b27788, 0xb40ece36b8c8c322, 0x44020fcb3cb8f143,
      0x75e5c6d5ed44ed13, 0x6695])))) (.fork (.fork (.fork (.leaf 0xfcb2c6cb11)
      (.leaf 0x5d557495c655ef44d91304498ffd3b48de73590c8d31b8b4e2d087e1))
      (.leaf 0x8331fa0671976e5da175f5d6174e3380c8931e4c712d88b4424108fa23b00c3)) (.fork
      (.leaf 0x1f915d7d749) (.leaf
      (words [0x642d888111f34106, 0x8da535c8c792e78b, 0xb9ced03a5cdf1379, 0x55d3571b3ff0ff23,
      0x19a961fd75]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cecb39)
      (.leaf 0x545d193419cec22cf87b7)) (.leaf 0xb602d58b4c2d089bf)) (.fork (.fork
      (.leaf 0x15ed3234c6f) (.leaf 0x17483240c8631cc7cc1f107c2))
      (.leaf 0x4020ff037d0de03244c862d3ca601f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xb4523b4893) (.leaf 0x199861f187a61d187261c186c3240c7c31c80c1)) (.leaf 0x27a48be))
      (.fork (.leaf 0x19b3413500f) (.leaf 0xb1d27c48c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7e85f9d) (.leaf 0x3b94dfa3594c8331f0b602bd47e00304087)) (.leaf 0x66c59a7)) (.fork
      (.fork (.leaf 0x17193b94ed1) (.leaf 0x7cb)) (.leaf 0x3b74db1357cc85))) (.fork (.fork (.fork
      (.leaf 0x5864a61) (.leaf 0x795588261b575658a561d5794c7329d07d81f587ce1f287c2))
      (.leaf 0x671163d57b514044e91223fc8ff035b87c3)) (.fork (.leaf 0x1f9958dd623)
      (.leaf 0x1e5f668187761b16123798c9031c4c2929a894724f48191f84109))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x44ad129)
      (.leaf 0x188458755ed5794f0a3b9cee137e8d653234c8524289021f787d6))
      (.leaf 0x189a6240db12d70904)) (.fork (.fork (.leaf 0x5d74da5) (.leaf 0x17493780c901f80087))
      (.leaf 0x173f587914035e4c462d888ea1f5c0cd))) (.fork (.fork (.fork (.leaf 0x1847242c901)
      (.leaf
      (words [0x5a2d588fe1f587c3, 0x112636bcd783218b, 0x5b914344cd12a44a, 0xc611564257951704,
      0x671988a61d986]))) (.leaf
      (words [0x4c20cc7e11f3c7cc, 0x8ec4338cbb22d80b, 0xfd8f2e3b7ced23b2, 0x75d851224188ffe3,
      0x87dd84]))) (.fork (.leaf 0x199f459d13b)
      (.leaf 0x669199c585d13444a90063fc8ee6324cc7931c49f51f8c7c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3c2c805) (.leaf 0x3218c8231f0c732bc87c2)) (.leaf 0x66e188c5d81634)) (.fork
      (.leaf 0x15ed403cff5) (.leaf 0x18813fc0c893218c7129d48191f347c0041c0cb))) (.fork (.fork
      (.fork (.leaf 0x17492e54b53) (.leaf
      (words [0xe11f307c41f0877b, 0x8c7e31e0b4c29d07, 0xb44de63240c86320, 0x84138ffe3cc4f0a3,
      0x19bc5d7d74]))) (.leaf 0x67199bc5dad63d46451213b14d6f338cc2b2ecc9ea256c7e31f0c087)) (.fork
      (.leaf 0x1f9f626d875) (.leaf
      (words [0x71f3c7c41d44085, 0xa6a298094420448, 0x244c7c2e70b8929c, 0x33c64ed337dcde63,
      0x62e58b117944c501, 0xe17645d697585d09, 0x669199b61])))))))

/-- A part of `db6_9`. -/
def db6_9_192 : Bank ℕ :=
  .fork db6_9_190 db6_9_191

/-- A part of `db6_9`. -/
def db6_9_193 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f607d61f507d2)
      (.leaf 0x16295848de61f5c0cb)) (.leaf 0x27b89e427689c626f075d)) (.fork (.fork
      (.leaf 0x1e692ea4b8b) (.leaf 0x3b44c7a1f340c3)) (.leaf 0x17575d197445d009451f2c753))) (.fork
      (.fork (.fork (.leaf 0x13dd20947ad) (.leaf 0x625576e5c3d642450d13344bc0c3))
      (.leaf 0x15064f68cd2)) (.fork (.leaf 0x174b4114ffb) (.leaf 0x58acc742d847cc041c085)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52f54b7) (.leaf 0x1e5f4138f213c70f183c48de230cc9dd24c8806))
      (.leaf 0x173a5cc172652c1384496112c4000ed431f08f5)) (.fork (.fork (.leaf 0x11273b5cea1)
      (.leaf 0x6684de035d4085)) (.leaf 0xdf03798d5f32307e1))) (.fork (.fork (.fork
      (.leaf 0xe9f27bc9db) (.leaf 0x79556293b90df035e0d6e31e8c732d807e11f080c1))
      (.leaf 0x66a187c588161e5871049400cff93c60f163c50ecd35e0a6a27ac77b)) (.fork
      (.leaf 0x20bf4f6d3d1) (.leaf 0x1877447900e4018ff23a5cde636bcc8631f4c7231b8c46))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3364cd5) (.leaf 0x3578c863208af520a07ca0304087))
      (.leaf 0x19c6626976e5908a85)) (.fork (.fork (.leaf 0x66c4c93)
      (.leaf 0x66817403fc8e9731f8c7d30a0b602d307d71f140c3))
      (.leaf 0x19a6668187a61d186d57b4ff031f4b882d0ca7724c47e31f2c7c304240cd))) (.fork (.fork (.fork
      (.leaf 0xfff23dc8bb) (.leaf 0xff13b68ed035e0c8d311c7c3))
      (.leaf 0x44c912c40190003b50c8231c8b4f1f847be1de00cb)) (.fork (.leaf 0x161d45cd11f)
      (.leaf 0x187761ad6124498daf35e0d723578c823118b5627a47d61dec084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x52e40cd) (.leaf 0x5d58dfa3218c8231f0c732d8caf21f080c1))
      (.leaf 0x189b32247d9)) (.fork (.leaf 0x18813c8ced9) (.leaf
      (words [0xd71f387cc041c0c1, 0x4b5323ac7e21f747, 0xfd8ff03240c8e31c, 0x65d257435c44ffd3,
      0x19a])))) (.fork (.fork (.fork (.leaf 0x379cb8d) (.leaf
      (words [0xc21dec75c041c0c1, 0x88191f8c7d71f287, 0x9a8a622984a5e277, 0x82d84b592c20a702,
      0xc8f31e8c7330a4b8, 0xe8df13798d5f3358, 0x58850624138eeb37, 0xaa66717515d39743, 0x7e2d9])))
      (.leaf 0x3fc4ede3224b5d1f540cb)) (.fork (.leaf 0x1e5f5d5573f)
      (.leaf 0x18775848df13798a74041c084)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x298ca61) (.leaf 0x113b357cc8d3218c822bc88290304084)) (.leaf 0x14bc4e4126432208ff))
      (.fork (.fork (.leaf 0x113d3234c47)
      (.leaf 0x584cde63218c8531ecc732d5c8ec1f807d71f307c204180c3)) (.leaf
      (words [0xdd1f287c304240cd, 0x890c20b88061f887, 0xd88b602980a5e243, 0xd3fc0f183380c8c2,
      0x66ad9a3666d63])))) (.fork (.fork (.fork (.leaf 0x1f93208c80f)
      (.leaf 0x19a45794c9031f0c782bc87d41f080c1)) (.leaf 0x164231c0c6e2d0c8f01f147c0)) (.fork
      (.leaf 0x189b419d00d) (.leaf 0x58acc74311caf3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x669d9a5) (.leaf
      (words [0x9120647cb1f14753, 0x9de25108f022c88, 0xd8cb592d20a7429c, 0x437dcd5f2e80b9c2,
      0x6258f2]))) (.leaf 0x19aa6680c91)) (.fork (.fork (.leaf 0x16393cbcec5)
      (.leaf 0x19ab3780d75)) (.leaf 0x5cfd61d37d8b9929d0a68))) (.fork (.fork (.fork
      (.leaf 0x49249ff) (.leaf 0x66999a25d3974a58a5622588504837e8dec3798d6e3594a6a1f107c21dec108))
      (.leaf 0xc9131f47d5)) (.fork (.leaf 0x1e5d58ad613) (.leaf
      (words [0xcc1f287c30304085, 0x47de1f707d31f3c7, 0xd58b4327a0932204, 0x235a8c8231e0c3e2,
      0xee83b4cdf13798de, 0xc1048400d0003ba8, 0x5d617445cf970f45, 0x7f61e18455db9764,
      0x66b59a466898])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4055013) (.leaf
      (words [0xd61f08779030c084, 0x93b23b882c1f807, 0x1d0c722d80a74256, 0x4337cc873208c793,
      0x70f58b11263b70d6, 0x83359b3625d]))) (.leaf 0x463918435e4b1c27c08c4)) (.fork (.fork
      (.leaf 0x543cd93) (.leaf 0x19b062117523798c902e248071f547c9))
      (.leaf 0x19995cfd719412103e405d0073238c8331c07e3041c0cd))) (.fork (.fork (.fork
      (.leaf 0x161d24ec8ed) (.leaf 0x58a4ff035e0c902bc87e2)) (.leaf 0x4ad0d7f35d8b2a27f8833))
      (.fork (.leaf 0x187545c5139) (.leaf 0x18835c44ffe3b48de136bcc8424c481b1f507ce1f307c8))))
      (.fork (.fork (.fork (.fork (.leaf 0xda71f2c77b) (.leaf
      (words [0xd71f307ca1f200c3, 0x890523c08ee1f747, 0x1f0c79311cb622bc, 0x33fc0d783238c853,
      0xf8961bd8455d3161, 0x1]))) (.leaf 0x19c666dcb622d4cb49)) (.fork (.leaf 0x15d93ffcff1)
      (.leaf 0x61d586f61b11204138ffb321cc4930f4a6022e87dd1f287c01de40cb))) (.fork (.fork (.fork
      (.leaf 0x16252e64b49) (.leaf 0x19aa5d495ed3798c8d3224c8631ccb4c1f847c41dec0c3)) (.leaf
      (words [0xb822b87de1f0c0c3, 0x89de276890a22e88, 0x1f4c4930cca6027a, 0xa3b60d6e3590c933,
      0x12e3b9cee03b70ed, 0x15ed450d]))) (.fork (.leaf 0x1e6b623d871)
      (.leaf 0x7e8d7695d2d19045c116c44d112935d0c722d18a6b27c87c1))))))

/-- A part of `db6_9`. -/
def db6_9_194 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23ec8f7) (.leaf 0xfcb30d4af5))
      (.leaf 0x44f10103b90c8c2d807df)) (.fork (.fork (.leaf 0xf2d3354c35)
      (.leaf 0x6680df03798d643218c731f807d61f080c3))
      (.leaf 0x170f58f4ff03230c7a2d88b60243890c1f887ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x176920b47c9) (.leaf 0x35e0c8631f0af21f580c1)) (.leaf 0x4fa8b342820829)) (.fork
      (.leaf 0x1847403d00b) (.leaf 0x61fd71b58acfcb3a84c7430f0c352d38b072bcc7cc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5d6d755) (.leaf
      (words [0x923d88051f547ca, 0x8c7c2e70a7025109, 0x7e8df436bcc8731f, 0xc5d5973e5c3d6123,
      0x61f986]))) (.leaf 0x10123b98c8e2d887e3)) (.fork (.fork (.leaf 0x15db3b5cec5)
      (.leaf 0x7c41f080cd)) (.leaf 0x5cfd71b35d0c8d31c47e1))) (.fork (.fork (.fork
      (.leaf 0x403c9e7) (.leaf
      (words [0xd61f501070304087, 0x8a6a29887e11f607, 0x788c8d31f0c732d3, 0x458855ed37b0de63,
      0x9ac66a99a25d5174, 0x7975]))) (.leaf 0x4024c35276c90022487e1)) (.fork (.leaf 0x186b58655e5)
      (.leaf 0x1e536699877587d04840e0ec537c4811))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b5ced5) (.leaf 0x61156193590c8d321ca7424287de1f547c9032c084))
      (.leaf 0x620187661b0c8323f87d2)) (.fork (.fork (.leaf 0xfff369cd6b)
      (.leaf 0x4048edd324cb6023fc7e3)) (.leaf 0x3b90eda3b40d5e))) (.fork (.fork (.fork
      (.leaf 0x113b242c8c9) (.leaf 0x18813b64df736bcc2a2e78108)) (.leaf
      (words [0xd91f247c11e900cb, 0x4b4924048eb22d47, 0xb84c8d3220c7030d, 0x63fb0fea3f98f373,
      0x2584489067415cff, 0xe562c58894a949b1, 0x6265769590163f58, 0x19b7]))) (.fork
      (.leaf 0x175b45e5127) (.leaf 0x171957950134018fff3fc89e9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8ed1f04753) (.leaf
      (words [0x6a1f607cd0304085, 0xc893218c7b2d34a, 0x50d13944d8d78324, 0x466818785d0d1754,
      0x1e5366a99a]))) (.leaf 0x66f19ba66e19b6)) (.fork (.leaf 0x1f973cc4f1b)
      (.leaf 0x5d01619404cc871f840cb))) (.fork (.fork (.fork (.leaf 0x11212d14b1d)
      (.leaf 0x18765d256124038b6129d07d71f107c20304087)) (.leaf 0x37d0b9c29c094424cc805)) (.fork
      (.leaf 0x20c95da5755) (.leaf 0x61dd6123798c9031f8c7c31c8b4523b07cd)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e2cb89) (.leaf
      (words [0x281eb87a01d440c1, 0x9c726f490f224c8, 0xd24b0827d09e8279, 0x3378c8430d0ba22,
      0xfd23cbcecd3a84d6, 0x210003fd8fea3f98, 0x413104a405101140, 0x8419d062416504e,
      0x137b464d13344391, 0x2354ba52d138e4e2, 0x83359c76]))) (.leaf 0x450913844b912435e09ef))
      (.fork (.fork (.leaf 0x5cfcc7f) (.leaf
      (words [0xde1f087bf1d70108, 0x4a7029848191f8c7, 0x248c90321cc7930a, 0x161d961e3c58dfa3,
      0x1f92795588]))) (.leaf 0x4020ff037dcc8629807dd1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x35e48c7) (.leaf 0x187561b1120447cffc3240c8d321cc7c31c0b4e1f807cc1f0c0c1))
      (.leaf 0x20b8824204077b1d70752)) (.fork (.leaf 0x1e55411503b)
      (.leaf 0x187758b162137dcde636bcc7030a4b5929807c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fac087) (.leaf 0x79559985cf971b585d16a3208c7b31ccc472e38b5629808f61f847c10304085))
      (.leaf 0x5c6d5ef)) (.fork (.fork (.leaf 0x17553c8cecf) (.leaf 0x19aa))
      (.leaf 0x611d12a3b68ed035e4c8231c4b612d58b4627788b41f847d61f507c1))) (.fork (.fork (.fork
      (.leaf 0x61aca5f) (.leaf 0x17483240c8631f0c7b31cc7d61f081080304087))
      (.leaf 0xda731fcb5223e87cf)) (.fork (.leaf 0x18755d3d70f)
      (.leaf 0x171b3234c782d3c7e11f300c1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x461d185)
      (.leaf 0x8334d5e3218c822bd4a7420a47e11f507cc030c087))
      (.leaf 0x19c466c19a6664998853113984501014)) (.fork (.fork (.leaf 0x1e5f37dcde3)
      (.leaf 0x44891214478ff53b28c6e1f087be)) (.leaf
      (words [0xea1f807d21f080c1, 0x4b6227a090823f88, 0xfc0ed835a8c9031c, 0x240210074010ff63,
      0x173f5c4501])))) (.fork (.fork (.fork (.leaf 0x19c12564909) (.leaf
      (words [0x6023b08ea1f807de, 0xb572d38b4429d8a, 0x780daf369cc8d2d6, 0x585961257955db3,
      0x86c611d76a5d0d74, 0x66c19a46229]))) (.leaf
      (words [0x4c1f847d21f307c4, 0x4c8631e0c7330d4b, 0xb48dec3798de2359, 0x83c48f0e3b84ed43,
      0x4e4000ffe3c84f1, 0x1876611d62144b1]))) (.fork (.leaf 0x19c5463513b)
      (.leaf 0x11353798db031247d704180cb)))) (.fork (.fork (.fork (.fork (.leaf 0x405c7e1) (.leaf
      (words [0xd71f307c2030c085, 0xc72311cb571f807, 0x5e0c913218c8531f, 0xa79919a04478de03,
      0x1e6]))) (.leaf 0x19c75db4c8831d07cd)) (.fork (.leaf 0x1629413cff1)
      (.leaf 0x58acc7c31d0c71041c0c1))) (.fork (.fork (.fork (.leaf 0x18752e4cb5d) (.leaf
      (words [0xe1251c90022bc7d4, 0x4de63214b0729809, 0x8715e54138ee13b3, 0x2611d746588961e5,
      0x666d88]))) (.leaf
      (words [0xf623b08911f700c1, 0xcd6431e8b4e27908, 0xfd4ff23b50e9f3a5, 0x640110034000ffc3,
      0x134448100c402900, 0x19c666f17685c65]))) (.fork (.leaf 0x1e5f66ad999) (.leaf
      (words [0xd71f307c11d440cb, 0xcc9129808071f747, 0x4c0df13798de136b, 0x4620574e5d316224,
      0x19a])))))))

/-- A part of `db6_9`. -/
def db6_9_195 : Bank ℕ :=
  .fork db6_9_193 db6_9_194

/-- A part of `db6_9`. -/
def db6_9_196 : Bank ℕ :=
  .fork db6_9_192 db6_9_195

/-- A part of `db6_9`. -/
def db6_9_197 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ee87b81ed87b4)
      (.leaf 0x19a061d987458a561229d07d704240cd)) (.leaf 0x1f897975e53)) (.fork (.fork
      (.leaf 0x6fbcb8b) (.leaf
      (words [0xe11f24778041c0c3, 0x4b0829a8a6027787, 0x79cd5f3380c8930d, 0x13c8cee13b34df43,
      0x83318835d4d71]))) (.leaf 0xee43b68ed035789de))) (.fork (.fork (.fork (.leaf 0x12491f147a5)
      (.leaf 0x6680d783218c843208c7c311caf21f587cc)) (.leaf 0x449112235c8c713118b4327b88c2)) (.fork
      (.leaf 0x1719403d003) (.leaf 0x162b5878c7031bcb6329ac7e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ea4fa13e64f913e2) (.leaf
      (words [0x191f547c51d4c0c3, 0x944243c8f422448, 0xd3cb4c2bd4a7429c, 0x731c4ba02e70b602,
      0xee137dccd93234c8, 0xf16233cb8f243b9c, 0x668d87961ad76458, 0x7e81f9a])))
      (.leaf 0xcde2ec8a86256882e)) (.fork (.fork (.leaf 0x10133b9ce97) (.leaf 0x7c204200c1))
      (.leaf 0x19a6623186e5cfd62237b0c88321893c24008101f50107))) (.fork (.fork (.fork
      (.leaf 0x358c9df) (.leaf 0x174d58a4de73780c903234c8931f0b581f587c204200c1))
      (.leaf 0x111e3fc8c731f087be)) (.fork (.leaf 0x15db4e15375) (.leaf 0x18775848de636bcc7c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3214c83) (.leaf
      (words [0xc81f107c21dec0c1, 0x8ed22e08ae20cc7, 0xe88b4d2d08a7427d, 0x9418900f3c98c7b2,
      0x8875db974a58a962, 0x7955]))) (.leaf 0x66c18845d6162c37e0a71)) (.fork (.fork
      (.leaf 0x1899338cc87) (.leaf 0x5d20c9030ac7c2))
      (.leaf 0x19bd666574937dcc8d2e80b602d38a7424208f622447e31f4c7cb1d4c0c1))) (.fork (.fork (.fork
      (.leaf 0x3f748bb) (.leaf 0x186c3240c7c2bc80c1)) (.leaf 0xd643580d5e)) (.fork
      (.leaf 0x15ef44ed11f) (.leaf 0x18775848de636bcd743124c3c27a4084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12af) (.leaf
      (words [0xd81f587cd1f040c1, 0x9f5232081b203c7, 0x210c82311cb4d29d, 0xa450d12937e8c863,
      0x87458b95e545e116, 0x188461f987a61e1]))) (.leaf 0x2e38a61)) (.fork (.leaf 0x18773c6ced9)
      (.leaf 0x31f8c7d2d487ce))) (.fork (.fork (.fork (.leaf 0xc512c94af3)
      (.leaf 0x5d39744584cc8c31f0c732d80b5629d0a6a1f5c7ce1f307c2041c0c1))
      (.leaf 0x199b5d8161b379cdaf3354c8931c4b5c24107c3)) (.fork (.leaf 0x19ab5d5571b) (.leaf
      (words [0xe11f087c0041c087, 0xba329c0a6027787, 0x57cc7c31d4c7231c, 0xa37e8df73798db13,
      0x62e58b0f233ba0ec, 0x66c99b061dd]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27d49f3) (.leaf 0x8330d5f3348c7d2d80b562bd4a7422448290304084))
      (.leaf 0x3af0eb23aa0d5e30c88b5)) (.fork (.fork (.leaf 0x112731fcc47)
      (.leaf 0x199e667186f611d7465d1100e4010fcb3590c8531e4c732e207cd1f080c3))
      (.leaf 0x5d90ffe3b48ce331f0c7a31e08fa1f300c3))) (.fork (.fork (.fork (.leaf 0x19ab206c7e3)
      (.leaf 0x19a461b15e53240c7c31ecb442bc87d31f107c21ef80c1)) (.leaf 0x3ba0d603234c342d8c9df))
      (.fork (.leaf 0x188d416d005) (.leaf 0x11304010ff036bcd651f807cc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x626d895) (.leaf
      (words [0xdd1f3c7c1041c0c1, 0x88fa22c88ae20647, 0xd80b592d48a74277, 0xf324cc732e70b632,
      0x4138eeb37e8d5]))) (.leaf 0x625976a58f8a85)) (.fork (.fork (.leaf 0x16253c6cecb)
      (.leaf 0xd751f300cd)) (.leaf 0x5cfcf2e3b90ece3578c8631c4c3527787e11f58109))) (.fork (.fork
      (.fork (.leaf 0x117529ac9f3) (.leaf 0x187a61b562a58a56173214ba224288ff23c08ee1f580c1))
      (.leaf 0x162b58848ed)) (.fork (.leaf 0x19ab58ad5ed)
      (.leaf 0x61dcff13798dae3248c8631f07c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x400cffd) (.leaf
      (words [0xc41de4107030c087, 0x89c720a07e01f507, 0x208c7431ccc2b2bc, 0x737d0d643580c863,
      0x18453cbcdf]))) (.leaf 0xce23360c2b)) (.fork (.fork (.leaf 0x117737ecd75)
      (.leaf 0x66c17113b74c903234085)) (.leaf 0x19a05cfd62258715e52d64a7423b47d71dec0cd))) (.fork
      (.fork (.fork (.leaf 0x531490f) (.leaf 0x1629576cd782bc890123d40c3)) (.leaf
      (words [0xe11f307ca1f107c2, 0x8b072bcc9db27247, 0x16cc3530a4b582d3, 0xf3234c7e31d0c703,
      0xf373cbced23b28d5, 0x91634541d0063fd0, 0x66dd8475d]))) (.fork (.leaf 0x187745c5131)
      (.leaf 0x187a5d3962237a8de13220c7e31bcb922044109)))) (.fork (.fork (.fork (.fork
      (.leaf 0x321c7d9) (.leaf
      (words [0x71f8c7d21f040c3, 0x8fe23b08c823188, 0xd10a7424c490e240, 0xd3214c472d98b582,
      0x12f37dcde135d4c8, 0x31748576d16a44cd, 0x5d8574e5d]))) (.leaf 0x671989a5db9642)) (.fork
      (.leaf 0x12614024fd7) (.leaf 0x1874586512637e8df731c4b9e2c749e01f34107))) (.fork (.fork
      (.fork (.leaf 0x57ecb49) (.leaf 0xc863210c8223fc7d91f500c3))
      (.leaf 0x19c666f19b83238c8c1f787dc)) (.fork (.leaf 0x1e5d620d86b) (.leaf
      (words [0x922c74a6027c8752, 0xc472e78b9c2e50b, 0x5c116e3784d75338, 0xe79b1e6a46191784,
      0x1f9])))))))

/-- A part of `db6_9`. -/
def db6_9_198 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c3) (.leaf
      (words [0xde1f5c7c21de40c3, 0xcc342d80a6a29809, 0x5b8d603230c82311, 0x63b68ed43b40de63,
      0x88258a10384014f2, 0x6699]))) (.leaf 0x44c90063b68c822d587d3)) (.fork (.fork
      (.leaf 0xecf31fcc35) (.leaf 0x10623b84d5f3224b59277890022c88321f507d31f040c3))
      (.leaf 0x1765416905841510003ff8ffa0304085))) (.fork (.fork (.fork (.leaf 0x1749203c7cb)
      (.leaf 0x17194498ffc3fc8da535bcc91320cc7b1f807cd)) (.leaf 0x3b14d65)) (.fork
      (.leaf 0x176b418cfff) (.leaf
      (words [0x101f307c204240cd, 0x8c7831d0c3c2d34b, 0xfe8fcb3a54dae31f, 0x25d2170f57b55e53,
      0x19aa61d175]))))) (.fork (.fork (.fork (.fork (.leaf 0x5d0d741)
      (.leaf 0x41390123f2cec437ecd5e3218c8230ccb071f807d61f507c2041c0c3))
      (.leaf 0x83320c245f0df735b0d622e80a74)) (.fork (.fork (.leaf 0x13eb3ceceb9)
      (.leaf 0x7cc1f08087)) (.leaf 0x19a361b973f58a500e3234c701f847d61f08107))) (.fork (.fork
      (.fork (.leaf 0x3fe49e9) (.leaf
      (words [0xce1f307c2041c0c1, 0xc7a31ccb601f847, 0x490084010ee431f, 0x75c655ef578d04e4,
      0x175]))) (.leaf 0x5d4174e5d1974424cc8fa23e08071f240c3)) (.fork (.leaf 0x175358b55d9) (.leaf
      (words [0xc6230889204240c1, 0xcb8a2bd4a7423208, 0x158ded3784d75311, 0x55cfd61745951294,
      0x1e5f61dd84])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e9e) (.leaf
      (words [0xe11f287c4032c087, 0x48f823c08ee20a07, 0xe7cb9c2d34b492bd, 0x63210c8231d0c702,
      0xdf436c0da7357cc8, 0x612523b78ed337dc, 0x58d962c58a562258, 0x765da97585d59719,
      0x1e5562398]))) (.leaf 0x58b96245868c7123c07c4)) (.fork (.fork (.leaf 0xf1d37c4d65)
      (.leaf 0xc900304084))
      (.leaf 0x5cfd12044790074000ed435b8c8931c8c7129d0a6123f87c41f087bf041c0cd))) (.fork (.fork
      (.fork (.leaf 0x112723dc8c9) (.leaf 0x113335e0c903218c7031b8af21f887c2))
      (.leaf 0x11203fd0ec831c0b441f107c2)) (.fork (.leaf 0x174745ad12f)
      (.leaf 0x5d3103e3ffceda3b40de6369cc8d31f4c472d8c9e627808c9203c7e11f24106)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1ad7) (.leaf
      (words [0xc31de41090304085, 0x8a601f487ca1f207, 0xacb622d80b4e29a, 0xc37a8ce03230c823,
      0x9a3666188161e8de, 0x1e5f6699]))) (.leaf 0x45f917c45e1176)) (.fork (.leaf 0x19b93cb4ee7)
      (.leaf
      (words [0xec224c7c91f140c3, 0xb4c242890823c08, 0x234c8731fcc712d8, 0x640510123b50ed23,
      0x5d9176044b101])))) (.fork (.fork (.fork (.leaf 0x10052d5cb13) (.leaf 0xfcb3234c861f5c0c1))
      (.leaf 0x79a99a66680dfb3788cd330aca601f74109)) (.fork (.leaf 0x1fa35db574f)
      (.leaf 0x669187a61e174b576cdec37a8de13220c7e31c0c6f2d48b5029a893d2044109)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d4cb51)
      (.leaf 0x176c5d897585d397445ce97305c9938344b10003b50c7e23d40c1))
      (.leaf 0x3ba0ede3b50eca35889dd)) (.fork (.fork (.leaf 0x58b4c75)
      (.leaf 0x188137e8de73248c90321ca601f8c7c21de0107)) (.leaf 0x3fc0dfa31f47cb1f0c1080334086)))
      (.fork (.fork (.fork (.leaf 0x31cc8ef)
      (.leaf 0x19a4667199a61d186c5cf8d783240c8d321cb631f807c30304085)) (.leaf 0x23248ba22e08b5))
      (.fork (.leaf 0x19b9415d00f) (.leaf 0x163c36bcc702d10af31f607d61f08779)))) (.fork (.fork
      (.fork (.fork (.leaf 0xec7) (.leaf
      (words [0xd71f087c0041c0c1, 0xb562c20af51f807, 0x594c8331f4c342d8, 0xe4048ee83b98dfa3,
      0x104]))) (.leaf 0x2e9ca7d2218750)) (.fork (.fork (.leaf 0x17513c6cecf) (.leaf 0xa61))
      (.leaf 0x2d88b602d4cb49))) (.fork (.fork (.fork (.leaf 0x5d14a63)
      (.leaf 0x57b4f2e3578c903230c8631ecc731f807cf1f081080304087))
      (.leaf 0x19a1587cff131e4c702d087d51f0c0c3)) (.fork (.leaf 0x20c958f5629)
      (.leaf 0x61bd73f578d01240390083fe8ff63fc0edd37e8db13590c8631c4b881f5c108))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x450d141) (.leaf 0xdfb3578cd931ecc732bd47e11f507cc030c087))
      (.leaf 0x7e79f9437c4b9429a093c)) (.fork (.fork (.leaf 0x187f37ecdb1) (.leaf 0x199d))
      (.leaf 0x5cfd62935e0c8f311cb6223a87dd1f5c0cd))) (.fork (.fork (.fork (.leaf 0x188d2544901)
      (.leaf 0x79558705d4d7485d016173780c902bc89f027208f723108901d74753))
      (.leaf 0x611d7614024eca30c8b08276c7e11f307c2)) (.fork (.leaf 0x19ad45e513d)
      (.leaf 0x113444a8d7231c8c4623208c21f0c085)))) (.fork (.fork (.fork (.fork (.leaf 0x3fec7cb)
      (.leaf
      (words [0xd41f287c21de80c3, 0x4c9131f0c7931d47, 0xd317445d0962157b, 0xb668d99b61b986a5,
      0x7e59e6a79919a]))) (.leaf 0x7e81f9637c0dee2e58a6a)) (.fork (.leaf 0x161340ecff7)
      (.leaf 0x5c44c933240c71298490b23ac7e21f547cd1f140cb))) (.fork (.fork (.fork (.leaf 0x614cb5d)
      (.leaf
      (words [0xe11f587cc1f040c3, 0xc8631cca7424087, 0xd6d64257b4de7322, 0xc66a989a62117685,
      0x20c883199a]))) (.leaf
      (words [0xde1f707c3030c085, 0xc2b2ecc9e4256c7, 0xb48ece3590ce3324, 0xa3fe8ff53b78eda3,
      0x5ef450113a448100, 0x19c666f171958f5]))) (.fork (.leaf 0x20c9626d87f)
      (.leaf 0x61151354014e9736c0c9122447d7041c0cb))))))

/-- A part of `db6_9`. -/
def db6_9_199 : Bank ℕ :=
  .fork db6_9_197 db6_9_198

/-- A part of `db6_9`. -/
def db6_9_200 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x204080e)
      (.leaf 0x173f5848de629d07d7041c0cd)) (.leaf 0x110e3f88eb62cc87ad)) (.fork (.fork
      (.leaf 0xd6b30fcc2b) (.leaf 0x17483240c8631ec7d61f107c2))
      (.leaf 0x18905c450083b4cc6f1f640cd))) (.fork (.fork (.fork (.leaf 0x15ed1f747bf)
      (.leaf 0x171944990063ff0ff23694d6f324c7e31f807cd)) (.leaf 0x29ec9bd224c887)) (.fork
      (.leaf 0x174f411d003) (.leaf 0x58acd74321cc742d10107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57b95ec) (.leaf 0x576cdfa3578c8531cc7cd1f0877a04200c3))
      (.leaf 0x419105a37e0dee3790d6927a08bc)) (.fork (.fork (.leaf 0x11673c3cea1)
      (.leaf 0x19aa3b9cde71f080cd))
      (.leaf 0x66f19a3624186d5d8173f58a4df73230c892d60a7424108ea1f8c107))) (.fork (.fork (.fork
      (.leaf 0x3b649db) (.leaf 0x79d174858a161c3780c903234c7c1f847c204200c1))
      (.leaf 0x624575f461905a3cb87e21f247c4)) (.fork (.leaf 0x189554454b7)
      (.leaf 0x1f9e7e699c6626974958795ed45c116e450d11f35e0c492d08a6b23a87be))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35d4d73)
      (.leaf 0x44e904e4020edc3578c8d3224c8231f47e11f307cb041c0c1)) (.leaf 0xdf637b0de230ac77a))
      (.fork (.fork (.leaf 0x7e84ce3)
      (.leaf 0x57bd120447cffc3fc8e973798c8d321cb602d307dc1f307c304180c1))
      (.leaf 0x186d5da570f462914344c11294480de13224c7d24cc0cd))) (.fork (.fork (.fork
      (.leaf 0x100f243c8bb) (.leaf 0x3240c7c2bc87cf)) (.leaf 0x10123234c352bd47e1)) (.fork
      (.leaf 0x171144dd127) (.leaf 0x61dd61241390444048ffe3a84daf35b8d683578c4730fc9f3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5c6c0c3) (.leaf 0x186d6114c911f4c7ca1f0077a)) (.leaf
      (words [0x74251c9041f147be, 0x4d9b3378c8331d4a, 0x8f963858d161e36c, 0x6624188562097565,
      0x20c2626989]))) (.fork (.leaf 0x188f3cbcee1)
      (.leaf 0x171158acc923224c7d31c4b4e2d30a6229807cc1ef8107))) (.fork (.fork (.fork
      (.leaf 0xecf2d4cb07) (.leaf 0x61b0ec43230c8729807e01f341060304087))
      (.leaf 0x62457603348c8931c49c9242c887)) (.fork (.leaf 0x1e755dad73f)
      (.leaf 0x18455d5d7114138f163b94c8c2d70b5a2d3c7dc)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2bd0af2) (.leaf 0x3388b44271c95b23dc8921f2c0c1))
      (.leaf 0x15164fa92be338895b)) (.fork (.fork (.leaf 0x12693234c51) (.leaf
      (words [0xec20647d71f100c3, 0xc792e88a6024308, 0x10ffe3780c8531f, 0xc66618815d6161d4,
      0x66c199]))) (.leaf 0x5cfca60))) (.fork (.fork (.fork (.leaf 0xa5f24cc889)
      (.leaf 0x6690c9031f0c782d10af21f080c1)) (.leaf 0x66e0c912d807dc)) (.fork
      (.leaf 0x19a14125011) (.leaf 0x58acc74311c7e1030c086)))) (.fork (.fork (.fork (.fork
      (.leaf 0x671d9c5) (.leaf 0xdfa357caf20304084)) (.leaf 0x118435e4b1c27c08c4)) (.fork (.fork
      (.leaf 0x170f3b7cecf) (.leaf 0x19ab37848110420086)) (.leaf 0x1847321c7e1032c085))) (.fork
      (.fork (.fork (.leaf 0x4e14a09) (.leaf
      (words [0xd91f081070304087, 0x8a6a29787e01f787, 0x210c7c31e0c732e2, 0xa3788c903230c863,
      0x86e5c6562137b0de, 0x1e5d61c1])))
      (.leaf 0x668574358ad61858495db44a504e3fecde131c0b522d409f524c881b1f147c0)) (.fork
      (.leaf 0x1e7558fd613) (.leaf 0x18775848df63798de131c4a6124c88181f5c7d4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x416d057)
      (.leaf 0x20be62056385878df737d0b9c29c090424088ed1f547c51ef80c3))
      (.leaf 0x15165430d932cf8a12)) (.fork (.fork (.leaf 0x171936e4da5)
      (.leaf 0x19b05d211643b10d753240b60)) (.leaf 0x164258f15ef323cc8831f8c6e1f007be))) (.fork
      (.fork (.fork (.leaf 0x173f24cc8fb) (.leaf 0x161e3780d783240af229807d4))
      (.leaf 0x5db951652c53e43b44d5e3370c7830c8a8528349db256c8f522d40c3)) (.fork
      (.leaf 0x188f461d139) (.leaf 0x18775848de636bcc91311c7c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b347c3) (.leaf 0x19a037ecc863208c7c31cc7e01f587c2030c085)) (.leaf 0x176531fc7cf))
      (.fork (.leaf 0x15e5402cff1) (.leaf 0x61d562b31d0c711f34107))) (.fork (.fork (.fork
      (.leaf 0x5cecb53) (.leaf 0xde63234c863208c7c31e8c7329d07e11f587d31f307c41f0877b041c0c3))
      (.leaf 0x61b112940e0d6e3590c93298090a22447de1d4c106)) (.fork (.leaf 0x1f8b620d879)
      (.leaf 0x58b16225860ce03358cae3290c9a31c08eb1f147c2))))))

/-- A part of `db6_9`. -/
def db6_9_201 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24c8930)
      (.leaf 0xc923240c8c3208c7c2d58af50304087)) (.leaf 0x11744120f1c2e60811)) (.fork (.fork
      (.leaf 0xfff31ecc3f) (.leaf 0x174b3fecf1c37c4da73590b98)) (.leaf 0x3b9cc9122b8107))) (.fork
      (.fork (.fork (.leaf 0x187f206c7d3) (.leaf 0xc86320cc7c31cc7e01f587c2030c085))
      (.leaf 0x7de1f507ca1f0077a)) (.fork (.leaf 0x187340fd00d) (.leaf
      (words [0x6023a87e01f300c3, 0xc742d88b582d30a, 0xb44ec53244c8431f, 0x58490443c60f173,
      0x7445d0571958ad62, 0x1e6a7991]))))) (.fork (.fork (.fork (.fork (.leaf 0x6119844) (.leaf
      (words [0xe01f547c5030c087, 0xaf529d094424207, 0x7e8df72d80b562d3, 0xb58795d93c84ee63,
      0xf92795588261ad74, 0x1]))) (.leaf 0x53a13bc3780933)) (.fork (.fork (.leaf 0x15ef3b94ec5)
      (.leaf 0x1123)) (.leaf 0x186f5cfd12929a87e11f58107))) (.fork (.fork (.fork
      (.leaf 0x105329d49e9) (.leaf 0x17485870c903234c8631f07c204200c1)) (.leaf
      (words [0xee22e48b51f040cb, 0xc8431f0c6e2d608, 0xcbcec83b10db0324, 0x75da964258e111e3,
      0x21f]))) (.fork (.leaf 0x187958855e5) (.leaf 0x19a46668c931f787dc))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xf1c3c68f183c58f14)
      (.leaf 0x611562c3590c8d321cc7431c8a7423b87e11f547c91f08107032c084))
      (.leaf 0x66b99a46668c8f24287de)) (.fork (.fork (.leaf 0x103f379cd6f)
      (.leaf 0x18455d1113a44d500e35e4c9031f0c782d309f227c07ce1f30084))
      (.leaf 0x173f44d913031c0b6329d0a611f847c00334085))) (.fork (.fork (.fork (.leaf 0x49748ff)
      (.leaf 0x11333240c862bc87c2)) (.leaf 0x94f221c8281d74751)) (.fork (.leaf 0x176b4645127)
      (.leaf 0x44b11283ffcc7c2d3c8fa1f240c3)))) (.fork (.fork (.fork (.fork (.leaf 0x95b20bc753)
      (.leaf 0x6690c863208c7c31ccaf21f080c1)) (.leaf 0x4e5cd89)) (.fork (.leaf 0x112b3fecfcb)
      (.leaf 0x5c6d1424501134403ced03590c8d31e0c712d307cc))) (.fork (.fork (.fork
      (.leaf 0x113b2d9cb1d) (.leaf 0x7e2599b620986f58855ef3788c8731c0b6329d0a5e1dec0c3))
      (.leaf 0x671976b5c456424644ee03b78ed83b58ed43b38d6f338cc3330ac087)) (.fork
      (.leaf 0x19a161f5845) (.leaf 0x61dd6123798c9031f0c72)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e8cb9d) (.leaf
      (words [0xca1de41070304087, 0xcaf2271c8281f607, 0x590d603224c8630a, 0xd403d00a3cbcdf73,
      0x113]))) (.leaf 0x13924e2137e4dd0a07)) (.fork (.fork (.leaf 0x17633364c7d)
      (.leaf 0x18453238b621f807d7032c087)) (.leaf
      (words [0x6b29809091f500cd, 0x8c8331c4b672d38a, 0x1e176a5d2171137e, 0xe66f1890623187a6,
      0x1f9])))) (.fork (.fork (.fork (.leaf 0xec923b48b1) (.leaf 0x61b0c903234c7c2d38af224200c1))
      (.leaf 0xee83b78ed43b289db)) (.fork (.leaf 0x137b4485109) (.leaf
      (words [0x70279094422e0109, 0xcc7130f4b9c2c40a, 0x1350493fd4df735a, 0x679ad62158650544,
      0x1f9]))))) (.fork (.fork (.fork (.fork (.leaf 0x1043041c085)
      (.leaf 0x3208c7c2d807e10304085)) (.leaf 0x5d5962e58b0d9b2e7094423b47d51efc77b)) (.fork
      (.leaf 0x17633cbced5) (.leaf 0x162b31d0c712d5cb462d10b4229d49471f347c41f04108))) (.fork
      (.fork (.fork (.leaf 0x621ca75) (.leaf
      (words [0xd71f3c7c21f040c1, 0xcc7f31e8c7322bc7, 0xfe8fcb3b9cd64320, 0xf579501240390083,
      0x170]))) (.leaf 0x19a15d0d62c5764ed13798c7931d0c7227788ee1f747cd1f080c3)) (.fork
      (.leaf 0x18815d5570f) (.leaf 0x7e258775d697585d2cc7a2d648f6206c0c1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4995263) (.leaf
      (words [0xdc1f647d61f300c3, 0x490823e88f422447, 0x1e8c782d80b4c2bd, 0x23240c8d3218c853,
      0x6133ff8ed23380c9, 0x3199862418455d91, 0x83]))) (.leaf 0x35b89ea22f8085)) (.fork (.fork
      (.leaf 0x8334dfb) (.leaf
      (words [0x301f087b81eb87a4, 0xcc7e31e4c472d308, 0xb9ceca36bcda7320, 0x544e113644c11223,
      0x5c655e]))) (.leaf 0x5cfd711578cffa37e8d783240c8e320cc712d887e01f747d71f14108))) (.fork
      (.fork (.fork (.leaf 0xaf3271c9bd)
      (.leaf 0x66b19aa61b5629587561757b4c8931f0c732d38a6b1f607d61f307c2041c0c1))
      (.leaf 0x1847584d17e3c88f183b70de63590d603234c8630d4b082bcc9f5276c7e1)) (.fork
      (.leaf 0x1fa34645173) (.leaf
      (words [0xdd1f5c7cc1f280c3, 0x4b892d9c931201c7, 0x5bcc863214c7c30f, 0xc4018ff23c60de63,
      0x9b266c19a161dd62, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x448c7c5)
      (.leaf 0x19a123b47bf)) (.leaf 0xb4823c07c3)) (.fork (.leaf 0x163d419cff1)
      (.leaf 0x66c19a6667162831f490c23bc7d81f5c7cb041c0c1))) (.fork (.fork (.fork (.leaf 0x65fcb65)
      (.leaf 0x1719403cffe3ff0ffa)) (.leaf 0x671971958f55e332189eb256490020c882d1f0c0cd)) (.fork
      (.leaf 0x1f9566dd9a1) (.leaf 0x11353798daf32147d70418085))))))

/-- A part of `db6_9`. -/
def db6_9_202 : Bank ℕ :=
  .fork db6_9_200 db6_9_201

/-- A part of `db6_9`. -/
def db6_9_203 : Bank ℕ :=
  .fork db6_9_199 db6_9_202

/-- A part of `db6_9`. -/
def db6_9_204 : Bank ℕ :=
  .fork db6_9_196 db6_9_203

/-- A part of `db6_9`. -/
def db6_9_205 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1de8778) (.leaf 0x19ab37987d7))
      (.leaf 0x20cd671d9ab)) (.fork (.fork (.leaf 0x6b0cb89)
      (.leaf 0x5d31742576ced2321cc8431f0c6e1f847d41f307c81f140c3))
      (.leaf 0x101335d4c8e3210c7a2d14b132c1caf527988ba))) (.fork (.fork (.fork (.leaf 0x461c829)
      (.leaf 0x19ab3224c842d5c9471f500c3)) (.leaf 0x1012402cffe3fd0d6a)) (.fork
      (.leaf 0x171b4054ffb) (.leaf 0x162b37e8c7431c4107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e65395) (.leaf 0x61f986c5d58ffe3b44dfb37b0c8731c4b5d2404107)) (.leaf 0xde62e38a62))
      (.fork (.fork (.leaf 0x10053b84e97) (.leaf 0x321cc7031b8b4c1f380cb))
      (.leaf 0x668d73f31d4a6a1f5c77b))) (.fork (.fork (.fork (.leaf 0xc5127e49c7)
      (.leaf 0x174d58a5006379cde03240c8d3224c7c1f587c204200c1)) (.leaf
      (words [0x3324209001f70779, 0x8b0729809db271c9, 0x788da53240c8d31c, 0x25d217403c5cee53,
      0x8846209878611575, 0x1f896661]))) (.fork (.leaf 0x176d4af5259)
      (.leaf 0x61dd6123798daf31f07cc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31f8c7c31e8c78) (.leaf 0x357cc863208af20304084)) (.leaf 0x66918785d3162037b0a69))
      (.fork (.fork (.leaf 0x61fcc89) (.leaf 0x17483240b601f887c2))
      (.leaf 0x19b06698c8831f8c742d38b4423d88ec1f8c7dc1f600cd))) (.fork (.fork (.fork
      (.leaf 0xf2d25448b1) (.leaf 0x61b0c9031f0b4e2bc80c1)) (.leaf 0x176e5d90da535d8d6c2d488fa))
      (.fork (.leaf 0x15e344cd11f)
      (.leaf 0x1f8966918785d3111e413904a37c4c7231c0c292d10a6027a47c2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x124b) (.leaf 0x17545d2974031f07cd)) (.leaf 0x16133780d9b)) (.fork
      (.leaf 0x186b3c4cedf) (.leaf
      (words [0xd61f507ca041c0c3, 0xca7729ac8ec1f847, 0x7ecc8231c4b562d0, 0xe58a15ed4048ffd3,
      0x7525d217465d1173, 0x6205])))) (.fork (.fork (.fork (.leaf 0x21f52a14a7b) (.leaf
      (words [0x4225148f023b87e0, 0xcc923240b662d88b, 0x85cf233c48f0a3ba, 0x666cd9b066996295,
      0x83320c]))) (.leaf
      (words [0xfa1f747d51f3c0c3, 0x8b4429a8a6024108, 0x364c8931e4b962d8, 0xf5d60df03788de03,
      0x1e74670575]))) (.fork (.leaf 0x19a55d3571b) (.leaf 0x6114ee73b74ec9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27a49e7)
      (.leaf 0x44ecede357cc8d3218c822d64af520a47d80304084)) (.leaf 0xa0c28089f82718887)) (.fork
      (.fork (.leaf 0x10553364c3f) (.leaf
      (words [0x823d08071f640c3, 0xca5e2510931242c9, 0x214c792d8cb602c1, 0xa37d0dec3788c933,
      0x622588504e3c58df, 0x49f90795574b5c3d, 0x1fa07e69f967e]))) (.leaf 0x79d1e6a40f0de12e30a60)))
      (.fork (.fork (.fork (.leaf 0x19a1203c7e3) (.leaf 0xc90321cc732bc87cd1f080c1))
      (.leaf 0x21f72ecca87)) (.fork (.leaf 0x187f4135009)
      (.leaf 0x171944b11293b90ed03b38c903218c3c2d48b502d38b1027d08c40418084)))) (.fork (.fork
      (.fork (.fork (.leaf 0x621d885) (.leaf 0xf223c38d6030d0b0829a48b0)) (.leaf 0x61a973e5848a61))
      (.fork (.fork (.leaf 0x16253c5cec5) (.leaf 0x19a56114de629800c1))
      (.leaf 0x5cfd13640290083578c923240c8e3218c7430cc7d6))) (.fork (.fork (.fork (.leaf 0x45049f3)
      (.leaf 0x17484048c903234c7c1f080c1)) (.leaf 0x19a557bcc8731ec8f41f200cd)) (.fork
      (.leaf 0x19a758755ed) (.leaf
      (words [0x820607d21f387c3, 0x8c7c31189ee24c89, 0x788dae3580c92321, 0x13c84edb3b24de63,
      0x62015e5450cff])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fdcff3) (.leaf
      (words [0xc41f087c1030c087, 0x88331f807d21f347, 0x71c8f023b88ea22b, 0xc2d5cb4229dc9dd2,
      0x62937d0c863214b9, 0x20cd79558766115]))) (.leaf 0x82c20887791d68750)) (.fork (.fork
      (.leaf 0x113b36ecd77) (.leaf 0x11204018c903224c491f887e0))
      (.leaf 0x15e34014eca37e8c7d31e0c722d30b461f307bf04200cd))) (.fork (.fork (.fork
      (.leaf 0x4f8c95b) (.leaf 0x113344a511f))
      (.leaf 0x18475d850093cbceca357cc352d8cb4f2c209db1f847cc)) (.fork (.leaf 0x186f45ad131) (.leaf
      (words [0xea1f887e01f500cb, 0x4c84311cc3427788, 0x798db03580d5e323, 0x84048f263b78eca3,
      0x8475d5574945c103, 0x620d]))))) (.fork (.fork (.fork (.fork (.leaf 0x2d9c7e1)
      (.leaf 0x5c450063ff4c8531e47d7)) (.leaf 0x187f251c900)) (.fork (.leaf 0x116740ecfcd)
      (.leaf 0x186f5c451263c70ede3b38c863208c7129d49dc1f34107))) (.fork (.fork (.fork
      (.leaf 0x14b72d5cb39) (.leaf 0x620d74158a561731f0c7a31e0c732d3090a1f3c0c3)) (.leaf
      (words [0x2d1f887e01f0c085, 0x4d6e311c95b20c88, 0x510024000fcb3b2, 0x658f512041910614,
      0x19c]))) (.fork (.leaf 0x1e5561d586b)
      (.leaf 0x199b5d5d16e40e0dfb3798a7024c490e24308c920607e21f807cd04180c1))))))

/-- A part of `db6_9`. -/
def db6_9_206 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf
      (words [0xdc1f5c7ce1f30779, 0xaf323d08ec23a87, 0x1c8c703124b4e2d3, 0xf3380c933208c783,
      0x12a4498ff23798da, 0x170f58a1]))) (.leaf 0x44a8ffe3b48c7a2d387cb)) (.fork (.fork
      (.leaf 0xec531d4c35)
      (.leaf 0x57b4f123c28ee137e8d5e3240c8631e4b632d80a601f747d91f587c41f08108))
      (.leaf 0x58f50083fc0c862d648321f0c0cd))) (.fork (.fork (.fork (.leaf 0x171b1f7c7cb)
      (.leaf 0x15ed35d0c913218c7c2bc87cd1f080c1)) (.leaf 0x58f96342d108ec)) (.fork
      (.leaf 0x17614155003) (.leaf 0x162b5848c74311caf31f340c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x590563d) (.leaf 0x7954c7323b47c1)) (.leaf 0x79d1e6a45a0de135b0d622e30a60)) (.fork
      (.fork (.leaf 0x138d3b74eb5) (.leaf 0x6684de71f307c2)) (.leaf 0x4048ee532347e1))) (.fork
      (.fork (.fork (.leaf 0xf352a149db)
      (.leaf 0x7e259a4621187861b175558a0de03240c8d31f0c721f080c1)) (.leaf 0x4024c8c276c7e1)) (.fork
      (.leaf 0x1749587d5db) (.leaf 0x18773798daf31f4c7431c8c462d0ca601f0c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37c4ded) (.leaf 0x31ccb9c29c09c726f4890221875a))
      (.leaf 0x14fe53d14ea319c7b6)) (.fork (.fork (.leaf 0xed936bcd65)
      (.leaf 0x5d20c9031f0b601f300c1)) (.leaf 0x163c58b962c31c8c7129848f01f107c2))) (.fork (.fork
      (.fork (.leaf 0x112123b48c5) (.leaf 0xc903234c8631c0af21f847c2))
      (.leaf 0x611d0624160ffe3ba0ee43a7cc7d31b8c462c689f5276c9bf22e87d61f247c5)) (.fork
      (.leaf 0x173f459d129) (.leaf 0x61dd61244a4ffe3798daf311c9f3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x625c0cd) (.leaf 0x19a137e8c863208c7c2bc87d81f080c1)) (.leaf 0x3c98f243c88f20))
      (.fork (.leaf 0x19ab3c8cee5) (.leaf 0x187f3b90ed037dcc8f30a4b9e1f84108))) (.fork (.fork
      (.fork (.leaf 0xffb2d3cb11) (.leaf 0x66957494010de73590c8d1f847c51f080c1))
      (.leaf 0x19c02d9490f)) (.fork (.leaf 0x1f995d95751)
      (.leaf 0x17475c6d16a4000ffc3fe8ed43b40ece3234c7b30d4b8e1f84085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d24b45) (.leaf
      (words [0xca1de41070304087, 0xc8f622448281f607, 0xe88ba02e70af5271, 0xf3580c893218c2b2,
      0xf2f3c98edd37d0d6, 0x188d44ec]))) (.leaf 0x3238c8431e8c7030a89c9)) (.fork (.fork
      (.leaf 0x5874c6f) (.leaf 0x17533240c8631c87d71f107c2041c086))
      (.leaf 0x187861b8c8923f87d91f480cd))) (.fork (.fork (.fork (.leaf 0xb8b24cc893)
      (.leaf 0x61fd62944d112a4024ffc3fc8db13248c9031c4b9e27d47c3))
      (.leaf 0x176037e0d7635b0c7d1f200c3)) (.fork (.leaf 0x19ab413d015)
      (.leaf 0x103937c0de637847e01f300c3)))) (.fork (.fork (.fork (.fork (.leaf 0x83360c9)
      (.leaf 0x10123b98c8331f4b602bd47e01f5c7cc1f040c1)) (.leaf 0xdec2e5c93c2040107)) (.fork (.fork
      (.leaf 0x17473c44ed5) (.leaf 0x8f5)) (.leaf 0xdae3224b591f507d2))) (.fork (.fork (.fork
      (.leaf 0x5894a6b) (.leaf 0x5c3d5e544c112c37e8c8331ecc731f5c7c204200c1))
      (.leaf 0x66851364028ee43b40d6e3218b572d10a6023fc7d51f280c3)) (.fork (.leaf 0x1fa15905623)
      (.leaf 0x666d0132e207e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x44d5133)
      (.leaf 0x20cd3578c862bc8a7420a07e11f507cc1f04778030c087)) (.leaf 0x79c9e68378cb8a2978932))
      (.fork (.fork (.leaf 0x187537b4daf) (.leaf 0xc90)) (.leaf 0x173f5878d792d888ea1f5c0cd)))
      (.fork (.fork (.fork (.leaf 0x187924f4901) (.leaf 0x20c65da975358f5629464117f44a9126447c7e3))
      (.leaf 0x104e3c88b9e)) (.fork (.leaf 0x19a345bd13d) (.leaf
      (words [0x6423dc7e21f80106, 0x8da73240c79311cb, 0xb4cecc3b28e97379, 0xd576d1404018ff23,
      0x15e]))))) (.fork (.fork (.fork (.fork (.leaf 0x3ce4833) (.leaf 0xc893218c8231f0af21f587c2))
      (.leaf 0x36c40c3)) (.fork (.leaf 0x161740fcff1)
      (.leaf 0x1711449d01240390043ff8ff03590c8731e4c711f340cb))) (.fork (.fork (.fork
      (.leaf 0x175b2e8cb53) (.leaf 0x20cc61d96124138de63240c8731c0a7425388f522b88291f8477b041c0c3))
      (.leaf
      (words [0x9030ccc2b1f0c087, 0x8ed43b38ce33248c, 0xfe8ee03b78ed83b5, 0x55c6563d450d0043,
      0x671984]))) (.fork (.leaf 0x1fa1626587d)
      (.leaf 0x1f89666d61244c4de63380c9131f0b89201c7d71f3c751))))))

/-- A part of `db6_9`. -/
def db6_9_207 : Bank ℕ :=
  .fork db6_9_205 db6_9_206

/-- A part of `db6_9`. -/
def db6_9_208 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f7c7dd) (.leaf
      (words [0x6a29787de1f5c109, 0x4de13240c6e2e28a, 0x86161257bcee637c, 0x55d497485cfd6285,
      0x9bc666987a61e184, 0x1e68794d]))) (.leaf 0x35e0d6e359077b)) (.fork (.fork
      (.leaf 0x20bf2e9cb9d) (.leaf 0x1719404d0024000ed32d34b09)) (.leaf 0x3220c861f847c3))) (.fork
      (.fork (.fork (.leaf 0x14c71f847b9) (.leaf 0x3218c8231f0af2))
      (.leaf 0x176e5da0c7a2d38af31f307ca1f200c1)) (.fork (.leaf 0x17494124ffd)
      (.leaf 0x19c762558455795190462913a44d113044a8d7431c8b461f5c7c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x150254014fe53f14fa) (.leaf 0x4138f1c3c48b07251c8af))
      (.leaf 0x188461e98703380cd632b8ca43268c8524087d6)) (.fork (.fork (.leaf 0x11313b84ea1)
      (.leaf 0x620987a61e187061b975657950083b70c862e88b56206c7ce1f107c21ef80c1))
      (.leaf 0x19a3666d73f3230c882d107e01f58107))) (.fork (.fork (.fork (.leaf 0x3b149e1) (.leaf
      (words [0xb01f847d804200c1, 0xc7a27789dc22d08, 0x7dcd603234c8431f, 0xf4020f263b5cdfa3,
      0x7575d5174c5d215e, 0x7975]))) (.leaf 0x4038c8c30d47e1)) (.fork (.leaf 0x171953054ad) (.leaf
      (words [0xe11f707ce1ef80c3, 0xc6e3124b5323e87, 0x7a8de63218c8231c, 0xe449911f40390063,
      0x18775d4174])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d5f)
      (.leaf 0xd7835b8c7d1f2c7c5041c0c1)) (.leaf 0x29d0a6a29809c9)) (.fork (.fork (.leaf 0x7994cd3)
      (.leaf 0xc903234c870304084)) (.leaf
      (words [0xdc1f2c7c304240cd, 0xca6d24c48fe201c7, 0x208c7d31e0b882d0, 0xe61b55e53fc0de63,
      0x621187])))) (.fork (.fork (.fork (.leaf 0x100524148bb)
      (.leaf 0x44c10064010ffc3fe0ff63fc8ff036bcd783234c711f807cc))
      (.leaf 0x611d12c4000ed435d8d6c31f0c782d88b572d3caf424047e11f3077b)) (.fork
      (.leaf 0x162d45f5125) (.leaf 0x61dcdaf3594c3c29ac9e91dec087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1615) (.leaf 0x19ab66917483244c863208c722e248181f800c1))
      (.leaf 0x17645d80c7c31e8c7823d07c81d4c0c3)) (.fork (.leaf 0x18833c8cedd)
      (.leaf 0x5cf8c9331f4c712d4c8eb1f5c7cc1f1477a041c0c3))) (.fork (.fork (.fork
      (.leaf 0xea12c74b09) (.leaf
      (words [0xf41f487cf1f300c1, 0x890e24208fe23d88, 0x1ecb662d80b522d3, 0xd37ecc933218c833,
      0x86c5d1170f58a55e, 0x66a9]))) (.leaf
      (words [0x2c20647cf1d400c3, 0xca6025648fa22408, 0xd7d7583780c792d3, 0xe66a19a666819985,
      0x20b]))) (.fork (.leaf 0x1e695d85743) (.leaf 0x61dd61237987e1041c084)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0xc332c1c7cd0304087))
      (.leaf 0x15064f692ae334894f)) (.fork (.fork (.leaf 0x1183334cc47) (.leaf
      (words [0xd71f307c41f080c3, 0x8b9c2d30a601f807, 0x1e0c7330d4c282e8, 0xa3780c8231f0c7a3,
      0xf263c64eea3ba0df, 0x66a98814048])))
      (.leaf 0x19a3666d0083fc0edc3244b4329809081f747ca1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x9bd2244887) (.leaf
      (words [0xcd1f147c01de40c1, 0x8c872d98a601f507, 0xcf971158e0c92323, 0x966919a061e186c5,
      0x1f8]))) (.leaf 0x10083b70c871f580cd)) (.fork (.leaf 0x199f40f5015)
      (.leaf 0x4018c87311c8c404240cb)))) (.fork (.fork (.fork (.fork (.leaf 0x66e59b7)
      (.leaf 0x5d5174a5d00c7c23d07c8)) (.leaf 0x1f9e79c8cdd256882e)) (.fork (.fork
      (.leaf 0x163d3cecec5) (.leaf 0x666d74137d0de72e787d41f30087)) (.leaf
      (words [0xec1f847cf1ef80c3, 0xb562d48b0729dc8, 0x7c0c8d31fcc2a2d6, 0x23fd8ff03b40dfb3,
      0x9aa620587561a912, 0x1])))) (.fork (.fork (.fork (.leaf 0x12ab29dc9ff) (.leaf
      (words [0xca1f2077a041c0c1, 0x7de1f607d41f307, 0xd80b4e2d34a621f8, 0x13230c8831ecc732,
      0x9a35d117195884de, 0x1]))) (.leaf
      (words [0x7127d47d51f140c3, 0x903e40f10383784c, 0xd7964258e161f585, 0x162698965da57625,
      0x20be79d19a]))) (.fork (.leaf 0x1e6b58e5619) (.leaf 0x61dd61237987c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4115043) (.leaf
      (words [0x281f80779030c084, 0xc722d30af5271c8, 0x238c873208c7931d, 0xb3cbcdf43590d603,
      0x15d]))) (.leaf 0x13e44f68d892cb8a02)) (.fork (.fork (.leaf 0x1613379cd9b)
      (.leaf 0x66c0d743240c862424107)) (.leaf 0x5cfd71144c50122d887e31f5c0cd))) (.fork (.fork
      (.fork (.leaf 0x170f23fc8f5) (.leaf 0x35e0c902bc87e2)) (.leaf
      (words [0xfc26fc95b23d48c3, 0x8b242a14a0427f89, 0x5f0d763370c7c2ca, 0x49a125e44bd10e3,
      0x151]))) (.fork (.leaf 0x188545f5139) (.leaf 0x61dd6123798daf311c7d9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ab47a7) (.leaf 0x44b112a3ff4c7c31e8b4d1f307cb)) (.leaf 0x8192014751))
      (.fork (.leaf 0x15d93fecff5) (.leaf 0x11293b44b1d1f340c3))) (.fork (.fork (.fork
      (.leaf 0x170f2d5cb4d) (.leaf 0x66a95ef4010de63234c7c31ecc7329d07e11f4c7cc1f107c21dec0c3))
      (.leaf 0x19c658f4ff130d095b20c882d1f8c7c3)) (.fork (.leaf 0x1e776265871)
      (.leaf 0x61dd61237987cd))))))

/-- A part of `db6_9`. -/
def db6_9_209 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2414903) (.leaf
      (words [0x582c448291f300c1, 0x8c7c311cc342d88b, 0x240c8c3220c86320, 0x83fc0ec43a84c923,
      0x404900]))) (.leaf 0x116440e0f0c2e20807)) (.fork (.fork (.leaf 0xff131bcc3f)
      (.leaf 0x17483240c8629807d61f107c2))
      (.leaf 0x17495c656123590c932d4c93c24287de1f4c1070334084))) (.fork (.fork (.fork
      (.leaf 0x186b20147d5) (.leaf
      (words [0x6a29888f51f307c2, 0xc7b31ccb932d80a, 0x8a56215878df4323, 0x65d6174a5d117195,
      0x795587]))) (.leaf 0xa1228209fe)) (.fork (.leaf 0x186b40ed007) (.leaf 0xc7431ccb48))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d8d761)
      (.leaf 0x5da904e3c84df72e70b632d3cb4829d0a7025108f020647d51f14753))
      (.leaf 0x10623cd8cde2ec882d)) (.fork (.fork (.leaf 0x15e53b7cec5) (.leaf 0x7c2))
      (.leaf 0x186f5cfd1293234c7129a87e11f58107))) (.fork (.fork (.fork (.leaf 0x103f298c9eb)
      (.leaf
      (words [0xf13590c8d2e287e1, 0xffa3fc0f0e37e8d, 0x4900a4021004400, 0x95d0d61344ed04e4,
      0x797599]))) (.leaf 0xc7d23d88f4)) (.fork (.leaf 0x187958755e3)
      (.leaf 0x66b587f5d5174a4480fff3f2cec93578c8c31e4b9e2d607dc1f0c0c1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3b9cee5) (.leaf 0x18474048d643234c872d0c7e11f140c3))
      (.leaf 0x61f987461a8c87)) (.fork (.fork (.leaf 0x100536c4d6f)
      (.leaf 0x61151353240c8d31f0c782d807ce1f30084)) (.leaf 0xee73234c351f84085))) (.fork (.fork
      (.fork (.leaf 0x118d25648c3) (.leaf 0x18955c3d19344cd12c4498c7d1f8c0c3)) (.leaf
      (words [0xfc27e88ff23b47c9, 0xc522ce0a1327f89, 0x4e4fd83ab0c8831d, 0x4df126c496124d4,
      0x54214c052b939]))) (.fork (.leaf 0x175b45fd12f)
      (.leaf 0x19a466818775d310144000ff03b9cee03b78eda3a5cde632449e722b87dd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x933201c753) (.leaf 0x66919a058755ef)) (.leaf 0x3b9cd61)) (.fork
      (.leaf 0x11153fa4fcb) (.leaf 0x162b58651223fc0ed031fcc7123ac7e11f307c91f00107))) (.fork
      (.fork (.fork (.leaf 0x11332d5cb1b)
      (.leaf 0x666586f5d2570f3a54d6a35a0c8330f0b6029d09e81f807d71f140c1)) (.leaf 0xffb27a09e4))
      (.fork (.leaf 0x199b61ad845) (.leaf
      (words [0x111f887d81f307c2, 0xcc7031b8a6a20648, 0x8a51793fc8dec31e, 0x461e17585d117405,
      0x66b59a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e5cb93)
      (.leaf 0x37d8d6431ccc2b1de8084)) (.leaf 0x49a125e495124a35f09fb)) (.fork (.fork
      (.leaf 0x5d4cc79) (.leaf 0x19ad66a962e58b0c7d1f5c7c5041c0c3))
      (.leaf 0x5cf90083b14dfb3218c8231d0c7231b88ae1f707cb1f100cd))) (.fork (.fork (.fork
      (.leaf 0x3ab48b5) (.leaf 0x19a061d586c379cc8d321cc7c31c4c472d38b4c2d109081f807c30304085))
      (.leaf 0xdf037b0dea)) (.fork (.leaf 0x20cf4195051)
      (.leaf 0x187741110404010ff03784daf35d0d5e3208c282d58a6b27787d6)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1007032c085) (.leaf 0x175731f0b6023d87e11f3c7cc1f281090304085))
      (.leaf 0x66817485870db029ac9001f500cb)) (.fork (.fork (.leaf 0x17553c84ed1) (.leaf 0x1880))
      (.leaf 0x31f0c7a31d0c722d347e01f287c81f080c1))) (.fork (.fork (.fork (.leaf 0x61eca6b) (.leaf
      (words [0xc41f0875c041c0c1, 0x490023f88191f487, 0xe48b5c2d68a5e272, 0xd37e8de73220c862,
      0x62958756174138ed, 0x18795d91]))) (.leaf 0x576cc7b31c88fa1f807d61f200c3)) (.fork
      (.leaf 0x18755d45711) (.leaf 0xdb13248c9031c4c2b1f807c2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x125a49612564951252)
      (.leaf 0x37e8d5e3234c863208af529d08291f847d41f307c1030c087)) (.leaf 0xaf426f8892)) (.fork
      (.fork (.leaf 0x7e44df1) (.leaf 0x171b379cd791f081070304087))
      (.leaf 0x7e796425901617338095a23ac82e))) (.fork (.fork (.fork (.leaf 0x1f8b251c93d)
      (.leaf 0x17492bc80c1)) (.leaf 0x18475d8161d4024f213594c352c209f5276c7e11f307c2)) (.fork
      (.leaf 0x1e5345bd165)
      (.leaf 0x187741010384038ffa3fc8e973798daf3218c7c31c8c4629809f41f307c2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x416c829) (.leaf
      (words [0x71f5c7c11de80cb, 0x8a662240888203c8, 0x244c722d18af229a, 0x961156224488d793,
      0x7e2d9a5668987]))) (.leaf 0x590963c3670c752d108291f007be)) (.fork (.leaf 0x162b413cff5)
      (.leaf 0x5c3d62b3224c7431c47cb041c0c1))) (.fork (.fork (.fork (.leaf 0x187f2e74b5d)
      (.leaf 0x1e556205845321cc782d30a6020647e11f487c81ef80c3)) (.leaf 0x112131c4b45)) (.fork
      (.leaf 0x1e77671599d) (.leaf 0x3fc47c2))))))

/-- A part of `db6_9`. -/
def db6_9_210 : Bank ℕ :=
  .fork db6_9_208 db6_9_209

/-- A part of `db6_9`. -/
def db6_9_211 : Bank ℕ :=
  .fork db6_9_207 db6_9_210

/-- A part of `db6_9`. -/
def db6_9_212 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f147c3) (.leaf
      (words [0xcc1f287c41f080cd, 0xb4223d87e01f5c7, 0x48fcb3b98c7c30a, 0x45d2970f58756174,
      0x795575]))) (.leaf 0x8c222e08ae2240751)) (.fork (.fork (.leaf 0x7494b93)
      (.leaf 0x5d20c903210c821f847d61f307c2)) (.leaf 0x4020edc321c0cd))) (.fork (.fork (.fork
      (.leaf 0x12b120947a3) (.leaf 0x19c5626964232447cf)) (.leaf 0x4154c3d)) (.fork
      (.leaf 0x174140e4ffd) (.leaf 0xdb131bcb612d147d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52a54a7) (.leaf 0x79a9e6466e599b61c987061b0f263c28ee737e8d6527848b41f547c9))
      (.leaf 0x37e8df035e0086)) (.fork (.fork (.leaf 0x11213b14e9f) (.leaf 0x1f08108))
      (.leaf 0x66a186e5cfceca3b10c8f3224c712d84a6a23b47c21ef8107))) (.fork (.fork (.fork
      (.leaf 0x3794a63) (.leaf 0x1f8958a56173788b8a29788191f107c2)) (.leaf 0x576d009276c7e1))
      (.fork (.leaf 0x17694f95381) (.leaf 0x18775d250063fc8ee03b78e973798daf3234c8530d4b94)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3244c8d)
      (.leaf 0xd5e3234c863208af520a07ca0304087)) (.leaf 0x19b6622975e58c8a7b)) (.fork (.fork
      (.leaf 0x66a4c91) (.leaf 0x19a35d2570f31c8b6027c893123d07e31f5c0c3)) (.leaf
      (words [0x4424388ea203c7e3, 0x4ba02d98a7429c09, 0x8a4df737d0c8d322, 0x679559b3624575e5,
      0x20c])))) (.fork (.fork (.fork (.leaf 0xff123c48bb) (.leaf 0x3240c7c2bc80c1))
      (.leaf 0x626505a402cd6e35a49e8)) (.fork (.leaf 0x16134595121)
      (.leaf 0x10123ff8ea13578c863208c7231b8c4927cc0c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ef40a3) (.leaf 0x44d9134401cedb3218c841f607d6)) (.leaf 0x5d6174e5d10c7923dc0c3))
      (.fork (.leaf 0x18753c74edd) (.leaf 0x58ad61931d0c711f10107))) (.fork (.fork (.fork
      (.leaf 0xc852d64af5) (.leaf 0x19a55d3974a5884dfa37b0de631ccb9429a87c21dec107))
      (.leaf 0x19a866999995d54df024247e21f807d51f0c0c3)) (.fork (.leaf 0x1e555d2d73f) (.leaf
      (words [0xe21f107c11dec107, 0x8b4d29d090a20147, 0xb70df636b8c822d5, 0x75d3562a58750083,
      0x187]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x283ca0d) (.leaf
      (words [0xbc22448290304087, 0x890824008fe22f88, 0xe80af529d09e8242, 0xf3348c7d30fcba22,
      0xf393ba0ede35a8d5, 0x499aa62697565878, 0x7e]))) (.leaf 0x14a84df125031d08ed)) (.fork (.fork
      (.leaf 0x1133320cc47) (.leaf 0x1e5558a55ed324cc7831ccb4c29808191f787dc1f5c0c3))
      (.leaf 0x189036c0c84320890424007d91f500cb))) (.fork (.fork (.fork (.leaf 0x1e552044807)
      (.leaf
      (words [0xcd1f1477904180c1, 0xcb632d20b421f4c7, 0x21cc7c31ecc7231b, 0x54494d783240c8c3,
      0x7e2587861b15e]))) (.leaf 0x11224478ff63fc8eca2d187c41f087be)) (.fork (.leaf 0x18974195005)
      (.leaf 0x5c6562b4498fcb3a84c7430fcc352d4cb071f807cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x667d99b) (.leaf
      (words [0x923b47d71f2c7be, 0x8df43694c7d2c1c9, 0x8495db4138f2137e, 0x461b17555d0161e5,
      0x187]))) (.leaf 0x53d14ea319c7b6)) (.fork (.fork (.leaf 0x162b3c94ec5)
      (.leaf 0x66a9998379cc8923f87cc)) (.leaf 0x19a85cfca6a))) (.fork (.fork (.fork
      (.leaf 0x117729d49f5) (.leaf 0x1e6466a97445d0cc8c31f0c7b31cca6229847e11f081070304087))
      (.leaf 0x176444a0ffc35d8c7f31e8c781f887d81f040c1)) (.fork (.leaf 0x1e535885613)
      (.leaf 0x19ad61fd7573ffced03b24d5e3248c9031c4b9e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4035007) (.leaf 0x357cc863208af2041c084)) (.leaf 0x10644168d6b27a08bc)) (.fork
      (.fork (.leaf 0x12393624d7f) (.leaf 0xedd3780c903234085))
      (.leaf 0x18825d3562a37d8a7424ec8f7201477b))) (.fork (.fork (.fork (.leaf 0x15e524048ed)
      (.leaf 0x3240c892bc87e2)) (.leaf 0x113a3ce4d5f3234c352c689e026fc7e1)) (.fork
      (.leaf 0x187545cd133) (.leaf 0x187758b0ed33798daf3214c7d311c80f1f8c7d71f3077b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x338c831) (.leaf 0x170f3b80ede3b68ed535e0c8d32149f2))
      (.leaf 0x1e5337a8b922998109)) (.fork (.leaf 0x14ad3ff4fe9) (.leaf
      (words [0xeb1f347c01ef8107, 0x4b1a29aca6229808, 0xfc0c93321cc7431c, 0x85d4917c45d91273,
      0x7e259b0620575])))) (.fork (.fork (.fork (.leaf 0x161b2e3cb49) (.leaf
      (words [0xaf1f847d41f080c3, 0xc732d80b4e27788, 0xb4cd60357cc89321, 0x24010ffe3fe8ee13,
      0x171157bd01]))) (.leaf 0x67199bc58f518a450113a41850144038ff13ba0c90311c95b20c87de1f707c3))
      (.fork (.leaf 0x1e5f61fd871) (.leaf 0x61dd62b5848de620647cd))))))

/-- A part of `db6_9`. -/
def db6_9_213 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23bc8ed)
      (.leaf 0x100e3a84d5e3218c843208c342d88b132bd48281f507cc0304087))
      (.leaf 0x44c90063b68c822d587d7)) (.fork (.fork (.leaf 0xed93224c35) (.leaf
      (words [0xcd1f087c11dec107, 0x8ec1f8c7d41f4c7, 0x9a09de27709c9240, 0x92e48b882d84a6c2,
      0xc893210c7931ccc2, 0x4cdeb379cd5f3240, 0x5d01629585ceeb3b, 0x5566a19a66671879, 0x7e25e])))
      (.leaf 0x1f9a671d9a666818955dad7555d2171b3590c7d2e7c8191f747cb0304084))) (.fork (.fork (.fork
      (.leaf 0x1753206c7cd) (.leaf 0x11704149048405100a4000ff63f34d6f311cc3e2c74085))
      (.leaf 0x587cdeb)) (.fork (.leaf 0x1845405d005)
      (.leaf 0x5c6d62b3f2ce9531fcc352d58b4e2c4c7cc1f08106)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4574b) (.leaf 0x795570f58a961237e8c8731e4a7423d88061f747ca1dec0c3))
      (.leaf 0x111e3fc8c6e2d087bf)) (.fork (.fork (.leaf 0x150b3cbcec1)
      (.leaf 0xd7523f87c41f080cd)) (.leaf 0x199837e8d7832187c304200cd))) (.fork (.fork (.fork
      (.leaf 0x40049eb) (.leaf 0x187f3218c82)) (.leaf
      (words [0xa24008c41f540c3, 0xc4730d4b07276c9, 0x5a4c923240c7e31e, 0xe3ff8ee43a54da73,
      0x66a913b44cd11]))) (.fork (.leaf 0x176958f55d9)
      (.leaf 0x1e5d66c9999620187e61c9870585d17f44d9130447cdb131f8c74))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3b04ebf) (.leaf 0x37dcd5f3218c822bc87e11f28107030c087))
      (.leaf 0x5d5174a5d00c7b23d07c8)) (.fork (.fork (.leaf 0xfd735fcd6b)
      (.leaf 0x45e0d783240c8d31fcc7c3124c3d30d49f01f30084)) (.leaf 0xb632c247e1))) (.fork (.fork
      (.fork (.leaf 0x113124048c9) (.leaf 0x666570f35e0c902d84af227c87e21f807c2)) (.leaf
      (words [0x93221c8281f3c7c4, 0xa1028189db24048, 0xa4b5d2d24b132bd, 0x23218c7030f4c353,
      0xeb03ab0ea63a5ccd, 0xdcedf3b34eca3ad8, 0x415d00f4024ffd3c, 0x1849b12624961067,
      0xd63958d962c58896, 0x66dd84758f]))) (.fork (.leaf 0x174945d5129) (.leaf
      (words [0xe923d48ae1f3c0c3, 0x4c7f31c8c4730fc9, 0xfe8ff23a5cde6324, 0x640fd00e4018fff3,
      0x8775d2161b579512, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x7e44109)
      (.leaf 0x37e8c863208c7c2bc80c1)) (.leaf 0x543150a5421506)) (.fork (.leaf 0x1e693cb4f0f)
      (.leaf 0x162b5864ed131fcc711f847cc1f14107))) (.fork (.fork (.fork (.leaf 0x10432e4cb11)
      (.leaf 0x1711405100e4020ffd3fe8ff03b60dfa36c4da53210b0723d47d70420087))
      (.leaf 0x447cff53f34d7531189ee23087c3)) (.fork (.leaf 0x20c15d85757)
      (.leaf 0x61dcde636c4c9031f8c7c31c8c7030ac7dc1f08085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d98b642d88b60) (.leaf
      (words [0x9120a07cb1f147c0, 0x90824048ec22f08, 0xd80b4c2c44b08251, 0xf30d0ba22e70b632,
      0xdf436c4d603210c3, 0x450084010f2f3ba0, 0x44d1064418905e40, 0xcd79558905d7975c, 0x20])))
      (.leaf 0x40410063ff0ff235a09e7)) (.fork (.fork (.leaf 0x170f320cc79)
      (.leaf 0x18813240c8729807c41f08107)) (.leaf 0xec537e8c9131f8c7c2d10a601f747cb1f0c0cd)))
      (.fork (.fork (.fork (.leaf 0x3224903)
      (.leaf 0x61e1874464113044ad11f3ff0c923240c8731c09081f387cc1f0c0c1))
      (.leaf 0x17685d78da735d8d6c2d308f4)) (.fork (.leaf 0x19c1419d00f)
      (.leaf 0x113644d0daf35d09f3)))) (.fork (.fork (.fork (.fork (.leaf 0x3c5c107)
      (.leaf 0x187461a95d9357cc863210c3430acb602c207e01f0877a030c084)) (.leaf 0x3340c3)) (.fork
      (.fork (.leaf 0x17493c5ced5) (.leaf 0x171b)) (.leaf 0x61fcd783230c2929d49de1f84108))) (.fork
      (.fork (.fork (.leaf 0x5d4ca71) (.leaf
      (words [0xe01f4c7ce1f100c1, 0x9da24c48ae20147, 0x57cc903230c35298, 0x13c64eea3ba0de03,
      0x9b0669999a4048f2, 0x20c666cd])))
      (.leaf 0x668574358495db449d0024000ff63fc0eda3b34de631e4c3527787dd)) (.fork
      (.leaf 0x186f5cfd70f) (.leaf 0x795587761b8de136c4c8432088071f587d4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x45c516f) (.leaf 0x5d61612576cdfa3234c7b31ccb5723e07e11f300c3))
      (.leaf 0x5d8974e5d117305c9938449610003b500c3)) (.fork (.fork (.leaf 0x19a137c4dbb)
      (.leaf 0x100f)) (.leaf 0x173f5878df123a87e21f747d71f280cd))) (.fork (.fork (.fork
      (.leaf 0x19a524f490b) (.leaf 0x5878c903234af2)) (.leaf 0xffe3b48c7d1f300c3)) (.fork
      (.leaf 0x19b7461513b) (.leaf
      (words [0x3429809f41f307c2, 0x4c7c31d0c7231c0c, 0xa5cde636bcd79324, 0x745b113440e0ff23,
      0x187]))))) (.fork (.fork (.fork (.fork (.leaf 0x402c7d7)
      (.leaf 0x79919bc61cd7615d0d638586d5db)) (.leaf 0x24c481b201c753)) (.fork
      (.leaf 0x161d4124ff3) (.leaf 0x58acc8c321cc7f31c47e1041c0c1))) (.fork (.fork (.fork
      (.leaf 0x18732e34b5b) (.leaf 0x15ef40390043fe8ff03b28c8d3214c7d31c8b461f847c1041c0c3)) (.leaf
      (words [0x2d1f787dc1f0c085, 0xbb3279095b20c88, 0xb58ed43b38d64324, 0xa3fd4f383b78edd3,
      0x12040290044000ff, 0xf55e5576514044e9, 0x67199bc58]))) (.fork (.leaf 0x21f7625d88d)
      (.leaf 0x45d4df129b48c8))))))

/-- A part of `db6_9`. -/
def db6_9_214 : Bank ℕ :=
  .fork db6_9_212 db6_9_213

/-- A part of `db6_9`. -/
def db6_9_215 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20bc82d)
      (.leaf 0x799199b61cd76458e161858495ef2d1490a)) (.leaf 0x111a3fb8ec22cf87b7)) (.fork (.fork
      (.leaf 0xd93319cc2b) (.leaf 0x19a037c0de63590c863208c731f807d61f080c3))
      (.leaf 0x626d87e61d174858715ef35e0ce33244959242c8ff20b47dd1f2c7c30334086))) (.fork (.fork
      (.fork (.leaf 0x161f203c7bf)
      (.leaf 0x57b513a4018d783244c86320cc7c311cb1d1f587d41f347c20304085)) (.leaf 0xb3428207b0))
      (.fork (.leaf 0x175b413cffb) (.leaf 0x44d112e44b112a4498d742d34b45)))) (.fork (.fork (.fork
      (.fork (.leaf 0x588561f) (.leaf
      (words [0xe23d08ae2244107, 0xcb662d30af529d09, 0x69cc933214c7931c, 0xe5d2d6134138dfa3,
      0x188a5da975]))) (.leaf 0x12be4ad0df837b8de435fcd7635b0d622ca89fe)) (.fork (.fork
      (.leaf 0x12513b34eaf) (.leaf 0x3b9cde71f080cd)) (.leaf 0x66e15ed32308eb1f587cc))) (.fork
      (.fork (.fork (.leaf 0x3ba49e1)
      (.leaf 0x19a4666974858716123ff0ff23a5cc903234c7c1f341080304086))
      (.leaf 0x4024ff231fc9db1f847bf)) (.fork (.leaf 0x20cd545d501) (.leaf
      (words [0xd81f587d21f0c109, 0x8c8c31f4c49201c7, 0x7a8de6369cd79323, 0xe5c65642464d0383,
      0x8775d5974c5d0d73, 0x668189a61f9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x364cd91)
      (.leaf 0x188d3b74eca3b10c933208c6e2d8ca7420a47d71f307c204240c1))
      (.leaf 0x104c410903830f48b8)) (.fork (.fork (.leaf 0xe9535a4d5f) (.leaf 0xdfa37d0de035d4085))
      (.leaf 0x11404050ee83240b641f887e0))) (.fork (.fork (.fork (.leaf 0x104524f48bb)
      (.leaf 0x2bc87e11f080c1)) (.leaf 0x44c9006321c0cb)) (.fork (.leaf 0x1719450d127) (.leaf
      (words [0xb822407e01f580c3, 0x4c91311cc3323248, 0xf2cf183b94ed83a8, 0x44e113641090383,
      0x61dd87]))))) (.fork (.fork (.fork (.fork (.leaf 0x5d5c0c3) (.leaf
      (words [0xd81f587d21f340c1, 0x88c823187e01f747, 0x5c8c913224c86320, 0xb5d54ffc3fc8d783,
      0x19a]))) (.leaf 0x7e259a062157485870a60)) (.fork (.leaf 0x18973cdcedd)
      (.leaf 0x611cc8c30d47e1))) (.fork (.fork (.fork (.leaf 0xed92d5cb09) (.leaf 0x5874a6a))
      (.leaf 0x666175f5c3cdf13224c7931c48fa23d07e01f547cf1f0c0c3)) (.fork (.leaf 0x1f895d65749)
      (.leaf 0x66918785d216124048fcb36c4d5e320cc7231c09de1f307c2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ca8b282c98b24) (.leaf
      (words [0xa41e8877a1d6c753, 0xc83320947c11eb07, 0xd24b112bd495b23a, 0x23388c7431c0c472,
      0x112419cff53f60fd, 0xa937c4de11934461, 0x4f]))) (.leaf 0x7e21f607ce1f1075d)) (.fork (.fork
      (.leaf 0x14ad31e4c65) (.leaf 0x3fc0daf31cc7e01f30106032c087)) (.leaf
      (words [0xd21f287c30334086, 0xc94424f4818203c7, 0x1f0c7130f8b4c2c1, 0xf3fc8ec535d4c863,
      0x66858805d5911])))) (.fork (.fork (.fork (.leaf 0xa87256c889)
      (.leaf 0x1e6d79a999c62357425cf8d78321cc75243890c24207e30304086))
      (.leaf 0x3580c4730d0b1d27708b0)) (.fork (.leaf 0x19a7411d015) (.leaf 0xc7431c8c291f5c0c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x79d5e73) (.leaf
      (words [0x9c29c094422c4824, 0xced43b40ece37dcb, 0xcb8f1c3c58f143c4, 0xd79a1e645d8574f3,
      0x20c]))) (.leaf 0x1e70378cb882970930)) (.fork (.fork (.leaf 0x17113b64ed5)
      (.leaf 0x6690d7532247cc)) (.leaf 0x187861d8b5729ac107))) (.fork (.fork (.fork
      (.leaf 0x52c4a13) (.leaf
      (words [0xcc1f287c2041c0c1, 0x8191f607d71f387, 0x1ecc732e50b4e2d3, 0x13c60f1437b0c7c3,
      0x187a5c4562]))) (.leaf 0x19a162695ed4500eda3798d7635a4ce031e4c6f2d149f2242c7dd1f3c7c3))
      (.fork (.leaf 0x1f8958a561f) (.leaf 0x18775848de63784c7130a4818))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x11244489120447911c)
      (.leaf 0x83320c65dbd7585d5975258f4ed123a88ae1ef8107)) (.leaf 0x17685d78da72d308f4)) (.fork
      (.fork (.leaf 0x174937acda7) (.leaf 0x19ad621988461d8df737c4c903218c842d6090920447d81f58109))
      (.leaf 0x186e5cfd61e37c49091f887e01f5c0cd))) (.fork (.fork (.fork (.leaf 0x175525148f5)
      (.leaf 0x19c66255845590914344cd12f)) (.leaf
      (words [0x29256c90f23d48b5, 0xced13388cdc3234c, 0xfb0fea3f98f3b3b9, 0xe4ae1259419cffd3,
      0x671d8475db92b]))) (.fork (.leaf 0x189b464d139) (.leaf
      (words [0x911f8c7c304180c3, 0x8a6127d49f223208, 0x240c472d8caf5298, 0x83b4ce9737a8de63,
      0x384018ff23c28ed, 0x3974845a913344b1, 0x1e535d617525d]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b647d5) (.leaf
      (words [0xc81f5c7ca1f080c3, 0xc732d8cb572bc88, 0x870c903220c8531f, 0xf5d4974c5d197445,
      0xf89669199e667186, 0x1]))) (.leaf 0xbb12e9c891)) (.fork (.leaf 0x15ed403cff1)
      (.leaf 0x5c4512637e8c8231e4c712d587d61f507cd04200cb))) (.fork (.fork (.fork
      (.leaf 0x173f2e2cb53) (.leaf
      (words [0xc11dec75c1d480c3, 0x88fa23b07d91f587, 0xd48b4c29d090023f, 0xd3218c8531fcc732,
      0x741588561337b0c8, 0x7e81f9a7e25]))) (.leaf 0x30f4b1127a89e8256c8bb222482d)) (.fork
      (.leaf 0x1f976245875) (.leaf
      (words [0x111f3c7c41f08751, 0x8a6024f490823d08, 0x798c9131f0c7a29a, 0x85d1117944c4ffc3,
      0x66918785d9175])))))))

/-- A part of `db6_9`. -/
def db6_9_216 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2568958) (.leaf
      (words [0xba22b87e11f3c7c2, 0xcc3f2d64b1127a08, 0x5bcd5e3234c8931c, 0x83fe8edb36b8da53,
      0x624139012402d00, 0x1896620976444ed]))) (.leaf 0x46110583cb0cd42ea0823)) (.fork (.fork
      (.leaf 0x10093214c3f) (.leaf
      (words [0xdc1f507cd1f107c1, 0x890423f87e21f807, 0x6bcda73590c892d8, 0x83b4cece37c4de13,
      0x71958a50123b68ed, 0x7999c61f587661b1, 0x66])))
      (.leaf 0x66919a3666d8785880dfa37847e21f807d21f2c7be))) (.fork (.fork (.fork
      (.leaf 0x188b208c7d3) (.leaf
      (words [0xd71f3c7cc1ef80c3, 0xc7c31e8c7231c07, 0x4d0ff235d0c91322, 0x5611574c5d0913a4,
      0x189]))) (.leaf 0x67119b06699992662139449b51404050c92323090b)) (.fork (.leaf 0x187d4115005)
      (.leaf 0x162b31f0c74311cb4f2bcc7e11f600c3)))) (.fork (.fork (.fork (.fork (.leaf 0x61cd871)
      (.leaf 0x187e61b17565cf961237ecdaf321cb5d23a87d31ef8107)) (.leaf 0xee43b68ed035789df)) (.fork
      (.fork (.leaf 0x16133c4cecb) (.leaf 0x186c5d2117e44d8de73218b5729a89051de40cd))
      (.leaf 0x66a173f4024ff029a87e0))) (.fork (.fork (.fork (.leaf 0x44949f3)
      (.leaf 0x1e5566b19aa666d75858a561d57b4de63234c7b30a48f623d47e11f300c1)) (.leaf 0xc4730ccb09))
      (.fork (.leaf 0x188358ad5e5) (.leaf 0x18775848de6324c7c3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c94f23) (.leaf 0xd64321c106030c084)) (.leaf 0x8301f9479a0cd32540824)) (.fork
      (.fork (.leaf 0x416cd6f) (.leaf 0xc9031f0b601f3c7cc))
      (.leaf 0x79559b7625988d5cfcc752d98b6024008ec1f8c7cb1f007bf))) (.fork (.fork (.fork
      (.leaf 0x4dd48ed) (.leaf 0x171b3240c892bc80c1)) (.leaf
      (words [0x7284c8ff1f647ae, 0xc85316cc352cf8b, 0xb08ec035d8d5f322, 0x24db5264446900f3,
      0x76954194ae52914a, 0x1]))) (.fork (.leaf 0x176d464512f)
      (.leaf 0x61dd1263ffcde63240c7c31c8c471f487cb030c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa73206c75d) (.leaf 0x626988b32088fe1f480cd)) (.leaf 0x66acdf5)) (.fork
      (.leaf 0x1131402cfcb) (.leaf 0x66ad88262057555d1173e5c44eca35e4c712e78a6d1f5c107))) (.fork
      (.fork (.fork (.leaf 0x12432cecb27) (.leaf 0x1847379cc7e31e0c7330a4a741f847c41f0877b041c0c3))
      (.leaf 0x19c6625d63d3fc0d78338c9bd256c7e21f807dc1f0c085)) (.fork (.leaf 0x19a561e5847)
      (.leaf 0x17193feced03a5cde63694c8e320cc7b2d887e01f34106)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x30acc29) (.leaf
      (words [0xcb1de41070304087, 0x889120cc8251f607, 0x71c95b23d48ed230, 0x931f4c3430acb082,
      0xea13590d603364c8, 0xb100f401cf2f3b10, 0x5d]))) (.leaf 0x53094b852b94a43648a13)) (.fork
      (.fork (.leaf 0x61acc83) (.leaf 0xc8c2d808ff1f887e01f707d5))
      (.leaf 0x66e599961f987437e8c8e3230c882d10a601f287c81f0c0cd))) (.fork (.fork (.fork
      (.leaf 0xecf23ec8b1) (.leaf 0xb9e2e70b942e48b8d)) (.leaf 0x464118645a0d7527c88c6)) (.fork
      (.leaf 0x13eb464d111) (.leaf 0x112035d09f3)))) (.fork (.fork (.fork (.fork (.leaf 0x418c087)
      (.leaf
      (words [0x1f887d81f100c3, 0xb582d30a6a24ec9, 0x878c8631e0b982d7, 0x4620187661c170f5,
      0x668988]))) (.leaf 0xc932d9890e1f787dc)) (.fork (.leaf 0x17693cd4ed1)
      (.leaf 0x18455c6ced03234c8431f4c713124b582d307e11f300cd))) (.fork (.fork (.fork
      (.leaf 0x669ca6b) (.leaf 0x174841390124020ffa3f2cc9031f0c7a31cc7d71f3c7cc1f081070304084))
      (.leaf 0x19a137987dd1f540c3)) (.fork (.leaf 0x188d5d85711) (.leaf 0x161237987cd0304084)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4aed2b9) (.leaf 0xed130ccb071f340c3))
      (.leaf 0xd903190b3828307b4)) (.fork (.fork (.leaf 0xff13b34e97) (.leaf
      (words [0xcd1f087a4041c0c3, 0xc9e827848bc20c07, 0xb4cea1379cd6a311, 0xc40e10123ff8fcb3,
      0x1224449108413904, 0x199b5d0513844d9]))) (.leaf
      (words [0xeb1f887dd1f5c7c5, 0xc903230c712d8c8, 0x10ffe3fe8eda35e, 0x95cfd71940490084,
      0x795599])))) (.fork (.fork (.fork (.leaf 0xb2727ec9bf) (.leaf 0x402100640109e9))
      (.leaf 0x1874611d74c3ff8ed131e0c722c1c7e11f307c4)) (.fork (.leaf 0x136f490d239) (.leaf
      (words [0x5e24c890823a87ca, 0xb8a2d70b4e2980a, 0x784daf3224c7c2e3, 0x27e59e6a626974c3,
      0x20c]))))) (.fork (.fork (.fork (.fork (.leaf 0x44c47d3) (.leaf
      (words [0xd21f307c31de80c3, 0xc7c31e4b4429a87, 0xc44dec3244c89321, 0x35d317465d117425,
      0xe6a79919ab66919a, 0x7e59]))) (.leaf 0xc4730f4c33)) (.fork (.leaf 0x170f4034ffb)
      (.leaf 0x58acc7d31d0c711f84107))) (.fork (.fork (.fork (.leaf 0x19a12e64b61)
      (.leaf 0x795588161d961e37e8df73240c7e31f0b4c29d09de1f847c91f140c3))
      (.leaf 0x44850123b98b622d60b4e1f8c7c3)) (.fork (.leaf 0x1fa1671d9a1)
      (.leaf 0x19ab66919a361e11313784db131d0c7231c093d1f787d71f007be))))))

/-- A part of `db6_9`. -/
def db6_9_217 : Bank ℕ :=
  .fork db6_9_215 db6_9_216

/-- A part of `db6_9`. -/
def db6_9_218 : Bank ℕ :=
  .fork db6_9_214 db6_9_217

/-- A part of `db6_9`. -/
def db6_9_219 : Bank ℕ :=
  .fork db6_9_211 db6_9_218

/-- A part of `db6_9`. -/
def db6_9_220 : Bank ℕ :=
  .fork db6_9_204 db6_9_219

/-- A part of `db6_9`. -/
def db6_9_221 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d48750) (.leaf 0x66acde61f707d7))
      (.leaf 0x20c366ed9b3)) (.fork (.fork (.leaf 0x19b32e8cb67) (.leaf
      (words [0xe11f547c91d700c3, 0xa6027248f620647, 0x21cc7e31f0b0729d, 0x15878f1637e8c8d3,
      0x795588]))) (.leaf 0x44f50133fc07c3))) (.fork (.fork (.fork (.leaf 0x45b480f)
      (.leaf 0x576512c44a8ec531f0c7a2d40b4e1f307cb)) (.leaf 0x21f52e9ca7b)) (.fork
      (.leaf 0x1719403cffb) (.leaf 0x188158ac90a241090224008f6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13904e3938c4e29388) (.leaf 0x18956245883611cc872d8c7e1041c0c3))
      (.leaf 0xc882d709041f600cd)) (.fork (.fork (.leaf 0x10093b64e95)
      (.leaf 0x1999379c7c20420087)) (.leaf 0xdb13248c9030ac7d7))) (.fork (.fork (.fork
      (.leaf 0xc3527749c9) (.leaf
      (words [0xe81f847c2041c0c1, 0x4c8931f0c732d649, 0x4900e37c0de7323, 0x95d0962a57bd5e34,
      0x199]))) (.leaf 0x40390063ff0ff23a5cc33276c7e1)) (.fork (.leaf 0x16434af524f)
      (.leaf 0x1f8966918775d5974c5d2171945c112a3798da73244c7231189011f0c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31d4c6f) (.leaf 0x44e8d5f3218c8231d0af523b48290304084))
      (.leaf 0x66918785d3162037b0a67)) (.fork (.fork (.leaf 0x61fcc83)
      (.leaf 0x5c44ed837e8c8731e0c2923fc7cd1f14108030c087)) (.leaf 0x19a46664c91))) (.fork (.fork
      (.fork (.leaf 0xeeb243c8b5) (.leaf 0x61d561f45c0ffc3fc0d782e50b612bc87c3))
      (.leaf 0x44b90023b58c7e2d488301f247b81eb87a4)) (.fork (.leaf 0x15d9449d121)
      (.leaf 0x19c54631141)))) (.fork (.fork (.fork (.fork (.leaf 0x117b) (.leaf 0x320caf21f840c1))
      (.leaf 0x66f18905d91638)) (.fork (.leaf 0x186f3c44ed9) (.leaf 0x324cc7f31c87c2))) (.fork
      (.fork (.fork (.leaf 0x1f9d2a14a67) (.leaf
      (words [0xca1f0475c1d400c1, 0x88b022408191f8c7, 0x9a09de272494722c, 0x22d84b0829dca742,
      0xdf7357cc8f31e8b9, 0x90f0e3baced43b38, 0x5c6d618585d0623c, 0xaa66918705d1d744,
      0x1e7466b19]))) (.leaf 0x66847e01f540c3)) (.fork (.leaf 0x19a75d25719)
      (.leaf 0x669500f3c70dfa37c4b982044108)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27849df) (.leaf 0xfcb2c24af5)) (.leaf 0x462905e3cc8831)) (.fork (.fork
      (.leaf 0x412cc3d) (.leaf
      (words [0xd61f087c1041c0c3, 0xb6029a8a621f807, 0x218c8531e4c732e2, 0x61bd6133798d643,
      0x668199e667187]))) (.leaf 0x418105635a4b1027908b8))) (.fork (.fork (.fork
      (.leaf 0x19a3203c7dd) (.leaf
      (words [0x181f807d41f0c0c3, 0x4c832e50af229988, 0x10df037b4de1324, 0x461e587657b51704,
      0x1f8979559a]))) (.leaf 0xbb32ea49bf)) (.fork (.leaf 0x1883414d005)
      (.leaf 0x5c6562b3f2cea13a54c8631d0c3f2d48b4e2d30b1d1f807cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6215881) (.leaf 0x15ed3ff8ee43b68d5e3234c861f847cc1de80c3))
      (.leaf 0x52f94b452a8a11)) (.fork (.fork (.leaf 0x16213c5cec5) (.leaf 0xde71f300cd)) (.leaf
      (words [0x4727788c51f587c3, 0xd5e3240c8631c8c, 0xfc4f263b24d78358, 0xf579516a44e511f3,
      0x87861b57575cfd70, 0x66b19aa668d])))) (.fork (.fork (.fork (.leaf 0x44c49f5)
      (.leaf 0xde61f341060304087)) (.leaf 0x186c3780c87298090924040cd)) (.fork
      (.leaf 0x19a158855ed) (.leaf 0x170f3fc4edb3b54ec936b8c7c2d8890822bc7d21f307c3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xff83fd8ff43fc8ff0) (.leaf
      (words [0xa41de875b1d4c0c3, 0x489120cc8251f047, 0xbd4a7723ec8eb22c, 0x431e4c7431c0b492,
      0xfcb3cbceca3b20d6, 0x654fa44b912c3fec, 0x58d962c588961857, 0x20cd82fd769])))
      (.leaf 0x8329f9e79c8cdf256882e)) (.fork (.fork (.leaf 0x113336bcd73)
      (.leaf 0x19b83240c8d2988084)) (.leaf 0x18774014f1c37c4db13590b98))) (.fork (.fork (.fork
      (.leaf 0x4e6490f) (.leaf 0xc903224af21f600c1)) (.leaf
      (words [0x8720a07e11f647c9, 0x89c923fc8c322d48, 0xd3cb492bcca10281, 0xf3234c5b30f4c352,
      0xee13b28ec93a5cd5, 0x98fd83f48f373b9c, 0x415cff63fb0fea3f, 0x3944bd1224485067,
      0x564052c125849451, 0x7dd891611d7695d8, 0x8]))) (.fork (.leaf 0x186d459d131)
      (.leaf 0x18835d5574337847d81f587d21f387cc1f107be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d6c7d9) (.leaf 0x3224c8231f0c731f807c2030c085))
      (.leaf 0x66999a4668199c6668c8e2d8ca7724207dc)) (.fork (.leaf 0x113b4044fcd)
      (.leaf 0x3b38dfa3694c711f34108))) (.fork (.fork (.fork (.leaf 0x13d32e7cb31) (.leaf
      (words [0xcc1f107c21de8108, 0xa601f847d61f507, 0x240c863208c7a2e3, 0xd585cdeb3788de03,
      0x7525d4174e5d2161, 0x61e5]))) (.leaf 0x671963d58d4ce3324482d)) (.fork (.leaf 0x19b7622d845)
      (.leaf 0x19a15d2d71144d8ffc3fc8ecf3798da53218b942d6880f1f54106))))))

/-- A part of `db6_9`. -/
def db6_9_222 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22cc8b1) (.leaf
      (words [0xf31f807d71f04085, 0x8c3d2e78b462c68a, 0x798daf3234c8531c, 0x544c11224018ff03,
      0x18815d4d5e]))) (.leaf 0x44a0ffc3b40c782d307c9)) (.fork (.fork (.leaf 0xeb53174c35)
      (.leaf 0x3578c8531cc7df1f347c41f080c3)) (.leaf 0x19b858f50083fc0d7832188321f0c0cd))) (.fork
      (.fork (.fork (.leaf 0x164320cc7c5) (.leaf 0xd783218c7c2bc87d61f080c1))
      (.leaf 0x176e5d9176058d0da631e8b4423e88f61f280c1)) (.fork (.leaf 0x175f4164ffb) (.leaf
      (words [0x7130fcb631f340cb, 0xcc8e3230c7931c8c, 0x10ffe3fe8ff03f2, 0x44c904e41110124,
      0x18745c4514]))))) (.fork (.fork (.fork (.fork (.leaf 0x58e5635)
      (.leaf 0x17563218c7329d08fe23b47d21f0877b041c0cb))
      (.leaf 0x189a6240df837b8de436bcd7635b0d622d70904)) (.fork (.fork (.leaf 0x137b3b34eb7)
      (.leaf 0x19a1379c7cc1f107c2)) (.leaf 0x1f9758dd620587961c))) (.fork (.fork (.fork
      (.leaf 0xf2129c49db) (.leaf
      (words [0xcd1f087be0304087, 0x4c8731c09081f707, 0x6698815d54de2323, 0x566999a4668199c6,
      0x7e25e5]))) (.leaf 0x188a5da95e531c0b56242890123d88ea20c87dc1f20778)) (.fork
      (.leaf 0x1747584d5db) (.leaf 0x18775d20de636bcc7d31c8c462d0c085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x379cde5) (.leaf 0x161d2e70b4929c09c726f4890221875a))
      (.leaf 0x12a44a69290314c7a0)) (.fork (.fork (.leaf 0xecf3694d65)
      (.leaf 0x5d4174e5d2112b447cffc31fcc7a24f480f1f307ca1f0c0c1)) (.leaf 0x1e535d4174e5d2973f)))
      (.fork (.fork (.fork (.leaf 0x444c8c5) (.leaf
      (words [0x3d23b07e21f380cb, 0xb8e2d60b4429a89, 0x1900437b0db031c, 0x35d3162b45a91354,
      0x669187]))) (.leaf 0x11213124b1d23b07c0)) (.fork (.leaf 0x174345a5127)
      (.leaf 0x449cffe3fe8fcd)))) (.fork (.fork (.fork (.fork (.leaf 0x61fc0cb)
      (.leaf 0x66918785d2161c45c0dfa3218c821f5c7c20304085)) (.leaf 0x3b08ec03af8ebc)) (.fork
      (.leaf 0x19a13c74ee7) (.leaf
      (words [0xc21f847d81f580cd, 0x4b5a2d4cb1a27a88, 0x5c8d653218c292d8, 0xa3f2ced03b38ec43,
      0x66e57655c6d00])))) (.fork (.fork (.fork (.leaf 0xff12d14b11)
      (.leaf 0x19a05d24de73234c7227788191f847d91de00c1)) (.leaf 0x36bcc8923fc8291f507d2)) (.fork
      (.leaf 0x1f995d7d749) (.leaf
      (words [0x562d3c7cd1f04085, 0x4c8d31e4c722e78b, 0x4990043b40da5359, 0x2450113a44d11304,
      0x61fd76e5d5564]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d14b43)
      (.leaf 0x671d51753114be3234c2b20cc7b81ed8779)) (.leaf 0x3238c8431e8c7030a89c7)) (.fork (.fork
      (.leaf 0x5864c73) (.leaf 0x3a5cb1b)) (.leaf 0x4020ff03218a601f747ca1f0c0cd))) (.fork (.fork
      (.fork (.leaf 0xb592404893) (.leaf 0x19a461b0c9031f0af21f080c1)) (.leaf 0xd63)) (.fork
      (.leaf 0x19ab412d013) (.leaf 0x666d7411f507c91f0077a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x830e0bf) (.leaf 0xee83b98dfb320cc7c2d80af51f807c10304087)) (.leaf 0x7e2c93d)) (.fork
      (.fork (.leaf 0x17433c4cecf) (.leaf 0x8fa)) (.leaf 0x1e5f7954933))) (.fork (.fork (.fork
      (.leaf 0x5874a69) (.leaf 0x666d7483590c903218c7c31ecc731f081080304087))
      (.leaf 0x19a1587cff035a0c712c489f51f540c3)) (.fork (.leaf 0x1fa158f561d)
      (.leaf 0x199e667187261c17443798b532980a5f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44bd12b) (.leaf 0x17193b50c7c2d409e01f847c9)) (.leaf 0x79c1e663784b882970930))
      (.fork (.fork (.leaf 0x186b378cdaf) (.leaf 0x37987c30418084))
      (.leaf 0x173f5878ee735e4c462d888f523a87dd1f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x186f24cc901) (.leaf 0x174935e0c902bc8a60)) (.leaf 0x15ed3234c731f84109)) (.fork
      (.leaf 0x19a545bd13b) (.leaf 0x669174c585cc923240c8e31f0c7a31c4b661f887de1f307ca1f200c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x3ca4823) (.leaf
      (words [0x622bc89f31f887ce, 0x8c8231ecc722e38b, 0x478daf369cc89321, 0x661b161b576d16a4,
      0x620187]))) (.leaf 0x1f887d81f387c4)) (.fork (.leaf 0x15ed403cff9)
      (.leaf 0x79758815d60ff031d0c7129847d41f340cb))) (.fork (.fork (.fork (.leaf 0x17532e8cb4f)
      (.leaf 0xc883210c7330a8b582d587e11f600c3))
      (.leaf 0x19c6625d84559091913fe8f353b80ede3b60ce33248c901f0c087)) (.fork (.leaf 0x1f9d6255877)
      (.leaf 0x7e2599b61d91313798ce03244c7c2e24a60201c7d71f3c7c41d44109))))))

/-- A part of `db6_9`. -/
def db6_9_223 : Bank ℕ :=
  .fork db6_9_221 db6_9_222

/-- A part of `db6_9`. -/
def db6_9_224 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f5c7d5) (.leaf 0x61d47d7))
      (.leaf 0xd7235a0d5e30a0779)) (.fork (.fork (.leaf 0x1f8b2e7cb95)
      (.leaf 0x19b75d915ed4048f313ba0ee63b4cc9031ccb6023b07cd1f107c2))
      (.leaf 0x19c658f55e33fc0ce33238c862d8882d1f707c31d4c0cd))) (.fork (.fork (.fork
      (.leaf 0x14ad1f247b5) (.leaf 0x3218c843208c7c311caf21f587cc)) (.leaf 0x311cc332c24af3))
      (.fork (.leaf 0x174d411cffb) (.leaf 0x162b31bcb451f5c107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53154c1) (.leaf 0x66e0c903230b602bd47e01f787dc))
      (.leaf 0x35d8d6c3588cdc3348c2b2bc89c6)) (.fork (.fork (.leaf 0x11333b6ce9f)
      (.leaf 0xee73218c7431c88fe1f347c20334087))
      (.leaf 0x186d5d9573f3388c8c3224c712d689de23b07e11f58107))) (.fork (.fork (.fork
      (.leaf 0x3b149db) (.leaf
      (words [0xde22d089004200c1, 0x4c8831ecb9c2d589, 0xb68ecd37e8de7323, 0x240210043f2cf263,
      0x13040d9016405101, 0xb561c5859612578d, 0x199b61])))
      (.leaf 0x5859612459103f3fe4f0e3c28ecd35e09eb)) (.fork (.leaf 0x163954354a9)
      (.leaf 0x111e1f0c085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x338ccdf)
      (.leaf 0x44ecd5e3218c822bd48281f841070304087)) (.leaf 0x29c0a6629709c7221875a)) (.fork (.fork
      (.leaf 0x19bd3364c93) (.leaf 0x32187c30334087))
      (.leaf 0x621187e61b55e53fc0de63234c7d2e20b4329b493123f88071f2c7c304240cd))) (.fork (.fork
      (.fork (.leaf 0x100123e48bf)
      (.leaf 0x187e61e587661b17585d597525d3974c5d2170f45a912f321cc4723207c9))
      (.leaf 0x17603ff8ed235d8d6c31f40c3)) (.fork (.leaf 0x161d45d5121)
      (.leaf 0x413904a4010ffe3fc0fcb3b44daf3594a7527a477b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1505) (.leaf 0x19a461e17525d217404010dfa36c4da53218c8231c87d70334086)) (.leaf
      (words [0x111f807df1f300c3, 0x8a7429ac94724288, 0x364c9231e4b8b2d8, 0xb5d196185848ded3,
      0x87061a97645d6574, 0xb5e5f79559bc666d, 0x79]))) (.fork (.leaf 0x187f3c9cedb)
      (.leaf 0x1e555cf8c9331f48ec1f8c7d71f0077a))) (.fork (.fork (.fork (.leaf 0x37ecba1)
      (.leaf 0x17483240c7c31cc7c204200c1)) (.leaf
      (words [0xcf1f0c75a1d480c3, 0xc8ff23dc7dd1f547, 0xd0ca632978932242, 0xe3224c7130acb622,
      0xdf1379ccdc3348c8, 0xcd74f5c3d63645b0, 0x79a1e53626989661, 0x1e72]))) (.fork
      (.leaf 0x1e5f5d5d743) (.leaf 0x5d5cc7d041c0c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29b4a67) (.leaf
      (words [0xb820a47ca0304087, 0x8f623188c222e88, 0xeccb4e2d0890a240, 0x435d0d5f3124c332,
      0x9bc6240f313b20ec, 0x1]))) (.leaf 0x14c64e6926e324890b)) (.fork (.fork (.leaf 0x45b4c47)
      (.leaf 0x5d20c903218c7b31cc7cc1f107c2)) (.leaf
      (words [0xdd1f287c31de00cd, 0x4b4e2d0ca6024c87, 0xfc0ee43798de2324, 0x35d2173e58810083,
      0x19a])))) (.fork (.fork (.fork (.leaf 0x20c1209481b) (.leaf 0x1f89201c753))
      (.leaf 0x23088b822b8890)) (.fork (.leaf 0x199b40e500f)
      (.leaf 0x7e2587e5d597535d3174131f47ca)))) (.fork (.fork (.fork (.fork (.leaf 0x66b59ab)
      (.leaf
      (words [0x2820647d71f04107, 0x90e24208fe22b88, 0xe70b662d80b5629d, 0x736c4c93320cc732,
      0x7405cf904e37e8df, 0x188061b1]))) (.leaf 0x20be7e48cd32538822)) (.fork (.fork
      (.leaf 0x16373cbcecd) (.leaf 0xde732247cc))
      (.leaf 0x58b962c369cc7f31c4b5229ac8ec1f847d81f107c2))) (.fork (.fork (.fork (.leaf 0x494c9ff)
      (.leaf 0x7e25e6861e186e5d0d7113b10c8c3218c7b31d0a611f840c1))
      (.leaf 0x19a15dbd61f31c49f520cc7d51f380c3)) (.fork (.leaf 0x1e6b58d5613)
      (.leaf 0x66b587f58a4ffc3fd4ff23b14d6f3248c9031c4b9e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40fd039) (.leaf
      (words [0xe01f547ca030c084, 0x4a7424308f623b07, 0x76cd64321cc7931c, 0x669999c58a96195,
      0x19b]))) (.leaf 0x12be4ad0d7f2ca89fe)) (.fork (.fork (.leaf 0x15e536c4d9d)
      (.leaf 0x3780c903234b60)) (.leaf 0x1e5f24ec933))) (.fork (.fork (.fork (.leaf 0x162b251c8ed)
      (.leaf 0x66999a45d4d74c58896203784da735e0b922bc8931201c751)) (.leaf
      (words [0xb0224c7e11f107c2, 0xb582c209db23d88, 0xb44eca3578c322d8, 0x75d8500e4024ee73,
      0x184]))) (.fork (.leaf 0x188145f5131) (.leaf 0x10134028ff635bcc4730f890e24307c8030c085))))
      (.fork (.fork (.fork (.fork (.leaf 0xde12014779)
      (.leaf 0x186f37e8c903220c8531f0c7a31ccc472d8caf21f607ca1f087c11dec0c3))
      (.leaf 0x1f9e79c8ce0256882e)) (.fork (.leaf 0x15db4004ff1)
      (.leaf 0x66a19a661d584544810124044ed035b8c8e321cb562d30b0723d88eb1f74107))) (.fork (.fork
      (.fork (.leaf 0x162f2e8cb49) (.leaf
      (words [0xd41f1077b041c0c3, 0x4b0729a893b23b07, 0x1f8c7c31ccb572d3, 0x14138dec37a8c843,
      0x87d61e97425c4562, 0x1fa07e59f907e2d]))) (.leaf 0x19c658f4ff1324cc34256c90a20c882d1f8c7c3))
      (.fork (.leaf 0x1e71625d86b) (.leaf 0x112b3ff0ed03a5cc7a2d3c7cd))))))

/-- A part of `db6_9`. -/
def db6_9_225 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x240c8ff)
      (.leaf 0xc90323cc863210b1b2bd48291f587d30304087)) (.leaf 0x44f90123b98c8e2d887e3)) (.fork
      (.fork (.leaf 0xfd53144c3d) (.leaf
      (words [0xdd1f507ce1f107c2, 0xcb582d58a6c1f807, 0x875617324cc732e3, 0x65d517525d0d6295,
      0x86e61b186a5da975, 0x7e69e746665]))) (.leaf
      (words [0xae20a07cb0334084, 0x4c6f2d80b5723d48, 0xb94edd3b14c8631f, 0x66a989a5c3cf353,
      0x20c6671d9b])))) (.fork (.fork (.fork (.leaf 0x18451f747d3)
      (.leaf 0x19a46680c8631f0af21f580c1)) (.leaf 0x4010ff027a89e923dc085)) (.fork
      (.leaf 0x186d40fd005) (.leaf 0x3b90c8631c8c7130d47e11f581060304084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17645d897605d7975c) (.leaf
      (words [0xf61f747d51f287c5, 0x8dfa36bcc8731f08, 0xd5973e5c3d61e584, 0x5668187e61d986c5,
      0x1e5]))) (.leaf 0x4138f222e7881b)) (.fork (.fork (.leaf 0x15e33b64ec5)
      (.leaf 0x5d30d751f080cd)) (.leaf 0x5cfcdf03234c8424048eb1f84087))) (.fork (.fork (.fork
      (.leaf 0x40549eb) (.leaf 0x1877588490a23fc8f6)) (.leaf
      (words [0x7424048be22447e1, 0x50524024f1630fca, 0x87961c58495ef579, 0x61b18455cf96225,
      0x87c61e987661c987, 0x1]))) (.fork (.leaf 0x1871584d5e5)
      (.leaf 0x794d9a661dd74b45d10483b14dec37a8a6a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b7cedd) (.leaf
      (words [0x331f547c51f080c3, 0xc90a23d88f522c48, 0xd20b4429c09c726f, 0x431fcc7431c8b9c2,
      0x62c58896184188df, 0x8335e555db9]))) (.leaf 0x620187661b0c8523f87d2)) (.fork (.fork
      (.leaf 0x100736bcd69) (.leaf 0x10123b98c8d24387e2))
      (.leaf 0x18945908cd431e8c702d84b4e2bd095123b48321f847c01efc0cd))) (.fork (.fork (.fork
      (.leaf 0x116f24ec8c3) (.leaf
      (words [0xf21f5c7c41f080c3, 0xb582d10b432c74a, 0x234c8631d4c7231c, 0xf5871122379cd793,
      0x668170]))) (.leaf
      (words [0xd91f247b81e900cb, 0x9ff23fc8ed1f847, 0x220c512d3cb24284, 0xa49a0ff63b28d763,
      0x4c052c13904ae926, 0xa576158d960457e9, 0x5d]))) (.fork (.leaf 0x175345fd12d)
      (.leaf 0x61acc86)))) (.fork (.fork (.fork (.fork (.leaf 0x9011f54753) (.leaf
      (words [0xd81f347c104240c1, 0x8a7429a88eb201c7, 0x224c8631c0b442bc, 0x3447cdf037a8c903,
      0x62b5891622584d14, 0xa99a466818785d0d, 0x66]))) (.leaf 0x83120c283020be)) (.fork
      (.leaf 0x20c13cb4f23) (.leaf 0x162b58651223fc0ed03234c7f31c4b4c23ac7e11f247c0041c0c3)))
      (.fork (.fork (.fork (.leaf 0x11272d44b1d)
      (.leaf 0x588561e410d0043ff4de73590c8331f4b4c29809de1f807d71f147c204200c1)) (.leaf 0x66c599d))
      (.fork (.leaf 0x20cd5db575b) (.leaf
      (words [0xf023b089320140c1, 0xb44298093223d88, 0x380c752e4cb4e2d2, 0xd5894df13798de13,
      0x7e4974]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e3cb8b) (.leaf
      (words [0xaa1e907a01de4107, 0x7cf1f047b81eb07, 0x43c8f523b488920a, 0x32d24a0828189c72,
      0xc7030acba22e70b5, 0xd0cde3234c7e31d0, 0x4fa93864df137837, 0xcd671d9b766b14b8, 0x20])))
      (.leaf 0x44f913444a912035d09f3)) (.fork (.fork (.leaf 0x5d3cc7d)
      (.leaf 0x6204c90321c7c41f08107)) (.leaf
      (words [0xe024208ea1f2c0cd, 0xb5a2d60b502c689, 0xc98ed43a7cd7231f, 0x644c112941490073,
      0x62698875c3d13])))) (.fork (.fork (.fork (.leaf 0xea123148b1)
      (.leaf 0x1e555d1d61f586d5db45c112c3fc0de735e0c7c2e50b501f387cc1f0c085))
      (.leaf 0x20c037ecd7635b0b9e29c8946)) (.fork (.leaf 0x1f994175049)
      (.leaf 0x61dd87061a91344478de636bcd7431c8c7030fcb592980084)))) (.fork (.fork (.fork (.fork
      (.leaf 0xffd0304085) (.leaf
      (words [0xa23d87cc1f040c1, 0xcc732e60b5629a89, 0x88561e3208c7c31e, 0x85d5174a5d1170f5,
      0x1e55668975]))) (.leaf 0xdb9)) (.fork (.fork (.leaf 0x175b3c8cecf) (.leaf 0x161f))
      (.leaf 0x6204f163218c712d84b462d10b4229d48191f807c21f040cb))) (.fork (.fork (.fork
      (.leaf 0x61cca61) (.leaf
      (words [0xc21f041070304087, 0xcb4c20cc7e01f587, 0x238c8c3218c8431c, 0xe5848f353c50c903,
      0x66c18985d5973]))) (.leaf 0xde63218c822d649f41f547c304180cb)) (.fork (.leaf 0x187b5d2570f)
      (.leaf
      (words [0x471f847d80304085, 0x11223b10c712e389, 0x8b962c586d5e344c, 0xb61fd8455d697585,
      0x66b599])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4909240)
      (.leaf 0x833176e37e8d5e3234c863214c7f31f0b4f2bd4a7420a47e11f0477a030c087))
      (.leaf 0x8922220752)) (.fork (.fork (.leaf 0x79d4de7) (.leaf 0x31f47c2041c0c1))
      (.leaf 0x5d4973f24cc807))) (.fork (.fork (.fork (.leaf 0x1e5f251c933)
      (.leaf 0x5d24af21f080c1)) (.leaf 0x18475d8500930c8b08276c7e11f307c2)) (.fork
      (.leaf 0x19c5464d141) (.leaf
      (words [0x901f5c7cf1f080c3, 0x49f427bc9e923248, 0x798c913214c7c2c7, 0x9410100e3fe8ff23,
      0x1877579517]))))) (.fork (.fork (.fork (.fork (.leaf 0x4104811) (.leaf
      (words [0xd71f287c41f080c3, 0x890e24308c61f887, 0xd10b432c74af227c, 0xc31c8c702e70b4f2,
      0x16a4488de73218c7, 0x718455d117415861, 0x1f8966ad9a366]))) (.leaf 0x2e60a6c29a0a66)) (.fork
      (.leaf 0x162d4134ff1) (.leaf 0x17525c45623576cc8931f4a741f84107))) (.fork (.fork (.fork
      (.leaf 0x18812e74b57) (.leaf
      (words [0x191f847d41f280c3, 0x4a6a277890022bc8, 0x57cce03378c86321, 0x13b4cecd3798de13,
      0x882611d7535848ee, 0x1]))) (.leaf 0x671963d58d55ef46450143ba0ce33348c8e3230c7120b4753))
      (.fork (.leaf 0x1e6b66ed99d) (.leaf 0x620562344c0de631f0c7229808071f5c7cf1d440c3))))))

/-- A part of `db6_9`. -/
def db6_9_226 : Bank ℕ :=
  .fork db6_9_224 db6_9_225

/-- A part of `db6_9`. -/
def db6_9_227 : Bank ℕ :=
  .fork db6_9_223 db6_9_226

/-- A part of `db6_9`. -/
def db6_9_228 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f0c7bf)
      (.leaf 0x162958756123798c7430a48191f5c0cd)) (.leaf 0x20c979c5e5d)) (.fork (.fork
      (.leaf 0x6fe4b95) (.leaf 0x62518924188ee1357ccd83224b5927788b2))
      (.leaf 0x19c658f501340209ea256483220b47e31f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x12571f2c7a3) (.leaf 0x66ad62944c10064010ff23fc0de636bcc7931c4b9e1f807cc1f0c106))
      (.leaf 0x44a0ffc31f48fa1f2c0c1)) (.fork (.leaf 0x174340f4ffb)
      (.leaf 0x58acc7231c0c6f2d8c7e11f30107)))) (.fork (.fork (.fork (.fork (.leaf 0x52954a3)
      (.leaf 0x37e8d5e3234c872bd47e11f54108030c087)) (.leaf 0x3798d640418084)) (.fork (.fork
      (.leaf 0x104d3c84e95) (.leaf 0xd751f08108)) (.leaf 0x669986e5cfcc8c32207e11f14107))) (.fork
      (.fork (.fork (.leaf 0x35bc9e9) (.leaf 0x5d5d74a58a4c7c31e8c7823c08ee1f3c0c1))
      (.leaf 0x171937b4da53234c7d24287de)) (.fork (.leaf 0x16394f7d37b)
      (.leaf 0x187744cd00e3798d723218c8231f4c6e3118b4327b88c21f080c3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3224c85) (.leaf 0xd5e3234c893218c8231ccaf520a07ca0304087))
      (.leaf 0x66c98865d6962e37e8a73)) (.fork (.fork (.leaf 0x6674c93)
      (.leaf 0x5c3cc7d1f5c7cc030c087)) (.leaf
      (words [0xdc1f387c4041c0c1, 0x8fe23a88111f887, 0x1f8c352d10b1a242, 0x93ba8ee83218c823,
      0x9a6620186c4048f1, 0x66a1])))) (.fork (.fork (.fork (.leaf 0x3f9c8bf)
      (.leaf 0x3240c8d31f0af224200c1)) (.leaf 0x11864168f2e20a0822)) (.fork (.leaf 0x15ed44ed125)
      (.leaf 0xed13218c7230f49e9030c087)))) (.fork (.fork (.fork (.fork (.leaf 0x4dd40a5) (.leaf
      (words [0xd81f587cd1f040c1, 0x8eb232081b203c7, 0x210c8231ecaf229d, 0xa447cdfa3234c863,
      0x62e58a516a450113, 0x1187e61e987861d1, 0x62]))) (.leaf 0x61e174b5c6570f37b4a6b)) (.fork
      (.leaf 0x18793c74ed9)
      (.leaf 0x666d75a5c456193c58df43238c873208b622d3c94724c490920607e31f340c3))) (.fork (.fork
      (.fork (.leaf 0xc712d14af5) (.leaf 0x20c67e49f8967199b137c4b922e20b6129c4a6624e8890)) (.leaf
      (words [0xfa1f747d51f3c0c3, 0xa6a298090b24108, 0x364c913224c792d3, 0x1668175f5d38df03,
      0x19c]))) (.fork (.leaf 0x19c15da5719)
      (.leaf 0x61dcde636c4c7c31d0c7229807e01f307c21de4084)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27fc9fb) (.leaf 0x626988b2d6c0c1)) (.leaf 0x4db92423648c66)) (.fork (.fork
      (.leaf 0x112731fcc49) (.leaf 0x5d20c9032187d61f107c2))
      (.leaf 0x5d917603690c7f1f307ca1f200c3))) (.fork (.fork (.fork (.leaf 0x19c120b47dd)
      (.leaf 0x19a45794c9031f0c782d10af21f080c1)) (.leaf 0xfcb3a7cb1b)) (.fork
      (.leaf 0x188f417500b) (.leaf
      (words [0xf1f807c404240c3, 0xcb602d30a6023a88, 0x210c7d2e54b922d8, 0x93788de03240c8e3,
      0x18475d2171]))))) (.fork (.fork (.fork (.fork (.leaf 0x666d999) (.leaf
      (words [0xd71f041070304084, 0xb0829d09de1f747, 0x20cc7330d0b632d8, 0x63b90dfa357cc933,
      0x61b17485cf8ee]))) (.leaf 0x45c1166311c8c4)) (.fork (.fork (.leaf 0x16233c6cecd)
      (.leaf 0x6660de735d4c8923f87cc))
      (.leaf 0x66f189061e186e5cfcf313b78ed23b38c883218c8231c0c6e2d587e11f587d4))) (.fork (.fork
      (.fork (.leaf 0x117729dc9f3) (.leaf 0x19aa5d35012379cc8c31f0c7a31cc7e11f081080304087))
      (.leaf 0x44a8ffe3b44ece369cc783118b0923ec7cd)) (.fork (.leaf 0x19ab58bd5ef)
      (.leaf 0x5c3cdb1321c7c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x401d005)
      (.leaf 0x403c7e0)) (.leaf 0xf323ca0d63)) (.fork (.fork (.leaf 0x462cd75)
      (.leaf 0x19b06670de035d4c903234085)) (.leaf 0x173f23d47d71efc0cd))) (.fork (.fork (.fork
      (.leaf 0x543c95b) (.leaf 0x19aa620575658a4d782980086)) (.leaf 0x21f526fc893)) (.fork
      (.leaf 0x187945d5131) (.leaf
      (words [0xcc1f1477b0418085, 0xca6023a88111f8c7, 0x798daf31f4c75311, 0xa3b80ede3b4cdea3,
      0x88061e161c447d00, 0x7955]))))) (.fork (.fork (.fork (.fork (.leaf 0x324c7e1)
      (.leaf 0x611513040190043ff0ff23fc0daf35e0c8e2d887e01f5c7cc)) (.leaf 0x20cc7e81e743388ce0))
      (.fork (.leaf 0x137b3fe4fe3) (.leaf 0x37d8dec35d4d7229ac8c41de4107))) (.fork (.fork (.fork
      (.leaf 0x16172e2cb45) (.leaf 0x66a8ec4379cc8731f0c7a2d80a741f847cc1f10778041c0c3))
      (.leaf 0x19c65c4563d3fe8ff1338cc9031fc95b24288b11f587c3)) (.fork (.leaf 0x1e5f61fd86d)
      (.leaf 0x18775848de631ec7cd))))))

/-- A part of `db6_9`. -/
def db6_9_229 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ee23b08ea)
      (.leaf 0x1130449900e4020ffa3fc0ed03a84db13578c8730f40cd)) (.leaf 0x44c90063b68c822d587d5))
      (.fork (.fork (.leaf 0xed93224c33) (.leaf 0xbb326fc893))
      (.leaf 0x671176558f563557b5190462913a3fc0c7d1f2c7c30334085))) (.fork (.fork (.fork
      (.leaf 0x175520647c9) (.leaf 0x67199c05db964232447d9)) (.leaf 0x161f37c0dee1efc77b)) (.fork
      (.leaf 0x176f419d003) (.leaf 0x1f89669187861d17485c6d62b5870c923230c7a31ccb4e2d107d7))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d1d743) (.leaf
      (words [0x642d34a611f747cd, 0x8ecb369cd5e3240b, 0xcb8f0a3ba0eda3b3, 0x35c6513a44c0fcb3,
      0x79b574]))) (.leaf 0xfea3af8c662ce87b5)) (.fork (.fork (.leaf 0x14ad3b44ebd)
      (.leaf 0x1f307c2)) (.leaf 0x199b5cfcdfa3234c8631c47e11f58108))) (.fork (.fork (.fork
      (.leaf 0x3fec9e7) (.leaf 0x15ef578d13440490084010dfa3234c7b31cc7e11f08108))
      (.leaf 0x41510093b70b082bd49db22ec8b022447e11ef8086)) (.fork (.leaf 0x175358b55db)
      (.leaf 0x113d44a511f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ad4eb3) (.leaf
      (words [0xc91f10107030c087, 0x88b122448281f847, 0x9dc9de271c8f023b, 0x82e70b562d24af52,
      0xd6f3214c7431c0c2, 0x6cf2f3b28df737d0, 0x58a562258615ed57, 0x833575258d962c])))
      (.leaf 0x5d5174a5d00c7923d07c8)) (.fork (.fork (.leaf 0x3cbcd65)
      (.leaf 0x611575858a511f3ff8ffc3c98c903230ba22d808ff20647d8)) (.leaf
      (words [0xe123dc8ee1f0877b, 0xcb5d29d0a6a29849, 0x784c8931d0c72311, 0xe44ed13344a4f163,
      0x88261d974a5cfd61, 0x7955])))) (.fork (.fork (.fork (.leaf 0x113124148c5)
      (.leaf 0x44ccd783240c8d3218c75311caf21f8c7c2))
      (.leaf 0x590163658b1622586160e58115fa4df51223fd8eca31c08eb)) (.fork (.leaf 0x174d45d5127)
      (.leaf 0x187758491263798daf311c9f3)))) (.fork (.fork (.fork (.fork (.leaf 0x1e67) (.leaf
      (words [0xd41f487c30304085, 0x8c842d147e21f807, 0x5d8dfa3784c8e321, 0x4668d99b62698784,
      0x66ad9a]))) (.leaf 0x4ad12b24ac12ac)) (.fork (.leaf 0x19c53cecee9) (.leaf
      (words [0xe11f287c91f140c3, 0xcc712d30a6023ac7, 0x48ed43b48c8d31f, 0x561bd764588512c4,
      0x79559b0620587])))) (.fork (.fork (.fork (.leaf 0x100f2d84b13) (.leaf
      (words [0xe11f607d604200c1, 0x4b4e23d88f520887, 0x218c7d31e8c462d8, 0x3cb8ee73b78ece3,
      0x71b40490083fe8ff, 0x1]))) (.leaf
      (words [0x291f747c31d68086, 0xc902ecc9bf256c8, 0x54ff53cd8ec535e, 0x58f95ef463113d4,
      0x67199c]))) (.fork (.leaf 0x20c15d7d753)
      (.leaf 0x61fd7554498ffc3fc8ed03a5cde63694c7b311cb9e2d84b1d1f34106)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d74b57) (.leaf 0x12bf20cc8251e907a0))
      (.leaf 0x3b90eda3b40ec635789e1)) (.fork (.fork (.leaf 0x163d3374c6f)
      (.leaf 0x1881379cc923240c8729807c41f08107))
      (.leaf 0x3ba8ee83b80ede3b4cc9131f8c792d108ae1f487ce1f207c3041c0cd))) (.fork (.fork (.fork
      (.leaf 0x31f48fb) (.leaf 0x7e81e74625987f5dbd63c3380c8d31fcc71))
      (.leaf 0x176e5d90da735d8d6c2d488fa)) (.fork (.leaf 0x19bb4175015)
      (.leaf 0x187744d9134447904436bcc7029ac9de23b47c21f00778)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b6c0cb) (.leaf 0xaf20304084)) (.leaf 0x3794de0)) (.fork (.fork
      (.leaf 0x17493c5ced3) (.leaf 0xca)) (.leaf 0x171136c0c892d80b522d40b4c2d087d41f480cb)))
      (.fork (.fork (.fork (.leaf 0x5d24a6d)
      (.leaf 0x17455c44f0e3c28c7c31e0b8f2d307d71f387cc1f280c1))
      (.leaf 0x668561f3fc4c8631e4c712d10a6023fc7d51f280c3)) (.fork (.leaf 0x18455c6570f)
      (.leaf 0x61dd6123798de131c4c29))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45ad165)
      (.leaf 0x6240db03210c8223fc7d91f500cb)) (.leaf 0x20c682f0df9)) (.fork (.fork
      (.leaf 0x624cdb1) (.leaf 0x19b1)) (.leaf 0x164258e0c922d94b622d38b4c2d0890023d87e2))) (.fork
      (.fork (.fork (.leaf 0x199b24cc90b) (.leaf 0x58a4ff03798c903234af22720106))
      (.leaf 0x587d133321cc4923100cb)) (.fork (.leaf 0x19b145fd141)
      (.leaf 0x44891213fc8eca3b10e9736bcc7f31f0c7431c8c7030d0b6227d09f223b07d7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x400c7cd) (.leaf 0x19a12e48819)) (.leaf 0x162b58847c1)) (.fork
      (.leaf 0x161f4124ff1) (.leaf 0x5d34b921f34107030c085))) (.fork (.fork (.fork
      (.leaf 0x186d2e24b57) (.leaf 0x1f84085)) (.leaf
      (words [0x321f787dc1f0c085, 0xc2b2ecc9e4256c8, 0xb58ed43b38d64324, 0xa3fd4f383b78edd3,
      0x13a448100a4000ff, 0x199bc58f55e54501, 0x67]))) (.fork (.leaf 0x20cd6265885)
      (.leaf 0x161244c0de631f0c72201c7d71f3c753))))))

/-- A part of `db6_9`. -/
def db6_9_230 : Bank ℕ :=
  .fork db6_9_228 db6_9_229

/-- A part of `db6_9`. -/
def db6_9_231 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4823)
      (.leaf 0x19a061156123798c821f5c0cd)) (.leaf 0x11183fb0ec02cf07b5)) (.fork (.fork
      (.leaf 0xd7f314cc2b) (.leaf 0x5da4ee8338cc933240b1a1f747cd030c087))
      (.leaf 0x10133fc0ee43230b601f747c3))) (.fork (.fork (.fork (.leaf 0x1617201c7c1)
      (.leaf 0x611571945011263ff0ff23b40da535e0c933240c8331ec9f21f807cd)) (.leaf 0x2ec4a8729f49bf))
      (.fork (.leaf 0x1755414cffb) (.leaf 0x162b35d0c742d10107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x586d617) (.leaf
      (words [0xae20647dd1f64107, 0xaf529d090123d08, 0x69cc7931ccb9c2d3, 0x15c3d04e37e8de73,
      0x88a61c576a5d7974, 0x6249]))) (.leaf 0x464118645f0dee3790d7527c88c6)) (.fork (.fork
      (.leaf 0x11853cb4ea1) (.leaf 0x5d3174257b55e54020edc379cb982d587c41f080cd))
      (.leaf 0x5cfd62929d08ea1f28107))) (.fork (.fork (.fork (.leaf 0x3b649e1) (.leaf
      (words [0xd31f34779041c0c1, 0xa6a23b08eb1f787, 0x1d4c6e2d60b562d1, 0x43380c8d31f0c7b3,
      0x6253ff0ff23a5cd7, 0xfd87c61e986d5c6d, 0x1e7461])))
      (.leaf 0x111e3fc8da73240c7c1f887cb1f107c2)) (.fork (.leaf 0x19b7541d4c1)
      (.leaf 0x18775848de636bcc702d087e01f707c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35f8d7c) (.leaf 0x5c44ec935bcc782d5cb4c2bd47d70304087)) (.leaf 0xf263c70f1230cc8b4))
      (.fork (.fork (.leaf 0x831cce3) (.leaf 0x5d597483240c8d31f0b601f300c1))
      (.leaf 0x79558825d3573f58a8df43784b9c29d08f7))) (.fork (.fork (.fork (.leaf 0x1017243c8bf)
      (.leaf
      (words [0xdc1f307c3032c085, 0x8b4c27c87e01f787, 0x230c8731e0c472d8, 0x3ba0daf35e0c903,
      0x8745c64ffc3fe8ff, 0x6691]))) (.leaf 0x611d7645d8100931c8c332d849db1f847cc1f007be)) (.fork
      (.leaf 0x170f44c512b) (.leaf 0x1877584904e41110124010ffe3fc0fcb36bcd683578c4727a09de))))
      (.fork (.fork (.fork (.fork (.leaf 0x174b041c0c1)
      (.leaf 0x66917483244c8631c87d31f287c01de80c1))
      (.leaf 0x5db97645d816343698d9b31e8b4423e88f61f280c1)) (.fork (.leaf 0x18953ceced9)
      (.leaf 0x19a53c70f162e5c7e1))) (.fork (.fork (.fork (.leaf 0xed32d3cb09)
      (.leaf 0xc903230c7c31ecc721f807c204240c1))
      (.leaf 0x19c6626976e5d90cd23224c712d88b4424108fa23b00c3)) (.fork (.leaf 0x1e775db5745)
      (.leaf 0x44e113644d0fcb320cb57)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c48b10) (.leaf 0x10612c448c222b8890)) (.leaf 0x7e21f607ce1f1075b)) (.fork (.fork
      (.leaf 0x137531ccc5d) (.leaf
      (words [0x3b203c7d81f247c4, 0x8c352e88b6029a89, 0x4900e3c98ee537a, 0x361d9719587913a4,
      0x19b]))) (.leaf 0x6688c9120447dd))) (.fork (.fork (.fork (.leaf 0xa73251c889)
      (.leaf 0x19a458495e33240c8d321cc7c31e0c472d34b451f807d31f347c50304085))
      (.leaf 0x40410063ff0ff235bcd68)) (.fork (.leaf 0x19a14125013) (.leaf 0x100430ccb071f5c0c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x79ade69) (.leaf 0x79917645d15635585c0c1))
      (.leaf 0x5420d932ce8a0e)) (.fork (.fork (.leaf 0x17113b64ed1)
      (.leaf 0x19ab4018d723224c843118b1a251c8ff1f607d61f500cb)) (.leaf 0x186f5d0490a23d48ec)))
      (.fork (.fork (.fork (.leaf 0x13dd29f4a05) (.leaf
      (words [0xcf1f081070304084, 0xcb6129a87e01f607, 0x84cd643230c7b31c, 0xb61b97485c656215,
      0x66a999]))) (.leaf 0x5d5974c5d08c7c23d87ca)) (.fork (.leaf 0x1e775905619)
      (.leaf 0xc7f31f0c712d2090823d87d71f100c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1106441110244010fe) (.leaf 0xdfa35787e11de8108)) (.leaf 0x164258e0d9d2d208f0))
      (.fork (.fork (.leaf 0x1743378cda7) (.leaf 0x66c0d753240b60))
      (.leaf 0x66c19aa66997555cfd71945d11434044c4924308f51f8c0c1))) (.fork (.fork (.fork
      (.leaf 0x174d24f48f7) (.leaf 0x199c6669748587cde035e0c902bc87d5)) (.leaf
      (words [0x871f847c81f107ae, 0x49c9256c8f522d48, 0x1ecc352d4cb0729f, 0xc3364cd43234c7c3,
      0xfe23cececa3388cd, 0xe126244bd1223fd8, 0x611d76e52c12be4a, 0x19c1]))) (.fork
      (.leaf 0x18994645137) (.leaf 0x44b10003ff8ed131f0c7831c4b582d30b442c1caf51f707cf1f300c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x3b547cd) (.leaf
      (words [0xe01f5c7ca030c085, 0xcb6324148c81f887, 0x214c7c31e8c73311, 0xc447cff03240c8e3,
      0x86f5d317465d1161, 0x1f89669199e6671]))) (.leaf 0x242890023d88ec)) (.fork
      (.leaf 0x15e54024ff5) (.leaf 0x1e556208c8431d0a7523a87cd1f107c21de00cb))) (.fork (.fork
      (.fork (.leaf 0x17432e2cb4f)
      (.leaf 0x5d20de63240c8d3218c7a2d30a741f847d61f487cc1f107c21dec107)) (.leaf 0x61c986e61b0c89))
      (.fork (.leaf 0x1f936245875) (.leaf
      (words [0xf201c7d71f307c2, 0x490823f8890206c8, 0xe30a6b298093a24c, 0xb31c8c7031b8b922,
      0xcae3290c9a31f0c7, 0x5cde13694ce03358, 0x44b11263ff0ed03a, 0x445d0116f45a112e,
      0x1f9e62597575d1d7])))))))

/-- A part of `db6_9`. -/
def db6_9_232 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944)
      (.leaf 0xc923240c8c3208af50304087)) (.leaf 0x11784130f202e7081b)) (.fork (.fork
      (.leaf 0x1007320cc3d) (.leaf
      (words [0xe31f087c11d40107, 0xa7029849dc242c7, 0xd84b592d3cb0829d, 0xf3248c9031ccc292,
      0xeeb3b60dfa37b0d5, 0xf5621418904e3c50, 0x1fa07e69f8b61]))) (.leaf
      (words [0x2e1f887ca1f0c0cd, 0x8b622d8090e24308, 0x380c923230c7c31e, 0xd58a90083fc0df03,
      0x8775d3973e5c4563, 0x1f9e66a999861e1])))) (.fork (.fork (.fork (.leaf 0x187f20647d7)
      (.leaf 0x44d500c4028ee03b78c342d64af224140c3)) (.leaf 0x66e575e20a08261f7c7d3)) (.fork
      (.leaf 0x1879410d005) (.leaf 0x3240b521f5c106030c084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x61bd86d) (.leaf
      (words [0xf423b07c81f147c2, 0x8b4c2d10a6a24388, 0x69cc9331e4c712d9, 0x65d016185764dea3,
      0x9b366a59a2622987, 0x19fa07e79f9a66dd, 0x83]))) (.leaf 0x4f992ba337895b)) (.fork (.fork
      (.leaf 0x16133c44ec9) (.leaf 0x8ed)) (.leaf 0x61bd73f29a87e11f58107))) (.fork (.fork (.fork
      (.leaf 0x10632a1c9e7) (.leaf 0x174858a561c3240c8d31f07e11f3c7c204200c1))
      (.leaf 0x189a62618924024f392ec8b57)) (.fork (.leaf 0x188158a55e3)
      (.leaf 0x1f89794d04840e0f1c37c4a682998109))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf263c90f223c80f1e) (.leaf 0xd5f3208c7c2bc88281f847ca041c084))
      (.leaf 0x6b59acc6b08c9b)) (.fork (.fork (.leaf 0x104f37dcd6b)
      (.leaf 0x61d170f4484c9031f0c791f747ca)) (.leaf 0x3364c7520c882e1f007bf))) (.fork (.fork
      (.fork (.leaf 0x49b490d) (.leaf 0xc903224af21f880c1)) (.leaf
      (words [0xc91ee07b01eb87a2, 0xc88720a07de1f507, 0x820a06276c8ed230, 0x530d4bb22bd0a132,
      0xe9f35acd5f3378c8, 0x6910c3fb0ec23ae0, 0x52d94b452892bb44, 0x16543950853014bc,
      0x21f75da55]))) (.fork (.leaf 0x17694635129) (.leaf 0x6690de632447dc)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa5f201c75d) (.leaf 0x19b7624188a622113935d49f223188281f747ca1f0077a))
      (.leaf 0x666cde3)) (.fork (.leaf 0x1127400cfcd)
      (.leaf 0x19ab62097555d1173e5c44d7931c4b9e29b47d7041c0cd))) (.fork (.fork (.fork
      (.leaf 0x11772e8cb1d) (.leaf 0x18455d20de73240c863208c7b29d07e11f107c2))
      (.leaf 0x176b5c4563d3b14d6f3218c8330d4b4426f895b1f707c3)) (.fork (.leaf 0x19a961d5845) (.leaf
      (words [0xe01f307c41f08107, 0x4d7231f0a6b23d87, 0xff0df637b0de636c, 0xa5c4562940e10043,
      0x61e17575d3974]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ea0ba6)
      (.leaf 0x171958b0dfa3234c8931f4c7431c88ee1f847d81f2c7c2041c0c1))
      (.leaf 0x53014b652b14a23640a0f)) (.fork (.fork (.leaf 0x176d338cc7d)
      (.leaf 0x5d20c9032187c2))
      (.leaf 0x61ed1244488ff83fd8ff03c28ec53238c8331d0c712d0ca601f807dc1f280cd))) (.fork (.fork
      (.fork (.leaf 0xecb23bc8b5) (.leaf 0x186c3240c8d31f0b4e2bc80c1))
      (.leaf 0x12be4ad0d7f35d8d6c2ca89fe)) (.fork (.leaf 0x139144dd10f)
      (.leaf 0x187758491203798de136bcd743210c342d64a752064084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x413c087) (.leaf 0x586cde1321cc7c31e0c6e2d88af229807e11f507ca1f080c1))
      (.leaf 0x5875613)) (.fork (.leaf 0x17653cc4ed7) (.leaf 0x162b5864c7e31c4b6329d48ea1f10107)))
      (.fork (.fork (.fork (.leaf 0x667ca61) (.leaf
      (words [0xcf1f107c2041c0c1, 0x8a6a23c08ee1f5c7, 0x1f0c7a31d0b8a2d0, 0xa3248c903230c863,
      0x621584d13a4138ed, 0x1e5d58a96295889]))) (.leaf 0x162c588961831d0c7223b87c2)) (.fork
      (.leaf 0x187f5d6d711) (.leaf
      (words [0xc81f087be1de80c1, 0x8071f887d71f307, 0xe80b8929d090e243, 0xc3fc8df631fcc712,
      0x16f45a91244488ff, 0xdd845586d6185859, 0x1f8979559a161])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4aad2a5) (.leaf 0x17603b9ced43b30ec437ecc7c31ecc732bd48291f847d41f240c3))
      (.leaf 0xd7827d08c8)) (.fork (.fork (.leaf 0xfe13ad4e97)
      (.leaf 0x19993fe8de735d4d6a35a09e822f08301f08107030c087))
      (.leaf 0x19a55cfcc903238c8c31c4b6223ac7e01f5c7c5))) (.fork (.fork (.fork (.leaf 0xb1127949bd)
      (.leaf 0x17545c3cc893208c7c31cc90a23d87de1f647d41f2877a041c0c1)) (.leaf 0x45f90523c98ba2))
      (.fork (.leaf 0x20cf464517d) (.leaf 0x113436bcd742d147d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x449c7cf) (.leaf 0x5d317423224c7c31e4c712d88b572d108ea1f887e01f487cc1f100c3))
      (.leaf 0xc7431c8c291f340c1)) (.fork (.leaf 0x1643419cff9) (.leaf 0x58acc7d31d0c711f2c107)))
      (.fork (.fork (.fork (.leaf 0x664cb67)
      (.leaf 0x1e554138f2137e8df437b0de22c1ca68297894424c4807))
      (.leaf 0x19c65c3d63d579518a40510003fc0c8724008321f807cc1f0c0cd)) (.fork (.leaf 0x1f9366dd9a3)
      (.leaf 0x3fc48ec1f887de1f5c0c3))))))

/-- A part of `db6_9`. -/
def db6_9_233 : Bank ℕ :=
  .fork db6_9_231 db6_9_232

/-- A part of `db6_9`. -/
def db6_9_234 : Bank ℕ :=
  .fork db6_9_230 db6_9_233

/-- A part of `db6_9`. -/
def db6_9_235 : Bank ℕ :=
  .fork db6_9_227 db6_9_234

/-- A part of `db6_9`. -/
def db6_9_236 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e9c7a3)
      (.leaf 0x19a061d162a5848de63590c7430a48191f5c0cd)) (.leaf 0x20cf67159b1)) (.fork (.fork
      (.leaf 0x6b34b93) (.leaf
      (words [0xd51f247c51f080c3, 0x48fa23d08911f847, 0xd30b4829a894424f, 0x43788c7f31c4b522,
      0x443cb8ee737dcdf, 0x6d7515d295ed45c1, 0x7e25e5566e186b5d, 0x7e79f90])))
      (.leaf 0x67199bc58f55ef3fc4ec9338cc903238c472d887de1f707c3))) (.fork (.fork (.fork
      (.leaf 0x4644833) (.leaf
      (words [0x1d2bc87e01f307c3, 0xcd782e78b502d38b, 0x190043fc0df136b, 0x158a562145d11304,
      0x66ad75]))) (.leaf 0x1010402cffc3fc8d68)) (.fork (.leaf 0x1719403cfff)
      (.leaf 0x58acffe3b44c7431c4107)))) (.fork (.fork (.fork (.fork (.leaf 0x4f5d3d1)
      (.leaf 0x61d98455878dfa3234c871f847d51f240c3)) (.leaf 0x37c0b9829b0109)) (.fork (.fork
      (.leaf 0x10113b94e95) (.leaf 0x666562558616124149042404cff43fc8ff022f87dd1f04779))
      (.leaf 0x173f2d847d70418084))) (.fork (.fork (.fork (.leaf 0xc67283c9c9) (.leaf
      (words [0xe11f587c2041c0c1, 0xc8d3224c7c29ac7, 0x85d0073b74de7324, 0x861b574d58a561d5,
      0x199]))) (.leaf 0x37d8de731ccc2b)) (.fork (.leaf 0x19c74afd26f)
      (.leaf 0x11324018eda3208b56))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f4c7b) (.leaf
      (words [0xca1f2077a04200c1, 0x8ee1f847d81f587, 0xd0b5a2d34b0823c, 0xe3b50d603578c863,
      0x5d2962a58a4ed]))) (.leaf 0x66918785d3162037b0a6b)) (.fork (.fork (.leaf 0x188f3364c87)
      (.leaf
      (words [0xe01f547ca1f00084, 0xb4f29d08f61f887, 0x69cd64321cc7e31f, 0xe58495e537e8df73,
      0x7565cf97195c3d61, 0x5588161f987661b1, 0x79])))
      (.leaf 0x19b0669999c66690123c64ee83240c892d88b5c23d88ec1f8c0c1))) (.fork (.fork (.fork
      (.leaf 0x3f4c8bb) (.leaf 0x61b175535e0c9031f0af21f880c1))
      (.leaf 0x7e79f9437acd7635b0b9429a093c)) (.fork (.leaf 0x15e344c5123)
      (.leaf 0x161244c903b3208a611f580c3)))) (.fork (.fork (.fork (.fork (.leaf 0x497c0cb)
      (.leaf 0x18815d6d70f45e11323210c822e8cb582d5881b1f340c1)) (.leaf 0x620975658a8df629d8a74))
      (.fork (.leaf 0x18733c44edf) (.leaf 0x161c31fcb4f29808f11f3c7c21dec107))) (.fork (.fork
      (.fork (.leaf 0xc3d2c44af3) (.leaf
      (words [0xe01f5c7c9041c0c1, 0x9de224081b1f8c7, 0xd3ca6c29a0a66298, 0xf31ccc292e48b612,
      0xd5f3248c903230c7, 0x28eeb3b5cdeb379c, 0x585d0623c8cf123c, 0xc27e259ac6691757,
      0x20cc831a0]))) (.leaf 0x3388cd8)) (.fork (.leaf 0x19ab5d6d719) (.leaf
      (words [0xe01f307c21f04107, 0xc7531c8a7522d07, 0x798db13590d5f31f, 0xa3fc0fcb3c98df13,
      0x87741010124020ff, 0x1]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27cc9ef)
      (.leaf 0x113a44dcd5f3234c8931f4b562bd48290304084)) (.leaf 0x2cf8b342ca8893)) (.fork (.fork
      (.leaf 0x111f31bcc47) (.leaf
      (words [0xdc1f587c2041c0c3, 0xa6a24ec7e01f787, 0x218c8531e4c732d8, 0x584d0123ff8de63,
      0x19a]))) (.leaf 0xc752d208f020c87c5))) (.fork (.fork (.fork (.leaf 0x19ab20647df)
      (.leaf 0x5c3cd74321c7cd1de00c1)) (.leaf 0x15e54028ec53218b5a27a87d5)) (.fork
      (.leaf 0x1887414500b) (.leaf 0x171958ad1263fe8fcb3a84e9530fcb522d38b071f807cc04180c3))))
      (.fork (.fork (.fork (.fork (.leaf 0x623d88d)
      (.leaf 0x187961d17483590c7324ec90923ac1070304084)) (.leaf 0x66a987e5d48a75)) (.fork (.fork
      (.leaf 0x161d3c64ecb) (.leaf 0x669187661d0dec37a8de135d4c8931f0b9629a893124008111f580cd))
      (.leaf 0x61e186e5cfd71b44d90443cb8ee43b38d5e3218c8431c49f41f847d6))) (.fork (.fork (.fork
      (.leaf 0x1169298c9f3) (.leaf 0x3f2cd6432307e1))
      (.leaf 0x19a461dd86c5d30dfa37a8c872e48b8e2e288fe23d08ed04240cd)) (.fork (.leaf 0x19a358755ef)
      (.leaf 0x18775794ff13798dae3248c8631f07c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ff4ffb) (.leaf 0x5dbd51752c14ae52a8c8531e4c2b28408331f047b81de475d))
      (.leaf 0xcdc3348c292bc89c6)) (.fork (.fork (.leaf 0x116b379cd79)
      (.leaf 0x66c199c3780c903234a741f807de)) (.leaf 0x5cfcb421f5c7bf0334085))) (.fork (.fork
      (.fork (.leaf 0x52c48fb) (.leaf 0x79a19bc66e199a61b976458a4de03240c8d3224b582bc87d9))
      (.leaf 0x12413644d89)) (.fork (.leaf 0x186b4595135)
      (.leaf 0x18773ffcde636bcc7d31c8c471f807cc1f0c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x31f47cd) (.leaf 0x17585d597525d3974c5d21621576516a44bcc73311c8c81f247c2))
      (.leaf 0x170f36bc0c1)) (.fork (.leaf 0x11854164fcd)
      (.leaf 0x61d175a5d6161937e8df731d0c712e78b1b27808af1f34107))) (.fork (.fork (.fork
      (.leaf 0x15e32d5cb43) (.leaf 0x1884620d87c61e970f58a4c8531f0c7a31e0c732d487e11f587d31f100c3))
      (.leaf 0x4484ec931247c3)) (.fork (.leaf 0x1e5361dd86d)
      (.leaf 0x188461e98703220c8624087d6))))))

/-- A part of `db6_9`. -/
def db6_9_237 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bd)
      (.leaf 0x5c3d0063b68e973798daf3234c8531f4c4730fc7d71f300c3)) (.leaf 0x44a0ffc3b40c782d307cd))
      (.fork (.fork (.leaf 0xecf31fcc33)
      (.leaf 0x795562a58a50624138f16357cc893210b4229d09de23b47d41f107c21dec0c3))
      (.leaf 0x83320c6671d9b066a8f353c84ee5))) (.fork (.fork (.fork (.leaf 0x1743201c7cb) (.leaf
      (words [0x1920447cd041c0c1, 0x8c7c31ecaf223b08, 0x7e8d7935b8c91321, 0x35d5971958a16203,
      0x1f8966919a]))) (.leaf 0x447cd73)) (.fork (.leaf 0x176b4184ffb) (.leaf 0xc4730ccaf3))))
      (.fork (.fork (.fork (.fork (.leaf 0x5c4170e)
      (.leaf 0x4048ee636bcc7e31d0b622d38b4424107e01f507d2))
      (.leaf 0x1f9e7e50df837acde435d8d6c3588b9429a093c)) (.fork (.fork (.leaf 0x13973b9ceb5)
      (.leaf 0x379c7cc1f08087)) (.leaf 0x404cdfa1f84108))) (.fork (.fork (.fork
      (.leaf 0xfef284c9eb) (.leaf 0x5d515ef578d01240210043234c8431f0c7b31cc7e11f3c7c2041c0c1))
      (.leaf 0x9bf256489120b475d)) (.fork (.leaf 0x174d58855db) (.leaf 0x35e0c7d31d01080304086)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x37ecdf5)
      (.leaf 0x19c15db976440590143b50d6f31fcc7c27787c9030c087)) (.leaf 0x58b96245868c6f23c07c4))
      (.fork (.fork (.leaf 0xf13379cd65) (.leaf 0x186c5d20c9031f0b4e1f300c1))
      (.leaf 0x173f3b74ecb3234c892c1ca6123c47d91f08778041c0cd))) (.fork (.fork (.fork
      (.leaf 0x112723ec8c5) (.leaf 0xc903218af21f847c2)) (.leaf
      (words [0xc422e87d61f387cc, 0xc7a2d38b08276c8, 0xb90eca35e0d7635b, 0x64150ffe3fe4ee83,
      0x8475d85184416105, 0x1]))) (.fork (.leaf 0x173f459512b)
      (.leaf 0x187758491273798daf311c9f327a081b)))) (.fork (.fork (.fork (.fork (.leaf 0x19af)
      (.leaf 0xdfa3218c8231f0af21f080c1)) (.leaf 0x44691184451112)) (.fork (.leaf 0x19ab3c94ee7)
      (.leaf 0x162b5864c8c31fcc7123b07e11f30107))) (.fork (.fork (.fork (.leaf 0xffb2d4cb13)
      (.leaf 0x668174937dcde7357cc8d32187e11f587c51f080c1))
      (.leaf 0x163d41990643fc0d782ecc9ee224882d1f0c087)) (.fork (.leaf 0x1f9d5da574b)
      (.leaf 0x61fd7553798c8d31ecc332e787cd04180c1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d44b4d) (.leaf
      (words [0x9120a07ca1f040c1, 0x90123d88ec22f08, 0xd08b112c20944242, 0x22e70b632d80b442,
      0xd603210c3f30d0ba, 0xe8f2f3ba0ed437d0, 0x404500840110003f, 0x8c5db9064418905e,
      0x8335e5562418]))) (.leaf 0x3b98edc3b48ec835809db)) (.fork (.fork (.leaf 0x5874c75)
      (.leaf 0x6204c90321cc7830a47e31f08107)) (.leaf 0x61b96213218c8231c4b4323f87d91f480cd)))
      (.fork (.fork (.fork (.leaf 0xba7253c891) (.leaf 0xda531fcb5223e87cf)) (.leaf 0x19b95d8d638))
      (.fork (.leaf 0x19b7415500f) (.leaf 0x4010ff0369cd7435c8d5e30a09de)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a54085) (.leaf 0x6259643324cb662d8090e24207dd1f2c7c5))
      (.leaf 0x1f8b24c4751)) (.fork (.fork (.leaf 0x174d3c54ecf) (.leaf 0xc87)) (.leaf 0x37d8a75)))
      (.fork (.fork (.fork (.leaf 0x5cfca5d)
      (.leaf 0x795599958a961d585d5e33230c7b31ccb6029d08f51f5c7cc1f280c1)) (.leaf
      (words [0xb222c07d51f3c0c3, 0xb442c209f523d48, 0xb90d603578c7a30d, 0xf41490063c98ee83,
      0x668570]))) (.fork (.leaf 0x20c158d562b) (.leaf
      (words [0x6a23f881920187cc, 0xde63784c9031c4a, 0x1390124020f1637b, 0x461dd74858a96124,
      0x19a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1142450113e44f113a) (.leaf
      (words [0xc21f0477b04240c3, 0x8281f847d41f307, 0x234c7a31e0c732d3, 0xf4048ffe3b48dfa3,
      0x833186]))) (.leaf 0x1fa07e58deb2e58a6a)) (.fork (.fork (.leaf 0x187537c4db1) (.leaf 0x7e1))
      (.leaf 0x19aa668173f58e16295870f2e3578c90311cb672d087e21f747d71f2c0cd))) (.fork (.fork (.fork
      (.leaf 0x1883251c901) (.leaf 0x175358a512a369cd7431f47c31de0108)) (.leaf
      (words [0xd81f587cc1f107c2, 0xc8f623d48b11f847, 0xd70b1a29c09e026f, 0x3594c7330d4b632,
      0x84758750093c84ee, 0x1]))) (.fork (.leaf 0x19ad45fd13b) (.leaf
      (words [0xd81f587cf1f300c3, 0x49f223207e01f747, 0x1e8c71311cb5827d, 0x73798c903220c7c3,
      0xffe3fe8ff23b98e9, 0xa9133447d0064000, 0x667188361dd61745, 0x668199e]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x3fdc7c3) (.leaf 0x668184758495ed3244c8531f0a601f587cd1f107c2030c085))
      (.leaf 0x587cdf037b8d9b1efc77b)) (.fork (.leaf 0x161340e4ff5)
      (.leaf 0x79b57435c651273f2cf2e3c28eda369cd5e3240b642d34a6123ec7dd))) (.fork (.fork (.fork
      (.leaf 0x176b2eccb4f) (.leaf
      (words [0xca1efc77b041c0c3, 0x890023d88101f547, 0x9a89de2428904240, 0x52e28b582d38a742,
      0xc8d31f8c7c31ecc7, 0x50dec37a8de2357c, 0x61d9742589504e3c, 0x907975882620587a, 0x7e59f])))
      (.leaf
      (words [0xbc1f0c7791d74087, 0xc8d31249f027909, 0xfc0ee83a5cce3324, 0x5405100e4010ffa3,
      0x63d450113a448106, 0x21f56719]))) (.fork (.leaf 0x20c3623587f)
      (.leaf 0x161244c4de63380c9131f08071f5c7cf))))))

/-- A part of `db6_9`. -/
def db6_9_238 : Bank ℕ :=
  .fork db6_9_236 db6_9_237

/-- A part of `db6_9`. -/
def db6_9_239 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f8c7df)
      (.leaf 0x19bc62418453cc4ee83b60ed23b40ece3248c9031f8c6e24387dd1f5c7c5))
      (.leaf 0x11043f60eac2ca07a3)) (.fork (.fork (.leaf 0x21f72eccba9) (.leaf
      (words [0xd41f107c21dec107, 0xc822d80a6a1f587, 0xb94de63240c86321, 0xf5d916134048f313,
      0x66dd86]))) (.leaf 0x671963d4020ff032188321f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x15d91f247bf) (.leaf 0x170f449900a40190043694d6527c87cd)) (.leaf 0x136d35fcc2b))
      (.fork (.leaf 0x17494124fff) (.leaf 0xc7e31f0c7231bcb631f387c4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x104e3ba0ed437e8daf3594d6031ccc342c208181f587d41f08107))
      (.leaf 0x3ce0f2e3c40df837b8d5f27788b2)) (.fork (.fork (.leaf 0x113d3b94e9f) (.leaf
      (words [0xcd1f087c10304085, 0xc6e27c890123f87, 0xb60ece35d0c7231c, 0x161dd1344010ee73,
      0x19a]))) (.leaf 0x668d86d5cfcc8c32207d61f10107))) (.fork (.fork (.fork (.leaf 0x3b549df)
      (.leaf
      (words [0xb422c089304200c1, 0x8b1a27789dc243c8, 0x234c8831ecc352d5, 0x63b68ecd37e8d603,
      0x1240210043f2cf2, 0x4913041390164051, 0x6665877588161c58, 0x19a5]))) (.leaf
      (words [0xbd22f88911f840cb, 0x8c4930f4a7427ac9, 0xfe4daf31fcc7031b, 0xc57bd05240e10093,
      0x19a0611561]))) (.fork (.leaf 0x176954454ad)
      (.leaf 0x19a4666d8775d317485d0d73e3798da731f4c702d60b4e2d10a5e24c87c2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35bcd69) (.leaf 0x3578c863208c732bc87e11f281070304087))
      (.leaf 0xb9c2e48b882bd4890)) (.fork (.fork (.leaf 0x7e44cd9) (.leaf 0x187f5d617565d49711))
      (.leaf 0x199c5cfd5ed3fe0ff63fc0ee63b14c883218c7431c4b881f8c0cd))) (.fork (.fork (.fork
      (.leaf 0x100b240c8bf) (.leaf 0xc9031f8c7c31ecaf2))
      (.leaf 0x44b10003ff8ed43b48c7c31e0b4c23dc0c3)) (.fork (.leaf 0x170f44d5127)
      (.leaf 0x18775848daf3594c4727a4084)))) (.fork (.fork (.fork (.fork (.leaf 0x1633)
      (.leaf 0x17195c451363fecd783244c862d687e01f540c1)) (.leaf 0x625988c621187a61c0db1320cb5d))
      (.fork (.leaf 0x188d3cb4edd) (.leaf 0x79559985d257435c44de23224a6024288eb1f387cc1de80c1)))
      (.fork (.fork (.fork (.leaf 0xec52d0cb09) (.leaf 0xeda3578b611f5c0c1))
      (.leaf 0x19c6626976e36bccd23224c712d70b4424108ec)) (.fork (.leaf 0x1e6d5d95747)
      (.leaf 0x18775d597505d396205848de136c4c7531c0a741f307c2041c087)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29dca73) (.leaf
      (words [0xcc1f207c21ef80c1, 0x8b822448281f847, 0xd5cb0827a090022f, 0xe3218c8430fcc342,
      0xede3a5cd6a3580c8, 0xcd01240350083cbc, 0x189a624188d44]))) (.leaf 0x15124f992ba3378959))
      (.fork (.fork (.leaf 0x12413194c51) (.leaf
      (words [0xd71f307c41f080c3, 0xb572d34a601f807, 0x1e0c7330d4ba22d8, 0x23780c8231f0c7a3,
      0xee53b64dfa37d0de, 0xcd74c41390123c98, 0x66])))
      (.leaf 0x626987d61e11744120f223b74c8930d4b5823fc8b01f500cd))) (.fork (.fork (.fork
      (.leaf 0x9e722ec889) (.leaf 0x19a457bcc903238c8d321cc7c31e0c722d38b441f507cd1f087be0304085))
      (.leaf 0x19c0625989423ac82f1f04753)) (.fork (.leaf 0x19a3412500f)
      (.leaf 0x5d0cde11f707d21f387cc1f207be)))) (.fork (.fork (.fork (.fork (.leaf 0x66f59b9)
      (.leaf 0x37e8d5f320cc7c2d88af5271c90820a07e00304084)) (.leaf 0xf34357cb0627688ae)) (.fork
      (.fork (.leaf 0x16433cd4ec5) (.leaf 0x1998379c7cc)) (.leaf 0x188a5d94cd43234c7f))) (.fork
      (.fork (.fork (.leaf 0x136d2834a03) (.leaf
      (words [0xde1f3c7c2041c0c1, 0xcc732d80a6a1f807, 0x7a8de23230c8631e, 0xe5c65621584cdec3,
      0x66a986]))) (.leaf 0x19a1587cc7127d47d51f380c3)) (.fork (.leaf 0x1e7158fd613)
      (.leaf 0x19a061d161237d8c71041c0c1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x413d04d)
      (.leaf 0x19a061d17485c3d61c3590c8731f8c7c23d87dd1f547ca030c084))
      (.leaf 0x15125420d912ce8a0e)) (.fork (.fork (.leaf 0x162937d4d9b) (.leaf 0x66c0c902d80108))
      (.leaf 0x173f44c50122d887e31f5c0cd))) (.fork (.fork (.fork (.leaf 0x173f24cc8f5)
      (.leaf 0xc902bc87e2)) (.leaf 0x14b144bcfec3b00b531ee87b8)) (.fork (.leaf 0x188d461d131)
      (.leaf 0x19a061dd0133ff8de636bcc9131c8c471f5c7cc1f08085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b147c1) (.leaf 0xdfa3240c863208c7c2bc87c2)) (.leaf 0x93d2064753)) (.fork
      (.leaf 0x15db3fecff9) (.leaf
      (words [0xdc1f207be032c087, 0xb5623d88ec1f807, 0x24cc8731e4c712d6, 0x140090003ff0deb3,
      0x75244b912c44a501, 0xc19a662058755d61, 0x1e5566])))) (.fork (.fork (.fork (.leaf 0x5c9cb51)
      (.leaf 0x5d2d6213220c782d80b4c2d0890a23d87d81f200c3))
      (.leaf 0x21f566d963e41950144028ff63fc0c7d27a89e4032c085)) (.fork (.leaf 0x1f8b6205875)
      (.leaf 0x19ab61dc7d70304086))))))

/-- A part of `db6_9`. -/
def db6_9_240 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c909) (.leaf
      (words [0x1b27a08290304087, 0xc4930d0b622d60b, 0x230c883218c8231f, 0x43b10e973248c903,
      0x100]))) (.leaf 0x11704110f182e5080f)) (.fork (.fork (.leaf 0xffb31f4c3d) (.leaf
      (words [0xce1f287c41f080c3, 0xcb6029d0a6a23d87, 0x218c8431e8c7931c, 0xc61bd61c3798c8c3,
      0x667999]))) (.leaf 0x3b14d7831f48ae1f2c1070334086))) (.fork (.fork (.fork
      (.leaf 0x1875203c7d5) (.leaf 0x187e61d113d3240c8c3220c8631f0b1d1f5c7c20304085))
      (.leaf 0x444c8c6)) (.fork (.leaf 0x186b40fd009) (.leaf 0x17193b387c30304087)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5dad769)
      (.leaf 0x5848ee83b98dfa3594c872d80af529d08061f807dd1f54107030c087))
      (.leaf 0xebc3ac8d5e30c88b5)) (.fork (.fork (.leaf 0x15e53b64ecd) (.leaf 0xc73))
      (.leaf 0x626988761dd7555cfd62937e8b602d6094424109022400807))) (.fork (.fork (.fork
      (.leaf 0x104929ac9e9) (.leaf
      (words [0xc41f081080304087, 0x88f023b87e11f387, 0x234c7b31d0b8a29a, 0x1584d00437e8de13,
      0x9a55d0d62a58a562, 0x1e5d66a9]))) (.leaf 0x625d88c3ce0d5f3224b08276c0c3)) (.fork
      (.leaf 0x1875587d5e5) (.leaf 0x18775d5574e3fc4de636c4c93321c7dc1f307c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3bacee7)
      (.leaf 0x5d90d643234c872d3c8331f847d51f307ca1f14107030c084)) (.leaf 0x66b99a46668c8d24287de))
      (.fork (.fork (.leaf 0x100f36ecd6f)
      (.leaf 0x18455d6d1283fd4d723240c7e31f0c4630a8b622d30b1a27a09081f30084))
      (.leaf 0x669562a5888dec3798c7d2d8ca7429a893c20407cb041c0cd))) (.fork (.fork (.fork
      (.leaf 0x493c8f1) (.leaf 0x19a057b513331d0c7231c0b442bc8a601f5c7c51ef80c3))
      (.leaf 0x590163658b1622586160e58115fa4df51223fd8eca31c08ed)) (.fork (.leaf 0x1763461d12d)
      (.leaf 0x5d5974c5cf96124018fff3f34c7c31c8c4722ec7e01f707ca04240cb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x947206c753) (.leaf 0x5c3cd783234c8431ecb582d347cd0304085)) (.leaf 0x403cd6f))
      (.fork (.leaf 0x11213fd4fcd) (.leaf
      (words [0xe11f307c81ef80c3, 0x4c7f31c4a7723ac7, 0xfd8ff03b40df0323, 0x5620586a44890123,
      0x1e5])))) (.fork (.fork (.fork (.leaf 0x113b2d8cb1b) (.leaf
      (words [0x1f887e01f5c108, 0x8c8331c4b4c29809, 0x7e8df73780db1357, 0x44d11303b60ed03,
      0x62097555d2574]))) (.leaf 0x19c658f51913fc0d782c449bc256c8321f887df1f707c3)) (.fork
      (.leaf 0x199b61bd847)
      (.leaf 0x66918775cf913b3fc8dec3784db13248c90321cc7231c0a6a1f847dc1f387cc)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e64b97) (.leaf
      (words [0xca1de41070304087, 0xc9c723d88281f607, 0x224c8630acaf229d, 0xf4028f2f3590d603,
      0x20cd44f500]))) (.leaf 0x49a9260495924c35f89ff)) (.fork (.fork (.leaf 0x5d4cc7f)
      (.leaf 0xe9735d0c883218c842d0890023f87d41f000c3))
      (.leaf 0x66a987c61e987437d8c912e48a7429987e01f707cb1f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x3adc8b5) (.leaf
      (words [0xea1f807ce1f300c1, 0xcb632d34a6024208, 0x7ecde73234c8731f, 0x61d586c5d216123,
      0x19a]))) (.leaf 0x199c61c17445860a5f)) (.fork (.leaf 0x126344e5105) (.leaf
      (words [0x2829d49de1f140c3, 0x8de135d0d5e30ccc, 0x10ff03f2cec4379, 0x2448104e41290444,
      0x58a561]))))) (.fork (.fork (.fork (.fork (.leaf 0x404c087) (.leaf 0xc8823f87e11f607cd))
      (.leaf 0x6684a6a)) (.fork (.leaf 0x17573c8ced3)
      (.leaf 0x187f5d5571b576d1263ba0ed031c4b9e2d84b4f2d18b422c1c90f1f347c1))) (.fork (.fork (.fork
      (.leaf 0x61fca73) (.leaf
      (words [0xd71f3c7c1041c0c1, 0xa6020448051f807, 0x1f0c7a2e30b4929b, 0x324cc903218c833,
      0x86c5d3574258a4de, 0x8319]))) (.leaf 0x66848f51f540c3)) (.fork (.leaf 0x187d5d25711)
      (.leaf 0x61bd73f3ff0db13240c7d31c4c2823d87e01f5c7c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x496d257) (.leaf 0x37e8d5e3218c822bd4a7420a47e11f507cc030c087)) (.leaf 0x30a877a))
      (.fork (.fork (.leaf 0x7e84df1) (.leaf 0x199961a8ffa3a5cd751f08107030c087))
      (.leaf 0x7e54b9524f4891))) (.fork (.fork (.fork (.leaf 0x20c12544947)
      (.leaf 0x170f3fe8c8431f0c732d607cd04200c1)) (.leaf 0x61a984745f9006321cc462c689ee)) (.fork
      (.leaf 0x1e714635165) (.leaf
      (words [0xf31f807d71f3c7cc, 0x8c332e50b622d10a, 0x6bcce03218c7c31e, 0x344ccff03a5cde63,
      0x6685877464114]))))) (.fork (.fork (.fork (.fork (.leaf 0x44147a7) (.leaf
      (words [0xcc1f0877a030c085, 0x8c4729ac7e01f5c7, 0x5e0c913214c7c31e, 0xc5d2d74158711703,
      0x199b611574]))) (.leaf 0x1711404cc822d587d51f340c3)) (.fork (.leaf 0x16394174ff9)
      (.leaf 0x62117695d5574a5cfd70f5878c7e31d0c7129a88f71f307c91f080c1))) (.fork (.fork (.fork
      (.leaf 0x188b2e9cb57) (.leaf
      (words [0xd51f307c81f147c2, 0xb4d29ac9001f847, 0x240c8d31f0c7a31d, 0x662057525878d643,
      0x20c]))) (.leaf 0x67199bc66e0c8e3220c862d807dc1f0c753)) (.fork (.leaf 0x1f8966b59a3)
      (.leaf 0x66ad17445a912c4488de636bcd723208c4623208c21f5c106))))))

/-- A part of `db6_9`. -/
def db6_9_241 : Bank ℕ :=
  .fork db6_9_239 db6_9_240

/-- A part of `db6_9`. -/
def db6_9_242 : Bank ℕ :=
  .fork db6_9_238 db6_9_241

/-- A part of `db6_9`. -/
def db6_9_243 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7c9)
      (.leaf 0x58a56123798c9031d07d7041c0cd)) (.leaf 0x27b89e427689c626f075b)) (.fork (.fork
      (.leaf 0x1e532e4cb89) (.leaf 0x32407e11f5c7c2)) (.leaf 0x163d41990644178ff3))) (.fork (.fork
      (.fork (.leaf 0x136f1edc7ad) (.leaf 0x668575a5d4174631e48fe1f747d41f0c77a))
      (.leaf 0x4f913da2cb8a02)) (.fork (.leaf 0x174540f5001)
      (.leaf 0x162b324cc7d31c0c6f2d847e21f807cc041c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52cd4b1) (.leaf 0x4138ffe3b44dfb3580c8731f8c342c207e11f540c3))
      (.leaf 0x11223fd8eca31c8b4620c08261f047b81eb87a4)) (.fork (.fork (.leaf 0x11293b44e9f)
      (.leaf 0x66b588261e987861c186e4138f2137e8df4320cba22c1c8fe20607cd))
      (.leaf 0x188c3224b561f587d41f480c1))) (.fork (.fork (.fork (.leaf 0x37c4a6b) (.leaf
      (words [0xd81f587c204200c1, 0xcc7c31ccb5829807, 0x875006379cc8d31f, 0x961e17425c656295,
      0x66a999]))) (.leaf 0x171940390063fc8e973234c33276c7e1)) (.fork (.leaf 0x18914f85391)
      (.leaf 0x6255193464112844991224010de636bcce031c8b461f8c7e01f5c7cc1f04106))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x324cc91) (.leaf 0x44e8ee83b2cc902d907dd1f5c0c1))
      (.leaf 0x19b8623176058d0a7d)) (.fork (.fork (.leaf 0x66acc8f)
      (.leaf 0x6114daf2d88b591f807d7032c087)) (.leaf 0x19b0669999c4048ee624307e3))) (.fork (.fork
      (.fork (.leaf 0xff923c48bf) (.leaf 0x4478ff237ecc90321cc7c1f08779041c0c3))
      (.leaf 0x31cc8ec1f107c0)) (.fork (.leaf 0x1613459d123) (.leaf 0x18775848de636bcc4627a0084))))
      (.fork (.fork (.fork (.fork (.leaf 0x14a1) (.leaf
      (words [0xc81f587cd1f080c1, 0x8c732d8caf229d08, 0x87113a37e8c86320, 0x961e17565d0d62a5,
      0x1f8]))) (.leaf 0x189158dcc891f807cc)) (.fork (.leaf 0x187b3c74edf)
      (.leaf 0x61b176b5c6cc8e31f4b4e2d30b4429808eb1f887e01f747d70304084))) (.fork (.fork (.fork
      (.leaf 0xcd52ea4af5) (.leaf 0x19ac66a904e37e8c7330a4b612c1ca7429c090b22b88191f8c107))
      (.leaf 0x1617579516a3b7cde735e0b8e27c87c3)) (.fork (.leaf 0x1e555d25741)
      (.leaf 0x188c5d5d71158a55e34020edc36b8c923208c7431ccb561f587d41f087c0)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2984a5d)
      (.leaf 0x10124020d6a30fcbb32d089e8242890023d88bb1f280c1)) (.leaf 0x14b04e1125831f08f5))
      (.fork (.fork (.leaf 0x11353214c49)
      (.leaf 0x66897525c3d61c3798c863214c7831ccc2a29d0a6a1f5c7cc1f107c2041c0c3))
      (.leaf 0x17545d48c7f2e8c8fa1f3c0c3))) (.fork (.fork (.fork (.leaf 0x1e7120b4805) (.leaf
      (words [0xdf1f4c7c51f080c1, 0x8b602d38b4223d87, 0x230c7b31c8c6f2d8, 0xb588961e3798c933,
      0x667d71]))) (.leaf 0x44d10083b70c842d607d6)) (.fork (.leaf 0x1899419d00b)
      (.leaf 0x58acde731f4c74311caf3)))) (.fork (.fork (.fork (.fork (.leaf 0x669d9a1)
      (.leaf 0x18963c90df7357cba02e70b4829d0a70277894423c08b220a48191f2c7c5))
      (.leaf 0x16285878c7323a87be)) (.fork (.fork (.leaf 0x162b3c8cec9)
      (.leaf 0x6690de732248fe1f30087)) (.leaf 0x174858816173218c7e31f4a6b1f807cc04240cd))) (.fork
      (.fork (.fork (.leaf 0x118529f49f1)
      (.leaf 0x5d45621584d13b3798d65323cc7c31e8c732d84a7429a87e11f081080304087))
      (.leaf 0x8fa1f387cd)) (.fork (.leaf 0x1e535875617) (.leaf 0x186f3784c871f707d21f207be)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x404d00f) (.leaf
      (words [0xcd1f08779030c084, 0x8a7423b87dd1f587, 0x21cc8231e4c7431c, 0xf58b11263b70d643,
      0x170]))) (.leaf 0x463918435d4b1c27c08c4)) (.fork (.fork (.leaf 0x136d3644d87)
      (.leaf 0x66c0ec43780c903234085)) (.leaf 0x5cfcdf023b87d71efc0cd))) (.fork (.fork (.fork
      (.leaf 0x161324c48ed) (.leaf 0x66657431f887e01f787d41f0077a))
      (.leaf 0x4af92624430fe03cecedf3af8ebc3578ce23218c5c30c895b24048b51eb87ac)) (.fork
      (.leaf 0x187945c5135) (.leaf 0x7954ded3784811)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd911ed4779) (.leaf 0x186f37e8c903214c8231f0c7a31ccc472bc87d81f287c21de80c3))
      (.leaf 0x2e70b922e20890)) (.fork (.leaf 0x14c1403cfef)
      (.leaf 0x112a37b0da735d4d722d34a6b23107cd1de4107))) (.fork (.fork (.fork
      (.leaf 0x16212e54b45) (.leaf 0xc731f847c21de8106)) (.leaf
      (words [0x321f787dc1f0c0c1, 0xc90a23d88ba22e08, 0x1f8c7031189ea256, 0xb3ba0ec935b8c903,
      0x6240090003ff0fc, 0x3118a450113a4191, 0x626d76846]))) (.fork (.leaf 0x1e6b623586b)
      (.leaf 0x19a261dd63c58a8de63244c7e31e4c702d108f4206c7c81f140c1))))))

/-- A part of `db6_9`. -/
def db6_9_244 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23dc8f5)
      (.leaf 0x4018c923240c8f3208c7c2d58af520a07780304087)) (.leaf 0x44f10103b90c8c2d807dd)) (.fork
      (.fork (.leaf 0x3c2cc33) (.leaf
      (words [0x2e20187cd1f080c3, 0x8b0729809de25108, 0x1e4c7330acb5a2d5, 0x137d0de7357cc893,
      0xe4010ffe3c58ee, 0x6189561e504e4049, 0x7e2599c66])))
      (.leaf 0x19c558f55ed3b14c7d22b87cb0334084))) (.fork (.fork (.fork (.leaf 0x175d20a47cb)
      (.leaf
      (words [0x7a31c88ea1f280c1, 0xed7379cd653218c, 0xd9174d5d20f263c7, 0xf66919a3620576e5,
      0x1e5]))) (.leaf 0x626989036b8c8224047d2)) (.fork (.leaf 0x1847403d007)
      (.leaf 0x66c19a6669199c6668c8d2d987e0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x175a5d617565d51752) (.leaf 0x37e8c8731c8b6029d07e21f807d41f340c3))
      (.leaf 0x111e3fc8c6e2d087c5)) (.fork (.fork (.leaf 0x15d93b54ec5)
      (.leaf 0x11344480ffc3a5cd741f340c1)) (.leaf 0x186d5cfcec43248c903230c7123ac7e11f58107)))
      (.fork (.fork (.fork (.leaf 0x40349e9) (.leaf 0x669174858856133240c8d3218c7c29a87c204200c1))
      (.leaf 0x188361d986c321c7d5)) (.fork (.leaf 0x186f584d5e3)
      (.leaf 0x1877585d16544a511f4158ff23798db135d4c7d311caf529d07e01f0c109))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b4ced1) (.leaf 0xd5f3218c822bc87e1041c084))
      (.leaf 0x5d497485cf8c7d)) (.fork (.fork (.leaf 0xff1366cd6f)
      (.leaf 0x19b361d113a4038ee53240c7c30d4b601f24084)) (.leaf 0xc8f2d08b092bcc7e11efc085)))
      (.fork (.fork (.fork (.leaf 0x113d24248c3) (.leaf 0x44ccd783240c862bc87c2)) (.leaf 0xd6d))
      (.fork (.leaf 0x175145cd12d) (.leaf
      (words [0x342d4c9ea242c8bf, 0x4c9131c8c4730fcc, 0x18fff3fc4de6359, 0x9579503d403100a4,
      0x8775d3974c5d2171, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x20cb)
      (.leaf 0x170f3b74d783234c7b1f340c1)) (.leaf 0x58e163658d1630)) (.fork (.leaf 0x1f893c84f17)
      (.leaf 0x61d5013321cb881f840cb))) (.fork (.fork (.fork (.leaf 0x10612ec4b11) (.leaf
      (words [0x942d64b4e2d08b1a, 0xcdb13590c8331b8b, 0x20ffd3c60ed2379, 0x6449904e403100a4,
      0x5e5450113a44e113, 0x5d557495c3d]))) (.leaf 0xff53b14d752d14af227b89bc22e87c3)) (.fork
      (.leaf 0x20c95dbd753) (.leaf
      (words [0xfe1f787dc1f34106, 0xcb9e2d909f224288, 0x798da535e0c9331e, 0x73fc8ed03a5cdf13,
      0x143449911f3ff0ff, 0xa587f5d5574d576d, 0x66]))))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d94b63) (.leaf
      (words [0xd61f307cb1f00751, 0x8ec22447e11f607, 0x234c782d30b4323d, 0x440490083b40d643,
      0x611513]))) (.leaf 0x40410063ff0ff235a09eb)) (.fork (.fork (.leaf 0x5cfcc79) (.leaf
      (words [0x881f8c7e01f7875c, 0x8a6a2998a5e27248, 0x248c903230b662d8, 0xc588961e37dcdea3,
      0x99a621187a61d962, 0x99b066b19a66671, 0x83])))
      (.leaf 0x10083fc0df73218c8231fcc7c1f747cb1f0c0cd))) (.fork (.fork (.fork (.leaf 0x35948b3)
      (.leaf 0x79a9e645db97475c45617321cb522d38b4424208fe23c40c1))
      (.leaf 0x20cc830917c37dcd6c2e80a74)) (.fork (.leaf 0x19c5419d015)
      (.leaf 0x61dd11e3798daf35d0c8531c8c7030f4b5929809e91f64084)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3f34087) (.leaf 0x187461a97113b68c883218c8430acb602bd47e01f4877a030c084))
      (.leaf 0xdae3208b5623f87d2)) (.fork (.fork (.leaf 0x17513c54ed5) (.leaf 0x908))
      (.leaf 0x58ad61931d0c7123c07c41efc107))) (.fork (.fork (.fork (.leaf 0x5d64a77)
      (.leaf 0x5d216123240c8631f0c7b31cc7d61f081080304087))
      (.leaf 0x19a13784c8231e4c7023d08ed203c7d51f140c3)) (.fork (.leaf 0x186d5cfd711)
      (.leaf 0x186f611573f58487e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45fd179)
      (.leaf 0x20cd830188458e561d5794f2d3c28ee13594c85254090220907d6))
      (.leaf 0x79a9bf46b218705d116184f0129440f0f10)) (.fork (.fork (.leaf 0x66fcdbb)
      (.leaf 0x6664811)) (.leaf 0x37e8df42e70b942e48b8f2510818))) (.fork (.fork (.fork
      (.leaf 0x19ad2514909) (.leaf 0x61e4ded36bc8111f607d6))
      (.leaf 0x5891622588161e2d10a741f547bf1dec0cb)) (.fork (.leaf 0x19b9461d13b)
      (.leaf 0x448911e4038ffa3fc8ff03b28de636bcd7431b89e91f787d41f287c41f08106)))) (.fork (.fork
      (.fork (.fork (.leaf 0x403c7df) (.leaf
      (words [0xcc1f0877a030c085, 0x8c471f807d71f3c7, 0x244c863214c7c31e, 0xb668d7445d08d783,
      0x1e6a79919a]))) (.leaf 0x1e5d58a961237d8a7429840c3)) (.fork (.leaf 0x161d410cff7)
      (.leaf 0x61bcf12379cd792e388051f5c0c1))) (.fork (.fork (.fork (.leaf 0x18752e64b57) (.leaf
      (words [0xe1251c90022bc7d4, 0xc862c1ca6a29989, 0x138ee13b34df0322, 0x75d4161858495e54,
      0x19a5620984]))) (.leaf 0x40450093fd4e9f3a5cd753234c7a)) (.fork (.leaf 0x1e55669599b)
      (.leaf 0x18815d6174e5d3171158891303798c7c31c8a6023d08071f5c7cf1d440c3))))))

/-- A part of `db6_9`. -/
def db6_9_245 : Bank ℕ :=
  .fork db6_9_243 db6_9_244

/-- A part of `db6_9`. -/
def db6_9_246 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2220886) (.leaf
      (words [0x582d38a6c24287de, 0xb9c2d90b622d80b, 0x8495ef3240c8c2e8, 0xa5d9163858ad6185,
      0x9aa669186e61b186, 0x1e6466b1]))) (.leaf 0x4480ff43b20c702d107bf)) (.fork (.fork
      (.leaf 0xdaf320cc29) (.leaf
      (words [0xdc1f587c41f080c3, 0x4c732d709091f807, 0xc58de23590c86321, 0xa58a962958755ed3,
      0x79559a]))) (.leaf 0x171158f50644020ff032188321f0c0cd))) (.fork (.fork (.fork
      (.leaf 0x161d203c7c5) (.leaf 0x15ed4018d783218c7c2bc87d61f080c1)) (.leaf 0x31bcc29)) (.fork
      (.leaf 0x17534134fff) (.leaf 0x162b31d0107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x162e58b162a58a1626) (.leaf
      (words [0xdd1f64107032c087, 0x8f623d08ae20647, 0xd80b4c2bd4a7429c, 0x33214c7931ccb632,
      0x61337e8daf369cc9, 0x176a5d2d7195c3d]))) (.leaf 0x164258e0df837b8de4366cd7635b0d622d208f0))
      (.fork (.fork (.leaf 0x12b13cb4eab) (.leaf 0x1877611cde036bcc29)) (.leaf 0x5cfd0081f847bf)))
      (.fork (.fork (.fork (.leaf 0xf1329849df) (.leaf 0x66a9886621175558a40c1)) (.leaf
      (words [0xea23108ba1f300c3, 0xaf3276c90824048, 0x690d763240c7f2c2, 0x3ff8ee83b90ec83,
      0x71144b112a418900, 0x1]))) (.fork (.leaf 0x171957b55d9)
      (.leaf 0xc7431c87de1f5c7ca1f000c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36c4daf)
      (.leaf 0x3208af20304084)) (.leaf 0x104e411103a30fc8ba)) (.fork (.fork (.leaf 0xeb3361cd5f)
      (.leaf 0x7975e5561fd7575d29629578d04237acd743248c90321cc711f387cc1f200c1))
      (.leaf 0x19a25cfd711578d0083fc0edb3798c932d10b07201c7d91f2c7c30334084))) (.fork (.fork (.fork
      (.leaf 0x106125648b9)
      (.leaf 0x7e259a4620d7565d3161857955d9369cd7831d0c7231c0b442bc87d51f247c2))
      (.leaf 0x6719768463112f4189006357ccdc3240c4630d4b1a2c209ee276c8ba1f140cb)) (.fork
      (.leaf 0x171944ed12b) (.leaf 0x18775848ffe3a84de636bcd5e311c9f3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5dac0c3) (.leaf 0x19ab5d54d7835c8c9131ecb572bc89ee23087e01f340c1))
      (.leaf 0x620575558a55db)) (.fork (.leaf 0x18993ce4ee1)
      (.leaf 0x6694f1c37c4c7d2e607e1041c0c3))) (.fork (.fork (.fork (.leaf 0xf172e4cb07)
      (.leaf 0x174832407c21de80c1)) (.leaf 0x20be7e48cd22538822)) (.fork (.leaf 0x1f895d5574b)
      (.leaf 0x61dd6123798084)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ca4b27)
      (.leaf
      (words [0xa41d6c7530304087, 0x482820947e11eb87, 0x9dca74271c8f7224, 0x23f60d5f31ccaf52,
      0x4fa44ecff53fb0fe, 0x83360bf6235]))) (.leaf 0x90a24008f623b0889)) (.fork (.fork
      (.leaf 0x15d931e4c6f) (.leaf 0x5d20c903218c7831cc7cc1f107c2))
      (.leaf 0x66618775d58df0298090b24208f71f0c0cd))) (.fork (.fork (.fork (.leaf 0xb1322ec893)
      (.leaf
      (words [0xf023b07e31f800c1, 0xb4429f490823d88, 0x1c8b662d80b4e2d2, 0x3234c7c31ecc753,
      0x87261c186c5d0cc9, 0xc19a661f187a61d1, 0x1e5566]))) (.leaf 0x10133b94e972c4c7e1)) (.fork
      (.leaf 0x19a7411d017) (.leaf 0x162b5860c7423b47c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7e55f93) (.leaf
      (words [0xe01f5c7c1041c0c1, 0xb562c20af522b87, 0x594c8331f0c342d8, 0x23ba0ee63b10dfa3,
      0x413901]))) (.leaf 0x5420df837b8de43644d7635b0d622ce8a0e)) (.fork (.fork
      (.leaf 0x17193bacecf) (.leaf 0x66907cc)) (.leaf 0x5c64fff37e87e104200c3))) (.fork (.fork
      (.fork (.leaf 0x15112a14a0d) (.leaf 0xb632d3490023d48ec))
      (.leaf 0xd7631f0c7a31e08fa23d07cf1f200c3)) (.fork (.leaf 0x1f9758e561d) (.leaf
      (words [0x8e251c7e11f600c1, 0x11223fc8ec431c4b, 0x86d5e345a9133449, 0xf5d6975858b962c5,
      0x66b587])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x112e44b112a44a1126)
      (.leaf 0x3578c863208af529d08281f847d41f30779030c087)) (.leaf 0x18966230daf2d60900)) (.fork
      (.fork (.leaf 0x175537d4da5) (.leaf 0x17493780d7532407e0))
      (.leaf 0x5d5d73f58a51403b98d793118b6224388f51f5c0cd))) (.fork (.fork (.fork
      (.leaf 0x176125448f7) (.leaf 0x162935e0c902bc8a60))
      (.leaf 0x671d847545d4b052a912f403cf3b2d4c90f20cc7b8)) (.fork (.leaf 0x199b459513b)
      (.leaf 0x11211f0c085)))) (.fork (.fork (.fork (.fork (.leaf 0x3b847d7) (.leaf
      (words [0xe01f307ca1f080c3, 0x8c73311cb4f23207, 0x234c883214c7c31e, 0x63fc8ee03b78d783,
      0x74c587100c402900, 0x7e2586f5d49]))) (.leaf 0x59096382d208f0)) (.fork (.leaf 0x15ef4044ff1)
      (.leaf 0xc8c3208c7831b8a751f747cd04200cb))) (.fork (.fork (.fork (.leaf 0x17492e64b4f)
      (.leaf 0x199b61bd743)) (.leaf 0x19c658f511f27a895b20c882d1f8c7c3)) (.fork
      (.leaf 0x1f99624587d) (.leaf 0x19ab5d357475c6d17045a8ffc3c70ee73b40b942e387cf))))))

/-- A part of `db6_9`. -/
def db6_9_247 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6)
      (.leaf 0x19c15d9113d44dd1283234c893124b592d48b4e2d08b1b24288c41f3c0c1))
      (.leaf 0x11864168f2e3358825)) (.fork (.fork (.leaf 0x100f3234c3f) (.leaf
      (words [0xd61f107c21f04107, 0x4b5629a8a611f707, 0x224c8431e8c732d8, 0x33b4cdf1357cc903,
      0x61bd61]))) (.leaf 0x7e71f9237c4b92299893a))) (.fork (.fork (.fork (.leaf 0x189520b47d3)
      (.leaf 0x3218c7c2bc87c2)) (.leaf 0x3b14c9331f0b4e2d108291f380cd)) (.fork
      (.leaf 0x1875410d009) (.leaf 0x666173e5c6562b5848ee4321c1060304084)))) (.fork (.fork (.fork
      (.fork (.leaf 0x61e5877) (.leaf
      (words [0xd51f347c51f080c3, 0x490b1f887e01f747, 0x7ecb602d58b4c298, 0xc58a16184048ee63,
      0x9ac66a97405c4562, 0x1]))) (.leaf 0x44e913044989f3)) (.fork (.fork (.leaf 0x16133c3cecd)
      (.leaf 0x44a0c7c2d387cf041c0cd))
      (.leaf 0x669d87861d186e5d2173f5c3d16a44e4c74311c9f523208111f587d4))) (.fork (.fork (.fork
      (.leaf 0x44b49f3) (.leaf 0x57bcd5e31cc7e11f0877a)) (.leaf 0x611d5ef)) (.fork
      (.leaf 0x199b584d5ed) (.leaf 0x5d44f183c58ed537c48b4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf3a3ce0f363cd0f32) (.leaf 0x5d7cf2c3b38ba829f49e720a07cd))
      (.leaf 0x20c27e59e6a3354826)) (.fork (.fork (.leaf 0x4194d6f) (.leaf 0x3240c7c2d807cc))
      (.leaf 0x1634334cc832d88b5c2d68b4c2d148f720a47dc1f387cc1d400cd))) (.fork (.fork (.fork
      (.leaf 0x4e148fb) (.leaf 0x587d17437c4d6f2e607c3)) (.leaf
      (words [0x281f847d91f247b8, 0xca0c23b48c3221c8, 0x1d0c702d24b38284, 0xc3b84ec93b00d5f3,
      0x4b052b937c4de0fe, 0x3950c54214c052f5, 0x21f75da551654]))) (.fork (.leaf 0x1845450d131)
      (.leaf 0x61dcfff3fd8de636bcd6f3244c85311ca631f5c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2ca47a7) (.leaf
      (words [0xd51f487ca1f140c1, 0x8c622448051f807, 0xe2cb4529808f623d, 0x13224c8231c0c6f2,
      0x1294158dfb35d4c9, 0x79616584916844e5, 0x186d58]))) (.leaf 0x19b82d8890a)) (.fork
      (.leaf 0x113b403cfcb) (.leaf 0x58ad61931d0c711f30107))) (.fork (.fork (.fork
      (.leaf 0x12532d34b27) (.leaf
      (words [0xc91f847cf1dec0c3, 0xca6c29a0a6027789, 0x1f0c7831c0b922c1, 0x73788de03234c873,
      0x74b586100a3c58df, 0x586f611d74e5d31, 0x7e25e5562])))
      (.leaf 0x19c658f519046291204194fcb3b14d742ecc95b24007e21f7c7c3)) (.fork (.leaf 0x19ab6215845)
      (.leaf
      (words [0xd21f347c41f08106, 0xc8f023b88ec20607, 0x208c7231c0a7029a, 0x3fc8dfb3798dae3,
      0x75758a55e344d913, 0x621d]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30fcc3d) (.leaf
      (words [0xcb1de41070304087, 0xcb08271c8281f607, 0x224c7d30d0c2b2c6, 0xf3b10df43590d603,
      0x100f401cf2]))) (.leaf 0x66798725d1961a3798a5d)) (.fork (.fork (.leaf 0x61acc89)
      (.leaf 0x18815c3cc8731f8c7c298090923d88191f707d21f287c81ef80c3))
      (.leaf 0x623187a61c186e3244c8329dc0cd))) (.fork (.fork (.fork (.leaf 0xed924148af)
      (.leaf 0x187461b0c9031f0b4e2bc80c1)) (.leaf 0x3cd8f2c35d8d6c3594b0827708b0)) (.fork
      (.leaf 0x150345f5119) (.leaf 0x113d3b94b61)))) (.fork (.fork (.fork (.fork (.leaf 0x449c0c1)
      (.leaf 0x173e37ecc863208c732d807e1030c085)) (.leaf 0x24387e1)) (.fork (.leaf 0x18453b9ced9)
      (.leaf 0x31c4c291f5c0c3))) (.fork (.fork (.fork (.leaf 0x66aca73) (.leaf
      (words [0xce1f307c41f080c1, 0x8f023b87d81f487, 0x1f0b602d58b4229d, 0x458a962957b4c8c3,
      0x1e555d3974]))) (.leaf 0x5d7d75937dccd431e4b6024200c3)) (.fork (.leaf 0x19995cfd71b)
      (.leaf 0x19a25d5573f5878c8631d4c7031b8a611f847c00334087))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x137c4de93784dd9374) (.leaf
      (words [0x11f847d81dec0c3, 0xc6e2d30b4329d09, 0x234c8831f8c7c31e, 0xe3b50ed237e8cd93,
      0x886621164258f0ff, 0x1]))) (.leaf 0x3698c7a2d388f61f280c1)) (.fork (.fork
      (.leaf 0xff93b14e97) (.leaf 0xffe3f2ced11f340c3)) (.leaf 0x5cfcc931f8c7d7))) (.fork (.fork
      (.fork (.leaf 0xb93299c9bd)
      (.leaf 0x66958875c6561d4019004379cc8d3210c732d607e11f647c2041c0c1))
      (.leaf 0x18474024f1630c8b08276c7e11f307c2)) (.fork (.leaf 0x15e5498d249)
      (.leaf 0x3a5cc712d147c3)))) (.fork (.fork (.fork (.fork (.leaf 0x44dc7d9)
      (.leaf 0x19ab58a513040190043fc8ff036bcd7831e4c712e787e01f307c3))
      (.leaf 0x111f3fd4fcb2c6c7c3)) (.fork (.leaf 0x170f401cffd)
      (.leaf 0x187e61d962b587961857955d9403d00737e8c8731c4c3d29d08ba1f547c9))) (.fork (.fork (.fork
      (.leaf 0x19a12e4cb67) (.leaf 0x3240c8231f0b4c29d0a601f847cc1f247c51f08107))
      (.leaf 0x66e57655d0173e5c6d05d404d00135b8d64324c90a1f78106)) (.fork (.leaf 0x20bf66e59ab)
      (.leaf 0x66acde61f5c0cb))))))

/-- A part of `db6_9`. -/
def db6_9_248 : Bank ℕ :=
  .fork db6_9_246 db6_9_247

/-- A part of `db6_9`. -/
def db6_9_249 : Bank ℕ :=
  .fork db6_9_245 db6_9_248

/-- A part of `db6_9`. -/
def db6_9_250 : Bank ℕ :=
  .fork db6_9_242 db6_9_249

/-- A part of `db6_9`. -/
def db6_9_251 : Bank ℕ :=
  .fork db6_9_235 db6_9_250

/-- A part of `db6_9`. -/
def db6_9_252 : Bank ℕ :=
  .fork db6_9_220 db6_9_251

/-- A part of `db6_9`. -/
def db6_9_253 : Bank ℕ :=
  .fork db6_9_189 db6_9_252

/-- A part of `db6_9`. -/
def db6_9_254 : Bank ℕ :=
  .fork db6_9_126 db6_9_253

/-- The clauses of the refutation of the board 6_9. -/
def db6_9 : Bank ℕ :=
  db6_9_254

end RACatalog.S4N0.RA2997
